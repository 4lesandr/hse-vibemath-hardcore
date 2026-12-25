/-
  HardCube3D/Grid3D.lean
  First-principles Pure Lean 4.20.0 (`Init`-only, ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`) formalization of the 3D Hard-Core (3D (0,1)-RLL) model
  on rectangular boxes `P_a □ P_b □ P_c`, cylinders, and toroidal tubes:
    - `G3D a b c pa pb pc` : exact independent-set count over `[0, 2^(a*b*c))`
    - `G a b c := G3D a b c false false false` (OEIS A292702 on the diagonal)
    - Full 3-axis permutation symmetries (`G3D_swap_ab`, `G3D_swap_bc`, `G3D_swap_ac`)
    - Monotonicity, positivity, `2^(a*b*c)` upper bound, periodic ≤ open
    - Exact 3D transfer-matrix identity (`G3D_eq_transfer`) and trace duality (`G3D_eq_trace`)
-/

import HardSquare.LinAlg

namespace HardCube3D

open HardSquare

/-! ### 1. Elementary Boolean quantifiers and bit-manipulation lemmas -/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

theorem allBelow_eq_true (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i < n
      · exact h1 i h
      · have : i = n := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem testBit_div_two_pow (s k i : Nat) :
    (s / 2 ^ k).testBit i = s.testBit (k + i) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem testBit_eq_false_of_lt {s K k : Nat} (hs : s < 2 ^ K) (hk : K ≤ k) :
    s.testBit k = false := by
  have hlt : s < 2 ^ k := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hk)
  exact Nat.testBit_lt_two_pow hlt

theorem land_eq_zero_iff_testBit (u v : Nat) :
    (u &&& v) = 0 ↔ ∀ k, (!(u.testBit k && v.testBit k)) = true := by
  constructor
  · intro h k
    have hk : (u &&& v).testBit k = false := by rw [h]; exact Nat.zero_testBit k
    rw [Nat.testBit_and] at hk
    simp [hk]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    have hk := h k
    cases hu : u.testBit k <;> cases hv : v.testBit k <;> simp_all

/-! ### 2. Bit-permutation bijection on `List.range (2 ^ K)` -/

def buildBits (K : Nat) (f : Nat → Bool) : Nat :=
  match K with
  | 0 => 0
  | k + 1 => buildBits k f + if f k then 2 ^ k else 0

theorem buildBits_lt (K : Nat) (f : Nat → Bool) : buildBits K f < 2 ^ K := by
  induction K with
  | zero => simp [buildBits]
  | succ k ih =>
    simp only [buildBits, Nat.pow_succ]
    cases f k <;> simp <;> omega

theorem testBit_buildBits (K : Nat) (f : Nat → Bool) (i : Nat) :
    (buildBits K f).testBit i = if i < K then f i else false := by
  induction K with
  | zero => simp [buildBits]
  | succ k ih =>
    simp only [buildBits]
    have hlt : buildBits k f < 2 ^ k := buildBits_lt k f
    cases hfk : f k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hi : i < k
      · have hi1 : i < k + 1 := by omega
        simp [hi, hi1]
      · by_cases hik : i = k
        · subst hik; simp [hfk]
        · have hi1 : ¬ i < k + 1 := by omega
          simp [hi, hi1]
    · simp only [↓reduceIte]
      have hadd : buildBits k f + 2 ^ k = buildBits k f ||| 2 ^ k := by
        symm
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hj : j < k
        · have hne : k ≠ j := by omega
          have hdiv : (buildBits k f + 2 ^ k) / 2 ^ j = buildBits k f / 2 ^ j + 2 ^ (k - j) := by
            have hk : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hk, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
          have heven : 2 ^ (k - j) % 2 = 0 := by
            obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
            rw [hd, Nat.pow_succ]; omega
          simp only [hne, decide_false, Bool.or_false, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          have hmod : (buildBits k f / 2 ^ j + 2 ^ (k - j)) % 2 = (buildBits k f / 2 ^ j) % 2 := by omega
          simp [Nat.and_one_is_mod, hmod]
        · by_cases hjk : j = k
          · subst hjk
            have h0 : buildBits j f / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
            have h1 : (buildBits j f + 2 ^ j) / 2 ^ j = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos j), h0]
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
          · have hne : k ≠ j := by omega
            have hlt1 : buildBits k f + 2 ^ k < 2 ^ j := by
              have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
              rw [Nat.pow_succ] at hle; omega
            have hlt0 : buildBits k f < 2 ^ j := by omega
            simp only [hne, decide_false, Bool.or_false]
            rw [Nat.testBit_lt_two_pow hlt0, Nat.testBit_lt_two_pow hlt1]
      rw [hadd, Nat.testBit_or, ih, Nat.testBit_two_pow]
      by_cases hi : i < k
      · have hi1 : i < k + 1 := by omega
        have hne : k ≠ i := by omega
        simp [hi, hi1, hne]
      · by_cases hik : i = k
        · subst hik; simp [hfk]
        · have hi1 : ¬ i < k + 1 := by omega
          have hne : k ≠ i := by omega
          simp [hi, hi1, hne]

def permBits (K : Nat) (invPerm : Nat → Nat) (s : Nat) : Nat :=
  buildBits K (fun i => s.testBit (invPerm i))

theorem permBits_lt (K : Nat) (invPerm : Nat → Nat) (s : Nat) :
    permBits K invPerm s < 2 ^ K := buildBits_lt K _

theorem testBit_permBits (K : Nat) (invPerm : Nat → Nat) (s i : Nat) (hi : i < K) :
    (permBits K invPerm s).testBit i = s.testBit (invPerm i) := by
  simp [permBits, testBit_buildBits, hi]

/-! ### 3. Cardinality bijection lemma on `List.filter` -/

theorem length_filter_eq_sumList {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = sumList (fun x => if p x then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, sumList]
    cases p x <;> simp [ih] <;> omega

theorem card_filter_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {la : List α} {lb : List β} (ha : la.Nodup) (hb : lb.Nodup)
    (pa : α → Bool) (pb : β → Bool)
    (toB : α → β) (toA : β → α)
    (hmemB : ∀ x ∈ la, toB x ∈ lb)
    (hmemA : ∀ y ∈ lb, toA y ∈ la)
    (hleft : ∀ x ∈ la, toA (toB x) = x)
    (hright : ∀ y ∈ lb, toB (toA y) = y)
    (hpred : ∀ x ∈ la, pb (toB x) = pa x) :
    (la.filter pa).length = (lb.filter pb).length := by
  rw [length_filter_eq_sumList, length_filter_eq_sumList]
  rw [← sumList_bij la lb toB toA ha hb hmemB hmemA hleft hright (fun y => if pb y then 1 else 0)]
  exact sumList_congr (fun x hx => by rw [hpred x hx])

theorem card_filter_bitPerm (K : Nat) (p q : Nat → Bool)
    (f g : Nat → Nat)
    (hf_lt : ∀ i, i < K → f i < K)
    (hg_lt : ∀ i, i < K → g i < K)
    (hfg : ∀ i, i < K → f (g i) = i)
    (hgf : ∀ i, i < K → g (f i) = i)
    (hpred : ∀ s, s < 2 ^ K → q (permBits K f s) = p s) :
    ((List.range (2 ^ K)).filter p).length = ((List.range (2 ^ K)).filter q).length := by
  apply card_filter_bij List.nodup_range List.nodup_range p q (permBits K f) (permBits K g)
  · intro s _; exact List.mem_range.mpr (permBits_lt K f s)
  · intro s _; exact List.mem_range.mpr (permBits_lt K g s)
  · intro s hs
    have hslt : s < 2 ^ K := List.mem_range.mp hs
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < K
    · rw [testBit_permBits K g _ i hi, testBit_permBits K f s (g i) (hg_lt i hi), hfg i hi]
    · rw [testBit_eq_false_of_lt (permBits_lt K g _) (by omega),
          testBit_eq_false_of_lt hslt (by omega)]
  · intro s hs
    have hslt : s < 2 ^ K := List.mem_range.mp hs
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < K
    · rw [testBit_permBits K f _ i hi, testBit_permBits K g s (f i) (hf_lt i hi), hgf i hi]
    · rw [testBit_eq_false_of_lt (permBits_lt K f _) (by omega),
          testBit_eq_false_of_lt hslt (by omega)]
  · intro s hs
    exact hpred s (List.mem_range.mp hs)

/-! ### 4. First-Principles Definition of 3D Independent Sets `G3D a b c pa pb pc` -/

/-- Index of cell `(x, y, z)` in `a × b × c` with outermost coordinate `z`:
    `idx3D a b x y z = z * (a * b) + (x * b + y)`. -/
def idx3D (a b x y z : Nat) : Nat := z * (a * b) + (x * b + y)

theorem idx3D_lt {a b c x y z : Nat} (hx : x < a) (hy : y < b) (hz : z < c) :
    idx3D a b x y z < c * (a * b) := by
  unfold idx3D
  have hxy : x * b + y < a * b := by
    have h1 : x * b + b ≤ a * b := by
      have : (x + 1) * b ≤ a * b := Nat.mul_le_mul_right b hx
      simpa [Nat.add_mul, Nat.one_mul] using this
    omega
  have hzc : z * (a * b) + (a * b) ≤ c * (a * b) := by
    have : (z + 1) * (a * b) ≤ c * (a * b) := Nat.mul_le_mul_right (a * b) hz
    simpa [Nat.add_mul, Nat.one_mul] using this
  omega

/-- Extract 2D layer `z` (an `a * b`-bit integer) from a 3D bitmask `s`. -/
def sliceAt (a b z s : Nat) : Nat := (s / 2 ^ (z * (a * b))) % 2 ^ (a * b)

theorem sliceAt_lt (a b z s : Nat) : sliceAt a b z s < 2 ^ (a * b) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem testBit_sliceAt (a b z s k : Nat) :
    (sliceAt a b z s).testBit k = if k < a * b then s.testBit (z * (a * b) + k) else false := by
  unfold sliceAt
  rw [Nat.testBit_mod_two_pow, testBit_div_two_pow]
  by_cases hk : k < a * b <;> simp [hk]

/-- First-principles cell-level validity of a 3D bitmask `s` on `a × b × c`
    with periodic flags `(pa, pb, pc)` along axes `(x, y, z)`. -/
def validBox (a b c : Nat) (pa pb pc : Bool) (s : Nat) : Bool :=
  allBelow a (fun x => allBelow b (fun y => allBelow c (fun z =>
    let cur := s.testBit (idx3D a b x y z)
    (if x + 1 < a then !(cur && s.testBit (idx3D a b (x + 1) y z)) else true) &&
    (if pa && decide (a > 1) && decide (x == 0) then !(cur && s.testBit (idx3D a b (a - 1) y z)) else true) &&
    (if y + 1 < b then !(cur && s.testBit (idx3D a b x (y + 1) z)) else true) &&
    (if pb && decide (b > 1) && decide (y == 0) then !(cur && s.testBit (idx3D a b x (b - 1) z)) else true) &&
    (if z + 1 < c then !(cur && s.testBit (idx3D a b x y (z + 1))) else true) &&
    (if pc && decide (c > 1) && decide (z == 0) then !(cur && s.testBit (idx3D a b x y (c - 1))) else true)
  )))

/-- Exact number of independent sets in the 3D grid graph with boundary flags `(pa, pb, pc)`. -/
def G3D (a b c : Nat) (pa pb pc : Bool) : Nat :=
  ((List.range (2 ^ (c * (a * b)))).filter (validBox a b c pa pb pc)).length

/-- Open 3D box `P_a □ P_b □ P_c` (on the diagonal `G N N N`, OEIS A292702). -/
def G (a b c : Nat) : Nat := G3D a b c false false false

/-- Periodic along axis 1 (`C_a □ P_b □ P_c`). -/
def Gcyl1 (a b c : Nat) : Nat := G3D a b c true false false

/-- Periodic along axis 2 (`P_a □ C_b □ P_c`). -/
def Gcyl2 (a b c : Nat) : Nat := G3D a b c false true false

/-- Periodic along axes 1 and 2 (`C_a □ C_b □ P_c`). -/
def Gtor12 (a b c : Nat) : Nat := G3D a b c true true false

/-- Valid 2D slice bitmask on `a × b` with boundary flags `(pa, pb)`. -/
def validSlice (a b : Nat) (pa pb : Bool) (u : Nat) : Bool :=
  allBelow a (fun x => allBelow b (fun y =>
    let cur := u.testBit (x * b + y)
    (if x + 1 < a then !(cur && u.testBit ((x + 1) * b + y)) else true) &&
    (if pa && decide (a > 1) && decide (x == 0) then !(cur && u.testBit ((a - 1) * b + y)) else true) &&
    (if y + 1 < b then !(cur && u.testBit (x * b + (y + 1))) else true) &&
    (if pb && decide (b > 1) && decide (y == 0) then !(cur && u.testBit (x * b + (b - 1))) else true)
  ))

/-- Exact sorted list of all valid 2D slice bitmasks in `[0, 2^(a*b))`. -/
def validSlices (a b : Nat) (pa pb : Bool) : List Nat :=
  (List.range (2 ^ (a * b))).filter (validSlice a b pa pb)

theorem validSlices_nodup (a b : Nat) (pa pb : Bool) :
    (validSlices a b pa pb).Nodup :=
  List.nodup_range.filter _

theorem mem_validSlices (a b : Nat) (pa pb : Bool) (u : Nat) :
    u ∈ validSlices a b pa pb ↔ u < 2 ^ (a * b) ∧ validSlice a b pa pb u = true := by
  simp [validSlices, List.mem_filter, List.mem_range]

/-- Bitmask compatibility between adjacent 2D layers: `1` iff `(u &&& v) = 0`. -/
def T_bitCompat (u v : Nat) : Nat := if (u &&& v) == 0 then 1 else 0

theorem T_bitCompat_symm (u v : Nat) : T_bitCompat u v = T_bitCompat v u := by
  simp [T_bitCompat, Nat.and_comm]

theorem validBox_iff (a b c : Nat) (pa pb pc : Bool) (s : Nat) :
    validBox a b c pa pb pc s = true ↔
      (∀ x y z, x < a → y < b → z < c →
        (x + 1 < a → (!(s.testBit (idx3D a b x y z) && s.testBit (idx3D a b (x + 1) y z))) = true) ∧
        (pa = true → a > 1 → x = 0 → (!(s.testBit (idx3D a b 0 y z) && s.testBit (idx3D a b (a - 1) y z))) = true) ∧
        (y + 1 < b → (!(s.testBit (idx3D a b x y z) && s.testBit (idx3D a b x (y + 1) z))) = true) ∧
        (pb = true → b > 1 → y = 0 → (!(s.testBit (idx3D a b x 0 z) && s.testBit (idx3D a b x (b - 1) z))) = true) ∧
        (z + 1 < c → (!(s.testBit (idx3D a b x y z) && s.testBit (idx3D a b x y (z + 1)))) = true) ∧
        (pc = true → c > 1 → z = 0 → (!(s.testBit (idx3D a b x y 0) && s.testBit (idx3D a b x y (c - 1)))) = true)) := by
  unfold validBox
  rw [allBelow_eq_true]
  constructor
  · intro h x y z hx hy hz
    have h1 := (allBelow_eq_true b _).mp (h x hx) y hy
    have h2 := (allBelow_eq_true c _).mp h1 z hz
    simp only [Bool.and_eq_true] at h2
    rcases h2 with ⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hlt; rw [if_pos hlt] at ha1; exact ha1
    · intro hpa ha hx0; subst hx0
      rw [if_pos ⟨⟨hpa, decide_eq_true ha⟩, decide_eq_true rfl⟩] at ha2; exact ha2
    · intro hlt; rw [if_pos hlt] at hb1; exact hb1
    · intro hpb hb hy0; subst hy0
      rw [if_pos ⟨⟨hpb, decide_eq_true hb⟩, decide_eq_true rfl⟩] at hb2; exact hb2
    · intro hlt; rw [if_pos hlt] at hc1; exact hc1
    · intro hpc hc hz0; subst hz0
      rw [if_pos ⟨⟨hpc, decide_eq_true hc⟩, decide_eq_true rfl⟩] at hc2; exact hc2
  · intro h x hx
    rw [allBelow_eq_true]; intro y hy
    rw [allBelow_eq_true]; intro z hz
    rcases h x y z hx hy hz with ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · split; exact ha1 ‹_›; rfl
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hpa, ha⟩, hx0⟩
        subst hx0; exact ha2 hpa ha rfl
      · rfl
    · split; exact hb1 ‹_›; rfl
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hpb, hb⟩, hy0⟩
        subst hy0; exact hb2 hpb hb rfl
      · rfl
    · split; exact hc1 ‹_›; rfl
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hpc, hc⟩, hz0⟩
        subst hz0; exact hc2 hpc hc rfl
      · rfl

theorem validBox_zero (a b c : Nat) (pa pb pc : Bool) :
    validBox a b c pa pb pc 0 = true := by
  rw [validBox_iff]
  intro x y z _ _ _
  refine ⟨fun _ => by simp, fun _ _ _ => by simp, fun _ => by simp,
          fun _ _ _ => by simp, fun _ => by simp, fun _ _ _ => by simp⟩

theorem G3D_pos (a b c : Nat) (pa pb pc : Bool) : G3D a b c pa pb pc ≥ 1 := by
  unfold G3D
  have hmem : 0 ∈ (List.range (2 ^ (c * (a * b)))).filter (validBox a b c pa pb pc) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨Nat.two_pow_pos _, validBox_zero a b c pa pb pc⟩
  cases h : (List.range (2 ^ (c * (a * b)))).filter (validBox a b c pa pb pc) with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp

theorem G3D_le_two_pow (a b c : Nat) (pa pb pc : Bool) :
    G3D a b c pa pb pc ≤ 2 ^ (c * (a * b)) := by
  unfold G3D
  calc ((List.range (2 ^ (c * (a * b)))).filter (validBox a b c pa pb pc)).length
      ≤ (List.range (2 ^ (c * (a * b)))).length := List.length_filter_le _ _
    _ = 2 ^ (c * (a * b)) := List.length_range

theorem G3D_per_le_open_c (a b c : Nat) (pa pb : Bool) :
    G3D a b c pa pb true ≤ G3D a b c pa pb false := by
  unfold G3D
  rw [length_filter_eq_sumList, length_filter_eq_sumList]
  apply sumList_le; intro s _
  by_cases h : validBox a b c pa pb true s = true
  · have h' : validBox a b c pa pb false s = true := by
      rw [validBox_iff] at h ⊢
      intro x y z hx hy hz
      rcases h x y z hx hy hz with ⟨h1, h2, h3, h4, h5, _⟩
      exact ⟨h1, h2, h3, h4, h5, fun hfalse => Bool.noConfusion hfalse⟩
    simp [h, h']
  · simp [h]

/-! ### 5. Exact 3-Axis Permutation Symmetries (`G3D_swap_ab`, `G3D_swap_bc`, `G3D_swap_ac`) -/

/-- Swap `(x, y)` coordinates inside flat `c * (a * b)` index. -/
def swapABIdx (a b i : Nat) : Nat :=
  let ab := a * b
  let z := i / ab
  let r := i % ab
  let x := r / b
  let y := r % b
  z * (b * a) + (y * a + x)

theorem swapABIdx_idx3D {a b x y z : Nat} (hx : x < a) (hy : y < b) :
    swapABIdx a b (idx3D a b x y z) = idx3D b a y x z := by
  unfold swapABIdx idx3D
  have hab : a * b > 0 := Nat.mul_pos (by omega) (by omega)
  have hxy : x * b + y < a * b := by
    have : (x + 1) * b ≤ a * b := Nat.mul_le_mul_right b hx
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hdiv : (z * (a * b) + (x * b + y)) / (a * b) = z := by
    rw [Nat.mul_comm z (a * b), Nat.mul_add_div hab, Nat.div_eq_of_lt hxy, Nat.add_zero]
  have hmod : (z * (a * b) + (x * b + y)) % (a * b) = x * b + y := by
    rw [Nat.mul_comm z (a * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
  have hxdiv : (x * b + y) / b = x := by
    rw [Nat.mul_comm x b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
  have hymod : (x * b + y) % b = y := by
    rw [Nat.mul_comm x b, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  dsimp only
  rw [hdiv, hmod, hxdiv, hymod]

theorem idx3D_decomp {a b c i : Nat} (hi : i < c * (a * b)) :
    let ab := a * b
    let z := i / ab
    let r := i % ab
    let x := r / b
    let y := r % b
    x < a ∧ y < b ∧ z < c ∧ idx3D a b x y z = i := by
  have hab : a * b > 0 := by
    cases h : a * b with
    | zero => rw [h, Nat.mul_zero] at hi; omega
    | succ _ => omega
  have hb : b > 0 := by
    cases b with
    | zero => rw [Nat.mul_zero] at hab; omega
    | succ _ => omega
  have hz : i / (a * b) < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hr : i % (a * b) < a * b := Nat.mod_lt i hab
  have hr' : i % (a * b) < b * a := by rw [Nat.mul_comm b a]; exact hr
  have hx : (i % (a * b)) / b < a := Nat.div_lt_of_lt_mul hr'
  have hy : (i % (a * b)) % b < b := Nat.mod_lt _ hb
  refine ⟨hx, hy, hz, ?_⟩
  unfold idx3D
  have h1 : (i % (a * b)) / b * b + (i % (a * b)) % b = i % (a * b) := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (i % (a * b)) b
  have h2 : i / (a * b) * (a * b) + i % (a * b) = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i (a * b)
  rw [h1, h2]

theorem G3D_swap_ab (a b c : Nat) (pa pb pc : Bool) :
    G3D a b c pa pb pc = G3D b a c pb pa pc := by
  unfold G3D
  have hK : c * (a * b) = c * (b * a) := by rw [Nat.mul_comm a b]
  rw [← hK]
  apply card_filter_bitPerm (c * (a * b))
    (validBox a b c pa pb pc) (validBox b a c pb pa pc)
    (swapABIdx b a) (swapABIdx a b)
  · intro i hi
    have hi' : i < c * (b * a) := hK ▸ hi
    rcases idx3D_decomp hi' with ⟨hy, hx, hz, heq⟩
    rw [← heq, swapABIdx_idx3D hy hx]
    exact idx3D_lt hx hy hz
  · intro i hi
    rcases idx3D_decomp hi with ⟨hx, hy, hz, heq⟩
    rw [← heq, swapABIdx_idx3D hx hy]
    rw [hK]; exact idx3D_lt hy hx hz
  · intro i hi
    rcases idx3D_decomp hi with ⟨hx, hy, hz, heq⟩
    rw [← heq, swapABIdx_idx3D hx hy, swapABIdx_idx3D hy hx]
  · intro i hi
    have hi' : i < c * (b * a) := hK ▸ hi
    rcases idx3D_decomp hi' with ⟨hy, hx, hz, heq⟩
    rw [← heq, swapABIdx_idx3D hy hx, swapABIdx_idx3D hx hy]
  · intro s _
    apply Bool.eq_iff_iff.mpr
    rw [validBox_iff, validBox_iff]
    have hbit : ∀ x y z, x < a → y < b → z < c →
        (permBits (c * (a * b)) (swapABIdx b a) s).testBit (idx3D b a y x z) =
        s.testBit (idx3D a b x y z) := by
      intro x y z hx hy hz
      have hlt : idx3D b a y x z < c * (a * b) := by rw [hK]; exact idx3D_lt hy hx hz
      rw [testBit_permBits _ _ _ _ hlt, swapABIdx_idx3D hy hx]
    constructor
    · intro h x y z hx hy hz
      rcases h y x z hy hx hz with ⟨hb1, hb2, ha1, ha2, hc1, hc2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt; simpa [hbit x y z hx hy hz, hbit (x+1) y z hlt hy hz] using ha1 hlt
      · intro hpa ha hx0; subst hx0
        simpa [hbit 0 y z hx hy hz, hbit (a-1) y z (by omega) hy hz] using ha2 hpa ha rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x (y+1) z hx hlt hz] using hb1 hlt
      · intro hpb hb hy0; subst hy0
        simpa [hbit x 0 z hx hy hz, hbit x (b-1) z hx (by omega) hz] using hb2 hpb hb rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x y (z+1) hx hy hlt] using hc1 hlt
      · intro hpc hc hz0; subst hz0
        simpa [hbit x y 0 hx hy hz, hbit x y (c-1) hx hy (by omega)] using hc2 hpc hc rfl
    · intro h y x z hy hx hz
      rcases h x y z hx hy hz with ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x (y+1) z hx hlt hz] using hb1 hlt
      · intro hpb hb hy0; subst hy0
        simpa [hbit x 0 z hx hy hz, hbit x (b-1) z hx (by omega) hz] using hb2 hpb hb rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit (x+1) y z hlt hy hz] using ha1 hlt
      · intro hpa ha hx0; subst hx0
        simpa [hbit 0 y z hx hy hz, hbit (a-1) y z (by omega) hy hz] using ha2 hpa ha rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x y (z+1) hx hy hlt] using hc1 hlt
      · intro hpc hc hz0; subst hz0
        simpa [hbit x y 0 hx hy hz, hbit x y (c-1) hx hy (by omega)] using hc2 hpc hc rfl

/-- Swap `(y, z)` coordinates inside flat `c * (a * b)` index. -/
def swapBCIdx (a b c i : Nat) : Nat :=
  let ab := a * b
  let z := i / ab
  let r := i % ab
  let x := r / b
  let y := r % b
  y * (a * c) + (x * c + z)

theorem swapBCIdx_idx3D {a b c x y z : Nat} (hx : x < a) (hy : y < b) :
    swapBCIdx a b c (idx3D a b x y z) = idx3D a c x z y := by
  unfold swapBCIdx idx3D
  have hab : a * b > 0 := Nat.mul_pos (by omega) (by omega)
  have hxy : x * b + y < a * b := by
    have : (x + 1) * b ≤ a * b := Nat.mul_le_mul_right b hx
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hdiv : (z * (a * b) + (x * b + y)) / (a * b) = z := by
    rw [Nat.mul_comm z (a * b), Nat.mul_add_div hab, Nat.div_eq_of_lt hxy, Nat.add_zero]
  have hmod : (z * (a * b) + (x * b + y)) % (a * b) = x * b + y := by
    rw [Nat.mul_comm z (a * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
  have hxdiv : (x * b + y) / b = x := by
    rw [Nat.mul_comm x b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
  have hymod : (x * b + y) % b = y := by
    rw [Nat.mul_comm x b, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  dsimp only
  rw [hdiv, hmod, hxdiv, hymod]

theorem G3D_swap_bc (a b c : Nat) (pa pb pc : Bool) :
    G3D a b c pa pb pc = G3D a c b pa pc pb := by
  unfold G3D
  have hK : c * (a * b) = b * (a * c) := by
    calc c * (a * b) = c * a * b := (Nat.mul_assoc c a b).symm
      _ = b * (c * a) := Nat.mul_comm _ b
      _ = b * (a * c) := by rw [Nat.mul_comm c a]
  rw [← hK]
  apply card_filter_bitPerm (c * (a * b))
    (validBox a b c pa pb pc) (validBox a c b pa pc pb)
    (swapBCIdx a c b) (swapBCIdx a b c)
  · intro i hi
    have hi' : i < b * (a * c) := hK ▸ hi
    rcases idx3D_decomp hi' with ⟨hx, hz, hy, heq⟩
    rw [← heq, swapBCIdx_idx3D hx hz]
    exact idx3D_lt hx hy hz
  · intro i hi
    rcases idx3D_decomp hi with ⟨hx, hy, hz, heq⟩
    rw [← heq, swapBCIdx_idx3D hx hy]
    rw [hK]; exact idx3D_lt hx hz hy
  · intro i hi
    rcases idx3D_decomp hi with ⟨hx, hy, hz, heq⟩
    rw [← heq, swapBCIdx_idx3D hx hy, swapBCIdx_idx3D hx hz]
  · intro i hi
    have hi' : i < b * (a * c) := hK ▸ hi
    rcases idx3D_decomp hi' with ⟨hx, hz, hy, heq⟩
    rw [← heq, swapBCIdx_idx3D hx hz, swapBCIdx_idx3D hx hy]
  · intro s _
    apply Bool.eq_iff_iff.mpr
    rw [validBox_iff, validBox_iff]
    have hbit : ∀ x y z, x < a → y < b → z < c →
        (permBits (c * (a * b)) (swapBCIdx a c b) s).testBit (idx3D a c x z y) =
        s.testBit (idx3D a b x y z) := by
      intro x y z hx hy hz
      have hlt : idx3D a c x z y < c * (a * b) := by rw [hK]; exact idx3D_lt hx hz hy
      rw [testBit_permBits _ _ _ _ hlt, swapBCIdx_idx3D hx hz]
    constructor
    · intro h x y z hx hy hz
      rcases h x z y hx hz hy with ⟨ha1, ha2, hc1, hc2, hb1, hb2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt; simpa [hbit x y z hx hy hz, hbit (x+1) y z hlt hy hz] using ha1 hlt
      · intro hpa ha hx0; subst hx0
        simpa [hbit 0 y z hx hy hz, hbit (a-1) y z (by omega) hy hz] using ha2 hpa ha rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x (y+1) z hx hlt hz] using hb1 hlt
      · intro hpb hb hy0; subst hy0
        simpa [hbit x 0 z hx hy hz, hbit x (b-1) z hx (by omega) hz] using hb2 hpb hb rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x y (z+1) hx hy hlt] using hc1 hlt
      · intro hpc hc hz0; subst hz0
        simpa [hbit x y 0 hx hy hz, hbit x y (c-1) hx hy (by omega)] using hc2 hpc hc rfl
    · intro h x z y hx hz hy
      rcases h x y z hx hy hz with ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt; simpa [hbit x y z hx hy hz, hbit (x+1) y z hlt hy hz] using ha1 hlt
      · intro hpa ha hx0; subst hx0
        simpa [hbit 0 y z hx hy hz, hbit (a-1) y z (by omega) hy hz] using ha2 hpa ha rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x y (z+1) hx hy hlt] using hc1 hlt
      · intro hpc hc hz0; subst hz0
        simpa [hbit x y 0 hx hy hz, hbit x y (c-1) hx hy (by omega)] using hc2 hpc hc rfl
      · intro hlt; simpa [hbit x y z hx hy hz, hbit x (y+1) z hx hlt hz] using hb1 hlt
      · intro hpb hb hy0; subst hy0
        simpa [hbit x 0 z hx hy hz, hbit x (b-1) z hx (by omega) hz] using hb2 hpb hb rfl

theorem G3D_swap_ac (a b c : Nat) (pa pb pc : Bool) :
    G3D a b c pa pb pc = G3D c b a pc pb pa := by
  calc G3D a b c pa pb pc
      = G3D b a c pb pa pc := G3D_swap_ab a b c pa pb pc
    _ = G3D b c a pb pc pa := G3D_swap_bc b a c pb pa pc
    _ = G3D c b a pc pb pa := G3D_swap_ab b c a pb pc pa

/-! ### 6. Monotonicity Along Any Open Axis -/

theorem G3D_mono_c (a b c : Nat) (pa pb : Bool) :
    G3D a b c pa pb false ≤ G3D a b (c + 1) pa pb false := by
  unfold G3D
  have hle_exp : 2 ^ (c * (a * b)) ≤ 2 ^ ((c + 1) * (a * b)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (a * b) (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_exp
  rw [hd, List.range_add, List.filter_append, List.length_append]
  have hsub : ((List.range (2 ^ (c * (a * b)))).filter (validBox a b c pa pb false)).length ≤
              ((List.range (2 ^ (c * (a * b)))).filter (validBox a b (c + 1) pa pb false)).length := by
    rw [length_filter_eq_sumList, length_filter_eq_sumList]
    apply sumList_le; intro s hs
    have hslt : s < 2 ^ (c * (a * b)) := List.mem_range.mp hs
    by_cases h : validBox a b c pa pb false s = true
    · have h' : validBox a b (c + 1) pa pb false s = true := by
        rw [validBox_iff] at h ⊢
        intro x y z hx hy hz
        by_cases hzc : z < c
        · rcases h x y z hx hy hzc with ⟨h1, h2, h3, h4, h5, _⟩
          refine ⟨h1, h2, h3, h4, ?_, fun hf => Bool.noConfusion hf⟩
          intro hlt
          by_cases hzc1 : z + 1 < c
          · exact h5 hzc1
          · have htop : s.testBit (idx3D a b x y (z + 1)) = false :=
              testBit_eq_false_of_lt hslt (by
                unfold idx3D
                have : c * (a * b) ≤ (z + 1) * (a * b) := Nat.mul_le_mul_right _ (by omega)
                omega)
            simp [htop]
        · have hz_eq : z = c := by omega
          have htop : ∀ x' y', s.testBit (idx3D a b x' y' z) = false := fun x' y' =>
            testBit_eq_false_of_lt hslt (by
              unfold idx3D
              have : c * (a * b) ≤ z * (a * b) := Nat.mul_le_mul_right _ (by omega)
              omega)
          refine ⟨fun _ => by simp [htop], fun _ _ _ => by simp [htop],
                  fun _ => by simp [htop], fun _ _ _ => by simp [htop],
                  fun hlt => by omega, fun hf => Bool.noConfusion hf⟩
      simp [h, h']
    · simp [h]
  omega

theorem G3D_mono_c_le {a b c1 c2 : Nat} (pa pb : Bool) (h : c1 ≤ c2) :
    G3D a b c1 pa pb false ≤ G3D a b c2 pa pb false := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact Nat.le_trans ih (G3D_mono_c a b (c1 + d) pa pb)

theorem G3D_mono_a_le {a1 a2 b c : Nat} (pb pc : Bool) (h : a1 ≤ a2) :
    G3D a1 b c false pb pc ≤ G3D a2 b c false pb pc := by
  rw [G3D_swap_ac a1 b c, G3D_swap_ac a2 b c]
  exact G3D_mono_c_le pc pb h

theorem G3D_mono_b_le {a b1 b2 c : Nat} (pa pc : Bool) (h : b1 ≤ b2) :
    G3D a b1 c pa false pc ≤ G3D a b2 c pa false pc := by
  rw [G3D_swap_bc a b1 c, G3D_swap_bc a b2 c]
  exact G3D_mono_c_le pa pc h

/-! ### 7. Exact 3D Transfer-Matrix Identity and Trace Duality Along Axis `c` -/

theorem validSlice_iff (a b : Nat) (pa pb : Bool) (u : Nat) :
    validSlice a b pa pb u = true ↔
      (∀ x y, x < a → y < b →
        (x + 1 < a → (!(u.testBit (x * b + y) && u.testBit ((x + 1) * b + y))) = true) ∧
        (pa = true → a > 1 → x = 0 → (!(u.testBit y && u.testBit ((a - 1) * b + y))) = true) ∧
        (y + 1 < b → (!(u.testBit (x * b + y) && u.testBit (x * b + (y + 1)))) = true) ∧
        (pb = true → b > 1 → y = 0 → (!(u.testBit (x * b) && u.testBit (x * b + (b - 1)))) = true)) := by
  unfold validSlice
  rw [allBelow_eq_true]
  constructor
  · intro h x y hx hy
    have h1 := (allBelow_eq_true b _).mp (h x hx) y hy
    simp only [Bool.and_eq_true] at h1
    rcases h1 with ⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt; rw [if_pos hlt] at ha1; exact ha1
    · intro hpa ha hx0; subst hx0
      rw [if_pos ⟨⟨hpa, decide_eq_true ha⟩, decide_eq_true rfl⟩] at ha2; simpa using ha2
    · intro hlt; rw [if_pos hlt] at hb1; exact hb1
    · intro hpb hb hy0; subst hy0
      rw [if_pos ⟨⟨hpb, decide_eq_true hb⟩, decide_eq_true rfl⟩] at hb2; simpa using hb2
  · intro h x hx
    rw [allBelow_eq_true]; intro y hy
    rcases h x y hx hy with ⟨ha1, ha2, hb1, hb2⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · split; exact ha1 ‹_›; rfl
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hpa, ha⟩, hx0⟩
        subst hx0; simpa using ha2 hpa ha rfl
      · rfl
    · split; exact hb1 ‹_›; rfl
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hpb, hb⟩, hy0⟩
        subst hy0; simpa using hb2 hpb hb rfl
      · rfl

theorem compat_slices_iff {a b u v : Nat} (hu : u < 2 ^ (a * b)) (hv : v < 2 ^ (a * b)) :
    (u &&& v) = 0 ↔ ∀ x y, x < a → y < b → (!(u.testBit (x * b + y) && v.testBit (x * b + y))) = true := by
  rw [land_eq_zero_iff_testBit]
  constructor
  · intro h x y _ _; exact h (x * b + y)
  · intro h k
    by_cases hk : k < a * b
    · have hb : b > 0 := by
        cases b with
        | zero => rw [Nat.mul_zero] at hk; omega
        | succ _ => omega
      have hx : k / b < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
      have hy : k % b < b := Nat.mod_lt k hb
      have heq : k / b * b + k % b = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k b
      rw [← heq]; exact h (k / b) (k % b) hx hy
    · rw [testBit_eq_false_of_lt hu (by omega)]; rfl

theorem validBox_eq_layers (a b c : Nat) (pa pb pc : Bool) (s : Nat) :
    validBox a b c pa pb pc s = true ↔
      (∀ z, z < c → validSlice a b pa pb (sliceAt a b z s) = true) ∧
      (∀ z, z + 1 < c → (sliceAt a b z s &&& sliceAt a b (z + 1) s) = 0) ∧
      (pc = true → c > 1 → (sliceAt a b 0 s &&& sliceAt a b (c - 1) s) = 0) := by
  have hbit : ∀ x y z, x < a → y < b →
      (sliceAt a b z s).testBit (x * b + y) = s.testBit (idx3D a b x y z) := by
    intro x y z hx hy
    have hxy : x * b + y < a * b := by
      have : (x + 1) * b ≤ a * b := Nat.mul_le_mul_right b hx
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [testBit_sliceAt, if_pos hxy]; rfl
  rw [validBox_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [validSlice_iff]
      intro x y hx hy
      rcases h x y z hx hy hz with ⟨ha1, ha2, hb1, hb2, _, _⟩
      refine ⟨fun hlt => by rw [hbit x y z hx hy, hbit (x+1) y z hlt hy]; exact ha1 hlt,
              fun hpa ha hx0 => by
                subst hx0
                have h0 := hbit 0 y z hx hy; simp only [Nat.zero_mul, Nat.zero_add] at h0
                rw [h0, hbit (a-1) y z (by omega) hy]; exact ha2 hpa ha rfl,
              fun hlt => by rw [hbit x y z hx hy, hbit x (y+1) z hx hlt]; exact hb1 hlt,
              fun hpb hb hy0 => by
                subst hy0
                have h0 := hbit x 0 z hx hy; simp only [Nat.add_zero] at h0
                rw [h0, hbit x (b-1) z hx (by omega)]; exact hb2 hpb hb rfl⟩
    · intro z hzc
      rw [compat_slices_iff (sliceAt_lt a b z s) (sliceAt_lt a b (z+1) s)]
      intro x y hx hy
      rw [hbit x y z hx hy, hbit x y (z+1) hx hy]
      exact (h x y z hx hy (by omega)).2.2.2.2.1 hzc
    · intro hpc hc
      rw [compat_slices_iff (sliceAt_lt a b 0 s) (sliceAt_lt a b (c-1) s)]
      intro x y hx hy
      rw [hbit x y 0 hx hy, hbit x y (c-1) hx hy]
      exact (h x y 0 hx hy (by omega)).2.2.2.2.2 hpc hc rfl
  · rintro ⟨hslices, hadj, hwrap⟩ x y z hx hy hz
    have hs := (validSlice_iff a b pa pb (sliceAt a b z s)).mp (hslices z hz) x y hx hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hlt; rw [← hbit x y z hx hy, ← hbit (x+1) y z hlt hy]; exact hs.1 hlt
    · intro hpa ha hx0; subst hx0
      rw [← hbit 0 y z hx hy, ← hbit (a-1) y z (by omega) hy]; simpa using hs.2.1 hpa ha rfl
    · intro hlt; rw [← hbit x y z hx hy, ← hbit x (y+1) z hx hlt]; exact hs.2.2.1 hlt
    · intro hpb hb hy0; subst hy0
      rw [← hbit x 0 z hx hy, ← hbit x (b-1) z hx (by omega)]; simpa using hs.2.2.2 hpb hb rfl
    · intro hlt
      have hc := (compat_slices_iff (sliceAt_lt a b z s) (sliceAt_lt a b (z+1) s)).mp (hadj z hlt) x y hx hy
      rwa [hbit x y z hx hy, hbit x y (z+1) hx hy] at hc
    · intro hpc hc hz0; subst hz0
      have hc' := (compat_slices_iff (sliceAt_lt a b 0 s) (sliceAt_lt a b (c-1) s)).mp (hwrap hpc hc) x y hx hy
      rwa [hbit x y 0 hx hy, hbit x y (c-1) hx hy] at hc'

/-- Helper: decompose `sumList` over `List.range (M * N)` into nested sums over `List.range M` and `List.range N`. -/
theorem sumList_range_mul (M N : Nat) (f : Nat → Nat) :
    sumList f (List.range (M * N)) =
    sumList (fun q => sumList (fun r => f (q * N + r)) (List.range N)) (List.range M) := by
  induction M with
  | zero => simp [sumList]
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, sumList_append, ih, List.range_succ, sumList_append]
    simp only [sumList, Nat.add_zero]
    congr 1
    exact sumList_map _ _ _

theorem sliceAt_concat_last (a b c q r : Nat) (hr : r < 2 ^ (c * (a * b))) :
    let s := q * 2 ^ (c * (a * b)) + r
    (∀ z, z < c → sliceAt a b z s = sliceAt a b z r) ∧
    (q < 2 ^ (a * b) → sliceAt a b c s = q) := by
  constructor
  · intro z hz
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_sliceAt, testBit_sliceAt]
    by_cases hk : k < a * b
    · simp only [hk, ↓reduceIte]
      have hpos : z * (a * b) + k < c * (a * b) := by
        have : (z + 1) * (a * b) ≤ c * (a * b) := Nat.mul_le_mul_right _ hz
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hmul : q * 2 ^ (c * (a * b)) + r = r + q * 2 ^ (c * (a * b)) := Nat.add_comm _ _
      -- Bit at position < c*(a*b) depends only on r!
      have hmod : (q * 2 ^ (c * (a * b)) + r) % 2 ^ (c * (a * b)) = r := by
        rw [Nat.mul_comm q _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have htb := congrArg (fun x => x.testBit (z * (a * b) + k)) hmod
      dsimp only at htb
      rw [Nat.testBit_mod_two_pow] at htb
      simp only [hpos, decide_true, Bool.true_and] at htb
      exact htb
    · simp [hk]
  · intro hq
    unfold sliceAt
    have hdiv : (q * 2 ^ (c * (a * b)) + r) / 2 ^ (c * (a * b)) = q := by
      rw [Nat.mul_comm q _, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hdiv, Nat.mod_eq_of_lt hq]

/-- Count of valid open-in-z chains of length `c + 1` starting at slice `u` and ending at slice `v`. -/
def chainCount (a b c : Nat) (pa pb : Bool) (u v : Nat) : Nat :=
  sumList (fun s =>
    if validBox a b (c + 1) pa pb false s && decide (sliceAt a b 0 s == u) && decide (sliceAt a b c s == v)
    then 1 else 0) (List.range (2 ^ ((c + 1) * (a * b))))

theorem chainCount_eq_matPow (a b : Nat) (pa pb : Bool) :
    ∀ c u v, u ∈ validSlices a b pa pb → v ∈ validSlices a b pa pb →
      chainCount a b c pa pb u v = matPowL (validSlices a b pa pb) T_bitCompat c u v := by
  intro c
  induction c with
  | zero =>
    intro u v hu hv
    unfold chainCount matPowL matId
    have hu' := (mem_validSlices a b pa pb u).mp hu
    have hv' := (mem_validSlices a b pa pb v).mp hv
    simp only [Nat.zero_add, Nat.one_mul]
    have hstep : ∀ s ∈ List.range (2 ^ (a * b)),
        (if validBox a b 1 pa pb false s && decide (sliceAt a b 0 s == u) && decide (sliceAt a b 0 s == v)
         then 1 else 0) = (if s = u ∧ u = v then 1 else 0) := by
      intro s hs
      have hslt : s < 2 ^ (a * b) := List.mem_range.mp hs
      have hs0 : sliceAt a b 0 s = s := by
        unfold sliceAt; simp [Nat.mod_eq_of_lt hslt]
      rw [hs0]
      by_cases hsu : s = u
      · subst hsu
        by_cases huv : s = v
        · subst huv
          have hvb : validBox a b 1 pa pb false s = true := by
            rw [validBox_eq_layers]
            refine ⟨fun z hz => ?_, fun z hlt => by omega, fun hf => Bool.noConfusion hf⟩
            have hz0 : z = 0 := by omega
            subst hz0; rw [hs0]; exact hu'.2
          simp [hvb]
        · simp [huv]
      · simp [hsu]
    rw [sumList_congr hstep]
    by_cases huv : u = v
    · subst huv
      have hmem : u ∈ List.range (2 ^ (a * b)) := List.mem_range.mpr hu'.1
      rw [sumList_erase_add _ hmem]
      simp only [and_self, ↓reduceIte]
      have hz : sumList (fun s => if s = u ∧ True then 1 else 0) ((List.range (2 ^ (a * b))).erase u) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro s hs
          have hne : s ≠ u := fun heq => List.nodup_range.not_mem_erase (heq ▸ hs)
          simp [hne]
      rw [hz, Nat.add_zero]
    · rw [sumList_congr (g := fun _ => 0)]
      · simp [huv, sumList_zero]
      · intro s _; simp [huv]
  | succ c ih =>
    intro u v hu hv
    have hu' := (mem_validSlices a b pa pb u).mp hu
    have hv' := (mem_validSlices a b pa pb v).mp hv
    unfold chainCount
    have hexp : 2 ^ ((c + 1 + 1) * (a * b)) = 2 ^ (a * b) * 2 ^ ((c + 1) * (a * b)) := by
      rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hexp, sumList_range_mul]
    -- Outer variable `q` is the last slice (layer `c+1`), inner `r` is the prefix of `c+1` layers!
    have hq_only : ∀ q ∈ List.range (2 ^ (a * b)),
        sumList (fun r =>
          if validBox a b (c + 2) pa pb false (q * 2 ^ ((c + 1) * (a * b)) + r) &&
             decide (sliceAt a b 0 (q * 2 ^ ((c + 1) * (a * b)) + r) == u) &&
             decide (sliceAt a b (c + 1) (q * 2 ^ ((c + 1) * (a * b)) + r) == v)
          then 1 else 0) (List.range (2 ^ ((c + 1) * (a * b)))) =
        if q = v then
          sumList (fun r =>
            if validBox a b (c + 1) pa pb false r &&
               decide (sliceAt a b 0 r == u) &&
               decide ((sliceAt a b c r &&& v) == 0)
            then 1 else 0) (List.range (2 ^ ((c + 1) * (a * b))))
        else 0 := by
      intro q hq
      have hqlt : q < 2 ^ (a * b) := List.mem_range.mp hq
      by_cases hqv : q = v
      · subst hqv
        rw [if_pos rfl]
        apply sumList_congr; intro r hr
        have hrlt : r < 2 ^ ((c + 1) * (a * b)) := List.mem_range.mp hr
        have hcat := sliceAt_concat_last a b (c + 1) q r hrlt
        rw [hcat.1 0 (by omega), hcat.2 hqlt]
        have hvb_iff : validBox a b (c + 2) pa pb false (q * 2 ^ ((c + 1) * (a * b)) + r) = true ↔
            validBox a b (c + 1) pa pb false r = true ∧ (sliceAt a b c r &&& q) = 0 := by
          rw [validBox_eq_layers, validBox_eq_layers]
          constructor
          · rintro ⟨hsl, hadj, _⟩
            refine ⟨⟨fun z hz => by rw [← hcat.1 z hz]; exact hsl z (by omega),
                     fun z hz => by rw [← hcat.1 z (by omega), ← hcat.1 (z+1) hz]; exact hadj z (by omega),
                     fun hf => Bool.noConfusion hf⟩, ?_⟩
            have hlast := hadj c (by omega)
            rwa [hcat.1 c (by omega), hcat.2 hqlt] at hlast
          · rintro ⟨⟨hsl, hadj, _⟩, hlast⟩
            refine ⟨fun z hz => ?_, fun z hz => ?_, fun hf => Bool.noConfusion hf⟩
            · by_cases hzc : z < c + 1
              · rw [hcat.1 z hzc]; exact hsl z hzc
              · have hzeq : z = c + 1 := by omega
                subst hzeq; rw [hcat.2 hqlt]; exact hv'.2
            · by_cases hzc : z + 1 < c + 1
              · rw [hcat.1 z (by omega), hcat.1 (z+1) hzc]; exact hadj z hzc
              · have hzeq : z = c := by omega
                rw [hzeq, hcat.1 c (by omega), hcat.2 hqlt]; exact hlast
        by_cases h1 : validBox a b (c + 1) pa pb false r = true ∧ (sliceAt a b c r &&& q) = 0
        · have h2 : validBox a b (c + 2) pa pb false (q * 2 ^ ((c + 1) * (a * b)) + r) = true := hvb_iff.mpr h1
          simp [h1.1, h1.2, h2]
        · have h2 : validBox a b (c + 2) pa pb false (q * 2 ^ ((c + 1) * (a * b)) + r) = false := by
            cases hv2 : validBox a b (c + 2) pa pb false (q * 2 ^ ((c + 1) * (a * b)) + r)
            · rfl
            · exact absurd (hvb_iff.mp hv2) h1
          cases hv1 : validBox a b (c + 1) pa pb false r <;> simp_all
      · rw [if_neg hqv]
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro r hr
          have hrlt : r < 2 ^ ((c + 1) * (a * b)) := List.mem_range.mp hr
          have hcat := sliceAt_concat_last a b (c + 1) q r hrlt
          rw [hcat.2 hqlt]
          simp [hqv]
    rw [sumList_congr hq_only]
    -- Collapse outer sum over `q` to `q = v`
    have hvmem : v ∈ List.range (2 ^ (a * b)) := List.mem_range.mpr hv'.1
    rw [sumList_erase_add _ hvmem, if_pos rfl]
    have hz_out : sumList (fun q => if q = v then
        sumList (fun r => if validBox a b (c + 1) pa pb false r && decide (sliceAt a b 0 r == u) && decide ((sliceAt a b c r &&& v) == 0) then 1 else 0)
          (List.range (2 ^ ((c + 1) * (a * b)))) else 0) ((List.range (2 ^ (a * b))).erase v) = 0 := by
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro q hq
        have hne : q ≠ v := fun heq => List.nodup_range.not_mem_erase (heq ▸ hq)
        simp [hne]
    rw [hz_out, Nat.add_zero]
    -- Partition `r` by its `c`-th slice `w ∈ validSlices a b pa pb`
    have hsplit_w : ∀ r ∈ List.range (2 ^ ((c + 1) * (a * b))),
        (if validBox a b (c + 1) pa pb false r && decide (sliceAt a b 0 r == u) && decide ((sliceAt a b c r &&& v) == 0) then 1 else 0) =
        sumList (fun w =>
          (if validBox a b (c + 1) pa pb false r && decide (sliceAt a b 0 r == u) && decide (sliceAt a b c r == w) then 1 else 0) *
          T_bitCompat w v) (validSlices a b pa pb) := by
      intro r _
      by_cases hok : validBox a b (c + 1) pa pb false r = true ∧ sliceAt a b 0 r = u
      · let w0 := sliceAt a b c r
        have hw0_mem : w0 ∈ validSlices a b pa pb := by
          rw [mem_validSlices]
          exact ⟨sliceAt_lt a b c r, ((validBox_eq_layers a b (c + 1) pa pb false r).mp hok.1).1 c (by omega)⟩
        rw [sumList_erase_add _ hw0_mem]
        have hz_w : sumList (fun w =>
            (if validBox a b (c + 1) pa pb false r && decide (sliceAt a b 0 r == u) && decide (sliceAt a b c r == w) then 1 else 0) *
            T_bitCompat w v) ((validSlices a b pa pb).erase w0) = 0 := by
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero _
          · intro w hw
            have hne : w0 ≠ w := fun heq => (validSlices_nodup a b pa pb).not_mem_erase (heq ▸ hw)
            simp [w0, hne]
        rw [hz_w, Nat.add_zero]
        simp [hok.1, hok.2, w0, T_bitCompat]
      · have hzero : (if validBox a b (c + 1) pa pb false r && decide (sliceAt a b 0 r == u) && decide ((sliceAt a b c r &&& v) == 0) then 1 else 0) = 0 := by
          cases hvb : validBox a b (c + 1) pa pb false r
          · rfl
          · have hne : sliceAt a b 0 r ≠ u := fun heq => hok ⟨hvb, heq⟩
            simp [hne]
        rw [hzero]
        symm
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro w _
          cases hvb : validBox a b (c + 1) pa pb false r
          · simp
          · have hne : sliceAt a b 0 r ≠ u := fun heq => hok ⟨hvb, heq⟩
            simp [hne]
    rw [sumList_congr hsplit_w, sumList_comm]
    -- Now use `matPowL (c+1) u v = sum_w matPowL c u w * T_bitCompat w v`
    have hpow_right : matPowL (validSlices a b pa pb) T_bitCompat (c + 1) u v =
        sumList (fun w => matPowL (validSlices a b pa pb) T_bitCompat c u w * T_bitCompat w v) (validSlices a b pa pb) := by
      have h1 : matPowL (validSlices a b pa pb) T_bitCompat (c + 1) u v =
          matPowL (validSlices a b pa pb) T_bitCompat (c + 1) v u :=
        matPowL_symm (validSlices_nodup a b pa pb) T_bitCompat (fun x _ y _ => T_bitCompat_symm x y) (c + 1) hu hv
      rw [h1, matPowL, matMulL]
      apply sumList_congr; intro w hw
      rw [T_bitCompat_symm v w, matPowL_symm (validSlices_nodup a b pa pb) T_bitCompat (fun x _ y _ => T_bitCompat_symm x y) c hw hu, Nat.mul_comm]
    rw [hpow_right]
    apply sumList_congr; intro w hw
    rw [sumList_mul_right, ← ih u w hu hw]
    rfl

/-- **Exact 3D Transfer-Matrix Identity:** `G3D a b (c + 1) pa pb false = 1^T (T_{a,b})^c 1`. -/
theorem G3D_eq_transfer (a b c : Nat) (pa pb : Bool) :
    G3D a b (c + 1) pa pb false = quadOnesL (validSlices a b pa pb) (matPowL (validSlices a b pa pb) T_bitCompat c) := by
  unfold G3D quadOnesL
  rw [length_filter_eq_sumList]
  have hpart : ∀ s ∈ List.range (2 ^ ((c + 1) * (a * b))),
      (if validBox a b (c + 1) pa pb false s then 1 else 0) =
      sumList (fun u => sumList (fun v =>
        if validBox a b (c + 1) pa pb false s && decide (sliceAt a b 0 s == u) && decide (sliceAt a b c s == v)
        then 1 else 0) (validSlices a b pa pb)) (validSlices a b pa pb) := by
    intro s _
    by_cases hok : validBox a b (c + 1) pa pb false s = true
    · let u0 := sliceAt a b 0 s
      let v0 := sliceAt a b c s
      have hu0 : u0 ∈ validSlices a b pa pb := by
        rw [mem_validSlices]
        exact ⟨sliceAt_lt a b 0 s, ((validBox_eq_layers a b (c + 1) pa pb false s).mp hok).1 0 (by omega)⟩
      have hv0 : v0 ∈ validSlices a b pa pb := by
        rw [mem_validSlices]
        exact ⟨sliceAt_lt a b c s, ((validBox_eq_layers a b (c + 1) pa pb false s).mp hok).1 c (by omega)⟩
      rw [sumList_erase_add _ hu0]
      have hzu : sumList (fun u => sumList (fun v =>
          if validBox a b (c + 1) pa pb false s && decide (sliceAt a b 0 s == u) && decide (sliceAt a b c s == v)
          then 1 else 0) (validSlices a b pa pb)) ((validSlices a b pa pb).erase u0) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro u hu
          have hne : u0 ≠ u := fun heq => (validSlices_nodup a b pa pb).not_mem_erase (heq ▸ hu)
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero _
          · intro v _; simp [u0, hne]
      rw [hzu, Nat.add_zero, sumList_erase_add _ hv0]
      have hzv : sumList (fun v =>
          if validBox a b (c + 1) pa pb false s && decide (sliceAt a b 0 s == u0) && decide (sliceAt a b c s == v)
          then 1 else 0) ((validSlices a b pa pb).erase v0) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro v hv
          have hne : v0 ≠ v := fun heq => (validSlices_nodup a b pa pb).not_mem_erase (heq ▸ hv)
          simp [v0, hne]
      rw [hzv, Nat.add_zero]
      simp [hok, u0, v0]
    · simp only [hok, ↓reduceIte]
      symm
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro u _
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro v _; simp [hok]
  rw [sumList_congr hpart, sumList_comm]
  apply sumList_congr; intro u hu
  rw [sumList_comm]
  apply sumList_congr; intro v hv
  exact chainCount_eq_matPow a b pa pb c u v hu hv

/-- **Exact 3D Trace Duality:** for `c ≥ 2`, `G3D a b c pa pb true = Tr((T_{a,b})^c)`. -/
theorem G3D_eq_trace (a b c : Nat) (pa pb : Bool) (hc : c ≥ 2) :
    G3D a b c pa pb true = traceL (validSlices a b pa pb) (matPowL (validSlices a b pa pb) T_bitCompat c) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  unfold G3D traceL
  rw [length_filter_eq_sumList]
  have hpart : ∀ s ∈ List.range (2 ^ ((c' + 1) * (a * b))),
      (if validBox a b (c' + 1) pa pb true s then 1 else 0) =
      sumList (fun u => sumList (fun v =>
        (if validBox a b (c' + 1) pa pb false s && decide (sliceAt a b 0 s == u) && decide (sliceAt a b c' s == v)
         then 1 else 0) * T_bitCompat v u) (validSlices a b pa pb)) (validSlices a b pa pb) := by
    intro s _
    have hiff : validBox a b (c' + 1) pa pb true s = true ↔
        validBox a b (c' + 1) pa pb false s = true ∧ (sliceAt a b 0 s &&& sliceAt a b c' s) = 0 := by
      rw [validBox_eq_layers, validBox_eq_layers]
      constructor
      · rintro ⟨hsl, hadj, hwrap⟩
        exact ⟨⟨hsl, hadj, fun hf => Bool.noConfusion hf⟩, by simpa using hwrap rfl (by omega)⟩
      · rintro ⟨⟨hsl, hadj, _⟩, hwrap⟩
        exact ⟨hsl, hadj, fun _ _ => by simpa using hwrap⟩
    by_cases hok : validBox a b (c' + 1) pa pb false s = true
    · let u0 := sliceAt a b 0 s
      let v0 := sliceAt a b c' s
      have hu0 : u0 ∈ validSlices a b pa pb := by
        rw [mem_validSlices]
        exact ⟨sliceAt_lt a b 0 s, ((validBox_eq_layers a b (c' + 1) pa pb false s).mp hok).1 0 (by omega)⟩
      have hv0 : v0 ∈ validSlices a b pa pb := by
        rw [mem_validSlices]
        exact ⟨sliceAt_lt a b c' s, ((validBox_eq_layers a b (c' + 1) pa pb false s).mp hok).1 c' (by omega)⟩
      rw [sumList_erase_add _ hu0]
      have hzu : sumList (fun u => sumList (fun v =>
          (if validBox a b (c' + 1) pa pb false s && decide (sliceAt a b 0 s == u) && decide (sliceAt a b c' s == v)
           then 1 else 0) * T_bitCompat v u) (validSlices a b pa pb)) ((validSlices a b pa pb).erase u0) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro u hu
          have hne : u0 ≠ u := fun heq => (validSlices_nodup a b pa pb).not_mem_erase (heq ▸ hu)
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero _
          · intro v _; simp [u0, hne]
      rw [hzu, Nat.add_zero, sumList_erase_add _ hv0]
      have hzv : sumList (fun v =>
          (if validBox a b (c' + 1) pa pb false s && decide (sliceAt a b 0 s == u0) && decide (sliceAt a b c' s == v)
           then 1 else 0) * T_bitCompat v u0) ((validSlices a b pa pb).erase v0) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro v hv
          have hne : v0 ≠ v := fun heq => (validSlices_nodup a b pa pb).not_mem_erase (heq ▸ hv)
          simp [v0, hne]
      rw [hzv, Nat.add_zero]
      by_cases hwrap : (u0 &&& v0) = 0
      · have ht : validBox a b (c' + 1) pa pb true s = true := hiff.mpr ⟨hok, hwrap⟩
        have hcomm : (v0 &&& u0) = 0 := by rw [Nat.and_comm]; exact hwrap
        simp [ht, hok, u0, v0, T_bitCompat, hcomm]
      · have hf : validBox a b (c' + 1) pa pb true s = false := by
          cases h : validBox a b (c' + 1) pa pb true s
          · rfl
          · exact absurd (hiff.mp h).2 hwrap
        have hcomm : (v0 &&& u0) ≠ 0 := by rw [Nat.and_comm]; exact hwrap
        simp [hf, hok, u0, v0, T_bitCompat, hcomm]
    · have hf : validBox a b (c' + 1) pa pb true s = false := by
        cases h : validBox a b (c' + 1) pa pb true s
        · rfl
        · exact absurd (hiff.mp h).1 hok
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro u _
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro v _; simp [hok]
  rw [sumList_congr hpart, sumList_comm]
  apply sumList_congr; intro u hu
  rw [sumList_comm]
  have hpow : matPowL (validSlices a b pa pb) T_bitCompat (c' + 1) u u =
      sumList (fun v => matPowL (validSlices a b pa pb) T_bitCompat c' u v * T_bitCompat v u) (validSlices a b pa pb) := by
    rw [matPowL, matMulL]
    apply sumList_congr; intro v hv
    rw [T_bitCompat_symm u v, matPowL_symm (validSlices_nodup a b pa pb) T_bitCompat (fun x _ y _ => T_bitCompat_symm x y) c' hv hu, Nat.mul_comm]
  rw [hpow]
  apply sumList_congr; intro v hv
  rw [sumList_mul_right, ← chainCount_eq_matPow a b pa pb c' u v hu hv]
  rfl

theorem G3D_one_c_eq_validSlices_len (a b : Nat) (pa pb : Bool) :
    G3D a b 1 pa pb false = (validSlices a b pa pb).length := by
  rw [G3D_eq_transfer a b 0 pa pb]
  unfold quadOnesL
  have hS := validSlices_nodup a b pa pb
  have hrow : ∀ i ∈ validSlices a b pa pb,
      sumList (fun j => matPowL (validSlices a b pa pb) T_bitCompat 0 i j) (validSlices a b pa pb) = 1 := by
    intro i hi
    simp only [matPowL, matId]
    rw [sumList_erase_add _ hi, if_pos rfl]
    have hz : sumList (fun j => if i = j then 1 else 0) ((validSlices a b pa pb).erase i) = 0 := by
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro j hj
        have hne : i ≠ j := fun h => hS.not_mem_erase (h ▸ hj)
        simp [hne]
    omega
  rw [sumList_congr hrow, sumList_const, Nat.mul_one]

end HardCube3D

/-
  HardCube3D/BitmaskDP.lean
  Pure Lean 4.20.0 (`Init`-only, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)
  formal verification of the O(a*b*|S_t|) Hereditary Single-Site Transfer DP
  operator for 3D Hard-Core transfer matrices:
    - `genValidSlices a b pa pb : Array Nat` + exact bijection with `validSlices`
    - `stepDP` (split + linear two-pointer `addW1` + linear `mergeKV`) on unboxed `Nat` arrays
    - Complete Pure-Kernel soundness proof `runDP_sound` via `sumRange` invariant
    - `checkUpperCertDP` & `checkLowerCertDP` with Pure-Kernel soundness theorems
      bridging directly into `diagonal_upper_bound_3d_nat` and `diagonal_lower_bound_3d_nat`
-/

import HardCube3D.Bounds3D

namespace HardCube3D

open HardSquare

/-! ### 0. Compact Array & Bit Helpers (`Init`-only) -/

theorem lt_two_pow_of_testBit {s K : Nat} (h : ∀ k, K ≤ k → s.testBit k = false) :
    s < 2 ^ K := by
  have hmod : s % 2 ^ K = s := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < K
    · simp [hk]
    · simp only [hk, decide_false, Bool.false_and]
      exact (h k (by omega)).symm
  rw [← hmod]
  exact Nat.mod_lt s (Nat.two_pow_pos K)

theorem arr_get!_eq {a : Array Nat} {i : Nat} (hi : i < a.size) : a[i]! = a[i] :=
  getElem!_pos a i hi

theorem arr_get!_push_lt {a : Array Nat} {k i : Nat} (hi : i < a.size) : (a.push k)[i]! = a[i]! := by
  have h1 : i < (a.push k).size := by rw [Array.size_push]; omega
  rw [arr_get!_eq h1, arr_get!_eq hi, Array.getElem_push_lt hi]

theorem arr_get!_push_eq {a : Array Nat} {k : Nat} : (a.push k)[a.size]! = k := by
  have h1 : a.size < (a.push k).size := by rw [Array.size_push]; omega
  rw [arr_get!_eq h1, Array.getElem_push_eq]

theorem arr_get!_set_eq {a : Array Nat} {p v : Nat} (hp : p < a.size) :
    (a.set p v hp)[p]! = v := by
  have h1 : p < (a.set p v hp).size := by rw [Array.size_set]; exact hp
  rw [arr_get!_eq h1, Array.getElem_set_self]

theorem arr_get!_set_ne {a : Array Nat} {p v i : Nat} (hp : p < a.size) (hi : i < a.size) (hne : p ≠ i) :
    (a.set p v hp)[i]! = a[i]! := by
  have h1 : i < (a.set p v hp).size := by rw [Array.size_set]; exact hi
  rw [arr_get!_eq h1, arr_get!_eq hi, Array.getElem_set_ne hp hi hne]

theorem arr_get!_map {a : Array Nat} {f : Nat → Nat} {i : Nat} (hi : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  have h1 : i < (a.map f).size := by rw [Array.size_map]; exact hi
  rw [arr_get!_eq h1, arr_get!_eq hi, Array.getElem_map]

/-! ### 1. Exact Edge Predecessor Mask `edgeAdjPrev` and Graph Equivalence -/

/-- Bitmask of all neighbors `u < t` of vertex `t = x * b + y` in the `a × b`
    grid graph with periodic flags `(pa, pb)`. -/
def edgeAdjPrev (a b : Nat) (pa pb : Bool) (t : Nat) : Nat :=
  if b == 0 then 0 else
  let x := t / b
  let y := t % b
  let m1 := if y > 0 then 1 <<< (t - 1) else 0
  let m2 := if pb && decide (b > 1) && decide (y == b - 1) then 1 <<< (x * b) else 0
  let m3 := if x > 0 then 1 <<< (t - b) else 0
  let m4 := if pa && decide (a > 1) && decide (x == a - 1) then 1 <<< y else 0
  m1 ||| m2 ||| m3 ||| m4

theorem testBit_one_shiftLeft (k i : Nat) :
    (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem testBit_edgeAdjPrev {a b : Nat} (pa pb : Bool) (hb : b > 0) {u t : Nat}
    (ht : t < a * b) :
    (edgeAdjPrev a b pa pb t).testBit u = true ↔
      let x := t / b; let y := t % b
      (y > 0 ∧ u = t - 1) ∨
      (pb = true ∧ b > 1 ∧ y = b - 1 ∧ u = x * b) ∨
      (x > 0 ∧ u = t - b) ∨
      (pa = true ∧ a > 1 ∧ x = a - 1 ∧ u = y) := by
  have hb0 : (b == 0) = false := by cases b with | zero => omega | succ _ => rfl
  unfold edgeAdjPrev
  rw [if_neg (by simp [hb0])]
  dsimp only
  simp only [Nat.testBit_or, Bool.or_eq_true]
  have hbit_ite : ∀ (c : Bool) (k : Nat), ((if c then 1 <<< k else 0).testBit u = true) ↔ (c = true ∧ u = k) := by
    intro c k
    cases c
    · simp
    · simp only [↓reduceIte, testBit_one_shiftLeft, decide_eq_true_eq, true_and]; exact eq_comm
  have hbit_pite : ∀ (P : Prop) [Decidable P] (k : Nat), ((if P then 1 <<< k else 0).testBit u = true) ↔ (P ∧ u = k) := by
    intro P _ k
    by_cases hP : P
    · simp only [hP, ↓reduceIte, testBit_one_shiftLeft, decide_eq_true_eq, true_and]; exact eq_comm
    · simp [hP]
  rw [hbit_pite, hbit_ite, hbit_pite, hbit_ite]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (((h1 | h2) | h3) | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩))
  · rintro (h1 | ⟨hpb, hb1, hy, hu⟩ | h3 | ⟨hpa, ha1, hx, hu⟩)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hpb, hb1⟩, hy⟩, hu⟩))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr ⟨⟨⟨hpa, ha1⟩, hx⟩, hu⟩

theorem testBit_edgeAdjPrev_lt {a b : Nat} (pa pb : Bool) (hb : b > 0) {u t : Nat}
    (ht : t < a * b) (h : (edgeAdjPrev a b pa pb t).testBit u = true) : u < t := by
  have hiff := (testBit_edgeAdjPrev pa pb hb ht).mp h
  have hdecomp : (t / b) * b + t % b = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t b
  have hmod : t % b < b := Nat.mod_lt t hb
  rcases hiff with ⟨hy, hu⟩ | ⟨_, hb1, hy, hu⟩ | ⟨hx, hu⟩ | ⟨_, ha1, hx, hu⟩
  · omega
  · omega
  · have : 1 * b ≤ (t / b) * b := Nat.mul_le_mul_right b hx
    omega
  · have h1 : (a - 1) * b ≥ 1 * b := Nat.mul_le_mul_right b (by omega)
    rw [hx] at hdecomp; omega

/-- Equivalence between `validSlice a b pa pb z` and all backward-neighbor constraints
    `∀ t < a*b, z.testBit t = true → (z &&& edgeAdjPrev a b pa pb t) = 0`. -/
theorem validSlice_iff_edgeAdjPrev (a b : Nat) (pa pb : Bool) (z : Nat) :
    validSlice a b pa pb z = true ↔
      ∀ t, t < a * b → z.testBit t = true →
        ∀ u, (edgeAdjPrev a b pa pb t).testBit u = true → z.testBit u = false := by
  rw [validSlice_iff]
  by_cases hb : b = 0
  · subst hb
    simp [Nat.mul_zero]
  have hb_pos : b > 0 := by omega
  have hxy_idx : ∀ x y, x < a → y < b → (x * b + y) / b = x ∧ (x * b + y) % b = y := by
    intro x y _ hy
    constructor
    · rw [Nat.mul_comm x b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hy, Nat.add_zero]
    · rw [Nat.mul_comm x b, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have hxy_lt : ∀ x y, x < a → y < b → x * b + y < a * b := by
    intro x y hx hy
    have : (x + 1) * b ≤ a * b := Nat.mul_le_mul_right b hx
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  constructor
  · intro h t ht hzt u hu
    have hx : t / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hy : t % b < b := Nat.mod_lt t hb_pos
    have htd : (t / b) * b + t % b = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t b
    rcases (testBit_edgeAdjPrev pa pb hb_pos ht).mp hu with
      ⟨hy0, rfl⟩ | ⟨hpb, hb1, hyb, rfl⟩ | ⟨hx0, rfl⟩ | ⟨hpa, ha1, hxa, rfl⟩
    · have hc := (h (t / b) (t % b - 1) hx (by omega)).2.2.1 (by omega)
      have heq1 : (t / b) * b + (t % b - 1) = t - 1 := by omega
      have heq2 : (t / b) * b + (t % b - 1 + 1) = t := by omega
      rw [heq1, heq2, hzt] at hc
      cases hz : z.testBit (t - 1) <;> simp_all
    · have hc := (h (t / b) 0 hx hb_pos).2.2.2 hpb hb1 rfl
      have heq : (t / b) * b + (b - 1) = t := by omega
      rw [heq, hzt] at hc
      cases hz : z.testBit ((t / b) * b) <;> simp_all
    · have hc := (h (t / b - 1) (t % b) (by omega) hy).1 (by omega)
      have h1 : (t / b - 1 + 1) * b + t % b = t := by
        have : t / b - 1 + 1 = t / b := by omega
        rw [this, htd]
      have h2 : (t / b - 1) * b + t % b = t - b := by
        have hstep : (t / b - 1) * b + b = (t / b) * b := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      rw [h1, h2, hzt] at hc
      cases hz : z.testBit (t - b) <;> simp_all
    · have hc := (h 0 (t % b) (by omega) hy).2.1 hpa ha1 rfl
      have heq : (a - 1) * b + t % b = t := by rw [← hxa, htd]
      rw [heq, hzt] at hc
      cases hz : z.testBit (t % b) <;> simp_all
  · intro h x y hx hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt
      cases h2 : z.testBit ((x + 1) * b + y)
      · simp
      · have hidx := hxy_idx (x + 1) y hlt hy
        have hu : (edgeAdjPrev a b pa pb ((x + 1) * b + y)).testBit (x * b + y) = true := by
          rw [testBit_edgeAdjPrev pa pb hb_pos (hxy_lt (x + 1) y hlt hy), hidx.1, hidx.2]
          right; right; left
          refine ⟨by omega, ?_⟩
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h1 := h ((x + 1) * b + y) (hxy_lt (x + 1) y hlt hy) h2 (x * b + y) hu
        simp [h1]
    · intro hpa ha1 hx0
      cases h2 : z.testBit ((a - 1) * b + y)
      · simp
      · have hidx := hxy_idx (a - 1) y (by omega) hy
        have hu : (edgeAdjPrev a b pa pb ((a - 1) * b + y)).testBit y = true := by
          rw [testBit_edgeAdjPrev pa pb hb_pos (hxy_lt (a - 1) y (by omega) hy), hidx.1, hidx.2]
          right; right; right
          exact ⟨hpa, ha1, rfl, rfl⟩
        have h1 := h ((a - 1) * b + y) (hxy_lt (a - 1) y (by omega) hy) h2 y hu
        simp [h1]
    · intro hlt
      cases h2 : z.testBit (x * b + (y + 1))
      · simp
      · have hidx := hxy_idx x (y + 1) hx hlt
        have hu : (edgeAdjPrev a b pa pb (x * b + (y + 1))).testBit (x * b + y) = true := by
          rw [testBit_edgeAdjPrev pa pb hb_pos (hxy_lt x (y + 1) hx hlt), hidx.1, hidx.2]
          left; exact ⟨by omega, by omega⟩
        have h1 := h (x * b + (y + 1)) (hxy_lt x (y + 1) hx hlt) h2 (x * b + y) hu
        simp [h1]
    · intro hpb hb1 hy0
      cases h2 : z.testBit (x * b + (b - 1))
      · simp
      · have hidx := hxy_idx x (b - 1) hx (by omega)
        have hu : (edgeAdjPrev a b pa pb (x * b + (b - 1))).testBit (x * b) = true := by
          rw [testBit_edgeAdjPrev pa pb hb_pos (hxy_lt x (b - 1) hx (by omega)), hidx.1, hidx.2]
          right; left; exact ⟨hpb, hb1, rfl, rfl⟩
        have h1 := h (x * b + (b - 1)) (hxy_lt x (b - 1) hx (by omega)) h2 (x * b) hu
        simp [h1]

/-! ### 2. `sumRange`: Indexed Key-Value Evaluation of Parallel `Nat` Arrays -/

def sumRange (ks vs : Array Nat) (z : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange ks vs z n + (if ks[n]! = z then vs[n]! else 0)

def evalArr (ks vs : Array Nat) (z : Nat) : Nat :=
  sumRange ks vs z ks.size

theorem sumRange_congr {k1 v1 k2 v2 : Array Nat} (z : Nat) :
    ∀ n, (∀ i, i < n → k1[i]! = k2[i]! ∧ v1[i]! = v2[i]!) →
      sumRange k1 v1 z n = sumRange k2 v2 z n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    have ih := sumRange_congr z n (fun i hi => h i (by omega))
    have hn := h n (by omega)
    rw [ih, hn.1, hn.2]

theorem sumRange_push {ks vs : Array Nat} (hk : ks.size = vs.size) (k v z : Nat) :
    evalArr (ks.push k) (vs.push v) z = evalArr ks vs z + (if k = z then v else 0) := by
  unfold evalArr
  rw [Array.size_push, sumRange]
  have h1 : sumRange (ks.push k) (vs.push v) z ks.size = sumRange ks vs z ks.size := by
    apply sumRange_congr; intro i hi
    have hvi : i < vs.size := hk ▸ hi
    exact ⟨arr_get!_push_lt hi, arr_get!_push_lt hvi⟩
  have h2 : (ks.push k)[ks.size]! = k := arr_get!_push_eq
  have h3 : (vs.push v)[ks.size]! = v := by rw [hk]; exact arr_get!_push_eq
  rw [h1, h2, h3]

theorem sumRange_set_add {ks vs : Array Nat} (z p delta : Nat) (hp : p < vs.size) :
    ∀ n, p < n → n ≤ vs.size →
      sumRange ks (vs.set p (vs[p]! + delta) hp) z n =
      sumRange ks vs z n + (if ks[p]! = z then delta else 0)
  | 0, h, _ => by omega
  | n + 1, h, hn => by
    simp only [sumRange]
    by_cases hpn : p < n
    · have ih := sumRange_set_add (ks := ks) z p delta hp n hpn (by omega)
      have hne : p ≠ n := by omega
      have hget : (vs.set p (vs[p]! + delta) hp)[n]! = vs[n]! := arr_get!_set_ne hp (by omega) hne
      rw [ih, hget]; omega
    · have hpeq : p = n := by omega
      subst hpeq
      have hpre : sumRange ks (vs.set p (vs[p]! + delta) hp) z p = sumRange ks vs z p := by
        apply sumRange_congr; intro i hi
        exact ⟨rfl, arr_get!_set_ne hp (by omega) (by omega)⟩
      have hget : (vs.set p (vs[p]! + delta) hp)[p]! = vs[p]! + delta := arr_get!_set_eq hp
      rw [hpre, hget]
      by_cases hkz : ks[p]! = z <;> simp [hkz] <;> omega

theorem evalArr_set_add {ks vs : Array Nat} (hk : ks.size = vs.size)
    (z p delta : Nat) (hp : p < vs.size) :
    evalArr ks (vs.set p (vs[p]! + delta) hp) z =
    evalArr ks vs z + (if ks[p]! = z then delta else 0) :=
  sumRange_set_add z p delta hp ks.size (hk ▸ hp) (hk ▸ Nat.le_refl _)

theorem sumRange_eq_zero {ks vs : Array Nat} (z : Nat) :
    ∀ n, (∀ i, i < n → ks[i]! ≠ z) → sumRange ks vs z n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange, sumRange_eq_zero z n (fun i hi => h i (by omega)), h n (by omega), ↓reduceIte]

theorem sumRange_unique {ks vs : Array Nat} (z idx : Nat) :
    ∀ n, idx < n → ks[idx]! = z → (∀ i, i < n → i ≠ idx → ks[i]! ≠ z) →
      sumRange ks vs z n = vs[idx]!
  | 0, hidx, _, _ => by omega
  | n + 1, hidx, hhit, huniq => by
    simp only [sumRange]
    by_cases hlt : idx < n
    · have ih := sumRange_unique (vs := vs) z idx n hlt hhit (fun i hi hne => huniq i (by omega) hne)
      have hne : ks[n]! ≠ z := huniq n (by omega) (by omega)
      simp [ih, hne]
    · have heq : idx = n := by omega
      subst heq
      have hz := sumRange_eq_zero (ks := ks) (vs := vs) z idx (fun i hi => huniq i (by omega) (by omega))
      simp [hz, hhit]

/-! ### 3. Linear-Time Single-Site DP Operator (`splitDP`, `addW1`, `mergeKV`, `stepDP`) -/

def splitDPLoop (t adjPrev : Nat) (ks vs : Array Nat) (i : Nat)
    (k0 v0 k1 v1 ka va : Array Nat) :
    Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat :=
  if h : i < ks.size then
    let s := ks[i]
    let w := vs[i]!
    let bit := 1 <<< t
    if s.testBit t then
      splitDPLoop t adjPrev ks vs (i + 1) k0 v0 (k1.push (s ^^^ bit)) (v1.push w) ka va
    else
      let k0' := k0.push s
      let v0' := v0.push w
      if (s &&& adjPrev) == 0 then
        splitDPLoop t adjPrev ks vs (i + 1) k0' v0' k1 v1 (ka.push (s ||| bit)) (va.push w)
      else
        splitDPLoop t adjPrev ks vs (i + 1) k0' v0' k1 v1 ka va
  else
    (k0, v0, k1, v1, ka, va)
termination_by ks.size - i

def splitDP (t adjPrev : Nat) (ks vs : Array Nat) :=
  splitDPLoop t adjPrev ks vs 0 #[] #[] #[] #[] #[] #[]

def addW1Loop (k0 k1 v1 : Array Nat) (j p : Nat) (v0 : Array Nat) : Option (Array Nat) :=
  if hj : j < k1.size then
    let key := k1[j]
    if hp : p < k0.size then
      if k0[p] < key then
        addW1Loop k0 k1 v1 j (p + 1) v0
      else if k0[p] == key then
        if hpv : p < v0.size then
          addW1Loop k0 k1 v1 (j + 1) p (v0.set p (v0[p] + v1[j]!) hpv)
        else none
      else none
    else none
  else
    some v0
termination_by (k1.size - j, k0.size - p)

def addW1 (k0 v0 k1 v1 : Array Nat) : Option (Array Nat) :=
  addW1Loop k0 k1 v1 0 0 v0

def mergeKVLoop (k0 v0 ka va : Array Nat) (i j : Nat) (ok ov : Array Nat) :
    Array Nat × Array Nat :=
  if hi : i < k0.size then
    if hj : j < ka.size then
      if k0[i] < ka[j] then
        mergeKVLoop k0 v0 ka va (i + 1) j (ok.push k0[i]) (ov.push v0[i]!)
      else
        mergeKVLoop k0 v0 ka va i (j + 1) (ok.push ka[j]) (ov.push va[j]!)
    else
      mergeKVLoop k0 v0 ka va (i + 1) j (ok.push k0[i]) (ov.push v0[i]!)
  else if hj : j < ka.size then
    mergeKVLoop k0 v0 ka va i (j + 1) (ok.push ka[j]) (ov.push va[j]!)
  else
    (ok, ov)
termination_by (k0.size - i) + (ka.size - j)

def mergeKV (k0 v0 ka va : Array Nat) : Array Nat × Array Nat :=
  mergeKVLoop k0 v0 ka va 0 0 #[] #[]

def stepDP (t adjPrev : Nat) (ks vs : Array Nat) : Option (Array Nat × Array Nat) :=
  let (k0, v0, k1, v1, ka, va) := splitDP t adjPrev ks vs
  match addW1 k0 v0 k1 v1 with
  | none => none
  | some v0' => some (mergeKV k0 v0' ka va)

def runDPLoop (a b : Nat) (pa pb : Bool) (t : Nat) (ks vs : Array Nat) :
    Option (Array Nat × Array Nat) :=
  if t < a * b then
    match stepDP t (edgeAdjPrev a b pa pb t) ks vs with
    | none => none
    | some (ks', vs') => runDPLoop a b pa pb (t + 1) ks' vs'
  else
    some (ks, vs)
termination_by a * b - t

def runDP (a b : Nat) (pa pb : Bool) (ks vs : Array Nat) : Option (Array Nat × Array Nat) :=
  runDPLoop a b pa pb 0 ks vs

/-! ### 4. Bitwise Toggle Helpers for `stepDP` Soundness -/

theorem xor_one_shiftLeft_testBit (s t i : Nat) :
    (s ^^^ (1 <<< t)).testBit i = if i = t then !s.testBit t else s.testBit i := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases h : i = t
  · subst h; simp
  · have hne : t ≠ i := fun heq => h heq.symm
    simp [h, hne]

theorem or_one_shiftLeft_testBit (s t i : Nat) :
    (s ||| (1 <<< t)).testBit i = if i = t then true else s.testBit i := by
  rw [Nat.testBit_or, testBit_one_shiftLeft]
  by_cases h : i = t
  · subst h; simp
  · have hne : t ≠ i := fun heq => h heq.symm
    simp [h, hne]

theorem xor_eq_iff_of_bit1 {s z t : Nat} (hs : s.testBit t = true) :
    (s ^^^ (1 <<< t) = z) ↔ (z.testBit t = false ∧ s = z ||| (1 <<< t)) := by
  constructor
  · intro h
    subst h
    refine ⟨by rw [xor_one_shiftLeft_testBit, if_pos rfl, hs]; rfl, ?_⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [or_one_shiftLeft_testBit, xor_one_shiftLeft_testBit]
    by_cases hi : i = t
    · subst hi; simp [hs]
    · simp [hi]
  · rintro ⟨hz, rfl⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [xor_one_shiftLeft_testBit]
    by_cases hi : i = t
    · subst hi; rw [if_pos rfl, or_one_shiftLeft_testBit, if_pos rfl, hz]; rfl
    · rw [if_neg hi, or_one_shiftLeft_testBit, if_neg hi]

theorem or_eq_iff_of_bit0 {s z t : Nat} (hs : s.testBit t = false) :
    (s ||| (1 <<< t) = z) ↔ (z.testBit t = true ∧ s = z ^^^ (1 <<< t)) := by
  constructor
  · intro h
    subst h
    refine ⟨by rw [or_one_shiftLeft_testBit, if_pos rfl], ?_⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [xor_one_shiftLeft_testBit]
    by_cases hi : i = t
    · subst hi; rw [if_pos rfl, or_one_shiftLeft_testBit, if_pos rfl, hs]; rfl
    · rw [if_neg hi, or_one_shiftLeft_testBit, if_neg hi]
  · rintro ⟨hz, rfl⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [or_one_shiftLeft_testBit, xor_one_shiftLeft_testBit]
    by_cases hi : i = t
    · subst hi; simp [hz]
    · rw [if_neg hi, if_neg hi]

/-! ### 5. Exact Soundness Proofs for `splitDP`, `addW1`, `mergeKV`, and `stepDP` -/

theorem splitDPLoop_spec (t adjPrev : Nat) (ks vs : Array Nat) (i : Nat)
    (k0 v0 k1 v1 ka va : Array Nat)
    (h0 : k0.size = v0.size) (h1 : k1.size = v1.size) (ha : ka.size = va.size) :
    let r := splitDPLoop t adjPrev ks vs i k0 v0 k1 v1 ka va
    let rk0 := r.1; let rv0 := r.2.1; let rk1 := r.2.2.1
    let rv1 := r.2.2.2.1; let rka := r.2.2.2.2.1; let rva := r.2.2.2.2.2
    rk0.size = rv0.size ∧ rk1.size = rv1.size ∧ rka.size = rva.size ∧
    (∀ z,
      evalArr rk0 rv0 z = evalArr k0 v0 z +
        (if z.testBit t = false then (evalArr ks vs z - sumRange ks vs z i) else 0) ∧
      evalArr rk1 rv1 z = evalArr k1 v1 z +
        (if z.testBit t = false then (evalArr ks vs (z ||| (1 <<< t)) - sumRange ks vs (z ||| (1 <<< t)) i) else 0) ∧
      evalArr rka rva z = evalArr ka va z +
        (if z.testBit t = true ∧ ((z ^^^ (1 <<< t)) &&& adjPrev) = 0
         then (evalArr ks vs (z ^^^ (1 <<< t)) - sumRange ks vs (z ^^^ (1 <<< t)) i) else 0)) := by
  -- Helper: tail sum `sumRange ks vs z n - sumRange ks vs z i`
  have hmono_sr : ∀ (w a b : Nat), a ≤ b → sumRange ks vs w a ≤ sumRange ks vs w b := by
    intro w a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [← Nat.add_assoc, sumRange]
      omega
  unfold splitDPLoop
  split
  · next hi =>
    have hsi : ks[i]! = ks[i] := arr_get!_eq hi
    have hstep_sr : ∀ w, evalArr ks vs w - sumRange ks vs w i =
        (if ks[i] = w then vs[i]! else 0) + (evalArr ks vs w - sumRange ks vs w (i + 1)) := by
      intro w
      have hle1 := hmono_sr w (i + 1) ks.size hi
      have hsr : sumRange ks vs w (i + 1) = sumRange ks vs w i + (if ks[i] = w then vs[i]! else 0) := by
        rw [sumRange, hsi]
      unfold evalArr
      omega
    by_cases hbt : ks[i].testBit t = true
    · simp only [hbt, ↓reduceIte]
      have ih := splitDPLoop_spec t adjPrev ks vs (i + 1) k0 v0
        (k1.push (ks[i] ^^^ (1 <<< t))) (v1.push vs[i]!) ka va h0
        (by simp [h1]) ha
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
      intro z
      rcases ih.2.2.2 z with ⟨e0, e1, ea⟩
      rw [sumRange_push h1] at e1
      refine ⟨?_, ?_, ?_⟩
      · rw [e0, hstep_sr z]
        by_cases hzt : z.testBit t = false
        · have hne : ks[i] ≠ z := fun heq => by rw [heq, hzt] at hbt; cases hbt
          simp [hzt, hne]
        · simp [hzt]
      · rw [e1, hstep_sr (z ||| (1 <<< t))]
        by_cases hzt : z.testBit t = false
        · have hiff := xor_eq_iff_of_bit1 (z := z) hbt
          simp only [hzt, true_and] at hiff
          by_cases hmatch : ks[i] = z ||| (1 <<< t)
          · have hx : ks[i] ^^^ (1 <<< t) = z := hiff.mpr hmatch
            rw [if_pos hx]; simp only [hzt, hmatch, ↓reduceIte]; omega
          · have hx : ks[i] ^^^ (1 <<< t) ≠ z := fun h => hmatch (hiff.mp h)
            simp [hzt, hmatch, hx]
        · have hx : ks[i] ^^^ (1 <<< t) ≠ z := by
            intro h
            have := (xor_eq_iff_of_bit1 hbt).mp h
            exact hzt this.1
          simp [hzt, hx]
      · rw [ea, hstep_sr (z ^^^ (1 <<< t))]
        by_cases hcond : z.testBit t = true ∧ ((z ^^^ (1 <<< t)) &&& adjPrev) = 0
        · have hne : ks[i] ≠ z ^^^ (1 <<< t) := by
            intro heq
            have hbit0 : (z ^^^ (1 <<< t)).testBit t = false := by
              rw [xor_one_shiftLeft_testBit, if_pos rfl, hcond.1]; rfl
            rw [heq, hbit0] at hbt; cases hbt
          simp [hcond, hne]
        · simp [hcond]
    · have hbf : ks[i].testBit t = false := Bool.eq_false_iff.mpr hbt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases hadj : (ks[i] &&& adjPrev) == 0
      · simp only [hadj, ↓reduceIte]
        have hadj_eq : (ks[i] &&& adjPrev) = 0 := beq_iff_eq.mp hadj
        have ih := splitDPLoop_spec t adjPrev ks vs (i + 1)
          (k0.push ks[i]) (v0.push vs[i]!) k1 v1
          (ka.push (ks[i] ||| (1 <<< t))) (va.push vs[i]!)
          (by simp [h0]) h1 (by simp [ha])
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
        intro z
        rcases ih.2.2.2 z with ⟨e0, e1, ea⟩
        rw [sumRange_push h0] at e0
        rw [sumRange_push ha] at ea
        refine ⟨?_, ?_, ?_⟩
        · rw [e0, hstep_sr z]
          by_cases hzt : z.testBit t = false
          · simp [hzt]; omega
          · have hne : ks[i] ≠ z := fun heq => hzt (heq ▸ hbf)
            simp [hzt, hne]
        · rw [e1, hstep_sr (z ||| (1 <<< t))]
          have hne : ks[i] ≠ z ||| (1 <<< t) := by
            intro heq
            have h1b : (z ||| (1 <<< t)).testBit t = true := by rw [or_one_shiftLeft_testBit, if_pos rfl]
            rw [heq, h1b] at hbf; cases hbf
          by_cases hzt : z.testBit t = false <;> simp [hzt, hne]
        · rw [ea, hstep_sr (z ^^^ (1 <<< t))]
          have hiff := or_eq_iff_of_bit0 (z := z) hbf
          by_cases hcond : z.testBit t = true ∧ ((z ^^^ (1 <<< t)) &&& adjPrev) = 0
          · by_cases hmatch : ks[i] = z ^^^ (1 <<< t)
            · have hor : ks[i] ||| (1 <<< t) = z := hiff.mpr ⟨hcond.1, hmatch⟩
              rw [if_pos hor]; simp only [hcond, hmatch, and_self, ↓reduceIte]; omega
            · have hor : ks[i] ||| (1 <<< t) ≠ z := fun h => hmatch (hiff.mp h).2
              simp [hcond, hmatch, hor]
          · have hor : ks[i] ||| (1 <<< t) ≠ z := by
              intro h
              have ⟨hz1, hkx⟩ := hiff.mp h
              exact hcond ⟨hz1, hkx ▸ hadj_eq⟩
            simp [hcond, hor]
      · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
        have hadj_ne : (ks[i] &&& adjPrev) ≠ 0 := fun h => hadj (beq_iff_eq.mpr h)
        have ih := splitDPLoop_spec t adjPrev ks vs (i + 1)
          (k0.push ks[i]) (v0.push vs[i]!) k1 v1 ka va
          (by simp [h0]) h1 ha
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
        intro z
        rcases ih.2.2.2 z with ⟨e0, e1, ea⟩
        rw [sumRange_push h0] at e0
        refine ⟨?_, ?_, ?_⟩
        · rw [e0, hstep_sr z]
          by_cases hzt : z.testBit t = false
          · simp [hzt]; omega
          · have hne : ks[i] ≠ z := fun heq => hzt (heq ▸ hbf)
            simp [hzt, hne]
        · rw [e1, hstep_sr (z ||| (1 <<< t))]
          have hne : ks[i] ≠ z ||| (1 <<< t) := by
            intro heq
            have h1b : (z ||| (1 <<< t)).testBit t = true := by rw [or_one_shiftLeft_testBit, if_pos rfl]
            rw [heq, h1b] at hbf; cases hbf
          by_cases hzt : z.testBit t = false <;> simp [hzt, hne]
        · rw [ea, hstep_sr (z ^^^ (1 <<< t))]
          by_cases hcond : z.testBit t = true ∧ ((z ^^^ (1 <<< t)) &&& adjPrev) = 0
          · have hne : ks[i] ≠ z ^^^ (1 <<< t) := fun heq => hadj_ne (heq ▸ hcond.2)
            simp [hcond, hne]
          · simp [hcond]
  · next hi =>
    have hge : i ≥ ks.size := by omega
    have hsr_eq : ∀ w, evalArr ks vs w - sumRange ks vs w i = 0 := by
      intro w
      unfold evalArr
      have := hmono_sr w ks.size i hge
      omega
    refine ⟨h0, h1, ha, fun z => ?_⟩
    simp [hsr_eq]
termination_by ks.size - i

theorem addW1Loop_spec (k0 k1 v1 : Array Nat) (j p : Nat) (v0 : Array Nat)
    (hk0 : k0.size = v0.size) (v0' : Array Nat)
    (hres : addW1Loop k0 k1 v1 j p v0 = some v0') :
    k0.size = v0'.size ∧
    ∀ z, evalArr k0 v0' z = evalArr k0 v0 z + (evalArr k1 v1 z - sumRange k1 v1 z j) := by
  have hmono_sr : ∀ (w a b : Nat), a ≤ b → sumRange k1 v1 w a ≤ sumRange k1 v1 w b := by
    intro w a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => rw [← Nat.add_assoc, sumRange]; omega
  unfold addW1Loop at hres
  by_cases hj : j < k1.size
  · rw [dif_pos hj] at hres
    by_cases hp : p < k0.size
    · rw [dif_pos hp] at hres
      by_cases hlt : k0[p] < k1[j]
      · rw [if_pos hlt] at hres
        exact addW1Loop_spec k0 k1 v1 j (p + 1) v0 hk0 v0' hres
      · rw [if_neg hlt] at hres
        by_cases heq : (k0[p] == k1[j]) = true
        · rw [if_pos heq] at hres
          by_cases hpv : p < v0.size
          · rw [dif_pos hpv] at hres
            have hk0_next : k0.size = (v0.set p (v0[p] + v1[j]!) hpv).size := by
              rw [Array.size_set]; exact hk0
            have ih := addW1Loop_spec k0 k1 v1 (j + 1) p (v0.set p (v0[p] + v1[j]!) hpv) hk0_next v0' hres
            refine ⟨ih.1, ?_⟩
            intro z
            have heval := ih.2 z
            have hvp : v0[p]! = v0[p] := arr_get!_eq hpv
            have hkp : k0[p]! = k0[p] := arr_get!_eq hp
            have hkj : k1[j]! = k1[j] := arr_get!_eq hj
            have hset := evalArr_set_add hk0 z p v1[j]! hpv
            rw [hvp, hkp] at hset
            rw [hset] at heval
            have hk_eq : k0[p] = k1[j] := beq_iff_eq.mp heq
            have hle1 := hmono_sr z (j + 1) k1.size hj
            have hsr : sumRange k1 v1 z (j + 1) = sumRange k1 v1 z j + (if k1[j] = z then v1[j]! else 0) := by
              rw [sumRange, hkj]
            rw [hk_eq] at heval
            unfold evalArr at heval ⊢
            omega
          · rw [dif_neg hpv] at hres; cases hres
        · rw [if_neg heq] at hres; cases hres
    · rw [dif_neg hp] at hres; cases hres
  · rw [dif_neg hj] at hres
    cases hres
    refine ⟨hk0, fun z => ?_⟩
    have hge : j ≥ k1.size := by omega
    have hle := hmono_sr z k1.size j hge
    unfold evalArr
    rw [Nat.sub_eq_zero_of_le hle, Nat.add_zero]
termination_by (k1.size - j, k0.size - p)

theorem mergeKVLoop_spec (k0 v0 ka va : Array Nat) (i j : Nat) (ok ov : Array Nat)
    (hok : ok.size = ov.size) :
    let r := mergeKVLoop k0 v0 ka va i j ok ov
    r.1.size = r.2.size ∧
    ∀ z, evalArr r.1 r.2 z = evalArr ok ov z +
      (evalArr k0 v0 z - sumRange k0 v0 z i) +
      (evalArr ka va z - sumRange ka va z j) := by
  have hmono : ∀ (ks vs : Array Nat) (w a b : Nat), a ≤ b → sumRange ks vs w a ≤ sumRange ks vs w b := by
    intro ks vs w a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => rw [← Nat.add_assoc, sumRange]; omega
  unfold mergeKVLoop
  split
  · next hi =>
    have hstep0 : ∀ w, evalArr k0 v0 w - sumRange k0 v0 w i =
        (if k0[i] = w then v0[i]! else 0) + (evalArr k0 v0 w - sumRange k0 v0 w (i + 1)) := by
      intro w
      have hle := hmono k0 v0 w (i + 1) k0.size hi
      have hki : k0[i]! = k0[i] := arr_get!_eq hi
      have hsr : sumRange k0 v0 w (i + 1) = sumRange k0 v0 w i + (if k0[i] = w then v0[i]! else 0) := by
        rw [sumRange, hki]
      unfold evalArr; omega
    split
    · next hj =>
      have hstepa : ∀ w, evalArr ka va w - sumRange ka va w j =
          (if ka[j] = w then va[j]! else 0) + (evalArr ka va w - sumRange ka va w (j + 1)) := by
        intro w
        have hle := hmono ka va w (j + 1) ka.size hj
        have hkj : ka[j]! = ka[j] := arr_get!_eq hj
        have hsr : sumRange ka va w (j + 1) = sumRange ka va w j + (if ka[j] = w then va[j]! else 0) := by
          rw [sumRange, hkj]
        unfold evalArr; omega
      split
      · have ih := mergeKVLoop_spec k0 v0 ka va (i + 1) j (ok.push k0[i]) (ov.push v0[i]!) (by simp [hok])
        refine ⟨ih.1, fun z => ?_⟩
        have e := ih.2 z
        rw [sumRange_push hok] at e
        rw [e, hstep0 z]; omega
      · have ih := mergeKVLoop_spec k0 v0 ka va i (j + 1) (ok.push ka[j]) (ov.push va[j]!) (by simp [hok])
        refine ⟨ih.1, fun z => ?_⟩
        have e := ih.2 z
        rw [sumRange_push hok] at e
        rw [e, hstepa z]; omega
    · next hj =>
      have ih := mergeKVLoop_spec k0 v0 ka va (i + 1) j (ok.push k0[i]) (ov.push v0[i]!) (by simp [hok])
      refine ⟨ih.1, fun z => ?_⟩
      have e := ih.2 z
      rw [sumRange_push hok] at e
      rw [e, hstep0 z]; omega
  · next hi =>
    split
    · next hj =>
      have hstepa : ∀ w, evalArr ka va w - sumRange ka va w j =
          (if ka[j] = w then va[j]! else 0) + (evalArr ka va w - sumRange ka va w (j + 1)) := by
        intro w
        have hle := hmono ka va w (j + 1) ka.size hj
        have hkj : ka[j]! = ka[j] := arr_get!_eq hj
        have hsr : sumRange ka va w (j + 1) = sumRange ka va w j + (if ka[j] = w then va[j]! else 0) := by
          rw [sumRange, hkj]
        unfold evalArr; omega
      have ih := mergeKVLoop_spec k0 v0 ka va i (j + 1) (ok.push ka[j]) (ov.push va[j]!) (by simp [hok])
      refine ⟨ih.1, fun z => ?_⟩
      have e := ih.2 z
      rw [sumRange_push hok] at e
      rw [e, hstepa z]; omega
    · next hj =>
      refine ⟨hok, fun z => ?_⟩
      have h1 := hmono k0 v0 z k0.size i (by omega)
      have h2 := hmono ka va z ka.size j (by omega)
      unfold evalArr
      simp only [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2, Nat.add_zero]
termination_by (k0.size - i) + (ka.size - j)

theorem stepDP_spec (t adjPrev : Nat) (ks vs ks' vs' : Array Nat)
    (hres : stepDP t adjPrev ks vs = some (ks', vs')) :
    ks'.size = vs'.size ∧
    ∀ z, evalArr ks' vs' z =
      if z.testBit t = false then
        evalArr ks vs z + evalArr ks vs (z ||| (1 <<< t))
      else if ((z ^^^ (1 <<< t)) &&& adjPrev) = 0 then
        evalArr ks vs (z ^^^ (1 <<< t))
      else 0 := by
  unfold stepDP at hres
  dsimp only [splitDP] at hres
  let sp := splitDPLoop t adjPrev ks vs 0 #[] #[] #[] #[] #[] #[]
  have hsp := splitDPLoop_spec t adjPrev ks vs 0 #[] #[] #[] #[] #[] #[] rfl rfl rfl
  change sp.1.size = sp.2.1.size ∧ sp.2.2.1.size = sp.2.2.2.1.size ∧
      sp.2.2.2.2.1.size = sp.2.2.2.2.2.size ∧ _ at hsp
  rcases hsp with ⟨h0, h1, ha, hsp_eq⟩
  change (match addW1 sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 with
      | none => none
      | some v0' => some (mergeKV sp.1 v0' sp.2.2.2.2.1 sp.2.2.2.2.2)) = some (ks', vs') at hres
  cases hadd : addW1 sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 with
  | none => rw [hadd] at hres; cases hres
  | some v0' =>
    rw [hadd] at hres
    have hpair : mergeKV sp.1 v0' sp.2.2.2.2.1 sp.2.2.2.2.2 = (ks', vs') :=
      Option.some.inj hres
    have hks_eq : ks' = (mergeKV sp.1 v0' sp.2.2.2.2.1 sp.2.2.2.2.2).1 := (congrArg Prod.fst hpair).symm
    have hvs_eq : vs' = (mergeKV sp.1 v0' sp.2.2.2.2.1 sp.2.2.2.2.2).2 := (congrArg Prod.snd hpair).symm
    rw [hks_eq, hvs_eq]
    have hadd_sp := addW1Loop_spec sp.1 sp.2.2.1 sp.2.2.2.1 0 0 sp.2.1 h0 v0' hadd
    have hmrg := mergeKVLoop_spec sp.1 v0' sp.2.2.2.2.1 sp.2.2.2.2.2 0 0 #[] #[] rfl
    refine ⟨hmrg.1, fun z => ?_⟩
    have em := hmrg.2 z
    have ea := hadd_sp.2 z
    rcases hsp_eq z with ⟨e0, e1, eka⟩
    have hempty : ∀ w, evalArr #[] #[] w = 0 := fun _ => rfl
    have hsr0 : ∀ (a b : Array Nat) (w : Nat), sumRange a b w 0 = 0 := fun _ _ _ => rfl
    simp only [hempty, hsr0, Nat.zero_add, Nat.sub_zero] at em ea e0 e1 eka
    unfold mergeKV
    dsimp only [sp] at em ea ⊢
    rw [em, ea, e0, e1, eka]
    by_cases hzt : z.testBit t = false
    · have hnt : ¬ z.testBit t = true := by rw [hzt]; decide
      simp [hzt, hnt]
    · have hzt1 : z.testBit t = true := by
        cases h : z.testBit t with
        | false => exact absurd h hzt
        | true => rfl
      by_cases hadj : ((z ^^^ (1 <<< t)) &&& adjPrev) = 0
      · simp [hzt, hzt1, hadj]
      · simp [hzt, hzt1, hadj]

/-! ### 6. Mathematical Hybrid Sum `H(a, b, pa, pb, v, t, z)` and Induction `t = 0 .. a*b` -/

section HybridDP
attribute [local instance] Classical.propDecidable

/-- Hybrid match predicate at sweep step `t`:
    - `z < 2^(a*b)`,
    - for all `u < t`: `!(x.testBit u && z.testBit u)` and `z` satisfies all backward edges `< t`,
    - for all `u ≥ t`: `x.testBit u = z.testBit u`. -/
def hybridMatch (a b : Nat) (pa pb : Bool) (t x z : Nat) : Prop :=
  z < 2 ^ (a * b) ∧
  (∀ u, u < t → (!(x.testBit u && z.testBit u)) = true) ∧
  (∀ u, u < t → z.testBit u = true →
    ∀ w, (edgeAdjPrev a b pa pb u).testBit w = true → z.testBit w = false) ∧
  (∀ u, t ≤ u → x.testBit u = z.testBit u)

noncomputable def hybridSum (a b : Nat) (pa pb : Bool) (v : Nat → Nat) (t z : Nat) : Nat :=
  sumList (fun x => if hybridMatch a b pa pb t x z then v x else 0) (validSlices a b pa pb)

theorem hybridSum_zero (a b : Nat) (pa pb : Bool) (v : Nat → Nat) (z : Nat) :
    hybridSum a b pa pb v 0 z = if z ∈ validSlices a b pa pb then v z else 0 := by
  unfold hybridSum
  by_cases hz : z ∈ validSlices a b pa pb
  · rw [if_pos hz, sumList_erase_add _ hz]
    have hmatch_z : hybridMatch a b pa pb 0 z z :=
      ⟨((mem_validSlices a b pa pb z).mp hz).1,
       fun _ hu => by omega, fun _ hu => by omega, fun _ _ => rfl⟩
    rw [if_pos hmatch_z]
    have hrest : sumList (fun x => if hybridMatch a b pa pb 0 x z then v x else 0)
        ((validSlices a b pa pb).erase z) = 0 := by
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro x hx
        have hne : x ≠ z := fun heq => (validSlices_nodup a b pa pb).not_mem_erase (heq ▸ hx)
        have hnm : ¬ hybridMatch a b pa pb 0 x z := by
          rintro ⟨_, _, _, hge⟩
          exact hne (Nat.eq_of_testBit_eq (fun u => hge u (Nat.zero_le u)))
        simp [hnm]
    omega
  · rw [if_neg hz]
    rw [sumList_congr (g := fun _ => 0)]
    · exact sumList_zero _
    · intro x hx
      have hnm : ¬ hybridMatch a b pa pb 0 x z := by
        rintro ⟨_, _, _, hge⟩
        have heq : x = z := Nat.eq_of_testBit_eq (fun u => hge u (Nat.zero_le u))
        exact hz (heq ▸ hx)
      simp [hnm]

theorem hybridSum_step (a b : Nat) (pa pb : Bool) (hb : b > 0) (v : Nat → Nat)
    (t : Nat) (ht : t < a * b) (z : Nat) :
    hybridSum a b pa pb v (t + 1) z =
      if z.testBit t = false then
        hybridSum a b pa pb v t z + hybridSum a b pa pb v t (z ||| (1 <<< t))
      else if ((z ^^^ (1 <<< t)) &&& edgeAdjPrev a b pa pb t) = 0 then
        hybridSum a b pa pb v t (z ^^^ (1 <<< t))
      else 0 := by
  have hlt_or : ∀ w, w < 2 ^ (a * b) → (w ||| (1 <<< t)) < 2 ^ (a * b) := by
    intro w hw
    apply lt_two_pow_of_testBit; intro k hk
    rw [or_one_shiftLeft_testBit, if_neg (by omega)]
    exact testBit_eq_false_of_lt hw hk
  have hlt_xor : ∀ w, w < 2 ^ (a * b) → (w ^^^ (1 <<< t)) < 2 ^ (a * b) := by
    intro w hw
    apply lt_two_pow_of_testBit; intro k hk
    rw [xor_one_shiftLeft_testBit, if_neg (by omega)]
    exact testBit_eq_false_of_lt hw hk
  unfold hybridSum
  by_cases hzt : z.testBit t = false
  · rw [if_pos hzt, ← sumList_add]
    apply sumList_congr; intro x hx
    by_cases hxt : x.testBit t = false
    · -- x_t = 0: matches `z` at step t, never matches `z ||| 2^t` at step t!
      have hnm2 : ¬ hybridMatch a b pa pb t x (z ||| (1 <<< t)) := by
        rintro ⟨_, _, _, hge⟩
        have h := hge t (Nat.le_refl t)
        rw [or_one_shiftLeft_testBit, if_pos rfl, hxt] at h; cases h
      have hiff : hybridMatch a b pa pb (t + 1) x z ↔ hybridMatch a b pa pb t x z := by
        unfold hybridMatch
        constructor
        · rintro ⟨hzlt, hdisj, hedge, hge⟩
          refine ⟨hzlt, fun u hu => hdisj u (by omega), fun u hu => hedge u (by omega), fun u hu => ?_⟩
          by_cases hut : u = t
          · subst hut; rw [hxt, hzt]
          · exact hge u (by omega)
        · rintro ⟨hzlt, hdisj, hedge, hge⟩
          refine ⟨hzlt, fun u hu => ?_, fun u hu hzu => ?_, fun u hu => hge u (by omega)⟩
          · by_cases hut : u = t
            · subst hut; simp [hxt, hzt]
            · exact hdisj u (by omega)
          · by_cases hut : u = t
            · subst hut; rw [hzt] at hzu; cases hzu
            · exact hedge u (by omega) hzu
      by_cases hm : hybridMatch a b pa pb t x z
      · simp [hiff, hm, hnm2]
      · simp [hiff, hm, hnm2]
    · -- x_t = 1: never matches `z` at step t, matches `z ||| 2^t` at step t!
      have hxt1 : x.testBit t = true := by cases h : x.testBit t <;> simp_all
      have hnm1 : ¬ hybridMatch a b pa pb t x z := by
        rintro ⟨_, _, _, hge⟩
        have h := hge t (Nat.le_refl t)
        rw [hxt1, hzt] at h; cases h
      have hiff : hybridMatch a b pa pb (t + 1) x z ↔ hybridMatch a b pa pb t x (z ||| (1 <<< t)) := by
        unfold hybridMatch
        constructor
        · rintro ⟨hzlt, hdisj, hedge, hge⟩
          refine ⟨hlt_or z hzlt, fun u hu => ?_, fun u hu hzu w hw => ?_, fun u hu => ?_⟩
          · rw [or_one_shiftLeft_testBit, if_neg (by omega)]; exact hdisj u (by omega)
          · rw [or_one_shiftLeft_testBit, if_neg (by omega)] at hzu
            have hwlt := testBit_edgeAdjPrev_lt pa pb hb (by omega) hw
            rw [or_one_shiftLeft_testBit, if_neg (by omega)]
            exact hedge u (by omega) hzu w hw
          · rw [or_one_shiftLeft_testBit]
            by_cases hut : u = t
            · subst hut; simp [hxt1]
            · rw [if_neg hut]; exact hge u (by omega)
        · rintro ⟨hzlt, hdisj, hedge, hge⟩
          have hzlt' : z < 2 ^ (a * b) := by
            apply lt_two_pow_of_testBit; intro k hk
            have := testBit_eq_false_of_lt hzlt hk
            rw [or_one_shiftLeft_testBit, if_neg (by omega)] at this
            exact this
          refine ⟨hzlt', fun u hu => ?_, fun u hu hzu w hw => ?_, fun u hu => ?_⟩
          · by_cases hut : u = t
            · subst hut; simp [hzt]
            · have h := hdisj u (by omega)
              rwa [or_one_shiftLeft_testBit, if_neg (by omega)] at h
          · by_cases hut : u = t
            · subst hut; rw [hzt] at hzu; cases hzu
            · have hzu' : (z ||| (1 <<< t)).testBit u = true := by
                rw [or_one_shiftLeft_testBit, if_neg (by omega)]; exact hzu
              have hwlt := testBit_edgeAdjPrev_lt pa pb hb (by omega) hw
              have h := hedge u (by omega) hzu' w hw
              rwa [or_one_shiftLeft_testBit, if_neg (by omega)] at h
          · have h := hge u (by omega)
            rwa [or_one_shiftLeft_testBit, if_neg (by omega)] at h
      by_cases hm : hybridMatch a b pa pb t x (z ||| (1 <<< t))
      · simp [hiff, hm, hnm1]
      · simp [hiff, hm, hnm1]
  · -- z_t = 1
    have hzt1 : z.testBit t = true := by cases h : z.testBit t <;> simp_all
    rw [if_neg hzt]
    have hadj_iff : ((z ^^^ (1 <<< t)) &&& edgeAdjPrev a b pa pb t) = 0 ↔
        ∀ w, (edgeAdjPrev a b pa pb t).testBit w = true → z.testBit w = false := by
      rw [land_eq_zero_iff_testBit]
      constructor
      · intro h w hw
        have hwlt := testBit_edgeAdjPrev_lt pa pb hb ht hw
        have hk := h w
        rw [hw, Bool.and_true, xor_one_shiftLeft_testBit, if_neg (by omega)] at hk
        cases hzw : z.testBit w <;> simp_all
      · intro h w
        cases hw : (edgeAdjPrev a b pa pb t).testBit w
        · simp
        · have hwlt := testBit_edgeAdjPrev_lt pa pb hb ht hw
          rw [xor_one_shiftLeft_testBit, if_neg (by omega), h w hw]; rfl
    by_cases hadj : ((z ^^^ (1 <<< t)) &&& edgeAdjPrev a b pa pb t) = 0
    · rw [if_pos hadj]
      have hedge_t := hadj_iff.mp hadj
      apply sumList_congr; intro x hx
      have hiff : hybridMatch a b pa pb (t + 1) x z ↔ hybridMatch a b pa pb t x (z ^^^ (1 <<< t)) := by
        unfold hybridMatch
        constructor
        · rintro ⟨hzlt, hdisj, hedge, hge⟩
          refine ⟨hlt_xor z hzlt, fun u hu => ?_, fun u hu hzu w hw => ?_, fun u hu => ?_⟩
          · rw [xor_one_shiftLeft_testBit, if_neg (by omega)]; exact hdisj u (by omega)
          · rw [xor_one_shiftLeft_testBit, if_neg (by omega)] at hzu
            have hwlt := testBit_edgeAdjPrev_lt pa pb hb (by omega) hw
            rw [xor_one_shiftLeft_testBit, if_neg (by omega)]
            exact hedge u (by omega) hzu w hw
          · rw [xor_one_shiftLeft_testBit]
            by_cases hut : u = t
            · rw [hut]
              have hd := hdisj t (by omega)
              rw [hzt1, Bool.and_true] at hd
              cases hxt : x.testBit t <;> simp_all
            · rw [if_neg hut]; exact hge u (by omega)
        · rintro ⟨hzlt, hdisj, hedge, hge⟩
          have hzlt' : z < 2 ^ (a * b) := by
            apply lt_two_pow_of_testBit; intro k hk
            have := testBit_eq_false_of_lt hzlt hk
            rw [xor_one_shiftLeft_testBit, if_neg (by omega)] at this
            exact this
          refine ⟨hzlt', fun u hu => ?_, fun u hu hzu w hw => ?_, fun u hu => ?_⟩
          · by_cases hut : u = t
            · rw [hut]
              have hx0 := hge t (Nat.le_refl t)
              rw [xor_one_shiftLeft_testBit, if_pos rfl, hzt1] at hx0
              simp [hx0]
            · have h := hdisj u (by omega)
              rwa [xor_one_shiftLeft_testBit, if_neg (by omega)] at h
          · by_cases hut : u = t
            · rw [hut] at hw; exact hedge_t w hw
            · have hzu' : (z ^^^ (1 <<< t)).testBit u = true := by
                rw [xor_one_shiftLeft_testBit, if_neg (by omega)]; exact hzu
              have hwlt := testBit_edgeAdjPrev_lt pa pb hb (by omega) hw
              have h := hedge u (by omega) hzu' w hw
              rwa [xor_one_shiftLeft_testBit, if_neg (by omega)] at h
          · have h := hge u (by omega)
            rwa [xor_one_shiftLeft_testBit, if_neg (by omega)] at h
      by_cases hm : hybridMatch a b pa pb t x (z ^^^ (1 <<< t))
      · simp [hiff, hm]
      · simp [hiff, hm]
    · rw [if_neg hadj]
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro x _
        have hnm : ¬ hybridMatch a b pa pb (t + 1) x z := by
          rintro ⟨_, _, hedge, _⟩
          exact hadj (hadj_iff.mpr (hedge t (by omega) hzt1))
        simp [hnm]

theorem hybridSum_final (a b : Nat) (pa pb : Bool) (v : Nat → Nat)
    (z : Nat) (hz : z ∈ validSlices a b pa pb) :
    hybridSum a b pa pb v (a * b) z = matVecL (validSlices a b pa pb) T_bitCompat v z := by
  unfold hybridSum matVecL
  have hz' := (mem_validSlices a b pa pb z).mp hz
  have hvedge := (validSlice_iff_edgeAdjPrev a b pa pb z).mp hz'.2
  apply sumList_congr; intro x hx
  have hx' := (mem_validSlices a b pa pb x).mp hx
  have hmatch : hybridMatch a b pa pb (a * b) x z ↔ (z &&& x) = 0 := by
    unfold hybridMatch
    rw [land_eq_zero_iff_testBit]
    constructor
    · rintro ⟨_, hdisj, _, _⟩ k
      by_cases hk : k < a * b
      · have := hdisj k hk
        rw [Bool.and_comm]; exact this
      · rw [testBit_eq_false_of_lt hz'.1 (by omega)]; rfl
    · intro h
      refine ⟨hz'.1, fun u _ => by rw [Bool.and_comm]; exact h u,
              fun u hu hzu w hw => hvedge u hu hzu w hw,
              fun u hu => by rw [testBit_eq_false_of_lt hx'.1 hu, testBit_eq_false_of_lt hz'.1 hu]⟩
  unfold T_bitCompat
  by_cases h0 : (z &&& x) = 0
  · simp [h0, hmatch]
  · simp [h0, hmatch]

end HybridDP

theorem runDPLoop_sound (a b : Nat) (pa pb : Bool) (hb : b > 0) (v : Nat → Nat)
    (t : Nat) (ks vs ks' vs' : Array Nat)
    (hinv : ∀ z, evalArr ks vs z = hybridSum a b pa pb v t z)
    (hres : runDPLoop a b pa pb t ks vs = some (ks', vs')) :
    ∀ z, evalArr ks' vs' z = hybridSum a b pa pb v (max t (a * b)) z := by
  unfold runDPLoop at hres
  split at hres
  · next ht =>
    cases hst : stepDP t (edgeAdjPrev a b pa pb t) ks vs with
    | none => rw [hst] at hres; cases hres
    | some p =>
      rw [hst] at hres
      have hsp := stepDP_spec t (edgeAdjPrev a b pa pb t) ks vs p.1 p.2 hst
      have hinv' : ∀ z, evalArr p.1 p.2 z = hybridSum a b pa pb v (t + 1) z := by
        intro z
        rw [hsp.2 z, hybridSum_step a b pa pb hb v t ht z, hinv z, hinv (z ||| (1 <<< t)), hinv (z ^^^ (1 <<< t))]
      have ih := runDPLoop_sound a b pa pb hb v (t + 1) p.1 p.2 ks' vs' hinv' hres
      have hmax : max (t + 1) (a * b) = max t (a * b) := by omega
      rwa [hmax] at ih
  · next ht =>
    cases hres
    intro z
    have hmax : max t (a * b) = t := by omega
    rw [hmax]; exact hinv z
termination_by a * b - t

theorem runDP_sound (a b : Nat) (pa pb : Bool) (hb : b > 0) (v : Nat → Nat)
    (ks vs ks' vs' : Array Nat)
    (hinit : ∀ z, evalArr ks vs z = if z ∈ validSlices a b pa pb then v z else 0)
    (hres : runDP a b pa pb ks vs = some (ks', vs')) :
    ∀ z ∈ validSlices a b pa pb, evalArr ks' vs' z = matVecL (validSlices a b pa pb) T_bitCompat v z := by
  have hinv0 : ∀ z, evalArr ks vs z = hybridSum a b pa pb v 0 z := by
    intro z; rw [hinit z, hybridSum_zero]
  have hfin := runDPLoop_sound a b pa pb hb v 0 ks vs ks' vs' hinv0 hres
  intro z hz
  have h := hfin z
  simp only [Nat.zero_max] at h
  rw [h, hybridSum_final a b pa pb v z hz]

/-! ### 7. Row-by-Row Valid Slice Generator & Exact Bijection With `validSlices` -/

def validRow1D (b : Nat) (pb : Bool) (r : Nat) : Bool :=
  allBelow b (fun y =>
    let cur := r.testBit y
    (if y + 1 < b then !(cur && r.testBit (y + 1)) else true) &&
    (if pb && decide (b > 1) && decide (y == 0) then !(cur && r.testBit (b - 1)) else true))

def genRows1D (b : Nat) (pb : Bool) : Array Nat :=
  ((List.range (2 ^ b)).filter (validRow1D b pb)).toArray

/-- Build all valid `a × b` open-in-a slices row by row (sorted strictly ascending!). -/
def genSlicesStepS (prev : Array Nat) (rm shift prevShift mask : Nat) (si : Nat) (acc : Array Nat) : Array Nat :=
  if hsi : si < prev.size then
    let st := prev[si]
    if (((st >>> prevShift) &&& mask) &&& rm) == 0 then
      genSlicesStepS prev rm shift prevShift mask (si + 1) (acc.push (st + (rm <<< shift)))
    else
      genSlicesStepS prev rm shift prevShift mask (si + 1) acc
  else acc
termination_by prev.size - si

def genSlicesStepR (prev rows : Array Nat) (shift prevShift mask : Nat) (ri : Nat) (acc : Array Nat) : Array Nat :=
  if hri : ri < rows.size then
    genSlicesStepR prev rows shift prevShift mask (ri + 1)
      (genSlicesStepS prev rows[ri] shift prevShift mask 0 acc)
  else acc
termination_by rows.size - ri

def genSlicesOpenA (a b : Nat) (pb : Bool) : Array Nat :=
  match a with
  | 0 => #[0]
  | 1 => genRows1D b pb
  | m + 1 =>
    let prev := genSlicesOpenA m b pb
    let rows := genRows1D b pb
    genSlicesStepR prev rows (m * b) ((m - 1) * b) ((1 <<< b) - 1) 0 #[]

/-- Exact fast generator of all valid `a × b` slices with flags `(pa, pb)`. -/
def genValidSlices (a b : Nat) (pa pb : Bool) : Array Nat :=
  let openArr := genSlicesOpenA a b pb
  if pa && decide (a > 1) then
    let mask := (1 <<< b) - 1
    let lastShift := (a - 1) * b
    openArr.filter (fun st => ((st &&& mask) &&& ((st >>> lastShift) &&& mask)) == 0)
  else
    openArr

theorem validRow1D_iff (b : Nat) (pb : Bool) (r : Nat) :
    validRow1D b pb r = true ↔
      ∀ y, y < b →
        (y + 1 < b → (!(r.testBit y && r.testBit (y + 1))) = true) ∧
        (pb = true → b > 1 → y = 0 → (!(r.testBit 0 && r.testBit (b - 1))) = true) := by
  unfold validRow1D
  rw [allBelow_eq_true]
  constructor
  · intro h y hy
    have h1 := h y hy
    simp only [Bool.and_eq_true] at h1
    refine ⟨fun hlt => by rw [if_pos hlt] at h1; exact h1.1,
            fun hpb hb1 hy0 => by
              subst hy0
              have hc : (pb = true ∧ decide (b > 1) = true) ∧ decide ((0 == 0) = true) = true :=
                ⟨⟨hpb, decide_eq_true hb1⟩, decide_eq_true rfl⟩
              rw [if_pos hc] at h1; exact h1.2⟩
  · intro h y hy
    rcases h y hy with ⟨h1, h2⟩
    simp only [Bool.and_eq_true]
    constructor
    · split; exact h1 ‹_›; rfl
    · split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨⟨hpb, hb1⟩, hy0⟩; subst hy0; exact h2 hpb hb1 rfl
      · rfl

theorem mem_genRows1D (b : Nat) (pb : Bool) (r : Nat) :
    r ∈ (genRows1D b pb).toList ↔ r < 2 ^ b ∧ validRow1D b pb r = true := by
  unfold genRows1D
  simp [List.mem_filter, List.mem_range]

theorem mem_genSlicesStepS (prev : Array Nat) (rm shift prevShift mask : Nat) (si : Nat) (acc : Array Nat) (u : Nat) :
    u ∈ (genSlicesStepS prev rm shift prevShift mask si acc).toList ↔
      u ∈ acc.toList ∨
      ∃ j, si ≤ j ∧ j < prev.size ∧
        (((prev[j]! >>> prevShift) &&& mask) &&& rm) = 0 ∧ u = prev[j]! + (rm <<< shift) := by
  unfold genSlicesStepS
  by_cases hsi : si < prev.size
  · rw [dif_pos hsi]
    have hget : prev[si]! = prev[si] := arr_get!_eq hsi
    by_cases hcompat : ((((prev[si] >>> prevShift) &&& mask) &&& rm) == 0) = true
    · rw [if_pos hcompat]
      have hc : (((prev[si] >>> prevShift) &&& mask) &&& rm) = 0 := beq_iff_eq.mp hcompat
      rw [mem_genSlicesStepS prev rm shift prevShift mask (si + 1) (acc.push (prev[si] + (rm <<< shift))) u]
      simp only [Array.mem_toList_iff, Array.mem_push]
      constructor
      · rintro ((hacc | rfl) | ⟨j, hj1, hj2, hcj, heq⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨si, Nat.le_refl _, hsi, hget ▸ hc, by rw [hget]⟩
        · exact Or.inr ⟨j, by omega, hj2, hcj, heq⟩
      · rintro (hacc | ⟨j, hj1, hj2, hcj, heq⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases hjeq : j = si
          · subst hjeq; rw [hget] at heq; exact Or.inl (Or.inr heq)
          · exact Or.inr ⟨j, by omega, hj2, hcj, heq⟩
    · rw [if_neg hcompat]
      have hnc : (((prev[si] >>> prevShift) &&& mask) &&& rm) ≠ 0 := fun h => hcompat (beq_iff_eq.mpr h)
      rw [mem_genSlicesStepS prev rm shift prevShift mask (si + 1) acc u]
      constructor
      · rintro (hacc | ⟨j, hj1, hj2, hcj, heq⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j, by omega, hj2, hcj, heq⟩
      · rintro (hacc | ⟨j, hj1, hj2, hcj, heq⟩)
        · exact Or.inl hacc
        · by_cases hjeq : j = si
          · subst hjeq; rw [hget] at hcj; exact absurd hcj hnc
          · exact Or.inr ⟨j, by omega, hj2, hcj, heq⟩
  · rw [dif_neg hsi]
    constructor
    · exact Or.inl
    · rintro (h | ⟨j, hj1, hj2, _, _⟩)
      · exact h
      · omega
termination_by prev.size - si

theorem mem_genSlicesStepR (prev rows : Array Nat) (shift prevShift mask : Nat) (ri : Nat) (acc : Array Nat) (u : Nat) :
    u ∈ (genSlicesStepR prev rows shift prevShift mask ri acc).toList ↔
      u ∈ acc.toList ∨
      ∃ i j, ri ≤ i ∧ i < rows.size ∧ j < prev.size ∧
        (((prev[j]! >>> prevShift) &&& mask) &&& rows[i]!) = 0 ∧ u = prev[j]! + (rows[i]! <<< shift) := by
  unfold genSlicesStepR
  by_cases hri : ri < rows.size
  · rw [dif_pos hri]
    have hget : rows[ri]! = rows[ri] := arr_get!_eq hri
    rw [mem_genSlicesStepR prev rows shift prevShift mask (ri + 1) _ u, mem_genSlicesStepS]
    constructor
    · rintro ((hacc | ⟨j, _, hj2, hcj, heq⟩) | ⟨i, j, hi1, hi2, hj2, hcj, heq⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ri, j, Nat.le_refl _, hri, hj2, hget ▸ hcj, hget ▸ heq⟩
      · exact Or.inr ⟨i, j, by omega, hi2, hj2, hcj, heq⟩
    · rintro (hacc | ⟨i, j, hi1, hi2, hj2, hcj, heq⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases hieq : i = ri
        · subst hieq; rw [hget] at hcj heq
          exact Or.inl (Or.inr ⟨j, Nat.zero_le _, hj2, hcj, heq⟩)
        · exact Or.inr ⟨i, j, by omega, hi2, hj2, hcj, heq⟩
  · rw [dif_neg hri]
    constructor
    · exact Or.inl
    · rintro (h | ⟨i, _, hi1, hi2, _, _, _⟩)
      · exact h
      · omega
termination_by rows.size - ri

theorem mem_toList_iff_exists_idx (arr : Array Nat) (x : Nat) :
    x ∈ arr.toList ↔ ∃ i, i < arr.size ∧ arr[i]! = x := by
  constructor
  · intro hx
    have ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < arr.size := by simpa using hi
    refine ⟨i, hi', ?_⟩
    rw [arr_get!_eq hi']
    exact heq
  · rintro ⟨i, hi, rfl⟩
    rw [arr_get!_eq hi]
    exact List.getElem_mem (show i < arr.toList.length by simpa using hi)

theorem land_two_pow_sub_one (x b : Nat) : (x &&& ((1 <<< b) - 1)) = x % 2 ^ b := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem mem_genSlicesOpenA (a b : Nat) (pb : Bool) (u : Nat) :
    u ∈ (genSlicesOpenA a b pb).toList ↔ u ∈ validSlices a b false pb := by
  induction a generalizing u with
  | zero =>
    simp only [genSlicesOpenA, mem_validSlices, Nat.zero_mul, Nat.pow_zero, validSlice_iff]
    constructor
    · intro h; simp at h; subst h; refine ⟨by omega, fun _ _ hx => by omega⟩
    · rintro ⟨hlt, _⟩
      have hu0 : u = 0 := by omega
      subst hu0; simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [genSlicesOpenA, mem_genRows1D, mem_validSlices]
      rw [Nat.one_mul, validRow1D_iff, validSlice_iff]
      constructor
      · rintro ⟨hlt, hrow⟩
        refine ⟨hlt, fun x y hx hy => ?_⟩
        have hx0 : x = 0 := by omega
        subst hx0
        rcases hrow y hy with ⟨h1, h2⟩
        simp only [Nat.zero_mul, Nat.zero_add]
        exact ⟨fun h => by omega, fun hf => Bool.noConfusion hf, h1, fun hpb hb1 hy0 => h2 hpb hb1 hy0⟩
      · rintro ⟨hlt, hsl⟩
        refine ⟨hlt, fun y hy => ?_⟩
        rcases hsl 0 y (by omega) hy with ⟨_, _, h1, h2⟩
        simp only [Nat.zero_mul, Nat.zero_add] at h1 h2
        exact ⟨h1, h2⟩
    | succ m' =>
      let m := m' + 1
      change u ∈ (genSlicesStepR (genSlicesOpenA m b pb) (genRows1D b pb) (m * b) ((m - 1) * b) ((1 <<< b) - 1) 0 #[]).toList ↔
        u ∈ validSlices (m + 1) b false pb
      rw [mem_genSlicesStepR]
      simp only [Array.toList_empty, List.not_mem_nil, false_or, Nat.zero_le, true_and]
      have hrow_bit : ∀ (st rm k : Nat), st < 2 ^ (m * b) →
          (st + (rm <<< (m * b))).testBit k =
            if k < m * b then st.testBit k else rm.testBit (k - m * b) := by
        intro st rm k hst
        have hsh : rm <<< (m * b) = rm * 2 ^ (m * b) := Nat.shiftLeft_eq rm (m * b)
        rw [hsh]
        by_cases hk : k < m * b
        · rw [if_pos hk]
          have hmod : (st + rm * 2 ^ (m * b)) % 2 ^ (m * b) = st := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hst]
          have htb := congrArg (fun z => z.testBit k) hmod
          dsimp only at htb; rw [Nat.testBit_mod_two_pow] at htb
          simp only [hk, decide_true, Bool.true_and] at htb
          exact htb
        · rw [if_neg hk]
          have hdiv : (st + rm * 2 ^ (m * b)) / 2 ^ (m * b) = rm := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hst, Nat.add_zero]
          have htb := congrArg (fun z => z.testBit (k - m * b)) hdiv
          dsimp only at htb
          rw [testBit_div_two_pow, Nat.add_sub_cancel' (by omega)] at htb
          exact htb
      constructor
      · rintro ⟨i, j, hi, hj, hcompat, rfl⟩
        have hrm_mem : (genRows1D b pb)[i]! ∈ (genRows1D b pb).toList :=
          (mem_toList_iff_exists_idx _ _).mpr ⟨i, hi, rfl⟩
        have hst_mem : (genSlicesOpenA m b pb)[j]! ∈ (genSlicesOpenA m b pb).toList :=
          (mem_toList_iff_exists_idx _ _).mpr ⟨j, hj, rfl⟩
        rcases (mem_genRows1D b pb _).mp hrm_mem with ⟨hrm_lt, hrm_val⟩
        rcases (mem_validSlices m b false pb _).mp ((ih _).mp hst_mem) with ⟨hst_lt, hst_val⟩
        let st := (genSlicesOpenA m b pb)[j]!
        let rm := (genRows1D b pb)[i]!
        rw [mem_validSlices]
        refine ⟨?_, ?_⟩
        · have hsh : rm <<< (m * b) = rm * 2 ^ (m * b) := Nat.shiftLeft_eq rm (m * b)
          have hpow : 2 ^ ((m + 1) * b) = 2 ^ b * 2 ^ (m * b) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
          rw [hsh, hpow]
          have h1 : (rm + 1) * 2 ^ (m * b) ≤ 2 ^ b * 2 ^ (m * b) := Nat.mul_le_mul_right _ hrm_lt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        · rw [validSlice_iff]
          have hst_v := (validSlice_iff m b false pb st).mp hst_val
          have hrm_v := (validRow1D_iff b pb rm).mp hrm_val
          have hcomp_bit : ∀ y, y < b → (!(st.testBit ((m - 1) * b + y) && rm.testBit y)) = true := by
            intro y hy
            rw [land_two_pow_sub_one, Nat.shiftRight_eq_div_pow] at hcompat
            have hc := (land_eq_zero_iff_testBit _ _).mp hcompat y
            rw [Nat.testBit_mod_two_pow, testBit_div_two_pow] at hc
            simp only [hy, decide_true, Bool.true_and] at hc
            exact hc
          intro x y hx hy
          by_cases hxm : x < m
          · have hxy_lt : x * b + y < m * b := by
              have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hxm
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rcases hst_v x y hxm hy with ⟨ha1, _, hb1, hb2⟩
            refine ⟨?_, fun hf => Bool.noConfusion hf, ?_, ?_⟩
            · intro hlt
              rw [hrow_bit st rm (x * b + y) hst_lt, if_pos hxy_lt]
              by_cases hx1m : x + 1 < m
              · have hxy1 : (x + 1) * b + y < m * b := by
                  have : ((x + 1) + 1) * b ≤ m * b := Nat.mul_le_mul_right b hx1m
                  rw [Nat.add_mul, Nat.one_mul] at this; omega
                rw [hrow_bit st rm ((x + 1) * b + y) hst_lt, if_pos hxy1]
                exact ha1 hx1m
              · have hxeq : x = m - 1 := by omega
                have hxm1 : x + 1 = m := by omega
                rw [hxm1, hrow_bit st rm (m * b + y) hst_lt, if_neg (by omega), Nat.add_sub_cancel_left, hxeq]
                exact hcomp_bit y hy
            · intro hylt
              have hxy1 : x * b + (y + 1) < m * b := by
                have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hxm
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              rw [hrow_bit st rm _ hst_lt, if_pos hxy_lt, hrow_bit st rm _ hst_lt, if_pos hxy1]
              exact hb1 hylt
            · intro hpb hb1 hy0
              have hx0 : x * b < m * b := by
                have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hxm
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              have hxb : x * b + (b - 1) < m * b := by
                have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hxm
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              rw [hrow_bit st rm _ hst_lt, if_pos hx0, hrow_bit st rm _ hst_lt, if_pos hxb]
              exact hb2 hpb hb1 hy0
          · have hxeq : x = m := by omega
            subst hxeq
            rcases hrm_v y hy with ⟨hr1, hr2⟩
            refine ⟨fun hlt => by omega, fun hf => Bool.noConfusion hf, ?_, ?_⟩
            · intro hylt
              rw [hrow_bit st rm (m * b + y) hst_lt, if_neg (by omega), Nat.add_sub_cancel_left,
                  hrow_bit st rm (m * b + (y + 1)) hst_lt, if_neg (by omega), Nat.add_sub_cancel_left]
              exact hr1 hylt
            · intro hpb hb1 hy0
              rw [hrow_bit st rm (m * b) hst_lt, if_neg (by omega), Nat.sub_self,
                  hrow_bit st rm (m * b + (b - 1)) hst_lt, if_neg (by omega), Nat.add_sub_cancel_left]
              exact hr2 hpb hb1 hy0
      · intro hu
        rcases (mem_validSlices (m + 1) b false pb u).mp hu with ⟨hu_lt, hu_val⟩
        let st := u % 2 ^ (m * b)
        let rm := u / 2 ^ (m * b)
        have hst_lt : st < 2 ^ (m * b) := Nat.mod_lt u (Nat.two_pow_pos _)
        have hrm_lt : rm < 2 ^ b := by
          have : u < 2 ^ (m * b) * 2 ^ b := by
            rwa [Nat.add_mul, Nat.one_mul, Nat.pow_add] at hu_lt
          exact Nat.div_lt_of_lt_mul this
        have hu_eq : u = st + (rm <<< (m * b)) := by
          rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
          exact (Nat.div_add_mod u (2 ^ (m * b))).symm
        have hu_v := (validSlice_iff (m + 1) b false pb u).mp hu_val
        have hst_mem : st ∈ (genSlicesOpenA m b pb).toList := by
          rw [ih, mem_validSlices]
          refine ⟨hst_lt, (validSlice_iff m b false pb st).mpr fun x y hx hy => ?_⟩
          rcases hu_v x y (by omega) hy with ⟨ha1, _, hb1, hb2⟩
          have hxy : x * b + y < m * b := by
            have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hx
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hbt : ∀ k, k < m * b → st.testBit k = u.testBit k := fun k hk => by
            dsimp only [st]; rw [Nat.testBit_mod_two_pow]; simp [hk]
          refine ⟨?_, fun hf => Bool.noConfusion hf, ?_, ?_⟩
          · intro hlt
            have hxy1 : (x + 1) * b + y < m * b := by
              have : ((x + 1) + 1) * b ≤ m * b := Nat.mul_le_mul_right b hlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hbt _ hxy, hbt _ hxy1]; exact ha1 (by omega)
          · intro hylt
            have hxy1 : x * b + (y + 1) < m * b := by
              have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hx
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hbt _ hxy, hbt _ hxy1]; exact hb1 hylt
          · intro hpb hb1 hy0
            have hx0 : x * b < m * b := by
              have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hx
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have hxb : x * b + (b - 1) < m * b := by
              have : (x + 1) * b ≤ m * b := Nat.mul_le_mul_right b hx
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hbt _ hx0, hbt _ hxb]; exact hb2 hpb hb1 hy0
        have hrm_mem : rm ∈ (genRows1D b pb).toList := by
          rw [mem_genRows1D]
          refine ⟨hrm_lt, (validRow1D_iff b pb rm).mpr fun y hy => ?_⟩
          rcases hu_v m y (by omega) hy with ⟨_, _, hb1, hb2⟩
          have hbt : ∀ y', rm.testBit y' = u.testBit (m * b + y') := fun y' => by
            dsimp only [rm]; exact testBit_div_two_pow u (m * b) y'
          refine ⟨fun hylt => by rw [hbt y, hbt (y + 1)]; exact hb1 hylt,
                  fun hpb hb1 hy0 => by rw [hbt 0, Nat.add_zero, hbt (b - 1)]; exact hb2 hpb hb1 hy0⟩
        rcases (mem_toList_iff_exists_idx _ _).mp hrm_mem with ⟨i, hi, hri⟩
        rcases (mem_toList_iff_exists_idx _ _).mp hst_mem with ⟨j, hj, hstj⟩
        refine ⟨i, j, hi, hj, ?_, by rw [hri, hstj]; exact hu_eq⟩
        rw [hri, hstj, land_two_pow_sub_one, Nat.shiftRight_eq_div_pow, land_eq_zero_iff_testBit]
        intro k
        by_cases hk : k < b
        · rw [Nat.testBit_mod_two_pow, testBit_div_two_pow]
          simp only [hk, decide_true, Bool.true_and]
          have hlt1 : (m - 1) * b + k < m * b := by
            have : (m - 1 + 1) * b = m * b := by rw [Nat.sub_add_cancel (by omega)]
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hst_tb : st.testBit ((m - 1) * b + k) = u.testBit ((m - 1) * b + k) := by
            dsimp only [st]; rw [Nat.testBit_mod_two_pow]; simp [hlt1]
          have hrm_tb : rm.testBit k = u.testBit (m * b + k) := testBit_div_two_pow u (m * b) k
          rw [hst_tb, hrm_tb]
          have hstep := (hu_v (m - 1) k (by omega) hk).1 (by omega)
          have hm1 : m - 1 + 1 = m := by omega
          rwa [hm1] at hstep
        · rw [testBit_eq_false_of_lt hrm_lt (by omega)]; simp

theorem mem_genValidSlices (a b : Nat) (pa pb : Bool) (u : Nat) :
    u ∈ (genValidSlices a b pa pb).toList ↔ u ∈ validSlices a b pa pb := by
  unfold genValidSlices
  by_cases hpa : pa = true ∧ a > 1
  · have hcond : (pa && decide (a > 1)) = true := by simp [hpa.1, hpa.2]
    rw [if_pos hcond, Array.toList_filter, List.mem_filter, mem_genSlicesOpenA]
    rw [mem_validSlices, mem_validSlices, validSlice_iff, validSlice_iff]
    simp only [beq_iff_eq, land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
    constructor
    · rintro ⟨⟨hlt, hsl⟩, hwrap⟩
      refine ⟨hlt, fun x y hx hy => ?_⟩
      rcases hsl x y hx hy with ⟨ha1, _, hb1, hb2⟩
      refine ⟨ha1, ?_, hb1, hb2⟩
      intro _ _ hx0
      have hc := (land_eq_zero_iff_testBit _ _).mp hwrap y
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, testBit_div_two_pow] at hc
      simp only [hy, decide_true, Bool.true_and] at hc
      exact hc
    · rintro ⟨hlt, hsl⟩
      refine ⟨⟨hlt, fun x y hx hy => ?_⟩, ?_⟩
      · rcases hsl x y hx hy with ⟨ha1, _, hb1, hb2⟩
        exact ⟨ha1, fun hf => Bool.noConfusion hf, hb1, hb2⟩
      · rw [land_eq_zero_iff_testBit]
        intro k
        by_cases hk : k < b
        · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, testBit_div_two_pow]
          simp only [hk, decide_true, Bool.true_and]
          exact (hsl 0 k (by omega) hk).2.1 hpa.1 hpa.2 rfl
        · rw [Nat.testBit_mod_two_pow]; simp [hk]
  · have hcond : (pa && decide (a > 1)) = false := by
      cases pa <;> simp_all
    rw [if_neg (by rw [hcond]; decide), mem_genSlicesOpenA]
    rw [mem_validSlices, mem_validSlices, validSlice_iff, validSlice_iff]
    constructor
    · rintro ⟨hlt, hsl⟩
      refine ⟨hlt, fun x y hx hy => ?_⟩
      rcases hsl x y hx hy with ⟨ha1, _, hb1, hb2⟩
      exact ⟨ha1, fun h1 h2 _ => absurd ⟨h1, h2⟩ hpa, hb1, hb2⟩
    · rintro ⟨hlt, hsl⟩
      refine ⟨hlt, fun x y hx hy => ?_⟩
      rcases hsl x y hx hy with ⟨ha1, _, hb1, hb2⟩
      exact ⟨ha1, fun hf => Bool.noConfusion hf, hb1, hb2⟩

/-! ### 8. Pure-Kernel Soundness of `checkUpperCertDP` and `checkLowerCertDP` -/

def isStrictlyIncLoop (arr : Array Nat) (i : Nat) : Bool :=
  if h : i + 1 < arr.size then
    if arr[i] < arr[i + 1] then isStrictlyIncLoop arr (i + 1) else false
  else true
termination_by arr.size - i

def isStrictlyInc (arr : Array Nat) : Bool := isStrictlyIncLoop arr 0

theorem isStrictlyInc_lt (arr : Array Nat) (h : isStrictlyInc arr = true) :
    ∀ i j, i < j → j < arr.size → arr[i]! < arr[j]! := by
  have hstep : ∀ k, isStrictlyIncLoop arr k = true → ∀ i, k ≤ i → i + 1 < arr.size → arr[i]! < arr[i + 1]! := by
    intro k
    induction hlen : arr.size - k generalizing k with
    | zero => intro _ i hki hi1; omega
    | succ d ih =>
      intro hlp i hki hi1
      unfold isStrictlyIncLoop at hlp
      rw [dif_pos (by omega)] at hlp
      by_cases hlt : arr[k] < arr[k + 1]
      · rw [if_pos hlt] at hlp
        by_cases hik : i = k
        · subst hik
          rw [arr_get!_eq (show i < arr.size by omega), arr_get!_eq hi1]; exact hlt
        · exact ih (k + 1) (by omega) hlp i (by omega) hi1
      · rw [if_neg hlt] at hlp; cases hlp
  have hadj := hstep 0 h
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
  clear hij
  induction d with
  | zero => exact hadj i (Nat.zero_le i) hj
  | succ d ih =>
    exact Nat.lt_trans (ih (by omega)) (hadj (i + 1 + d) (Nat.zero_le _) (by omega))

theorem isStrictlyInc_nodup (arr : Array Nat) (h : isStrictlyInc arr = true) :
    arr.toList.Nodup := by
  have hlt := isStrictlyInc_lt arr h
  have haux : ∀ (l : List Nat), (∀ i j, (hi : i < l.length) → (hj : j < l.length) → i < j → l[i] < l[j]) → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hstrict
      refine List.nodup_cons.mpr ⟨?_, ih (fun i j hi hj hij => by
        exact hstrict (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega))⟩
      intro hxmem
      rcases List.mem_iff_getElem.mp hxmem with ⟨j, hj, hjeq⟩
      have := hstrict 0 (j + 1) (by simp) (by simp; omega) (by omega)
      simp [hjeq] at this
  apply haux arr.toList
  intro i j hi hj hij
  have hi' : i < arr.size := by simpa using hi
  have hj' : j < arr.size := by simpa using hj
  have := hlt i j hij hj'
  rw [arr_get!_eq hi', arr_get!_eq hj'] at this
  exact this

theorem array_sum_eq_sumList (arr : Array Nat) (f : Nat → Nat) :
    sumList f arr.toList = sumRange (Array.replicate arr.size 0) (arr.map f) 0 arr.size := by
  have hlen : (arr.map f).size = arr.size := Array.size_map
  have haux : ∀ n (hn : n ≤ arr.size),
      sumList f (arr.toList.take n) = sumRange (Array.replicate arr.size 0) (arr.map f) 0 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlen_tl : arr.toList.length = arr.size := Array.length_toList
      rw [sumRange, List.take_succ_eq_append_getElem (by omega), sumList_append, ih (by omega)]
      simp only [sumList, Nat.add_zero]
      have h0 : (Array.replicate arr.size 0)[n]! = 0 := by
        have hlt : n < (Array.replicate arr.size 0).size := by rw [Array.size_replicate]; omega
        rw [arr_get!_eq hlt, Array.getElem_replicate]
      have hf : (arr.map f)[n]! = f (arr.toList[n]) := by
        rw [arr_get!_map (show n < arr.size by omega), arr_get!_eq (show n < arr.size by omega)]; rfl
      rw [h0, if_pos rfl, hf]
  have hfull := haux arr.size (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

/-- Linear checker for upper CW certificate on `(ks, vs, tvs)` plus sum `S_v`. -/
def checkUpperLoop (vs tvs : Array Nat) (P Q vMin : Nat) (i acc : Nat) : Option Nat :=
  if h : i < vs.size then
    let vi := vs[i]
    let tvi := tvs[i]!
    if vMin ≤ vi && Q * tvi ≤ P * vi then
      checkUpperLoop vs tvs P Q vMin (i + 1) (acc + vi)
    else none
  else some acc
termination_by vs.size - i

def checkUpperCertDP (a b : Nat) (pa pb : Bool) (v : Nat → Nat) (P Q vMin S_v : Nat) : Bool :=
  let ks := genValidSlices a b pa pb
  if !isStrictlyInc ks then false
  else
    let vs := ks.map v
    match runDP a b pa pb ks vs with
    | none => false
    | some (ks', tvs) =>
      if ks' == ks && tvs.size == ks.size then
        match checkUpperLoop vs tvs P Q vMin 0 0 with
        | none => false
        | some total => total ≤ S_v
      else false

def checkLowerLoop (vs tvs : Array Nat) (P Q wMax : Nat) (i acc : Nat) : Option Nat :=
  if h : i < vs.size then
    let vi := vs[i]
    let tvi := tvs[i]!
    if vi ≤ wMax && P * vi ≤ Q * tvi then
      checkLowerLoop vs tvs P Q wMax (i + 1) (acc + vi)
    else none
  else some acc
termination_by vs.size - i

def checkLowerCertDP (a b : Nat) (pa pb : Bool) (w : Nat → Nat) (P Q wMax S_w : Nat) : Bool :=
  let ks := genValidSlices a b pa pb
  if !isStrictlyInc ks then false
  else
    let vs := ks.map w
    match runDP a b pa pb ks vs with
    | none => false
    | some (ks', tvs) =>
      if ks' == ks && tvs.size == ks.size then
        match checkLowerLoop vs tvs P Q wMax 0 0 with
        | none => false
        | some total => S_w ≤ total
      else false

theorem checkUpperLoop_spec (vs tvs : Array Nat) (P Q vMin : Nat) (i acc total : Nat)
    (h : checkUpperLoop vs tvs P Q vMin i acc = some total) :
    (∀ j, i ≤ j → j < vs.size → vMin ≤ vs[j]! ∧ Q * tvs[j]! ≤ P * vs[j]!) ∧
    total = acc + (sumList id vs.toList - sumList id (vs.toList.take i)) := by
  have hmono : ∀ a b, a ≤ b → sumList id (vs.toList.take a) ≤ sumList id (vs.toList.take b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      by_cases hlt : a + d < vs.size
      · rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hlt, sumList_append]; omega
      · have h1 : vs.toList.take (a + d + 1) = vs.toList := List.take_of_length_le (by simp; omega)
        have h2 : vs.toList.take (a + d) = vs.toList := List.take_of_length_le (by simp; omega)
        rw [← Nat.add_assoc, h1]; rw [h2] at ih; exact ih
  unfold checkUpperLoop at h
  by_cases hi : i < vs.size
  · rw [dif_pos hi] at h
    by_cases hok : (decide (vMin ≤ vs[i]) && decide (Q * tvs[i]! ≤ P * vs[i])) = true
    · rw [if_pos hok] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have ih := checkUpperLoop_spec vs tvs P Q vMin (i + 1) (acc + vs[i]) total h
      have hvi : vs[i]! = vs[i] := arr_get!_eq hi
      refine ⟨fun j hj1 hj2 => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; rw [hvi]; exact hok
        · exact ih.1 j (by omega) hj2
      · have hstep : sumList id (vs.toList.take (i + 1)) = sumList id (vs.toList.take i) + vs[i] := by
          rw [List.take_succ_eq_append_getElem hi, sumList_append]; simp [sumList]
        have hle := hmono (i + 1) vs.size hi
        have htake_all : vs.toList.take vs.size = vs.toList := List.take_of_length_le (by simp)
        rw [htake_all] at hle
        rw [ih.2, hstep]; omega
    · rw [if_neg hok] at h; cases h
  · rw [dif_neg hi] at h
    cases h
    have htake : vs.toList.take i = vs.toList := List.take_of_length_le (by simp; omega)
    rw [htake]; exact ⟨fun j hj1 hj2 => by omega, by omega⟩
termination_by vs.size - i

theorem checkLowerLoop_spec (vs tvs : Array Nat) (P Q wMax : Nat) (i acc total : Nat)
    (h : checkLowerLoop vs tvs P Q wMax i acc = some total) :
    (∀ j, i ≤ j → j < vs.size → vs[j]! ≤ wMax ∧ P * vs[j]! ≤ Q * tvs[j]!) ∧
    total = acc + (sumList id vs.toList - sumList id (vs.toList.take i)) := by
  have hmono : ∀ a b, a ≤ b → sumList id (vs.toList.take a) ≤ sumList id (vs.toList.take b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      by_cases hlt : a + d < vs.size
      · rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hlt, sumList_append]; omega
      · have h1 : vs.toList.take (a + d + 1) = vs.toList := List.take_of_length_le (by simp; omega)
        have h2 : vs.toList.take (a + d) = vs.toList := List.take_of_length_le (by simp; omega)
        rw [← Nat.add_assoc, h1]; rw [h2] at ih; exact ih
  unfold checkLowerLoop at h
  by_cases hi : i < vs.size
  · rw [dif_pos hi] at h
    by_cases hok : (decide (vs[i] ≤ wMax) && decide (P * vs[i] ≤ Q * tvs[i]!)) = true
    · rw [if_pos hok] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have ih := checkLowerLoop_spec vs tvs P Q wMax (i + 1) (acc + vs[i]) total h
      have hvi : vs[i]! = vs[i] := arr_get!_eq hi
      refine ⟨fun j hj1 hj2 => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; rw [hvi]; exact hok
        · exact ih.1 j (by omega) hj2
      · have hstep : sumList id (vs.toList.take (i + 1)) = sumList id (vs.toList.take i) + vs[i] := by
          rw [List.take_succ_eq_append_getElem hi, sumList_append]; simp [sumList]
        have hle := hmono (i + 1) vs.size hi
        have htake_all : vs.toList.take vs.size = vs.toList := List.take_of_length_le (by simp)
        rw [htake_all] at hle
        rw [ih.2, hstep]; omega
    · rw [if_neg hok] at h; cases h
  · rw [dif_neg hi] at h
    cases h
    have htake : vs.toList.take i = vs.toList := List.take_of_length_le (by simp; omega)
    rw [htake]; exact ⟨fun j hj1 hj2 => by omega, by omega⟩
termination_by vs.size - i

theorem evalArr_map_of_strictlyInc (ks : Array Nat) (hinc : isStrictlyInc ks = true) (v : Nat → Nat) (z : Nat) :
    evalArr ks (ks.map v) z = if z ∈ ks.toList then v z else 0 := by
  have hlt := isStrictlyInc_lt ks hinc
  by_cases hz : z ∈ ks.toList
  · rw [if_pos hz]
    rcases (mem_toList_iff_exists_idx ks z).mp hz with ⟨idx, hidx, hhit⟩
    unfold evalArr
    rw [sumRange_unique z idx ks.size hidx hhit (fun i hi hne => by
      by_cases hcmp : i < idx
      · have := hlt i idx hcmp hidx; omega
      · have := hlt idx i (by omega) hi; omega)]
    rw [arr_get!_map hidx, hhit]
  · rw [if_neg hz]
    unfold evalArr
    apply sumRange_eq_zero; intro i hi heq
    exact hz ((mem_toList_iff_exists_idx ks z).mpr ⟨i, hi, heq⟩)

/-- **Soundness of `checkUpperCertDP` (Pure Lean 4 Kernel, ZERO `sorry`, ZERO `native_decide`):** -/
theorem checkUpperCertDP_sound (a b : Nat) (pa pb : Bool) (hb : b > 0)
    (v : Nat → Nat) (P Q vMin S_v : Nat)
    (h : checkUpperCertDP a b pa pb v P Q vMin S_v = true) :
    (∀ x ∈ validSlices a b pa pb, vMin ≤ v x) ∧
    (sumList v (validSlices a b pa pb) ≤ S_v) ∧
    (∀ x ∈ validSlices a b pa pb, Q * matVecL (validSlices a b pa pb) T_bitCompat v x ≤ P * v x) := by
  unfold checkUpperCertDP at h
  dsimp only at h
  let ks := genValidSlices a b pa pb
  by_cases hinc : isStrictlyInc ks = true
  · rw [show (!isStrictlyInc ks) = false by simp [hinc]] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hdp : runDP a b pa pb ks (ks.map v) with
    | none => rw [hdp] at h; cases h
    | some pair =>
      rw [hdp] at h
      dsimp only at h
      by_cases heq : (pair.1 == ks && pair.2.size == ks.size) = true
      · rw [if_pos heq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨hks_eq, htv_sz⟩
        cases hchk : checkUpperLoop (ks.map v) pair.2 P Q vMin 0 0 with
        | none => rw [hchk] at h; cases h
        | some total =>
          rw [hchk] at h
          dsimp only at h
          have htot_le : total ≤ S_v := decide_eq_true_eq.mp h
          have hloop := checkUpperLoop_spec (ks.map v) pair.2 P Q vMin 0 0 total hchk
          have hinit : ∀ z, evalArr ks (ks.map v) z = if z ∈ validSlices a b pa pb then v z else 0 := by
            intro z
            rw [evalArr_map_of_strictlyInc ks hinc v z]
            have hmem := mem_genValidSlices a b pa pb z
            by_cases hz : z ∈ ks.toList
            · rw [if_pos hz, if_pos (hmem.mp hz)]
            · rw [if_neg hz, if_neg (fun h' => hz (hmem.mpr h'))]
          have hdp_s := runDP_sound a b pa pb hb v ks (ks.map v) pair.1 pair.2 hinit hdp
          have hlt := isStrictlyInc_lt ks hinc
          have hsum_eq : sumList v (validSlices a b pa pb) = total := by
            have hperm := sumList_perm_of_nodup_same_mem v (validSlices_nodup a b pa pb)
              (isStrictlyInc_nodup ks hinc) (fun z => (mem_genValidSlices a b pa pb z).symm)
            have hmap : sumList id (ks.map v).toList = sumList v ks.toList := by
              rw [Array.toList_map, sumList_map]; rfl
            have htot_eq := hloop.2
            simp only [List.take_zero, sumList, Nat.sub_zero, Nat.zero_add] at htot_eq
            rw [hperm, ← hmap, ← htot_eq]
          refine ⟨?_, hsum_eq ▸ htot_le, ?_⟩
          · intro x hx
            have hx_ks : x ∈ ks.toList := (mem_genValidSlices a b pa pb x).mpr hx
            rcases (mem_toList_iff_exists_idx ks x).mp hx_ks with ⟨i, hi, hhit⟩
            have hhi : i < (ks.map v).size := by rw [Array.size_map]; exact hi
            have hget : (ks.map v)[i]! = v x := by rw [arr_get!_map hi, hhit]
            have hb1 := (hloop.1 i (Nat.zero_le _) hhi).1
            rwa [hget] at hb1
          · intro x hx
            have hx_ks : x ∈ ks.toList := (mem_genValidSlices a b pa pb x).mpr hx
            rcases (mem_toList_iff_exists_idx ks x).mp hx_ks with ⟨i, hi, hhit⟩
            have hhi : i < (ks.map v).size := by rw [Array.size_map]; exact hi
            have hget : (ks.map v)[i]! = v x := by rw [arr_get!_map hi, hhit]
            have htv_eq : pair.2[i]! = matVecL (validSlices a b pa pb) T_bitCompat v x := by
              rw [← hdp_s x hx, hks_eq]
              unfold evalArr
              symm
              exact sumRange_unique x i ks.size hi hhit (fun j hj hne => by
                by_cases hcmp : j < i
                · have := hlt j i hcmp hi; omega
                · have := hlt i j (by omega) hj; omega)
            have hb2 := (hloop.1 i (Nat.zero_le _) hhi).2
            rwa [hget, htv_eq] at hb2
      · rw [if_neg heq] at h; cases h
  · have hf : (!isStrictlyInc ks) = true := by cases hc : isStrictlyInc ks <;> simp_all
    rw [hf, if_pos rfl] at h; cases h

/-- **Soundness of `checkLowerCertDP` (Pure Lean 4 Kernel, ZERO `sorry`, ZERO `native_decide`):** -/
theorem checkLowerCertDP_sound (a b : Nat) (pa pb : Bool) (hb : b > 0)
    (w : Nat → Nat) (P Q wMax S_w : Nat)
    (h : checkLowerCertDP a b pa pb w P Q wMax S_w = true) :
    (∀ x ∈ validSlices a b pa pb, w x ≤ wMax) ∧
    (S_w ≤ sumList w (validSlices a b pa pb)) ∧
    (∀ x ∈ validSlices a b pa pb, P * w x ≤ Q * matVecL (validSlices a b pa pb) T_bitCompat w x) := by
  unfold checkLowerCertDP at h
  dsimp only at h
  let ks := genValidSlices a b pa pb
  by_cases hinc : isStrictlyInc ks = true
  · rw [show (!isStrictlyInc ks) = false by simp [hinc]] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hdp : runDP a b pa pb ks (ks.map w) with
    | none => rw [hdp] at h; cases h
    | some pair =>
      rw [hdp] at h
      dsimp only at h
      by_cases heq : (pair.1 == ks && pair.2.size == ks.size) = true
      · rw [if_pos heq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨hks_eq, htv_sz⟩
        cases hchk : checkLowerLoop (ks.map w) pair.2 P Q wMax 0 0 with
        | none => rw [hchk] at h; cases h
        | some total =>
          rw [hchk] at h
          dsimp only at h
          have htot_ge : S_w ≤ total := decide_eq_true_eq.mp h
          have hloop := checkLowerLoop_spec (ks.map w) pair.2 P Q wMax 0 0 total hchk
          have hinit : ∀ z, evalArr ks (ks.map w) z = if z ∈ validSlices a b pa pb then w z else 0 := by
            intro z
            rw [evalArr_map_of_strictlyInc ks hinc w z]
            have hmem := mem_genValidSlices a b pa pb z
            by_cases hz : z ∈ ks.toList
            · rw [if_pos hz, if_pos (hmem.mp hz)]
            · rw [if_neg hz, if_neg (fun h' => hz (hmem.mpr h'))]
          have hdp_s := runDP_sound a b pa pb hb w ks (ks.map w) pair.1 pair.2 hinit hdp
          have hlt := isStrictlyInc_lt ks hinc
          have hsum_eq : sumList w (validSlices a b pa pb) = total := by
            have hperm := sumList_perm_of_nodup_same_mem w (validSlices_nodup a b pa pb)
              (isStrictlyInc_nodup ks hinc) (fun z => (mem_genValidSlices a b pa pb z).symm)
            have hmap : sumList id (ks.map w).toList = sumList w ks.toList := by
              rw [Array.toList_map, sumList_map]; rfl
            have htot_eq := hloop.2
            simp only [List.take_zero, sumList, Nat.sub_zero, Nat.zero_add] at htot_eq
            rw [hperm, ← hmap, ← htot_eq]
          refine ⟨?_, hsum_eq ▸ htot_ge, ?_⟩
          · intro x hx
            have hx_ks : x ∈ ks.toList := (mem_genValidSlices a b pa pb x).mpr hx
            rcases (mem_toList_iff_exists_idx ks x).mp hx_ks with ⟨i, hi, hhit⟩
            have hhi : i < (ks.map w).size := by rw [Array.size_map]; exact hi
            have hget : (ks.map w)[i]! = w x := by rw [arr_get!_map hi, hhit]
            have hb1 := (hloop.1 i (Nat.zero_le _) hhi).1
            rwa [hget] at hb1
          · intro x hx
            have hx_ks : x ∈ ks.toList := (mem_genValidSlices a b pa pb x).mpr hx
            rcases (mem_toList_iff_exists_idx ks x).mp hx_ks with ⟨i, hi, hhit⟩
            have hhi : i < (ks.map w).size := by rw [Array.size_map]; exact hi
            have hget : (ks.map w)[i]! = w x := by rw [arr_get!_map hi, hhit]
            have htv_eq : pair.2[i]! = matVecL (validSlices a b pa pb) T_bitCompat w x := by
              rw [← hdp_s x hx, hks_eq]
              unfold evalArr
              symm
              exact sumRange_unique x i ks.size hi hhit (fun j hj hne => by
                by_cases hcmp : j < i
                · have := hlt j i hcmp hi; omega
                · have := hlt i j (by omega) hj; omega)
            have hb2 := (hloop.1 i (Nat.zero_le _) hhi).2
            rwa [hget, htv_eq] at hb2
      · rw [if_neg heq] at h; cases h
  · have hf : (!isStrictlyInc ks) = true := by cases hc : isStrictlyInc ks <;> simp_all
    rw [hf, if_pos rfl] at h; cases h

/-! ### 9. Fast Orbit-Table Evaluator (Pure Function `Nat → Nat` for Compact Certificates) -/

def bsearchVal (reps vals : Array Nat) (key : Nat) : Nat :=
  let rec go (lo hi : Nat) : Nat :=
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      let rk := reps[mid]!
      if rk < key then go (mid + 1) hi
      else if key < rk then go lo mid
      else vals[mid]!
    else 1
  termination_by hi - lo
  go 0 reps.size

/-- Precompute horizontal dihedral lookup tables (`2 * b` or `2` tables of size `2^b`). -/
def buildRowSymTables (b : Nat) (pb : Bool) : Array (Array Nat) :=
  let nShifts := if pb then b else 1
  let sz := 1 <<< b
  Id.run do
    let mut out : Array (Array Nat) := #[]
    for refl in [false, true] do
      for dc in List.range nShifts do
        let mut tbl := Array.replicate sz 0
        for x in List.range sz do
          let mut y := 0
          for c in List.range b do
            if x.testBit c then
              let c1 := if refl then (b - 1 - c) else c
              let c2 := (c1 + dc) % b
              y := y ||| (1 <<< c2)
          tbl := tbl.set! x y
        out := out.push tbl
    return out

/-- Precompute transpose lookup tables for a `6 × 6` square slice (`6` tables of size `64`). -/
def buildTranspose6Tables : Array (Array Nat) :=
  Id.run do
    let mut out : Array (Array Nat) := #[]
    for r in [:6] do
      let mut tbl := Array.replicate 64 0
      for x in [:64] do
        let mut acc := 0
        for c in [:6] do
          if x.testBit c then
            acc := acc ||| (1 <<< (c * 6 + r))
        tbl := tbl.set! x acc
      out := out.push tbl
    return out

/-- Zero-allocation canonical representative for `6 × 6` Torus (`|G| = 288`). -/
@[inline] def updateBest6 (a0 a1 a2 a3 a4 a5 best : Nat) : Nat :=
  let topBest := best >>> 30
  if a5 > topBest then best
  else
    let cand := a0 ||| (a1 <<< 6) ||| (a2 <<< 12) ||| (a3 <<< 18) ||| (a4 <<< 24) ||| (a5 <<< 30)
    if cand < best then cand else best

def checkPass6x6 (hTabs : Array (Array Nat)) (s initBest : Nat) : Nat :=
  Id.run do
    let r0 := s &&& 63
    let r1 := (s >>> 6) &&& 63
    let r2 := (s >>> 12) &&& 63
    let r3 := (s >>> 18) &&& 63
    let r4 := (s >>> 24) &&& 63
    let r5 := (s >>> 30) &&& 63
    let mut best := initBest
    for tbl in hTabs do
      let m0 := tbl[r0]!
      let m1 := tbl[r1]!
      let m2 := tbl[r2]!
      let m3 := tbl[r3]!
      let m4 := tbl[r4]!
      let m5 := tbl[r5]!
      best := updateBest6 m0 m1 m2 m3 m4 m5 best
      best := updateBest6 m5 m0 m1 m2 m3 m4 best
      best := updateBest6 m4 m5 m0 m1 m2 m3 best
      best := updateBest6 m3 m4 m5 m0 m1 m2 best
      best := updateBest6 m2 m3 m4 m5 m0 m1 best
      best := updateBest6 m1 m2 m3 m4 m5 m0 best
      best := updateBest6 m5 m4 m3 m2 m1 m0 best
      best := updateBest6 m0 m5 m4 m3 m2 m1 best
      best := updateBest6 m1 m0 m5 m4 m3 m2 best
      best := updateBest6 m2 m1 m0 m5 m4 m3 best
      best := updateBest6 m3 m2 m1 m0 m5 m4 best
      best := updateBest6 m4 m3 m2 m1 m0 m5 best
    return best

def canonOrbit6x6 (hTabs trTabs : Array (Array Nat)) (st : Nat) : Nat :=
  let b1 := checkPass6x6 hTabs st st
  let r0 := st &&& 63
  let r1 := (st >>> 6) &&& 63
  let r2 := (st >>> 12) &&& 63
  let r3 := (st >>> 18) &&& 63
  let r4 := (st >>> 24) &&& 63
  let r5 := (st >>> 30) &&& 63
  let tr := trTabs[0]![r0]! ||| trTabs[1]![r1]! ||| trTabs[2]![r2]! |||
            trTabs[3]![r3]! ||| trTabs[4]![r4]! ||| trTabs[5]![r5]!
  checkPass6x6 hTabs tr b1

/-- Zero-allocation canonical representative for `3 × b` open-vertical slice (`a = 3, pa = false`). -/
def canonOrbit3xB (b : Nat) (hTabs : Array (Array Nat)) (st : Nat) : Nat :=
  Id.run do
    let mask := (1 <<< b) - 1
    let b2 := 2 * b
    let r0 := st &&& mask
    let r1 := (st >>> b) &&& mask
    let r2 := (st >>> b2) &&& mask
    let mut best := st
    for tbl in hTabs do
      let m0 := tbl[r0]!
      let m1 := tbl[r1]!
      let m2 := tbl[r2]!
      let c1 := m0 ||| (m1 <<< b) ||| (m2 <<< b2)
      if c1 < best then best := c1
      let c2 := m2 ||| (m1 <<< b) ||| (m0 <<< b2)
      if c2 < best then best := c2
    return best

/-- Fast canonical orbit representative for an `a × b` bitmask under the grid symmetry group. -/
def canonOrbit (a b : Nat) (pa pb : Bool) (hTabs : Array (Array Nat)) (st : Nat) : Nat :=
  let mask := (1 <<< b) - 1
  let drMax := if pa then a else 1
  let checkPass (s : Nat) (initBest : Nat) : Nat := Id.run do
    let mut best := initBest
    let mut rArr := Array.replicate a 0
    for r in [:a] do
      rArr := rArr.set! r ((s >>> (r * b)) &&& mask)
    for tbl in hTabs do
      let mut mapped := Array.replicate a 0
      for r in [:a] do
        mapped := mapped.set! r tbl[rArr[r]!]!
      for vrefl in [false, true] do
        for dr in [:drMax] do
          let mut acc := 0
          for r in [:a] do
            let r1 := if vrefl then (a - 1 - r) else r
            let nr := (r1 + dr) % a
            acc := acc ||| (mapped[r]! <<< (nr * b))
          if acc < best then best := acc
    return best
  let b1 := checkPass st st
  if a == b && pa == pb then
    let tr : Nat := Id.run do
      let mut acc := 0
      for r in [:a] do
        for c in [:b] do
          if st.testBit (r * b + c) then
            acc := acc ||| (1 <<< (c * b + r))
      return acc
    checkPass tr b1
  else b1

/-- Zero-allocation canonical representative for `4 × b` torus (`a = 4, pa = true`). -/
def canonOrbit4xB (b : Nat) (hTabs : Array (Array Nat)) (st : Nat) : Nat :=
  Id.run do
    let mask := (1 <<< b) - 1
    let b2 := 2 * b
    let b3 := 3 * b
    let r0 := st &&& mask
    let r1 := (st >>> b) &&& mask
    let r2 := (st >>> b2) &&& mask
    let r3 := (st >>> b3) &&& mask
    let mut best := st
    for tbl in hTabs do
      let m0 := tbl[r0]!
      let m1 := tbl[r1]!
      let m2 := tbl[r2]!
      let m3 := tbl[r3]!
      let c0 := m0 ||| (m1 <<< b) ||| (m2 <<< b2) ||| (m3 <<< b3)
      if c0 < best then best := c0
      let c1 := m3 ||| (m0 <<< b) ||| (m1 <<< b2) ||| (m2 <<< b3)
      if c1 < best then best := c1
      let c2 := m2 ||| (m3 <<< b) ||| (m0 <<< b2) ||| (m1 <<< b3)
      if c2 < best then best := c2
      let c3 := m1 ||| (m2 <<< b) ||| (m3 <<< b2) ||| (m0 <<< b3)
      if c3 < best then best := c3
      let c4 := m3 ||| (m2 <<< b) ||| (m1 <<< b2) ||| (m0 <<< b3)
      if c4 < best then best := c4
      let c5 := m0 ||| (m3 <<< b) ||| (m2 <<< b2) ||| (m1 <<< b3)
      if c5 < best then best := c5
      let c6 := m1 ||| (m0 <<< b) ||| (m3 <<< b2) ||| (m2 <<< b3)
      if c6 < best then best := c6
      let c7 := m2 ||| (m1 <<< b) ||| (m0 <<< b2) ||| (m3 <<< b3)
      if c7 < best then best := c7
    return best

/-- Precomputed-table orbit evaluator (zero per-state table rebuild!). -/
def evalOrbitVec (a b : Nat) (pa pb : Bool) (hTabs trTabs : Array (Array Nat))
    (reps vals : Array Nat) (st : Nat) : Nat :=
  if a == 6 && b == 6 && pa && pb then
    bsearchVal reps vals (canonOrbit6x6 hTabs trTabs st)
  else if a == 4 && pa && (a != b || pa != pb) then
    bsearchVal reps vals (canonOrbit4xB b hTabs st)
  else if a == 3 && !pa && (a != b || pa != pb) then
    bsearchVal reps vals (canonOrbit3xB b hTabs st)
  else
    bsearchVal reps vals (canonOrbit a b pa pb hTabs st)

def mkOrbitVec (a b : Nat) (pa pb : Bool) (reps vals : Array Nat) : Nat → Nat :=
  let hTabs := buildRowSymTables b pb
  let trTabs := if a == 6 && b == 6 && pa && pb then buildTranspose6Tables else #[]
  evalOrbitVec a b pa pb hTabs trTabs reps vals

end HardCube3D


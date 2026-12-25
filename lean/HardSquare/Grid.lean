/-
  HardSquare/Grid.lean
  First-principles combinatorial definitions of the 2D hard-square model:
    - Rectangular grid independent sets `F m n` (P_m □ P_n)
    - Cylindrical independent sets `Zcyl m n` (C_m □ P_n)
    - Exact transfer matrices `T_open m`, `T_per m`
    - Exact combinatorial bridge theorems:
        * `F_symm`, `F_mono_left`, `F_one_le_two_pow`, `F_submul_left`, `Zcyl_le_F`
        * `F_eq_open_transfer`, `Zcyl_eq_per_transfer`, `Zcyl_eq_open_trace`
        * Symmetry & dihedral/reflection invariance of `T_open` and `T_per`
-/

import HardSquare.LinAlg

namespace HardSquare

/-! ### 1. Bit-list state spaces (exact `2^m` enumeration) -/

def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBitLists m).map (false :: ·) ++ (allBitLists m).map (true :: ·)

theorem allBitLists_length_eq (m : Nat) : ∀ s ∈ allBitLists m, s.length = m := by
  induction m with
  | zero =>
    intro s hs
    simp [allBitLists] at hs
    rw [hs]; rfl
  | succ m ih =>
    intro s hs
    simp only [allBitLists, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · simp [ih t ht]
    · simp [ih t ht]

theorem mem_allBitLists_of_length (m : Nat) : ∀ s : List Bool, s.length = m → s ∈ allBitLists m := by
  induction m with
  | zero =>
    intro s hs
    cases s with
    | nil => simp [allBitLists]
    | cons _ _ => simp at hs
  | succ m ih =>
    intro s hs
    cases s with
    | nil => simp at hs
    | cons b t =>
      simp only [List.length_cons] at hs
      have ht : t ∈ allBitLists m := ih t (by omega)
      simp only [allBitLists, List.mem_append, List.mem_map]
      cases b
      · left; exact ⟨t, ht, rfl⟩
      · right; exact ⟨t, ht, rfl⟩

theorem nodup_append_of {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup →
      (∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, l2, h1, h2, hdisj => by
    have ⟨ha_not, has⟩ := List.nodup_cons.mp h1
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, nodup_append_of has h2 (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y hy)⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1' | h2'
    · exact ha_not h1'
    · exact hdisj a (List.mem_cons_self ..) a h2' rfl

theorem allBitLists_nodup (m : Nat) : (allBitLists m).Nodup := by
  induction m with
  | zero => simp [allBitLists]
  | succ m ih =>
    simp only [allBitLists]
    refine nodup_append_of ?_ ?_ ?_
    · exact nodup_map_on ih (fun _ _ _ _ h => List.cons.inj h |>.2)
    · exact nodup_map_on ih (fun _ _ _ _ h => List.cons.inj h |>.2)
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨t1, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨t2, _, rfl⟩
      exact Bool.false_ne_true (List.cons.inj heq).1

theorem allBitLists_card (m : Nat) : (allBitLists m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allBitLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-! ### 2. Independent-set predicates on paths `P_m`, cycles `C_m`, and column compatibility -/

def validOpenCol : List Bool → Bool
  | [] => true
  | [_] => true
  | true :: true :: _ => false
  | _ :: b :: rest => validOpenCol (b :: rest)

def validCyclicCol (c : List Bool) : Bool :=
  validOpenCol c && !(c.headD false && c.getLastD false)

def compatCol : List Bool → List Bool → Bool
  | [], [] => true
  | true :: _, true :: _ => false
  | _ :: r1, _ :: r2 => compatCol r1 r2
  | _, _ => false

theorem compatCol_symm : ∀ c1 c2 : List Bool, compatCol c1 c2 = compatCol c2 c1
  | [], [] => rfl
  | [], false :: _ => rfl
  | [], true :: _ => rfl
  | false :: _, [] => rfl
  | true :: _, [] => rfl
  | false :: r1, false :: r2 => compatCol_symm r1 r2
  | false :: r1, true :: r2 => compatCol_symm r1 r2
  | true :: r1, false :: r2 => compatCol_symm r1 r2
  | true :: _, true :: _ => rfl

theorem compatCol_false_right (c : List Bool) :
    compatCol c (List.replicate c.length false) = true := by
  induction c with
  | nil => rfl
  | cons b r ih =>
    cases b <;> simp [List.replicate, compatCol, ih]

theorem validOpenCol_replicate_false (m : Nat) :
    validOpenCol (List.replicate m false) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [List.replicate, validOpenCol]
      exact ih

theorem validCyclicCol_replicate_false (m : Nat) :
    validCyclicCol (List.replicate m false) = true := by
  simp only [validCyclicCol, validOpenCol_replicate_false, Bool.true_and]
  cases m with
  | zero => rfl
  | succ m' =>
    simp [List.replicate, List.headD]

theorem validOpenCol_of_validCyclicCol {c : List Bool} (h : validCyclicCol c = true) :
    validOpenCol c = true := by
  simp only [validCyclicCol, Bool.and_eq_true] at h
  exact h.1

theorem validOpenCol_cons_false (c : List Bool) :
    validOpenCol (false :: c) = validOpenCol c := by
  cases c <;> rfl

theorem validOpenCol_append_right {c1 c2 : List Bool} (h : validOpenCol (c1 ++ c2) = true) :
    validOpenCol c1 = true ∧ validOpenCol c2 = true := by
  induction c1 with
  | nil => exact ⟨rfl, h⟩
  | cons b1 r1 ih =>
    cases r1 with
    | nil =>
      cases c2 with
      | nil => exact ⟨by cases b1 <;> rfl, rfl⟩
      | cons b2 r2 =>
        cases b1 <;> cases b2 <;> simp [validOpenCol] at h ⊢
        · exact h
        · exact h
        · exact h
    | cons b2 r2 =>
      cases b1 <;> cases b2 <;> simp only [List.cons_append, validOpenCol] at h ⊢
      · exact ih h
      · exact ih h
      · exact ih h
      · cases h

theorem compatCol_append {a1 a2 b1 b2 : List Bool} (hlen : a1.length = b1.length) :
    compatCol (a1 ++ a2) (b1 ++ b2) = (compatCol a1 b1 && compatCol a2 b2) := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => simp [compatCol]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      cases x <;> cases y <;> simp [List.cons_append, compatCol, ih hlen']

/-! ### 3. Index-based characterization of `validOpenCol`, `validCyclicCol`, `compatCol` -/

def getBit (c : List Bool) (i : Nat) : Bool := c.getD i false

theorem getBit_cons_zero (b : Bool) (r : List Bool) : getBit (b :: r) 0 = b := rfl
theorem getBit_cons_succ (b : Bool) (r : List Bool) (i : Nat) : getBit (b :: r) (i + 1) = getBit r i := rfl

theorem validOpenCol_iff_getBit (c : List Bool) :
    validOpenCol c = true ↔ ∀ i, i + 1 < c.length → ¬(getBit c i = true ∧ getBit c (i + 1) = true) := by
  induction c with
  | nil => simp [validOpenCol]
  | cons b1 r ih =>
    cases r with
    | nil =>
      simp only [validOpenCol, List.length_singleton, true_iff]
      intro i hi; omega
    | cons b2 r2 =>
      cases b1 <;> cases b2
      · simp only [validOpenCol, ih]
        constructor
        · intro h i hi
          cases i with
          | zero => simp [getBit]
          | succ j => exact h j (by simp at hi ⊢; omega)
        · intro h j hj
          exact h (j + 1) (by simp at hj ⊢; omega)
      · simp only [validOpenCol, ih]
        constructor
        · intro h i hi
          cases i with
          | zero => simp [getBit]
          | succ j => exact h j (by simp at hi ⊢; omega)
        · intro h j hj
          exact h (j + 1) (by simp at hj ⊢; omega)
      · simp only [validOpenCol, ih]
        constructor
        · intro h i hi
          cases i with
          | zero => simp [getBit]
          | succ j => exact h j (by simp at hi ⊢; omega)
        · intro h j hj
          exact h (j + 1) (by simp at hj ⊢; omega)
      · simp only [validOpenCol, Bool.false_eq_true, false_iff]
        intro h
        exact h 0 (by simp) ⟨rfl, rfl⟩

theorem compatCol_iff_getBit {c1 c2 : List Bool} (hlen : c1.length = c2.length) :
    compatCol c1 c2 = true ↔ ∀ i, i < c1.length → ¬(getBit c1 i = true ∧ getBit c2 i = true) := by
  induction c1 generalizing c2 with
  | nil =>
    cases c2 with
    | nil => simp [compatCol]
    | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
    cases c2 with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [List.length_cons] at hlen
      have hlen' : r1.length = r2.length := by omega
      cases b1 <;> cases b2
      · simp only [compatCol, ih hlen']
        constructor
        · intro h i hi
          cases i with
          | zero => simp [getBit]
          | succ j => exact h j (by simp at hi ⊢; omega)
        · intro h j hj
          exact h (j + 1) (by simp at hj ⊢; omega)
      · simp only [compatCol, ih hlen']
        constructor
        · intro h i hi
          cases i with
          | zero => simp [getBit]
          | succ j => exact h j (by simp at hi ⊢; omega)
        · intro h j hj
          exact h (j + 1) (by simp at hj ⊢; omega)
      · simp only [compatCol, ih hlen']
        constructor
        · intro h i hi
          cases i with
          | zero => simp [getBit]
          | succ j => exact h j (by simp at hi ⊢; omega)
        · intro h j hj
          exact h (j + 1) (by simp at hj ⊢; omega)
      · simp only [compatCol, Bool.false_eq_true, false_iff]
        intro h
        exact h 0 (by simp) ⟨rfl, rfl⟩

theorem getLastD_eq_getBit {c : List Bool} (h : c.length ≥ 1) :
    c.getLastD false = getBit c (c.length - 1) := by
  induction c with
  | nil => simp at h
  | cons b r ih =>
    cases r with
    | nil => rfl
    | cons b2 r2 =>
      have h' : (b2 :: r2).length ≥ 1 := by simp
      have hl : (b :: b2 :: r2).getLastD false = (b2 :: r2).getLastD false := by
        simp [List.getLastD]
      rw [hl, ih h']
      have hidx : (b :: b2 :: r2).length - 1 = ((b2 :: r2).length - 1) + 1 := by simp
      rw [hidx, getBit_cons_succ]

theorem validCyclicCol_iff_getBit {c : List Bool} (h : c.length ≥ 2) :
    validCyclicCol c = true ↔
      (∀ i, i + 1 < c.length → ¬(getBit c i = true ∧ getBit c (i + 1) = true)) ∧
      ¬(getBit c 0 = true ∧ getBit c (c.length - 1) = true) := by
  simp only [validCyclicCol, Bool.and_eq_true, validOpenCol_iff_getBit, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  have h1 : c.length ≥ 1 := by omega
  rw [getLastD_eq_getBit h1]
  have hhd : c.headD false = getBit c 0 := by
    cases c with
    | nil => simp at h
    | cons b r => rfl
  rw [hhd]
  constructor
  · rintro ⟨ho, hc⟩
    refine ⟨ho, ?_⟩
    rintro ⟨h0, hl⟩
    rcases hc with h0f | hlf
    · rw [h0] at h0f; cases h0f
    · rw [hl] at hlf; cases hlf
  · rintro ⟨ho, hc⟩
    refine ⟨ho, ?_⟩
    cases h0 : getBit c 0 <;> cases hl : getBit c (c.length - 1) <;> simp_all

/-! ### 4. First-Principles Grid Space (`allGrids m n`), `F m n`, and `Zcyl m n` -/

def allGrids (m : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | n + 1 => (allBitLists m).flatMap (fun col => (allGrids m n).map (col :: ·))

theorem allGrids_spec (m n : Nat) :
    ∀ g ∈ allGrids m n, g.length = n ∧ ∀ c ∈ g, c.length = m := by
  induction n with
  | zero =>
    intro g hg
    simp [allGrids] at hg
    rw [hg]; simp
  | succ n ih =>
    intro g hg
    simp only [allGrids, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨col, hcol, rest, hrest, rfl⟩
    have ⟨hlen, hcols⟩ := ih rest hrest
    refine ⟨by simp [hlen], ?_⟩
    intro c hc
    cases hc with
    | head => exact allBitLists_length_eq m col hcol
    | tail _ hc' => exact hcols c hc'

theorem mem_allGrids_of_spec (m n : Nat) :
    ∀ g : List (List Bool), g.length = n → (∀ c ∈ g, c.length = m) → g ∈ allGrids m n := by
  induction n with
  | zero =>
    intro g hlen _
    cases g with
    | nil => simp [allGrids]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro g hlen hcols
    cases g with
    | nil => simp at hlen
    | cons col rest =>
      simp only [List.length_cons] at hlen
      simp only [allGrids, List.mem_flatMap, List.mem_map]
      refine ⟨col, mem_allBitLists_of_length m col (hcols col (List.mem_cons_self ..)),
        rest, ih rest (by omega) (fun c hc => hcols c (List.mem_cons_of_mem _ hc)), rfl⟩

theorem allGrids_nodup (m n : Nat) : (allGrids m n).Nodup := by
  induction n with
  | zero => simp [allGrids]
  | succ n ih =>
    simp only [allGrids]
    have hhelper : ∀ (l1 : List (List Bool)) (l2 : List (List (List Bool))),
        l1.Nodup → l2.Nodup → (l1.flatMap (fun c => l2.map (c :: ·))).Nodup := by
      intro l1 l2 h1 h2
      induction l1 with
      | nil => simp
      | cons c cs ih1 =>
        have ⟨hc_not, hcs⟩ := List.nodup_cons.mp h1
        simp only [List.flatMap_cons]
        refine nodup_append_of ?_ (ih1 hcs) ?_
        · exact nodup_map_on h2 (fun _ _ _ _ h => List.cons.inj h |>.2)
        · intro x hx y hy heq
          rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨c2, hc2, hy2⟩
          rcases List.mem_map.mp hy2 with ⟨r2, _, rfl⟩
          have hceq := (List.cons.inj heq).1
          exact hc_not (hceq ▸ hc2)
    exact hhelper _ _ (allBitLists_nodup m) ih

def validGridCols : List (List Bool) → Bool
  | [] => true
  | [c] => validOpenCol c
  | c1 :: c2 :: rest => validOpenCol c1 && compatCol c1 c2 && validGridCols (c2 :: rest)

def validCylCols : List (List Bool) → Bool
  | [] => true
  | [c] => validCyclicCol c
  | c1 :: c2 :: rest => validCyclicCol c1 && compatCol c1 c2 && validCylCols (c2 :: rest)

/-- Number of independent sets in the `m × n` rectangular grid graph `P_m □ P_n`. -/
def F (m n : Nat) : Nat :=
  sumList (fun g => if validGridCols g then 1 else 0) (allGrids m n)

/-- Number of independent sets in the cylindrical grid `C_m □ P_n` (periodic in `m`, open in `n`). -/
def Zcyl (m n : Nat) : Nat :=
  sumList (fun g => if validCylCols g then 1 else 0) (allGrids m n)

/-! ### 5. Exact cell-level characterization & Grid Transpose (`F m n = F n m`) -/

def getCell (g : List (List Bool)) (r c : Nat) : Bool :=
  getBit (g.getD c []) r

theorem getCell_cons_zero (col : List Bool) (rest : List (List Bool)) (r : Nat) :
    getCell (col :: rest) r 0 = getBit col r := rfl

theorem getCell_cons_succ (col : List Bool) (rest : List (List Bool)) (r c : Nat) :
    getCell (col :: rest) r (c + 1) = getCell rest r c := rfl

theorem validGridCols_iff_cells {m : Nat} (g : List (List Bool))
    (hcols : ∀ col ∈ g, col.length = m) :
    validGridCols g = true ↔
      (∀ c, c < g.length → ∀ r, r + 1 < m → ¬(getCell g r c = true ∧ getCell g (r + 1) c = true)) ∧
      (∀ c, c + 1 < g.length → ∀ r, r < m → ¬(getCell g r c = true ∧ getCell g r (c + 1) = true)) := by
  induction g with
  | nil => simp [validGridCols]
  | cons c1 rest ih =>
    have hc1 : c1.length = m := hcols c1 (List.mem_cons_self ..)
    cases rest with
    | nil =>
      simp only [validGridCols, validOpenCol_iff_getBit, hc1, List.length_singleton]
      constructor
      · intro h
        refine ⟨?_, fun c hc => by omega⟩
        intro c hc r hr
        have hc0 : c = 0 := by omega
        subst hc0
        exact h r hr
      · rintro ⟨hv, _⟩ r hr
        exact hv 0 (by omega) r hr
    | cons c2 r2 =>
      have hc2 : c2.length = m := hcols c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrest_cols : ∀ col ∈ (c2 :: r2), col.length = m :=
        fun col hcol => hcols col (List.mem_cons_of_mem _ hcol)
      simp only [validGridCols, Bool.and_eq_true, validOpenCol_iff_getBit,
        compatCol_iff_getBit (hc1.trans hc2.symm), hc1, ih hrest_cols]
      constructor
      · rintro ⟨⟨hv1, hh1⟩, ⟨hvr, hhr⟩⟩
        constructor
        · intro c hc r hr
          cases c with
          | zero => exact hv1 r hr
          | succ c' => exact hvr c' (by simp at hc ⊢; omega) r hr
        · intro c hc r hr
          cases c with
          | zero => exact hh1 r hr
          | succ c' => exact hhr c' (by simp at hc ⊢; omega) r hr
      · rintro ⟨hv, hh⟩
        refine ⟨⟨fun r hr => hv 0 (by simp) r hr, fun r hr => hh 0 (by simp) r hr⟩,
                ⟨fun c hc r hr => hv (c + 1) (by simp at hc ⊢; omega) r hr,
                 fun c hc r hr => hh (c + 1) (by simp at hc ⊢; omega) r hr⟩⟩

theorem validCylCols_iff_cells {m : Nat} (hm : m ≥ 2) (g : List (List Bool))
    (hcols : ∀ col ∈ g, col.length = m) :
    validCylCols g = true ↔
      (∀ c, c < g.length → ∀ r, r + 1 < m → ¬(getCell g r c = true ∧ getCell g (r + 1) c = true)) ∧
      (∀ c, c < g.length → ¬(getCell g 0 c = true ∧ getCell g (m - 1) c = true)) ∧
      (∀ c, c + 1 < g.length → ∀ r, r < m → ¬(getCell g r c = true ∧ getCell g r (c + 1) = true)) := by
  induction g with
  | nil => simp [validCylCols]
  | cons c1 rest ih =>
    have hc1 : c1.length = m := hcols c1 (List.mem_cons_self ..)
    have hc1_ge2 : c1.length ≥ 2 := hc1 ▸ hm
    cases rest with
    | nil =>
      simp only [validCylCols, validCyclicCol_iff_getBit hc1_ge2, hc1, List.length_singleton]
      constructor
      · rintro ⟨hv1, hw1⟩
        refine ⟨?_, ?_, fun c hc => by omega⟩
        · intro c hc r hr
          have hc0 : c = 0 := by omega
          subst hc0; exact hv1 r hr
        · intro c hc
          have hc0 : c = 0 := by omega
          subst hc0; exact hw1
      · rintro ⟨hv, hw, _⟩
        exact ⟨fun r hr => hv 0 (by omega) r hr, hw 0 (by omega)⟩
    | cons c2 r2 =>
      have hc2 : c2.length = m := hcols c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hrest_cols : ∀ col ∈ (c2 :: r2), col.length = m :=
        fun col hcol => hcols col (List.mem_cons_of_mem _ hcol)
      simp only [validCylCols, Bool.and_eq_true, validCyclicCol_iff_getBit hc1_ge2,
        compatCol_iff_getBit (hc1.trans hc2.symm), hc1, ih hrest_cols]
      constructor
      · rintro ⟨⟨⟨hv1, hw1⟩, hh1⟩, ⟨hvr, hwr, hhr⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · intro c hc r hr; cases c with
          | zero => exact hv1 r hr
          | succ c' => exact hvr c' (by simp at hc ⊢; omega) r hr
        · intro c hc; cases c with
          | zero => exact hw1
          | succ c' => exact hwr c' (by simp at hc ⊢; omega)
        · intro c hc r hr; cases c with
          | zero => exact hh1 r hr
          | succ c' => exact hhr c' (by simp at hc ⊢; omega) r hr
      · rintro ⟨hv, hw, hh⟩
        refine ⟨⟨⟨fun r hr => hv 0 (by simp) r hr, hw 0 (by simp)⟩,
                 fun r hr => hh 0 (by simp) r hr⟩,
                ⟨fun c hc r hr => hv (c + 1) (by simp at hc ⊢; omega) r hr,
                 fun c hc => hw (c + 1) (by simp at hc ⊢; omega),
                 fun c hc r hr => hh (c + 1) (by simp at hc ⊢; omega) r hr⟩⟩

def buildList {α : Type} (n : Nat) (f : Nat → α) : List α :=
  (List.range n).map f

theorem buildList_length {α : Type} (n : Nat) (f : Nat → α) :
    (buildList n f).length = n := by
  simp [buildList]

theorem buildList_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) (hi : i < n) :
    (buildList n f).getD i d = f i := by
  simp only [buildList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]

theorem list_eq_of_length_getD {α : Type} (d : α) :
    ∀ {l1 l2 : List α}, l1.length = l2.length →
      (∀ i, i < l1.length → l1.getD i d = l2.getD i d) → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hget => by
    have hab : a = b := hget 0 (by simp)
    have htail : as = bs := list_eq_of_length_getD d (by simp at hlen; omega)
      (fun i hi => hget (i + 1) (by simp; omega))
    rw [hab, htail]

def transposeGrid (m n : Nat) (g : List (List Bool)) : List (List Bool) :=
  buildList m (fun r => buildList n (fun c => getCell g r c))

theorem transposeGrid_mem {m n : Nat} {g : List (List Bool)} :
    transposeGrid m n g ∈ allGrids n m := by
  apply mem_allGrids_of_spec
  · exact buildList_length m _
  · intro col hcol
    simp only [transposeGrid, buildList, List.mem_map] at hcol
    rcases hcol with ⟨r, _, rfl⟩
    exact buildList_length n _

theorem getCell_transpose {m n : Nat} (g : List (List Bool)) {r c : Nat} (hr : r < m) (hc : c < n) :
    getCell (transposeGrid m n g) c r = getCell g r c := by
  simp only [getCell, getBit, transposeGrid]
  rw [buildList_getD m _ [] r hr, buildList_getD n _ false c hc]

theorem transposeGrid_invol {m n : Nat} {g : List (List Bool)} (hg : g ∈ allGrids m n) :
    transposeGrid n m (transposeGrid m n g) = g := by
  have ⟨hlen, hcols⟩ := allGrids_spec m n g hg
  apply list_eq_of_length_getD []
  · unfold transposeGrid; rw [buildList_length, hlen]
  · intro c hc
    unfold transposeGrid at hc
    rw [buildList_length] at hc
    have hcol_c : g.getD c [] ∈ g := by
      have hc' : c < g.length := hlen.symm ▸ hc
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
      exact List.getElem_mem hc'
    have hclen : (g.getD c []).length = m := hcols _ hcol_c
    unfold transposeGrid
    rw [buildList_getD n _ [] c hc]
    apply list_eq_of_length_getD false
    · rw [buildList_length, hclen]
    · intro r hr
      rw [buildList_length] at hr
      rw [buildList_getD m _ false r hr]
      exact getCell_transpose g hr hc

theorem validGridCols_transpose {m n : Nat} {g : List (List Bool)} (hg : g ∈ allGrids m n) :
    validGridCols (transposeGrid m n g) = validGridCols g := by
  have ⟨hlen, hcols⟩ := allGrids_spec m n g hg
  have ⟨hlenT, hcolsT⟩ := allGrids_spec n m (transposeGrid m n g) transposeGrid_mem
  apply Bool.eq_iff_iff.mpr
  rw [validGridCols_iff_cells g hcols, validGridCols_iff_cells (transposeGrid m n g) hcolsT,
      hlen, hlenT]
  constructor
  · rintro ⟨hv, hh⟩
    constructor
    · intro c hc r hr
      have := hh r hr c hc
      rwa [getCell_transpose g (by omega) hc, getCell_transpose g hr hc] at this
    · intro c hc r hr
      have := hv r hr c hc
      rwa [getCell_transpose g hr (by omega), getCell_transpose g hr hc] at this
  · rintro ⟨hv, hh⟩
    constructor
    · intro r hr c hc
      rw [getCell_transpose g hr (by omega), getCell_transpose g hr hc]
      exact hh c hc r hr
    · intro r hr c hc
      rw [getCell_transpose g (by omega) hc, getCell_transpose g hr hc]
      exact hv c hc r hr

/-- `L1(b)`: Symmetry of rectangular grid counts `F(m, n) = F(n, m)`. -/
theorem F_symm (m n : Nat) : F m n = F n m := by
  unfold F
  have hbij := sumList_bij (allGrids m n) (allGrids n m)
    (transposeGrid m n) (transposeGrid n m)
    (allGrids_nodup m n) (allGrids_nodup n m)
    (fun _ _ => transposeGrid_mem)
    (fun _ _ => transposeGrid_mem)
    (fun g hg => transposeGrid_invol hg)
    (fun g hg => transposeGrid_invol hg)
    (fun g => if validGridCols g then 1 else 0)
  rw [← hbij]
  apply sumList_congr
  intro g hg
  rw [validGridCols_transpose hg]

/-! ### 6. Basic Monotonicity, Boundary & Submultiplicativity Lemmas (`L3`) -/

theorem validGridCols_of_validCylCols : ∀ g : List (List Bool), validCylCols g = true → validGridCols g = true
  | [], _ => rfl
  | [c], h => validOpenCol_of_validCyclicCol h
  | c1 :: c2 :: rest, h => by
    simp only [validCylCols, Bool.and_eq_true] at h
    simp only [validGridCols, Bool.and_eq_true]
    exact ⟨⟨validOpenCol_of_validCyclicCol h.1.1, h.1.2⟩, validGridCols_of_validCylCols (c2 :: rest) h.2⟩

/-- `L3(b)`: Cylindrical configurations are a subset of open grid configurations. -/
theorem Zcyl_le_F (m n : Nat) : Zcyl m n ≤ F m n := by
  unfold Zcyl F
  apply sumList_le
  intro g _
  cases hc : validCylCols g
  · simp
  · rw [validGridCols_of_validCylCols g hc]
    exact Nat.le_refl 1

/-- `L3(a)`: Monotonicity `F(m, n) ≤ F(m + 1, n)` via prepending an all-false row. -/
theorem F_mono_left (m n : Nat) : F m n ≤ F (m + 1) n := by
  -- Prepend false to each column: injective map from valid m×n grids to valid (m+1)×n grids
  let ext : List (List Bool) → List (List Bool) := fun g => g.map (false :: ·)
  have hext_mem : ∀ g ∈ allGrids m n, ext g ∈ allGrids (m + 1) n := by
    intro g hg
    have ⟨hlen, hcols⟩ := allGrids_spec m n g hg
    apply mem_allGrids_of_spec
    · simp [ext, hlen]
    · intro c hc
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      simp [hcols c0 hc0]
  have hext_valid : ∀ g, validGridCols (ext g) = validGridCols g := by
    intro g
    induction g with
    | nil => rfl
    | cons c1 rest ih =>
      cases rest with
      | nil => simp [ext, validGridCols, validOpenCol_cons_false]
      | cons c2 r2 =>
        simp only [ext, List.map_cons, validGridCols, validOpenCol_cons_false, compatCol]
        exact congrArg (validOpenCol c1 && compatCol c1 c2 && ·) ih
  have hext_inj : ∀ g1 g2, ext g1 = ext g2 → g1 = g2 := by
    intro g1
    induction g1 with
    | nil => intro g2 h; cases g2 <;> simp [ext] at h ⊢
    | cons c1 r1 ih =>
      intro g2 h
      cases g2 with
      | nil => simp [ext] at h
      | cons c2 r2 =>
        simp only [ext, List.map_cons] at h
        have h1 := List.cons.inj h
        have hc := (List.cons.inj h1.1).2
        rw [hc, ih r2 h1.2]
  -- Sum over mapped sublist ≤ sum over allGrids (m+1) n
  have hsub_sum : ∀ {α : Type} [DecidableEq α] (f : α → Nat) (l1 l2 : List α),
      l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∈ l2) → sumList f l1 ≤ sumList f l2 := by
    intro α _ f l1
    induction l1 with
    | nil => intro _ _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro l2 h1 h2 hsub
      have ⟨hx_not, hxs⟩ := List.nodup_cons.mp h1
      have hx2 : x ∈ l2 := hsub x (List.mem_cons_self ..)
      rw [sumList, sumList_erase_add f hx2]
      apply Nat.add_le_add_left
      apply ih (l2.erase x) hxs (h2.erase x)
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
  unfold F
  calc sumList (fun g => if validGridCols g then 1 else 0) (allGrids m n)
      = sumList (fun g => if validGridCols (ext g) then 1 else 0) (allGrids m n) := by
          apply sumList_congr; intro g _; rw [hext_valid g]
    _ = sumList (fun g => if validGridCols g then 1 else 0) ((allGrids m n).map ext) :=
          (sumList_map ext (fun g => if validGridCols g then 1 else 0) (allGrids m n)).symm
    _ ≤ sumList (fun g => if validGridCols g then 1 else 0) (allGrids (m + 1) n) :=
          hsub_sum _ _ _
            (nodup_map_on (allGrids_nodup m n) (fun g1 _ g2 _ h => hext_inj g1 g2 h))
            (allGrids_nodup (m + 1) n)
            (fun y hy => by
              rcases List.mem_map.mp hy with ⟨g, hg, rfl⟩
              exact hext_mem g hg)

theorem F_mono_left_le {m1 m2 n : Nat} (h : m1 ≤ m2) : F m1 n ≤ F m2 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (F_mono_left (m1 + d) n)

theorem F_one_le_two_pow (n : Nat) : F 1 n ≤ 2 ^ n := by
  rw [F_symm 1 n]
  unfold F
  have hle : sumList (fun g => if validGridCols g then 1 else 0) (allGrids n 1) ≤
      sumList (fun _ => 1) (allGrids n 1) := by
    apply sumList_le; intro g _; split <;> omega
  have hlen : (allGrids n 1).length = 2 ^ n := by
    have h1 : allGrids n 1 = (allBitLists n).map (fun c => [c]) := by
      simp only [allGrids, List.map_singleton]
      induction (allBitLists n) with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, ih]
    rw [h1, List.length_map, allBitLists_card]
  rw [sumList_const, hlen, Nat.mul_one] at hle
  exact hle

/-- Bonus Fekete submultiplicativity in Pure Lean 4: `F(m1 + m2, n) ≤ F(m1, n) * F(m2, n)`. -/
theorem F_submul_left (m1 m2 n : Nat) : F (m1 + m2) n ≤ F m1 n * F m2 n := by
  -- Split each column of length m1+m2 into take m1 and drop m1!
  let splitGrid : List (List Bool) → List (List Bool) × List (List Bool) :=
    fun g => (g.map (List.take m1), g.map (List.drop m1))
  let joinGrid : List (List Bool) × List (List Bool) → List (List Bool) :=
    fun p => List.zipWith (· ++ ·) p.1 p.2
  have hsplit_valid : ∀ g ∈ allGrids (m1 + m2) n, validGridCols g = true →
      validGridCols (splitGrid g).1 = true ∧ validGridCols (splitGrid g).2 = true := by
    intro g hg hv
    have ⟨_, hcols⟩ := allGrids_spec (m1 + m2) n g hg
    have haux : ∀ l : List (List Bool), (∀ col ∈ l, col.length = m1 + m2) →
        validGridCols l = true →
        validGridCols (splitGrid l).1 = true ∧ validGridCols (splitGrid l).2 = true := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨rfl, rfl⟩
      | cons c1 rest ih =>
        intro hl hv'
        have hc1 : c1.length = m1 + m2 := hl c1 (List.mem_cons_self ..)
        have htake1 : (c1.take m1).length = m1 := by simp [hc1]
        have hrecomb1 : c1.take m1 ++ c1.drop m1 = c1 := List.take_append_drop m1 c1
        cases rest with
        | nil =>
          simp only [validGridCols] at hv'
          rw [← hrecomb1] at hv'
          have ⟨h1, h2⟩ := validOpenCol_append_right hv'
          exact ⟨h1, h2⟩
        | cons c2 r2 =>
          have hc2 : c2.length = m1 + m2 := hl c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have htake2 : (c2.take m1).length = m1 := by simp [hc2]
          have hrecomb2 : c2.take m1 ++ c2.drop m1 = c2 := List.take_append_drop m1 c2
          simp only [validGridCols, Bool.and_eq_true] at hv'
          have hvo := hv'.1.1
          rw [← hrecomb1] at hvo
          have ⟨hv1, hv2⟩ := validOpenCol_append_right hvo
          have hcp := hv'.1.2
          rw [← hrecomb1, ← hrecomb2, compatCol_append (htake1.trans htake2.symm), Bool.and_eq_true] at hcp
          have ⟨hr1, hr2⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hv'.2
          simp only [splitGrid, List.map_cons, validGridCols, Bool.and_eq_true]
          exact ⟨⟨⟨hv1, hcp.1⟩, hr1⟩, ⟨⟨hv2, hcp.2⟩, hr2⟩⟩
    exact haux g hcols hv
  -- Use bijection allGrids (m1+m2) n <-> allGrids m1 n × allGrids m2 n
  let prodGrids : List (List (List Bool) × List (List Bool)) :=
    (allGrids m1 n).flatMap (fun g1 => (allGrids m2 n).map (fun g2 => (g1, g2)))
  have hprod_sum : sumList (fun p => (if validGridCols p.1 then 1 else 0) * (if validGridCols p.2 then 1 else 0)) prodGrids =
      F m1 n * F m2 n := by
    unfold prodGrids F
    have hflat : ∀ (l1 : List (List (List Bool))) (l2 : List (List (List Bool))) (f1 f2 : List (List Bool) → Nat),
        sumList (fun p => f1 p.1 * f2 p.2) (l1.flatMap (fun a => l2.map (fun b => (a, b)))) =
        sumList f1 l1 * sumList f2 l2 := by
      intro l1 l2 f1 f2
      induction l1 with
      | nil => simp [sumList]
      | cons a as iha =>
        simp only [List.flatMap_cons, sumList_append, sumList_map, sumList, Nat.add_mul]
        rw [sumList_mul_left, iha]
    exact hflat (allGrids m1 n) (allGrids m2 n)
      (fun g => if validGridCols g then 1 else 0) (fun g => if validGridCols g then 1 else 0)
  have hsplit_mem : ∀ g ∈ allGrids (m1 + m2) n, splitGrid g ∈ prodGrids := by
    intro g hg
    have ⟨hlen, hcols⟩ := allGrids_spec (m1 + m2) n g hg
    simp only [prodGrids, List.mem_flatMap, List.mem_map]
    refine ⟨g.map (List.take m1), ?_, g.map (List.drop m1), ?_, rfl⟩
    · apply mem_allGrids_of_spec
      · simp [hlen]
      · intro c hc; rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
        simp [hcols c0 hc0]
    · apply mem_allGrids_of_spec
      · simp [hlen]
      · intro c hc; rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
        simp [hcols c0 hc0]
  have hjoin_mem : ∀ p ∈ prodGrids, joinGrid p ∈ allGrids (m1 + m2) n := by
    intro p hp
    simp only [prodGrids, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨g1, hg1, g2, hg2, rfl⟩
    have ⟨hl1, hc1⟩ := allGrids_spec m1 n g1 hg1
    have ⟨hl2, hc2⟩ := allGrids_spec m2 n g2 hg2
    apply mem_allGrids_of_spec
    · simp [joinGrid, hl1, hl2]
    · intro c hc
      have hzip : ∀ (a b : List (List Bool)),
          (∀ x ∈ a, x.length = m1) → (∀ y ∈ b, y.length = m2) →
          ∀ z ∈ List.zipWith (· ++ ·) a b, z.length = m1 + m2 := by
        intro a
        induction a with
        | nil => intro b _ _ z hz; cases b <;> simp at hz
        | cons x xs iha =>
          intro b ha hb z hz
          cases b with
          | nil => simp at hz
          | cons y ys =>
            simp only [List.zipWith_cons_cons] at hz
            cases hz with
            | head => simp [ha x (List.mem_cons_self ..), hb y (List.mem_cons_self ..)]
            | tail _ htail =>
              exact iha ys (fun u hu => ha u (List.mem_cons_of_mem _ hu))
                (fun v hv => hb v (List.mem_cons_of_mem _ hv)) z htail
      exact hzip g1 g2 hc1 hc2 c hc
  have hleft_inv : ∀ g ∈ allGrids (m1 + m2) n, joinGrid (splitGrid g) = g := by
    intro g _
    have haux : ∀ l : List (List Bool), joinGrid (splitGrid l) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons c rest ihr =>
        simp only [splitGrid, joinGrid, List.map_cons, List.zipWith_cons_cons, List.take_append_drop]
        exact congrArg (c :: ·) ihr
    exact haux g
  have hright_inv : ∀ p ∈ prodGrids, splitGrid (joinGrid p) = p := by
    intro p hp
    simp only [prodGrids, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨g1, hg1, g2, hg2, rfl⟩
    have ⟨hl1, hc1⟩ := allGrids_spec m1 n g1 hg1
    have ⟨hl2, hc2⟩ := allGrids_spec m2 n g2 hg2
    clear hg1 hg2
    have haux : ∀ (a b : List (List Bool)), a.length = b.length →
        (∀ c ∈ a, c.length = m1) →
        ((List.zipWith (· ++ ·) a b).map (List.take m1) = a ∧
         (List.zipWith (· ++ ·) a b).map (List.drop m1) = b) := by
      intro a
      induction a with
      | nil =>
        intro b hlen _; cases b with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => simp at hlen
      | cons x xs iha =>
        intro b hlen ha
        cases b with
        | nil => simp at hlen
        | cons y ys =>
          have hx : x.length = m1 := ha x (List.mem_cons_self ..)
          have h1 : (x ++ y).take m1 = x := by rw [← hx, List.take_left]
          have h2 : (x ++ y).drop m1 = y := by rw [← hx, List.drop_left]
          have ⟨r1, r2⟩ := iha ys (by simp at hlen; omega) (fun c hc => ha c (List.mem_cons_of_mem _ hc))
          simp [List.zipWith_cons_cons, h1, h2, r1, r2]
    have ⟨h1, h2⟩ := haux g1 g2 (hl1.trans hl2.symm) hc1
    exact Prod.ext h1 h2
  have hprod_nodup : prodGrids.Nodup := by
    have hhelper : ∀ {α β : Type} (l1 : List α) (l2 : List β),
        l1.Nodup → l2.Nodup → (l1.flatMap (fun a => l2.map (fun b => (a, b)))).Nodup := by
      intro α β l1 l2 h1 h2
      induction l1 with
      | nil => simp
      | cons a as ih =>
        have ⟨ha_not, has⟩ := List.nodup_cons.mp h1
        simp only [List.flatMap_cons]
        refine nodup_append_of (nodup_map_on h2 (fun _ _ _ _ h => Prod.mk.inj h |>.2)) (ih has) ?_
        intro x hx y hy heq
        rcases List.mem_map.mp hx with ⟨b1, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨a2, ha2, hy2⟩
        rcases List.mem_map.mp hy2 with ⟨b2, _, rfl⟩
        exact ha_not ((Prod.mk.inj heq).1 ▸ ha2)
    exact hhelper _ _ (allGrids_nodup m1 n) (allGrids_nodup m2 n)
  rw [← hprod_sum]
  rw [← sumList_bij (allGrids (m1 + m2) n) prodGrids splitGrid joinGrid
      (allGrids_nodup (m1 + m2) n) hprod_nodup hsplit_mem hjoin_mem hleft_inv hright_inv]
  unfold F
  apply sumList_le
  intro g hg
  cases hv : validGridCols g
  · simp
  · have ⟨h1, h2⟩ := hsplit_valid g hg hv
    simp [h1, h2]

/-! ### 7. Transfer Matrices `T_open` and `T_per`, and Exact Combinatorial Identities (`L1`, `L2`) -/

def openStates (m : Nat) : List (List Bool) :=
  (allBitLists m).filter validOpenCol

def cyclicStates (m : Nat) : List (List Bool) :=
  (allBitLists m).filter validCyclicCol

theorem openStates_nodup (m : Nat) : (openStates m).Nodup :=
  (allBitLists_nodup m).filter _

theorem cyclicStates_nodup (m : Nat) : (cyclicStates m).Nodup :=
  (allBitLists_nodup m).filter _

theorem mem_openStates_iff (m : Nat) (c : List Bool) :
    c ∈ openStates m ↔ c.length = m ∧ validOpenCol c = true := by
  simp only [openStates, List.mem_filter]
  constructor
  · rintro ⟨hm, hv⟩; exact ⟨allBitLists_length_eq m c hm, hv⟩
  · rintro ⟨hl, hv⟩; exact ⟨mem_allBitLists_of_length m c hl, hv⟩

theorem mem_cyclicStates_iff (m : Nat) (c : List Bool) :
    c ∈ cyclicStates m ↔ c.length = m ∧ validCyclicCol c = true := by
  simp only [cyclicStates, List.mem_filter]
  constructor
  · rintro ⟨hm, hv⟩; exact ⟨allBitLists_length_eq m c hm, hv⟩
  · rintro ⟨hl, hv⟩; exact ⟨mem_allBitLists_of_length m c hl, hv⟩

def T_compat (c1 c2 : List Bool) : Nat :=
  if compatCol c1 c2 then 1 else 0

theorem T_compat_symm (c1 c2 : List Bool) : T_compat c1 c2 = T_compat c2 c1 := by
  simp [T_compat, compatCol_symm]

-- General path-counting lemma for any column predicate `P` (covers BOTH `openStates` and `cyclicStates`!)
def validWalk (P : List Bool → Bool) : List (List Bool) → Bool
  | [] => true
  | [c] => P c
  | c1 :: c2 :: rest => P c1 && compatCol c1 c2 && validWalk P (c2 :: rest)

theorem sumList_filter_indicator {α : Type} (l : List α) (P : α → Bool) (f : α → Nat) :
    sumList (fun x => if P x then f x else 0) l = sumList f (l.filter P) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hP : P x
    · simp [sumList, List.filter_cons, hP, ih]
    · simp [sumList, List.filter_cons, hP, ih]

theorem walk_count_start_end (m : Nat) (P : List Bool → Bool) :
    ∀ (t : Nat) (c0 : List Bool), c0 ∈ (allBitLists m).filter P →
      ∀ (cEnd : List Bool), cEnd ∈ (allBitLists m).filter P →
      matPowL ((allBitLists m).filter P) T_compat t c0 cEnd =
        sumList (fun rest =>
          if validWalk P (c0 :: rest) && ((c0 :: rest).getLastD [] == cEnd) then 1 else 0)
          (allGrids m t) := by
  let S := (allBitLists m).filter P
  have hSnd : S.Nodup := (allBitLists_nodup m).filter P
  intro t
  induction t with
  | zero =>
    intro c0 hc0 cEnd hcEnd
    have hP0 : P c0 = true := (List.mem_filter.mp hc0).2
    simp only [matPowL, matId, allGrids, sumList, validWalk, hP0, List.getLastD, Bool.true_and, Nat.add_zero]
    by_cases h : c0 = cEnd
    · subst h; simp
    · have hbf : (c0 == cEnd) = false := beq_false_of_ne h
      simp [h, hbf]
  | succ t ih =>
    intro c0 hc0 cEnd hcEnd
    have hP0 : P c0 = true := (List.mem_filter.mp hc0).2
    -- LHS = ∑_{c1 ∈ S} T_compat c0 c1 * matPowL S T_compat t c1 cEnd
    -- RHS = sum over (c1 :: rest) in allGrids m (t+1)
    have hrhs_split :
        sumList (fun g => if validWalk P (c0 :: g) && ((c0 :: g).getLastD [] == cEnd) then 1 else 0)
          (allGrids m (t + 1)) =
        sumList (fun c1 => sumList (fun rest =>
          if (P c0 && compatCol c0 c1 && validWalk P (c1 :: rest)) && ((c1 :: rest).getLastD [] == cEnd)
          then 1 else 0) (allGrids m t)) (allBitLists m) := by
      simp only [allGrids]
      have hflat : ∀ (l1 : List (List Bool)) (f : List (List Bool) → Nat),
          sumList f (l1.flatMap (fun c1 => (allGrids m t).map (c1 :: ·))) =
          sumList (fun c1 => sumList (fun rest => f (c1 :: rest)) (allGrids m t)) l1 := by
        intro l1 f
        induction l1 with
        | nil => rfl
        | cons x xs ihl =>
          simp only [List.flatMap_cons, sumList_append, sumList_map, sumList, ihl]
      rw [hflat]
      apply sumList_congr; intro c1 _
      apply sumList_congr; intro rest _
      simp only [validWalk, List.getLastD, List.getLast?_cons_cons, List.getLast_cons_cons]
    rw [hrhs_split]
    -- Factor out P c1 from validWalk P (c1 :: rest)
    have hvalid_P : ∀ c1 rest, validWalk P (c1 :: rest) = true → P c1 = true := by
      intro c1 rest hv
      cases rest with
      | nil => exact hv
      | cons c2 r2 =>
        simp only [validWalk, Bool.and_eq_true] at hv
        exact hv.1.1
    have hfilter :
        sumList (fun c1 => sumList (fun rest =>
          if (P c0 && compatCol c0 c1 && validWalk P (c1 :: rest)) && ((c1 :: rest).getLastD [] == cEnd)
          then 1 else 0) (allGrids m t)) (allBitLists m) =
        sumList (fun c1 => if P c1 then
          T_compat c0 c1 * sumList (fun rest =>
            if validWalk P (c1 :: rest) && ((c1 :: rest).getLastD [] == cEnd) then 1 else 0) (allGrids m t)
          else 0) (allBitLists m) := by
      apply sumList_congr; intro c1 _
      cases hP1 : P c1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro rest _
          cases hvw : validWalk P (c1 :: rest)
          · simp
          · have := hvalid_P c1 rest hvw; rw [hP1] at this; cases this
      · simp only [↓reduceIte, hP0, Bool.true_and, T_compat]
        cases hcp : compatCol c0 c1
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          exact sumList_zero _
        · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
    rw [hfilter, sumList_filter_indicator]
    change sumList (fun c1 => T_compat c0 c1 * matPowL S T_compat t c1 cEnd) S = _
    apply sumList_congr
    intro c1 hc1
    rw [ih c1 hc1 cEnd hcEnd]

theorem walk_count_total (m : Nat) (P : List Bool → Bool) (t : Nat) :
    sumList (fun g => if validWalk P g then 1 else 0) (allGrids m (t + 1)) =
    quadOnesL ((allBitLists m).filter P) (matPowL ((allBitLists m).filter P) T_compat t) := by
  let S := (allBitLists m).filter P
  have hSnd : S.Nodup := (allBitLists_nodup m).filter P
  -- Rewrite RHS using walk_count_start_end and swap sums
  unfold quadOnesL
  have hinner : ∀ c0 ∈ S,
      sumList (fun cEnd => matPowL S T_compat t c0 cEnd) S =
      sumList (fun rest => if validWalk P (c0 :: rest) then 1 else 0) (allGrids m t) := by
    intro c0 hc0
    have h1 : sumList (fun cEnd => matPowL S T_compat t c0 cEnd) S =
        sumList (fun cEnd => sumList (fun rest =>
          if validWalk P (c0 :: rest) && ((c0 :: rest).getLastD [] == cEnd) then 1 else 0)
          (allGrids m t)) S := by
      apply sumList_congr; intro cEnd hcEnd
      exact walk_count_start_end m P t c0 hc0 cEnd hcEnd
    rw [h1, sumList_comm]
    apply sumList_congr; intro rest hrest
    cases hvw : validWalk P (c0 :: rest)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumList_zero _
    · simp only [Bool.true_and, ↓reduceIte]
      -- The last column of (c0 :: rest) is in S!
      have hlast_mem : (c0 :: rest).getLastD [] ∈ S := by
        have hc0_len : c0.length = m := allBitLists_length_eq m c0 (List.mem_filter.mp hc0).1
        have hrest_len : ∀ c ∈ rest, c.length = m := (allGrids_spec m t rest hrest).2
        have hlast_all : ∀ (a : List Bool) (bs : List (List Bool)),
            a.length = m → (∀ c ∈ bs, c.length = m) → validWalk P (a :: bs) = true →
            (a :: bs).getLastD [] ∈ S := by
          intro a bs
          induction bs generalizing a with
          | nil =>
            intro ha _ hvw'
            simp only [List.getLastD, validWalk] at hvw' ⊢
            exact List.mem_filter.mpr ⟨mem_allBitLists_of_length m a ha, hvw'⟩
          | cons b bs' ihb =>
            intro _ hbs hvw'
            simp only [validWalk, Bool.and_eq_true] at hvw'
            exact ihb b (hbs b (List.mem_cons_self ..)) (fun c hc => hbs c (List.mem_cons_of_mem _ hc)) hvw'.2
        exact hlast_all c0 rest hc0_len hrest_len hvw
      -- Sum over Nodup list S of delta indicator (x == cEnd) * f cEnd equals f x!
      have hdelta : ∀ (l : List (List Bool)) (x : List Bool) (f : List Bool → Nat),
          l.Nodup → x ∈ l → sumList (fun cEnd => if (x == cEnd) = true then f cEnd else 0) l = f x := by
        intro l x f hnd hmem
        induction l with
        | nil => cases hmem
        | cons a as iha =>
          have ⟨ha_not, has⟩ := List.nodup_cons.mp hnd
          simp only [sumList]
          by_cases hax : x = a
          · subst hax
            have hbeq : (x == x) = true := beq_self_eq_true x
            rw [if_pos hbeq]
            have hz : sumList (fun cEnd => if (x == cEnd) = true then f cEnd else 0) as = 0 := by
              rw [sumList_congr (g := fun _ => 0)]
              · exact sumList_zero _
              · intro y hy
                have hne : x ≠ y := fun h => ha_not (h ▸ hy)
                simp [beq_false_of_ne hne]
            rw [hz, Nat.add_zero]
          · have hbeq : (x == a) = false := beq_false_of_ne hax
            have hxas : x ∈ as := by
              cases hmem with
              | head => exact absurd rfl hax
              | tail _ h => exact h
            rw [if_neg (by rw [hbeq]; decide), Nat.zero_add]
            exact iha has hxas
      exact hdelta S ((c0 :: rest).getLastD []) (fun _ => 1) hSnd hlast_mem
  rw [sumList_congr hinner]
  -- Now match LHS = sum over allGrids m (t+1)
  have hvalid_P : ∀ c0 rest, validWalk P (c0 :: rest) = true → P c0 = true := by
    intro c0 rest hv
    cases rest with
    | nil => exact hv
    | cons _ _ => simp only [validWalk, Bool.and_eq_true] at hv; exact hv.1.1
  have hflat : ∀ (l1 : List (List Bool)) (f : List (List Bool) → Nat),
      sumList f (l1.flatMap (fun c0 => (allGrids m t).map (c0 :: ·))) =
      sumList (fun c0 => sumList (fun rest => f (c0 :: rest)) (allGrids m t)) l1 := by
    intro l1 f
    induction l1 with
    | nil => rfl
    | cons x xs ihl =>
      simp only [List.flatMap_cons, sumList_append, sumList_map, sumList, ihl]
  simp only [allGrids]
  rw [hflat]
  rw [← sumList_filter_indicator]
  apply sumList_congr; intro c0 _
  cases hP0 : P c0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sumList_congr (g := fun _ => 0)]
    · exact sumList_zero _
    · intro rest _
      cases hvw : validWalk P (c0 :: rest)
      · rfl
      · have := hvalid_P c0 rest hvw; rw [hP0] at this; cases this
  · simp

theorem validWalk_open_eq : ∀ g, validWalk validOpenCol g = validGridCols g
  | [] => rfl
  | [_] => rfl
  | c1 :: c2 :: rest => by
    simp only [validWalk, validGridCols, validWalk_open_eq (c2 :: rest)]

theorem validWalk_cyclic_eq : ∀ g, validWalk validCyclicCol g = validCylCols g
  | [] => rfl
  | [_] => rfl
  | c1 :: c2 :: rest => by
    simp only [validWalk, validCylCols, validWalk_cyclic_eq (c2 :: rest)]

/-- `L1(a)`: Transfer-matrix identity for open rectangular grids `F(m, t+1) = 1^T (T_m^open)^t 1`. -/
theorem F_eq_open_transfer (m t : Nat) :
    F m (t + 1) = quadOnesL (openStates m) (matPowL (openStates m) T_compat t) := by
  unfold F openStates
  rw [← walk_count_total m validOpenCol t]
  apply sumList_congr; intro g _
  rw [validWalk_open_eq]

/-- `L2(b)` part 1: Transfer-matrix identity for cylindrical grids `Zcyl(m, t+1) = 1^T (T_m^per)^t 1`. -/
theorem Zcyl_eq_per_transfer (m t : Nat) :
    Zcyl m (t + 1) = quadOnesL (cyclicStates m) (matPowL (cyclicStates m) T_compat t) := by
  unfold Zcyl cyclicStates
  rw [← walk_count_total m validCyclicCol t]
  apply sumList_congr; intro g _
  rw [validWalk_cyclic_eq]

/-- `L2(b)` part 2: Trace duality `Zcyl(m, n) = Tr((T_n^open)^m)` for `m ≥ 2`. -/
theorem Zcyl_eq_open_trace (m n : Nat) (hm : m ≥ 2) :
    Zcyl m n = traceL (openStates n) (matPowL (openStates n) T_compat m) := by
  -- Use transposeGrid m n : allGrids m n <-> allGrids n m
  -- Under transpose, validCylCols g (m rows periodic, n cols open) becomes:
  -- validGridCols gT ∧ compatCol (gT.head) (gT.last)!
  cases m with
  | zero => omega
  | succ m' =>
    -- m = m' + 1 ≥ 2
    have hbij := sumList_bij (allGrids (m' + 1) n) (allGrids n (m' + 1))
      (transposeGrid (m' + 1) n) (transposeGrid n (m' + 1))
      (allGrids_nodup (m' + 1) n) (allGrids_nodup n (m' + 1))
      (fun _ _ => transposeGrid_mem)
      (fun _ _ => transposeGrid_mem)
      (fun g hg => transposeGrid_invol hg)
      (fun g hg => transposeGrid_invol hg)
      (fun gT => if validGridCols gT && compatCol (gT.headD []) (gT.getLastD []) then 1 else 0)
    have hpred : ∀ g ∈ allGrids (m' + 1) n,
        validCylCols g = (validGridCols (transposeGrid (m' + 1) n g) &&
          compatCol ((transposeGrid (m' + 1) n g).headD []) ((transposeGrid (m' + 1) n g).getLastD [])) := by
      intro g hg
      have ⟨hlen, hcols⟩ := allGrids_spec (m' + 1) n g hg
      have ⟨hlenT, hcolsT⟩ := allGrids_spec n (m' + 1) (transposeGrid (m' + 1) n g) transposeGrid_mem
      apply Bool.eq_iff_iff.mpr
      rw [validCylCols_iff_cells hm g hcols, Bool.and_eq_true,
          validGridCols_iff_cells (transposeGrid (m' + 1) n g) hcolsT, hlen, hlenT]
      -- Express headD and getLastD of transposeGrid
      have hhead_len : ((transposeGrid (m' + 1) n g).headD []).length = n := by
        cases hT : transposeGrid (m' + 1) n g with
        | nil => rw [hT] at hlenT; simp at hlenT
        | cons a as => exact hcolsT a (by rw [hT]; exact List.mem_cons_self ..)
      have hlast_len : ((transposeGrid (m' + 1) n g).getLastD []).length = n := by
        have hpos : 0 < (transposeGrid (m' + 1) n g).length := by rw [hlenT]; omega
        have hmem : (transposeGrid (m' + 1) n g).getLastD [] ∈ transposeGrid (m' + 1) n g := by
          have : ∀ {α : Type} (l : List α) (d : α), 0 < l.length → l.getLastD d ∈ l := by
            intro α l d hl
            induction l with
            | nil => simp at hl
            | cons x xs ihx =>
              cases xs with
              | nil => exact List.mem_cons_self ..
              | cons y ys =>
                have : (x :: y :: ys).getLastD d = (y :: ys).getLastD d := by simp [List.getLastD]
                rw [this]; exact List.mem_cons_of_mem _ (ihx (by simp))
          exact this _ [] hpos
        exact hcolsT _ hmem
      have hhead_bit : ∀ c, c < n → getBit ((transposeGrid (m' + 1) n g).headD []) c = getCell g 0 c := by
        intro c hc
        have : (transposeGrid (m' + 1) n g).headD [] = (transposeGrid (m' + 1) n g).getD 0 [] := by
          cases hT : transposeGrid (m' + 1) n g with
          | nil => rw [hT] at hlenT; simp at hlenT
          | cons a as => rfl
        rw [this]
        exact getCell_transpose g (by omega) hc
      have hlast_bit : ∀ c, c < n → getBit ((transposeGrid (m' + 1) n g).getLastD []) c = getCell g m' c := by
        intro c hc
        have hgl : (transposeGrid (m' + 1) n g).getLastD [] =
            (transposeGrid (m' + 1) n g).getD m' [] := by
          have haux : ∀ {α : Type} (l : List α) (d : α) (k : Nat), l.length = k + 1 → l.getLastD d = l.getD k d := by
            intro α l d
            induction l with
            | nil => intro k hk; simp at hk
            | cons x xs ihx =>
              intro k hk
              cases xs with
              | nil =>
                simp at hk; subst hk; rfl
              | cons y ys =>
                cases k with
                | zero => simp at hk
                | succ k' =>
                  have hl' : (x :: y :: ys).getLastD d = (y :: ys).getLastD d := by simp [List.getLastD]
                  have hk' : (y :: ys).length = k' + 1 := by
                    simp only [List.length_cons] at hk ⊢; omega
                  rw [hl', ihx k' hk']
                  rfl
          exact haux _ [] m' hlenT
        rw [hgl]
        exact getCell_transpose g (by omega) hc
      rw [compatCol_iff_getBit (hhead_len.trans hlast_len.symm), hhead_len]
      have hsub : m' + 1 - 1 = m' := by omega
      rw [hsub]
      constructor
      · rintro ⟨hv, hw, hh⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro r hr c hc
          rw [getCell_transpose g hr (by omega), getCell_transpose g hr hc]
          exact hh c hc r hr
        · intro r hr c hc
          rw [getCell_transpose g (by omega) hc, getCell_transpose g hr hc]
          exact hv c hc r hr
        · intro c hc
          rw [hhead_bit c hc, hlast_bit c hc]
          exact hw c hc
      · rintro ⟨⟨hv, hh⟩, hw⟩
        refine ⟨?_, ?_, ?_⟩
        · intro c hc r hr
          have := hh r hr c hc
          rwa [getCell_transpose g (by omega) hc, getCell_transpose g hr hc] at this
        · intro c hc
          have := hw c hc
          rwa [hhead_bit c hc, hlast_bit c hc] at this
        · intro c hc r hr
          have := hv r hr c hc
          rwa [getCell_transpose g hr (by omega), getCell_transpose g hr hc] at this
    -- Now compute traceL (openStates n) (matPowL (openStates n) T_compat (m'+1))
    -- Note: (T^{m'+1})_{c0, c0} = ∑_{cEnd ∈ S} (T^{m'})_{c0, cEnd} * T(cEnd, c0)
    --       = ∑_{cEnd ∈ S} (walks of length m' from c0 to cEnd) * T(c0, cEnd)
    --       = ∑_{rest ∈ allGrids n m'} [validGridCols (c0 :: rest) ∧ compatCol c0 (c0 :: rest).last]
    have htrace : traceL (openStates n) (matPowL (openStates n) T_compat (m' + 1)) =
        sumList (fun gT => if validGridCols gT && compatCol (gT.headD []) (gT.getLastD []) then 1 else 0)
          (allGrids n (m' + 1)) := by
      let S := openStates n
      have hSnd : S.Nodup := openStates_nodup n
      have hpow_split : ∀ c0 ∈ S,
          matPowL S T_compat (m' + 1) c0 c0 =
          sumList (fun rest =>
            if validWalk validOpenCol (c0 :: rest) && compatCol c0 ((c0 :: rest).getLastD [])
            then 1 else 0) (allGrids n m') := by
        intro c0 hc0
        have hstep : matPowL S T_compat (m' + 1) c0 c0 =
            matMulL S (matPowL S T_compat m') T_compat c0 c0 := by
          rw [matPowL_add hSnd T_compat m' 1 hc0]
          apply sumList_congr; intro cEnd hcEnd
          congr 1
          exact matMulL_id_right hSnd T_compat cEnd hc0
        rw [hstep]
        change sumList (fun cEnd => matPowL S T_compat m' c0 cEnd * T_compat cEnd c0) S = _
        have h1 : sumList (fun cEnd => matPowL S T_compat m' c0 cEnd * T_compat cEnd c0) S =
            sumList (fun cEnd => sumList (fun rest =>
              (if validWalk validOpenCol (c0 :: rest) && ((c0 :: rest).getLastD [] == cEnd) then 1 else 0) *
              T_compat c0 cEnd) (allGrids n m')) S := by
          apply sumList_congr; intro cEnd hcEnd
          have hwc := walk_count_start_end n validOpenCol m' c0 hc0 cEnd hcEnd
          change matPowL S T_compat m' c0 cEnd = _ at hwc
          rw [hwc, T_compat_symm cEnd c0, sumList_mul_right]
        rw [h1, sumList_comm]
        apply sumList_congr; intro rest hrest
        cases hvw : validWalk validOpenCol (c0 :: rest)
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          exact sumList_zero _
        · simp only [Bool.true_and]
          have hlast_mem : (c0 :: rest).getLastD [] ∈ S := by
            have hc0_len : c0.length = n := (mem_openStates_iff n c0).mp hc0 |>.1
            have hrest_len : ∀ c ∈ rest, c.length = n := (allGrids_spec n m' rest hrest).2
            have haux : ∀ (a : List Bool) (bs : List (List Bool)),
                a.length = n → (∀ c ∈ bs, c.length = n) → validWalk validOpenCol (a :: bs) = true →
                (a :: bs).getLastD [] ∈ S := by
              intro a bs
              induction bs generalizing a with
              | nil =>
                intro ha _ hv'
                exact (mem_openStates_iff n a).mpr ⟨ha, hv'⟩
              | cons b bs' ihb =>
                intro _ hbs hv'
                simp only [validWalk, Bool.and_eq_true] at hv'
                exact ihb b (hbs b (List.mem_cons_self ..)) (fun c hc => hbs c (List.mem_cons_of_mem _ hc)) hv'.2
            exact haux c0 rest hc0_len hrest_len hvw
          have hdelta : ∀ (l : List (List Bool)) (x : List Bool) (f : List Bool → Nat),
              l.Nodup → x ∈ l →
              sumList (fun cEnd => (if (x == cEnd) = true then 1 else 0) * f cEnd) l = f x := by
            intro l x f hnd hmem
            induction l with
            | nil => cases hmem
            | cons a as iha =>
              have ⟨ha_not, has⟩ := List.nodup_cons.mp hnd
              simp only [sumList]
              by_cases hax : x = a
              · subst hax
                have hbeq : (x == x) = true := beq_self_eq_true x
                rw [if_pos hbeq, Nat.one_mul]
                have hz : sumList (fun cEnd => (if (x == cEnd) = true then 1 else 0) * f cEnd) as = 0 := by
                  rw [sumList_congr (g := fun _ => 0)]
                  · exact sumList_zero _
                  · intro y hy
                    have hne : x ≠ y := fun h => ha_not (h ▸ hy)
                    simp [beq_false_of_ne hne]
                rw [hz, Nat.add_zero]
              · have hbeq : (x == a) = false := beq_false_of_ne hax
                have hxas : x ∈ as := by
                  cases hmem with
                  | head => exact absurd rfl hax
                  | tail _ h => exact h
                rw [if_neg (by rw [hbeq]; decide), Nat.zero_mul, Nat.zero_add]
                exact iha has hxas
          exact hdelta S ((c0 :: rest).getLastD []) (T_compat c0) hSnd hlast_mem
      unfold traceL
      rw [sumList_congr hpow_split]
      -- Expand allGrids n (m'+1) on RHS
      have hflat : ∀ (l1 : List (List Bool)) (f : List (List Bool) → Nat),
          sumList f (l1.flatMap (fun c0 => (allGrids n m').map (c0 :: ·))) =
          sumList (fun c0 => sumList (fun rest => f (c0 :: rest)) (allGrids n m')) l1 := by
        intro l1 f
        induction l1 with
        | nil => rfl
        | cons x xs ihl =>
          simp only [List.flatMap_cons, sumList_append, sumList_map, sumList, ihl]
      simp only [allGrids]
      rw [hflat]
      symm
      change sumList (fun c0 => sumList (fun rest =>
        if (validGridCols (c0 :: rest) && compatCol ((c0 :: rest).headD []) ((c0 :: rest).getLastD [])) = true then 1 else 0)
        (allGrids n m')) (allBitLists n) =
        sumList (fun x => sumList (fun rest =>
          if (validWalk validOpenCol (x :: rest) && compatCol x ((x :: rest).getLastD [])) = true then 1 else 0)
          (allGrids n m')) ((allBitLists n).filter validOpenCol)
      rw [← sumList_filter_indicator]
      apply sumList_congr; intro c0 _
      cases hP0 : validOpenCol c0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro rest _
          have hfalse : validGridCols (c0 :: rest) = false := by
            cases rest with
            | nil => exact hP0
            | cons _ _ => simp [validGridCols, hP0]
          simp [hfalse]
      · simp only [↓reduceIte]
        apply sumList_congr; intro rest _
        rw [validWalk_open_eq]
        rfl
    rw [htrace]
    unfold Zcyl
    rw [← hbij]
    apply sumList_congr
    intro g hg
    rw [hpred g hg]

/-! ### 8. Positivity & Symmetry Invariance of Transfer Matrices (`Z_2` and `D_m`) -/

theorem zero_col_mem_openStates (m : Nat) : List.replicate m false ∈ openStates m :=
  (mem_openStates_iff m _).mpr ⟨List.length_replicate .., validOpenCol_replicate_false m⟩

theorem zero_col_mem_cyclicStates (m : Nat) : List.replicate m false ∈ cyclicStates m :=
  (mem_cyclicStates_iff m _).mpr ⟨List.length_replicate .., validCyclicCol_replicate_false m⟩

theorem F_pos (m n : Nat) : 1 ≤ F m n := by
  unfold F
  let z := List.replicate n (List.replicate m false)
  have hz_mem : z ∈ allGrids m n :=
    mem_allGrids_of_spec m n z (List.length_replicate ..) (fun c hc => by
      have heq := List.eq_of_mem_replicate hc
      rw [heq]; exact List.length_replicate ..)
  have hz_val : ∀ k, validGridCols (List.replicate k (List.replicate m false)) = true := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ihk =>
      cases k' with
      | zero => exact validOpenCol_replicate_false m
      | succ k'' =>
        simp only [List.replicate, validGridCols, validOpenCol_replicate_false, Bool.true_and]
        have hc : compatCol (List.replicate m false) (List.replicate m false) = true := by
          have := compatCol_false_right (List.replicate m false)
          rwa [List.length_replicate] at this
        rw [hc, Bool.true_and]
        exact ihk
  have hle := sumList_le_of_mem (fun g => if validGridCols g then 1 else 0) hz_mem
  have hzv : validGridCols z = true := hz_val n
  simp only [hzv, ↓reduceIte] at hle
  exact hle

/-- Cyclic rotation by 1 position (moves head to end). -/
def rot1 : List Bool → List Bool
  | [] => []
  | b :: rest => rest ++ [b]

/-- Inverse cyclic rotation (moves last to head). -/
def rot1Inv (c : List Bool) : List Bool :=
  (rot1 c.reverse).reverse

theorem rot1_length (c : List Bool) : (rot1 c).length = c.length := by
  cases c with
  | nil => rfl
  | cons b r => simp [rot1]

theorem rot1Inv_length (c : List Bool) : (rot1Inv c).length = c.length := by
  simp [rot1Inv, rot1_length]

theorem rot1_rot1Inv (c : List Bool) : rot1 (rot1Inv c) = c := by
  -- Prove on reversed list: rot1 (rev (rot1 (rev c))) = c
  have haux : ∀ l : List Bool, (rot1 (rot1 l).reverse).reverse = l := by
    intro l
    cases l with
    | nil => rfl
    | cons b r =>
      simp [rot1, List.reverse_append, List.reverse_cons]
  have h1 := haux c.reverse
  simp only [List.reverse_reverse] at h1
  -- Wait: h1 says (rot1 (rot1 c.reverse).reverse).reverse = c.reverse
  have h2 := congrArg List.reverse h1
  simp only [List.reverse_reverse] at h2
  exact h2

theorem rot1Inv_rot1 (c : List Bool) : rot1Inv (rot1 c) = c := by
  cases c with
  | nil => rfl
  | cons b r =>
    simp [rot1, rot1Inv, List.reverse_append]

theorem compatCol_reverse {c1 c2 : List Bool} (hlen : c1.length = c2.length) :
    compatCol c1.reverse c2.reverse = compatCol c1 c2 := by
  induction c1 generalizing c2 with
  | nil =>
    cases c2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases c2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      simp only [List.reverse_cons]
      have hrl : as.reverse.length = bs.reverse.length := by simp; omega
      rw [compatCol_append hrl, ih (by omega)]
      cases a <;> cases b <;> simp [compatCol, Bool.and_comm]

theorem validOpenCol_reverse (c : List Bool) : validOpenCol c.reverse = validOpenCol c := by
  apply Bool.eq_iff_iff.mpr
  rw [validOpenCol_iff_getBit, validOpenCol_iff_getBit, List.length_reverse]
  have hrev_bit : ∀ (l : List Bool) (i : Nat), i < l.length →
      getBit l.reverse i = getBit l (l.length - 1 - i) := by
    intro l i hi
    simp only [getBit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hi),
      List.getElem?_eq_getElem (by omega : l.length - 1 - i < l.length),
      Option.getD_some, List.getElem_reverse]
  constructor
  · intro h i hi
    have hj : c.length - 2 - i + 1 < c.length := by omega
    have hstep := h (c.length - 2 - i) hj
    rw [hrev_bit c (c.length - 2 - i) (by omega),
        hrev_bit c (c.length - 2 - i + 1) (by omega)] at hstep
    have heq1 : c.length - 1 - (c.length - 2 - i) = i + 1 := by omega
    have heq2 : c.length - 1 - (c.length - 2 - i + 1) = i := by omega
    rw [heq1, heq2] at hstep
    rintro ⟨h1, h2⟩; exact hstep ⟨h2, h1⟩
  · intro h i hi
    rw [hrev_bit c i (by omega), hrev_bit c (i + 1) hi]
    have hj : (c.length - 1 - (i + 1)) + 1 < c.length := by omega
    have hstep := h (c.length - 1 - (i + 1)) hj
    have heq : c.length - 1 - (i + 1) + 1 = c.length - 1 - i := by omega
    rw [heq] at hstep
    rintro ⟨h1, h2⟩; exact hstep ⟨h2, h1⟩

theorem validCyclicCol_reverse {c : List Bool} (hm : c.length ≥ 2) :
    validCyclicCol c.reverse = validCyclicCol c := by
  have hm' : c.reverse.length ≥ 2 := by rw [List.length_reverse]; exact hm
  apply Bool.eq_iff_iff.mpr
  rw [validCyclicCol_iff_getBit hm', validCyclicCol_iff_getBit hm, List.length_reverse]
  have hrev_bit : ∀ (i : Nat), i < c.length →
      getBit c.reverse i = getBit c (c.length - 1 - i) := by
    intro i hi
    simp only [getBit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hi),
      List.getElem?_eq_getElem (by omega : c.length - 1 - i < c.length),
      Option.getD_some, List.getElem_reverse]
  have hopen : validOpenCol c.reverse = validOpenCol c := validOpenCol_reverse c
  have hopen_iff := Bool.eq_iff_iff.mp hopen
  rw [validOpenCol_iff_getBit, validOpenCol_iff_getBit, List.length_reverse] at hopen_iff
  rw [hopen_iff, hrev_bit 0 (by omega), hrev_bit (c.length - 1) (by omega)]
  have hz : c.length - 1 - 0 = c.length - 1 := by omega
  have h0 : c.length - 1 - (c.length - 1) = 0 := by omega
  rw [hz, h0]
  constructor
  · rintro ⟨ho, hc⟩; exact ⟨ho, fun ⟨h1, h2⟩ => hc ⟨h2, h1⟩⟩
  · rintro ⟨ho, hc⟩; exact ⟨ho, fun ⟨h1, h2⟩ => hc ⟨h2, h1⟩⟩

theorem compatCol_rot1 {c1 c2 : List Bool} (hlen : c1.length = c2.length) :
    compatCol (rot1 c1) (rot1 c2) = compatCol c1 c2 := by
  cases c1 with
  | nil =>
    cases c2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as =>
    cases c2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      simp only [rot1]
      rw [compatCol_append (by omega : as.length = bs.length)]
      cases a <;> cases b <;> simp [compatCol, Bool.and_comm]

theorem validCyclicCol_rot1 {c : List Bool} (hm : c.length ≥ 2) :
    validCyclicCol (rot1 c) = validCyclicCol c := by
  cases c with
  | nil => simp at hm
  | cons a rest =>
    have hrest_pos : rest.length ≥ 1 := by simp at hm; omega
    have hm' : (rot1 (a :: rest)).length ≥ 2 := by rw [rot1_length]; exact hm
    apply Bool.eq_iff_iff.mpr
    rw [validCyclicCol_iff_getBit hm', validCyclicCol_iff_getBit hm, rot1_length]
    have hbit : ∀ i, i < (a :: rest).length →
        getBit (rot1 (a :: rest)) i =
          if i < rest.length then getBit (a :: rest) (i + 1) else getBit (a :: rest) 0 := by
      intro i hi
      simp only [rot1, getBit, List.getD_eq_getElem?_getD]
      by_cases hlt : i < rest.length
      · simp only [hlt, ↓reduceIte, List.getElem?_append_left hlt,
          List.getElem?_eq_getElem hlt, List.getElem?_cons_succ, Option.getD_some]
      · have hieq : i = rest.length := by simp at hi; omega
        subst hieq
        simp [List.getElem?_append_right (Nat.le_refl _)]
    have hlen : (a :: rest).length = rest.length + 1 := by simp
    constructor
    · rintro ⟨ho, hw⟩
      constructor
      · intro i hi
        cases i with
        | zero =>
          rintro ⟨h0, h1⟩
          have h0' : getBit (rot1 (a :: rest)) ((a :: rest).length - 1) = getBit (a :: rest) 0 := by
            rw [hbit _ (by omega)]; simp [hlen]
          have h1' : getBit (rot1 (a :: rest)) 0 = getBit (a :: rest) 1 := by
            rw [hbit 0 (by omega)]; simp [show 0 < rest.length by omega]
          exact hw ⟨h1'.trans h1, h0'.trans h0⟩
        | succ j =>
          have hj : j + 1 < (a :: rest).length := by omega
          have h := ho j hj
          have hb1 : getBit (rot1 (a :: rest)) j = getBit (a :: rest) (j + 1) := by
            rw [hbit j (by omega)]; simp [show j < rest.length by omega]
          have hb2 : getBit (rot1 (a :: rest)) (j + 1) = getBit (a :: rest) (j + 2) := by
            rw [hbit (j + 1) (by omega)]; simp [show j + 1 < rest.length by omega]
          rw [hb1, hb2] at h
          exact h
      · have h := ho (rest.length - 1) (by omega)
        have hb1 : getBit (rot1 (a :: rest)) (rest.length - 1) = getBit (a :: rest) ((a :: rest).length - 1) := by
          rw [hbit (rest.length - 1) (by omega)]
          simp only [show rest.length - 1 < rest.length by omega, ↓reduceIte]
          congr 1; omega
        have hb2 : getBit (rot1 (a :: rest)) (rest.length - 1 + 1) = getBit (a :: rest) 0 := by
          rw [hbit (rest.length - 1 + 1) (by omega)]
          simp [show ¬ (rest.length - 1 + 1 < rest.length) by omega]
        rw [hb1, hb2] at h
        rintro ⟨h1, h2⟩; exact h ⟨h2, h1⟩
    · rintro ⟨ho, hw⟩
      constructor
      · intro i hi
        by_cases hlt : i + 1 < rest.length
        · have hb1 : getBit (rot1 (a :: rest)) i = getBit (a :: rest) (i + 1) := by
            rw [hbit i (by omega)]; simp [show i < rest.length by omega]
          have hb2 : getBit (rot1 (a :: rest)) (i + 1) = getBit (a :: rest) (i + 2) := by
            rw [hbit (i + 1) (by omega)]; simp [hlt]
          rw [hb1, hb2]
          exact ho (i + 1) (by omega)
        · have hieq : i = rest.length - 1 := by omega
          subst hieq
          have hb1 : getBit (rot1 (a :: rest)) (rest.length - 1) = getBit (a :: rest) ((a :: rest).length - 1) := by
            rw [hbit (rest.length - 1) (by omega)]
            simp only [show rest.length - 1 < rest.length by omega, ↓reduceIte]
            congr 1; omega
          have hb2 : getBit (rot1 (a :: rest)) (rest.length - 1 + 1) = getBit (a :: rest) 0 := by
            rw [hbit (rest.length - 1 + 1) (by omega)]
            simp [show ¬ (rest.length - 1 + 1 < rest.length) by omega]
          rw [hb1, hb2]
          rintro ⟨h1, h2⟩; exact hw ⟨h2, h1⟩
      · have hb0 : getBit (rot1 (a :: rest)) 0 = getBit (a :: rest) 1 := by
          rw [hbit 0 (by omega)]; simp [show 0 < rest.length by omega]
        have hbl : getBit (rot1 (a :: rest)) ((a :: rest).length - 1) = getBit (a :: rest) 0 := by
          rw [hbit _ (by omega)]; simp [hlen]
        rw [hb0, hbl]
        rintro ⟨h1, h2⟩; exact ho 0 (by omega) ⟨h2, h1⟩

/-- Reflection invariance of `matVecL (openStates m) T_compat v` when `v` is reflection-invariant! -/
theorem matVec_open_rev_invar (m : Nat) (v : List Bool → Nat)
    (hrev : ∀ y ∈ openStates m, v y.reverse = v y)
    {x : List Bool} (hx : x ∈ openStates m) :
    matVecL (openStates m) T_compat v x.reverse = matVecL (openStates m) T_compat v x := by
  have hxlen : x.length = m := (mem_openStates_iff m x).mp hx |>.1
  unfold matVecL
  have hbij := sumList_bij (openStates m) (openStates m)
    List.reverse List.reverse
    (openStates_nodup m) (openStates_nodup m)
    (fun y hy => by
      have ⟨hl, hv⟩ := (mem_openStates_iff m y).mp hy
      exact (mem_openStates_iff m y.reverse).mpr ⟨by simp [hl], by rw [validOpenCol_reverse, hv]⟩)
    (fun y hy => by
      have ⟨hl, hv⟩ := (mem_openStates_iff m y).mp hy
      exact (mem_openStates_iff m y.reverse).mpr ⟨by simp [hl], by rw [validOpenCol_reverse, hv]⟩)
    (fun y _ => List.reverse_reverse y)
    (fun y _ => List.reverse_reverse y)
    (fun y => T_compat x.reverse y * v y)
  rw [← hbij]
  apply sumList_congr; intro y hy
  have hylen : y.length = m := (mem_openStates_iff m y).mp hy |>.1
  rw [hrev y hy]
  simp only [T_compat, compatCol_reverse (hxlen.trans hylen.symm)]

/-- Dihedral rotation invariance of `matVecL (cyclicStates m) T_compat v` when `v` is rotation-invariant! -/
theorem matVec_cyclic_rot1_invar (m : Nat) (hm : m ≥ 2) (v : List Bool → Nat)
    (hrot : ∀ y ∈ cyclicStates m, v (rot1 y) = v y)
    {x : List Bool} (hx : x ∈ cyclicStates m) :
    matVecL (cyclicStates m) T_compat v (rot1 x) = matVecL (cyclicStates m) T_compat v x := by
  have hxlen : x.length = m := (mem_cyclicStates_iff m x).mp hx |>.1
  have hrot_mem : ∀ y ∈ cyclicStates m, rot1 y ∈ cyclicStates m := by
    intro y hy
    have ⟨hl, hv⟩ := (mem_cyclicStates_iff m y).mp hy
    exact (mem_cyclicStates_iff m _).mpr ⟨by rw [rot1_length, hl], by rw [validCyclicCol_rot1 (hl ▸ hm), hv]⟩
  have hrotInv_mem : ∀ y ∈ cyclicStates m, rot1Inv y ∈ cyclicStates m := by
    intro y hy
    have ⟨hl, hv⟩ := (mem_cyclicStates_iff m y).mp hy
    have hrev_len : y.reverse.length ≥ 2 := by simp [hl]; omega
    have hv1 : validCyclicCol y.reverse = true := by rw [validCyclicCol_reverse (hl ▸ hm), hv]
    have hv2 : validCyclicCol (rot1 y.reverse) = true := by rw [validCyclicCol_rot1 hrev_len, hv1]
    have hv3 : validCyclicCol (rot1Inv y) = true := by
      unfold rot1Inv
      rw [validCyclicCol_reverse (by rw [rot1_length]; exact hrev_len), hv2]
    exact (mem_cyclicStates_iff m _).mpr ⟨by rw [rot1Inv_length, hl], hv3⟩
  unfold matVecL
  have hbij := sumList_bij (cyclicStates m) (cyclicStates m)
    rot1 rot1Inv
    (cyclicStates_nodup m) (cyclicStates_nodup m)
    hrot_mem hrotInv_mem
    (fun y _ => rot1Inv_rot1 y)
    (fun y _ => rot1_rot1Inv y)
    (fun y => T_compat (rot1 x) y * v y)
  rw [← hbij]
  apply sumList_congr; intro y hy
  have hylen : y.length = m := (mem_cyclicStates_iff m y).mp hy |>.1
  rw [hrot y hy]
  simp only [T_compat, compatCol_rot1 (hxlen.trans hylen.symm)]

/-- Dihedral reflection invariance of `matVecL (cyclicStates m) T_compat v`! -/
theorem matVec_cyclic_rev_invar (m : Nat) (hm : m ≥ 2) (v : List Bool → Nat)
    (hrev : ∀ y ∈ cyclicStates m, v y.reverse = v y)
    {x : List Bool} (hx : x ∈ cyclicStates m) :
    matVecL (cyclicStates m) T_compat v x.reverse = matVecL (cyclicStates m) T_compat v x := by
  have hxlen : x.length = m := (mem_cyclicStates_iff m x).mp hx |>.1
  unfold matVecL
  have hbij := sumList_bij (cyclicStates m) (cyclicStates m)
    List.reverse List.reverse
    (cyclicStates_nodup m) (cyclicStates_nodup m)
    (fun y hy => by
      have ⟨hl, hv⟩ := (mem_cyclicStates_iff m y).mp hy
      exact (mem_cyclicStates_iff m _).mpr ⟨by simp [hl], by rw [validCyclicCol_reverse (hl ▸ hm), hv]⟩)
    (fun y hy => by
      have ⟨hl, hv⟩ := (mem_cyclicStates_iff m y).mp hy
      exact (mem_cyclicStates_iff m _).mpr ⟨by simp [hl], by rw [validCyclicCol_reverse (hl ▸ hm), hv]⟩)
    (fun y _ => List.reverse_reverse y)
    (fun y _ => List.reverse_reverse y)
    (fun y => T_compat x.reverse y * v y)
  rw [← hbij]
  apply sumList_congr; intro y hy
  have hylen : y.length = m := (mem_cyclicStates_iff m y).mp hy |>.1
  rw [hrev y hy]
  simp only [T_compat, compatCol_reverse (hxlen.trans hylen.symm)]

end HardSquare

/-
  HardSquare/TreeCert.lean
  Zero-trust-gap binary-trie certificate verifier in Pure Lean 4 kernel (`Init`-only,
  ZERO `native_decide`, ZERO Mathlib).

  Bridges fast kernel `rfl` checks on a pruned binary trie `BT` directly to universal
  Collatz-Wielandt hypotheses over `openStates m` and `cyclicStates (2*p)` in `Bounds.lean`.
-/

import HardSquare.Bounds

namespace HardSquare

/-! ### 1. Pruned Binary Trie `BT` & Exact Semantic Evaluation -/

inductive BT where
  | leaf (v : Nat)
  | only0 (l : BT)
  | both (l r : BT)

def BT.eval : List Bool → BT → Nat
  | [], .leaf v => v
  | false :: bs, .only0 l => BT.eval bs l
  | false :: bs, .both l _ => BT.eval bs l
  | true :: bs, .both _ r => BT.eval bs r
  | _, _ => 0

def BT.sumCompat : List Bool → BT → Nat
  | [], .leaf v => v
  | true :: bs, .only0 l => BT.sumCompat bs l
  | true :: bs, .both l _ => BT.sumCompat bs l
  | false :: bs, .only0 l => BT.sumCompat bs l
  | false :: bs, .both l r => BT.sumCompat bs l + BT.sumCompat bs r
  | _, _ => 0

def BT.isDepth : Nat → BT → Bool
  | 0, .leaf _ => true
  | k + 1, .only0 l => BT.isDepth k l
  | k + 1, .both l r => BT.isDepth k l && BT.isDepth k r
  | _, _ => false

theorem BT.sumCompat_eq_allBitLists :
    ∀ (m : Nat) (t : BT), t.isDepth m = true →
      ∀ (x : List Bool), x.length = m →
        t.sumCompat x = sumList (fun y => T_compat x y * t.eval y) (allBitLists m)
  | 0, .leaf v, _, x, hx => by
    cases x with
    | nil => simp [BT.sumCompat, allBitLists, sumList, T_compat, compatCol, BT.eval]
    | cons _ _ => simp at hx
  | 0, .only0 _, hd, _, _ => by cases hd
  | 0, .both _ _, hd, _, _ => by cases hd
  | _ + 1, .leaf _, hd, _, _ => by cases hd
  | m + 1, .only0 l, hd, x, hx => by
    cases x with
    | nil => simp at hx
    | cons b bs =>
      have hbs : bs.length = m := by simp at hx; omega
      simp only [allBitLists, sumList_append, sumList_map]
      have hright_zero : sumList (fun y => T_compat (b :: bs) (true :: y) * BT.eval (true :: y) (.only0 l)) (allBitLists m) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro y _; simp [BT.eval]
      rw [hright_zero, Nat.add_zero]
      have hleft : sumList (fun y => T_compat (b :: bs) (false :: y) * BT.eval (false :: y) (.only0 l)) (allBitLists m) =
          sumList (fun y => T_compat bs y * BT.eval y l) (allBitLists m) := by
        apply sumList_congr; intro y _
        cases b <;> rfl
      rw [hleft, ← BT.sumCompat_eq_allBitLists m l hd bs hbs]
      cases b <;> rfl
  | m + 1, .both l r, hd, x, hx => by
    cases x with
    | nil => simp at hx
    | cons b bs =>
      have hbs : bs.length = m := by simp at hx; omega
      simp only [BT.isDepth, Bool.and_eq_true] at hd
      simp only [allBitLists, sumList_append, sumList_map]
      have hleft : sumList (fun y => T_compat (b :: bs) (false :: y) * BT.eval (false :: y) (.both l r)) (allBitLists m) =
          sumList (fun y => T_compat bs y * BT.eval y l) (allBitLists m) := by
        apply sumList_congr; intro y _
        cases b <;> rfl
      cases b
      · have hright : sumList (fun y => T_compat (false :: bs) (true :: y) * BT.eval (true :: y) (.both l r)) (allBitLists m) =
            sumList (fun y => T_compat bs y * BT.eval y r) (allBitLists m) := by
          apply sumList_congr; intro y _; rfl
        rw [hleft, hright, ← BT.sumCompat_eq_allBitLists m l hd.1 bs hbs,
            ← BT.sumCompat_eq_allBitLists m r hd.2 bs hbs]
        rfl
      · have hright_zero : sumList (fun y => T_compat (true :: bs) (true :: y) * BT.eval (true :: y) (.both l r)) (allBitLists m) = 0 := by
          rw [sumList_congr (g := fun _ => 0)]
          · exact sumList_zero _
          · intro y _; simp [T_compat, compatCol]
        rw [hleft, hright_zero, Nat.add_zero, ← BT.sumCompat_eq_allBitLists m l hd.1 bs hbs]
        rfl

/-! ### 2. Exact Shape Predicates: Open Strip (`P_m`) and Cyclic Strip (`C_m`) -/

def validOpenFrom (prevOne : Bool) : List Bool → Bool
  | [] => true
  | false :: rest => validOpenFrom false rest
  | true :: rest => !prevOne && validOpenFrom true rest

theorem validOpenFrom_false_eq : ∀ c : List Bool, validOpenFrom false c = validOpenCol c
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: b :: rest => validOpenFrom_false_eq (b :: rest)
  | true :: false :: rest => by
    simp only [validOpenFrom, validOpenCol, Bool.not_false, Bool.true_and, validOpenCol_cons_false]
    exact validOpenFrom_false_eq rest
  | true :: true :: _ => rfl

def BT.checkOpenShape : Bool → Nat → BT → Bool
  | _, 0, .leaf _ => true
  | true, k + 1, .only0 l => BT.checkOpenShape false k l
  | false, k + 1, .both l r => BT.checkOpenShape false k l && BT.checkOpenShape true k r
  | _, _, _ => false

theorem BT.isDepth_of_checkOpenShape :
    ∀ (prevOne : Bool) (m : Nat) (t : BT), t.checkOpenShape prevOne m = true → t.isDepth m = true
  | _, 0, .leaf _, _ => rfl
  | true, k + 1, .only0 l, h => BT.isDepth_of_checkOpenShape false k l h
  | false, k + 1, .both l r, h => by
    simp only [BT.checkOpenShape, Bool.and_eq_true] at h
    simp only [BT.isDepth, Bool.and_eq_true]
    exact ⟨BT.isDepth_of_checkOpenShape false k l h.1, BT.isDepth_of_checkOpenShape true k r h.2⟩
  | _, 0, .only0 _, h => by simp [BT.checkOpenShape] at h
  | _, 0, .both _ _, h => by simp [BT.checkOpenShape] at h
  | _, _ + 1, .leaf _, h => by simp [BT.checkOpenShape] at h
  | false, _ + 1, .only0 _, h => by simp [BT.checkOpenShape] at h
  | true, _ + 1, .both _ _, h => by simp [BT.checkOpenShape] at h

theorem BT.eval_zero_of_not_open :
    ∀ (prevOne : Bool) (m : Nat) (t : BT), t.checkOpenShape prevOne m = true →
      ∀ (y : List Bool), y.length = m → validOpenFrom prevOne y = false → t.eval y = 0
  | _, 0, .leaf _, _, y, hy, hnv => by
    cases y with
    | nil => cases hnv
    | cons _ _ => simp at hy
  | true, k + 1, .only0 l, h, y, hy, hnv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases b
      · exact BT.eval_zero_of_not_open false k l h bs (by simp at hy; omega) hnv
      · rfl
  | false, k + 1, .both l r, h, y, hy, hnv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      simp only [BT.checkOpenShape, Bool.and_eq_true] at h
      cases b
      · exact BT.eval_zero_of_not_open false k l h.1 bs (by simp at hy; omega) hnv
      · simp only [validOpenFrom, Bool.not_false, Bool.true_and] at hnv
        exact BT.eval_zero_of_not_open true k r h.2 bs (by simp at hy; omega) hnv
  | _, 0, .only0 _, h, _, _, _ => by simp [BT.checkOpenShape] at h
  | _, 0, .both _ _, h, _, _, _ => by simp [BT.checkOpenShape] at h
  | _, _ + 1, .leaf _, h, _, _, _ => by simp [BT.checkOpenShape] at h
  | false, _ + 1, .only0 _, h, _, _, _ => by simp [BT.checkOpenShape] at h
  | true, _ + 1, .both _ _, h, _, _, _ => by simp [BT.checkOpenShape] at h

-- Open shape whose last bit is forced to false (used for the `bit 0 = true` branch of C_m!)
def validOpenEndZero (prevOne : Bool) : List Bool → Bool
  | [] => true
  | [b] => !b
  | false :: b :: rest => validOpenEndZero false (b :: rest)
  | true :: b :: rest => !prevOne && validOpenEndZero true (b :: rest)

def BT.checkOpenEndZeroShape : Bool → Nat → BT → Bool
  | _, 0, .leaf _ => true
  | _, 1, .only0 (.leaf _) => true
  | true, k + 2, .only0 l => BT.checkOpenEndZeroShape false (k + 1) l
  | false, k + 2, .both l r =>
      BT.checkOpenEndZeroShape false (k + 1) l && BT.checkOpenEndZeroShape true (k + 1) r
  | _, _, _ => false

theorem BT.isDepth_of_checkOpenEndZeroShape :
    ∀ (prevOne : Bool) (m : Nat) (t : BT), t.checkOpenEndZeroShape prevOne m = true → t.isDepth m = true
  | _, 0, .leaf _, _ => rfl
  | _, 1, .only0 (.leaf _), _ => rfl
  | true, k + 2, .only0 l, h => BT.isDepth_of_checkOpenEndZeroShape false (k + 1) l h
  | false, k + 2, .both l r, h => by
    simp only [BT.checkOpenEndZeroShape, Bool.and_eq_true] at h
    simp only [BT.isDepth, Bool.and_eq_true]
    exact ⟨BT.isDepth_of_checkOpenEndZeroShape false (k + 1) l h.1,
           BT.isDepth_of_checkOpenEndZeroShape true (k + 1) r h.2⟩
  | _, 0, .only0 _, h => by simp [BT.checkOpenEndZeroShape] at h
  | _, 0, .both _ _, h => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .leaf _, h => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.only0 _), h => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.both _ _), h => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .both _ _, h => by simp [BT.checkOpenEndZeroShape] at h
  | _, _ + 2, .leaf _, h => by simp [BT.checkOpenEndZeroShape] at h
  | false, _ + 2, .only0 _, h => by simp [BT.checkOpenEndZeroShape] at h
  | true, _ + 2, .both _ _, h => by simp [BT.checkOpenEndZeroShape] at h

theorem BT.eval_zero_of_not_openEndZero :
    ∀ (prevOne : Bool) (m : Nat) (t : BT), t.checkOpenEndZeroShape prevOne m = true →
      ∀ (y : List Bool), y.length = m → validOpenEndZero prevOne y = false → t.eval y = 0
  | _, 0, .leaf _, _, y, hy, hnv => by
    cases y with | nil => cases hnv | cons _ _ => simp at hy
  | _, 1, .only0 (.leaf _), _, y, hy, hnv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | cons _ _ => simp at hy
      | nil =>
        cases b
        · simp [validOpenEndZero] at hnv
        · rfl
  | true, k + 2, .only0 l, h, y, hy, hnv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | nil => simp at hy
      | cons b2 r2 =>
        have hlen : (b2 :: r2).length = k + 1 := by simp only [List.length_cons] at hy ⊢; omega
        cases b
        · exact BT.eval_zero_of_not_openEndZero false (k + 1) l h (b2 :: r2) hlen hnv
        · rfl
  | false, k + 2, .both l r, h, y, hy, hnv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | nil => simp at hy
      | cons b2 r2 =>
        have hlen : (b2 :: r2).length = k + 1 := by simp only [List.length_cons] at hy ⊢; omega
        simp only [BT.checkOpenEndZeroShape, Bool.and_eq_true] at h
        cases b
        · exact BT.eval_zero_of_not_openEndZero false (k + 1) l h.1 (b2 :: r2) hlen hnv
        · simp only [validOpenEndZero, Bool.not_false, Bool.true_and] at hnv
          exact BT.eval_zero_of_not_openEndZero true (k + 1) r h.2 (b2 :: r2) hlen hnv
  | _, 0, .only0 _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 0, .both _ _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .leaf _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.only0 _), h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.both _ _), h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .both _ _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, _ + 2, .leaf _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | false, _ + 2, .only0 _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | true, _ + 2, .both _ _, h, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h

theorem validOpenEndZero_eq_open_and_last :
    ∀ (prevOne : Bool) (c : List Bool), c.length ≥ 1 →
      validOpenEndZero prevOne c = (validOpenFrom prevOne c && !(c.getLastD false))
  | _, [], h => by simp at h
  | prevOne, [b], _ => by
    cases prevOne <;> cases b <;> rfl
  | prevOne, false :: b :: rest, _ => by
    simp only [validOpenEndZero, validOpenFrom]
    have hgl : (false :: b :: rest).getLastD false = (b :: rest).getLastD false := by simp [List.getLastD]
    rw [hgl]
    exact validOpenEndZero_eq_open_and_last false (b :: rest) (by simp)
  | prevOne, true :: b :: rest, _ => by
    simp only [validOpenEndZero, validOpenFrom]
    have hgl : (true :: b :: rest).getLastD false = (b :: rest).getLastD false := by simp [List.getLastD]
    rw [hgl, validOpenEndZero_eq_open_and_last true (b :: rest) (by simp), Bool.and_assoc]

def BT.checkCyclicShape : Nat → BT → Bool
  | m + 2, .both l r =>
      BT.checkOpenShape false (m + 1) l && BT.checkOpenEndZeroShape true (m + 1) r
  | _, _ => false

theorem BT.isDepth_of_checkCyclicShape (m : Nat) (t : BT) (h : t.checkCyclicShape m = true) :
    t.isDepth m = true := by
  cases m with
  | zero => cases h
  | succ m1 =>
    cases m1 with
    | zero => cases h
    | succ m2 =>
      cases t with
      | leaf _ => cases h
      | only0 _ => cases h
      | both l r =>
        simp only [BT.checkCyclicShape, Bool.and_eq_true] at h
        simp only [BT.isDepth, Bool.and_eq_true]
        exact ⟨BT.isDepth_of_checkOpenShape false (m2 + 1) l h.1,
               BT.isDepth_of_checkOpenEndZeroShape true (m2 + 1) r h.2⟩

theorem BT.eval_zero_of_not_cyclic (m : Nat) (t : BT) (h : t.checkCyclicShape m = true)
    (y : List Bool) (hy : y.length = m) (hnv : validCyclicCol y = false) : t.eval y = 0 := by
  cases m with
  | zero => cases h
  | succ m1 =>
    cases m1 with
    | zero => cases h
    | succ m2 =>
      cases t with
      | leaf _ => cases h
      | only0 _ => cases h
      | both l r =>
        simp only [BT.checkCyclicShape, Bool.and_eq_true] at h
        cases y with
        | nil => simp at hy
        | cons b bs =>
          have hbs_len : bs.length = m2 + 1 := by simp at hy; omega
          cases b
          · -- b = false: validCyclicCol (false :: bs) = validOpenCol bs = validOpenFrom false bs
            have hvo : validOpenFrom false bs = false := by
              rw [validOpenFrom_false_eq]
              simp only [validCyclicCol, validOpenCol_cons_false, List.headD, Bool.false_and,
                Bool.not_false, Bool.and_true] at hnv
              exact hnv
            exact BT.eval_zero_of_not_open false (m2 + 1) l h.1 bs hbs_len hvo
          · -- b = true: validCyclicCol (true :: bs) = validOpenFrom true bs && !(bs.getLastD false) = validOpenEndZero true bs
            have hvo : validOpenEndZero true bs = false := by
              rw [validOpenEndZero_eq_open_and_last true bs (by omega)]
              have hgl : (true :: bs).getLastD false = bs.getLastD false := by
                cases bs with
                | nil => simp at hbs_len
                | cons _ _ => simp [List.getLastD]
              have hopen : validOpenCol (true :: bs) = validOpenFrom true bs := by
                have := validOpenFrom_false_eq (true :: bs)
                simp only [validOpenFrom, Bool.not_false, Bool.true_and] at this
                exact this.symm
              simp only [validCyclicCol, List.headD, Bool.true_and, hgl, hopen] at hnv
              exact hnv
            exact BT.eval_zero_of_not_openEndZero true (m2 + 1) r h.2 bs hbs_len hvo

/-- Exact bridge: `t.sumCompat x = matVecL (openStates m) T_compat t.eval x`! -/
theorem BT.sumCompat_eq_matVec_open (m : Nat) (t : BT) (hshape : t.checkOpenShape false m = true)
    (x : List Bool) (hx : x.length = m) :
    t.sumCompat x = matVecL (openStates m) T_compat t.eval x := by
  rw [BT.sumCompat_eq_allBitLists m t (BT.isDepth_of_checkOpenShape false m t hshape) x hx]
  unfold matVecL openStates
  rw [← sumList_filter_indicator]
  apply sumList_congr; intro y hy
  have hylen := allBitLists_length_eq m y hy
  cases hv : validOpenCol y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hvf : validOpenFrom false y = false := by rw [validOpenFrom_false_eq, hv]
    rw [BT.eval_zero_of_not_open false m t hshape y hylen hvf, Nat.mul_zero]
  · simp

/-- Exact bridge: `t.sumCompat x = matVecL (cyclicStates m) T_compat t.eval x`! -/
theorem BT.sumCompat_eq_matVec_cyclic (m : Nat) (t : BT) (hshape : t.checkCyclicShape m = true)
    (x : List Bool) (hx : x.length = m) :
    t.sumCompat x = matVecL (cyclicStates m) T_compat t.eval x := by
  rw [BT.sumCompat_eq_allBitLists m t (BT.isDepth_of_checkCyclicShape m t hshape) x hx]
  unfold matVecL cyclicStates
  rw [← sumList_filter_indicator]
  apply sumList_congr; intro y hy
  have hylen := allBitLists_length_eq m y hy
  cases hv : validCyclicCol y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BT.eval_zero_of_not_cyclic m t hshape y hylen hv, Nat.mul_zero]
  · simp

/-! ### 3. Leaf Aggregates (Min, Max, Sum) & Universal Leaf Predicates -/

def BT.allLeafVals (pred : Nat → Bool) : BT → Bool
  | .leaf v => pred v
  | .only0 l => BT.allLeafVals pred l
  | .both l r => BT.allLeafVals pred l && BT.allLeafVals pred r

def BT.sumLeaves : BT → Nat
  | .leaf v => v
  | .only0 l => BT.sumLeaves l
  | .both l r => BT.sumLeaves l + BT.sumLeaves r

theorem BT.sumLeaves_eq_allBitLists :
    ∀ (m : Nat) (t : BT), t.isDepth m = true →
      t.sumLeaves = sumList t.eval (allBitLists m)
  | 0, .leaf v, _ => by simp [BT.sumLeaves, allBitLists, sumList, BT.eval]
  | 0, .only0 _, h => by cases h
  | 0, .both _ _, h => by cases h
  | _ + 1, .leaf _, h => by cases h
  | m + 1, .only0 l, h => by
    simp only [BT.sumLeaves, allBitLists, sumList_append, sumList_map]
    have hz : sumList (fun y => BT.eval (true :: y) (.only0 l)) (allBitLists m) = 0 := by
      rw [sumList_congr (g := fun _ => 0)]
      · exact sumList_zero _
      · intro y _; rfl
    rw [hz, Nat.add_zero]
    exact BT.sumLeaves_eq_allBitLists m l h
  | m + 1, .both l r, h => by
    simp only [BT.isDepth, Bool.and_eq_true] at h
    simp only [BT.sumLeaves, allBitLists, sumList_append, sumList_map]
    rw [BT.sumLeaves_eq_allBitLists m l h.1, BT.sumLeaves_eq_allBitLists m r h.2]
    rfl

theorem BT.sumLeaves_eq_openStates (m : Nat) (t : BT) (hshape : t.checkOpenShape false m = true) :
    t.sumLeaves = sumList t.eval (openStates m) := by
  rw [BT.sumLeaves_eq_allBitLists m t (BT.isDepth_of_checkOpenShape false m t hshape)]
  unfold openStates
  rw [← sumList_filter_indicator]
  apply sumList_congr; intro y hy
  cases hv : validOpenCol y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hvf : validOpenFrom false y = false := by rw [validOpenFrom_false_eq, hv]
    exact BT.eval_zero_of_not_open false m t hshape y (allBitLists_length_eq m y hy) hvf
  · simp

theorem BT.sumLeaves_eq_cyclicStates (m : Nat) (t : BT) (hshape : t.checkCyclicShape m = true) :
    t.sumLeaves = sumList t.eval (cyclicStates m) := by
  rw [BT.sumLeaves_eq_allBitLists m t (BT.isDepth_of_checkCyclicShape m t hshape)]
  unfold cyclicStates
  rw [← sumList_filter_indicator]
  apply sumList_congr; intro y hy
  cases hv : validCyclicCol y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact BT.eval_zero_of_not_cyclic m t hshape y (allBitLists_length_eq m y hy) hv
  · simp

-- Universal leaf traversal with accumulated bit-path (in reverse, then reversed at leaf!)
def BT.allLeaves (pred : List Bool → Nat → Bool) (revPath : List Bool) : BT → Bool
  | .leaf v => pred revPath.reverse v
  | .only0 l => BT.allLeaves pred (false :: revPath) l
  | .both l r => BT.allLeaves pred (false :: revPath) l && BT.allLeaves pred (true :: revPath) r

theorem BT.allLeaves_sound_open (pred : List Bool → Nat → Bool) :
    ∀ (prevOne : Bool) (m : Nat) (t : BT) (revPath : List Bool),
      t.checkOpenShape prevOne m = true →
      t.allLeaves pred revPath = true →
      ∀ (y : List Bool), y.length = m → validOpenFrom prevOne y = true →
        pred (revPath.reverse ++ y) (t.eval y) = true
  | _, 0, .leaf v, revPath, _, hall, y, hy, _ => by
    cases y with
    | nil =>
      simp only [List.append_nil, BT.eval]
      exact hall
    | cons _ _ => simp at hy
  | true, k + 1, .only0 l, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases b
      · have heq : (false :: revPath).reverse ++ bs = revPath.reverse ++ (false :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact BT.allLeaves_sound_open pred false k l (false :: revPath) hsh hall bs (by simp at hy; omega) hv
      · cases hv
  | false, k + 1, .both l r, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      simp only [BT.checkOpenShape, Bool.and_eq_true] at hsh
      simp only [BT.allLeaves, Bool.and_eq_true] at hall
      cases b
      · have heq : (false :: revPath).reverse ++ bs = revPath.reverse ++ (false :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact BT.allLeaves_sound_open pred false k l (false :: revPath) hsh.1 hall.1 bs (by simp at hy; omega) hv
      · simp only [validOpenFrom, Bool.not_false, Bool.true_and] at hv
        have heq : (true :: revPath).reverse ++ bs = revPath.reverse ++ (true :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact BT.allLeaves_sound_open pred true k r (true :: revPath) hsh.2 hall.2 bs (by simp at hy; omega) hv
  | _, 0, .only0 _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | _, 0, .both _ _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | _, _ + 1, .leaf _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | false, _ + 1, .only0 _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | true, _ + 1, .both _ _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h

theorem BT.allLeaves_sound_openEndZero (pred : List Bool → Nat → Bool) :
    ∀ (prevOne : Bool) (m : Nat) (t : BT) (revPath : List Bool),
      t.checkOpenEndZeroShape prevOne m = true →
      t.allLeaves pred revPath = true →
      ∀ (y : List Bool), y.length = m → validOpenEndZero prevOne y = true →
        pred (revPath.reverse ++ y) (t.eval y) = true
  | _, 0, .leaf v, revPath, _, hall, y, hy, _ => by
    cases y with
    | nil => simp only [List.append_nil, BT.eval]; exact hall
    | cons _ _ => simp at hy
  | _, 1, .only0 (.leaf v), revPath, _, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | cons _ _ => simp at hy
      | nil =>
        cases b
        · simp only [BT.allLeaves, List.reverse_cons] at hall
          simpa [BT.eval] using hall
        · cases hv
  | true, k + 2, .only0 l, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | nil => simp at hy
      | cons b2 r2 =>
        have hlen : (b2 :: r2).length = k + 1 := by simp only [List.length_cons] at hy ⊢; omega
        cases b
        · have heq : (false :: revPath).reverse ++ (b2 :: r2) = revPath.reverse ++ (false :: b2 :: r2) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [← heq]
          exact BT.allLeaves_sound_openEndZero pred false (k + 1) l (false :: revPath)
            hsh hall (b2 :: r2) hlen hv
        · cases hv
  | false, k + 2, .both l r, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | nil => simp at hy
      | cons b2 r2 =>
        have hlen : (b2 :: r2).length = k + 1 := by simp only [List.length_cons] at hy ⊢; omega
        simp only [BT.checkOpenEndZeroShape, Bool.and_eq_true] at hsh
        simp only [BT.allLeaves, Bool.and_eq_true] at hall
        cases b
        · have heq : (false :: revPath).reverse ++ (b2 :: r2) = revPath.reverse ++ (false :: b2 :: r2) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [← heq]
          exact BT.allLeaves_sound_openEndZero pred false (k + 1) l (false :: revPath)
            hsh.1 hall.1 (b2 :: r2) hlen hv
        · simp only [validOpenEndZero, Bool.not_false, Bool.true_and] at hv
          have heq : (true :: revPath).reverse ++ (b2 :: r2) = revPath.reverse ++ (true :: b2 :: r2) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [← heq]
          exact BT.allLeaves_sound_openEndZero pred true (k + 1) r (true :: revPath)
            hsh.2 hall.2 (b2 :: r2) hlen hv
  | _, 0, .only0 _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 0, .both _ _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .leaf _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.only0 _), _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.both _ _), _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .both _ _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, _ + 2, .leaf _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | false, _ + 2, .only0 _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | true, _ + 2, .both _ _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h

theorem BT.allLeaves_open_states (m : Nat) (t : BT) (pred : List Bool → Nat → Bool)
    (hsh : t.checkOpenShape false m = true) (hall : t.allLeaves pred [] = true) :
    ∀ y ∈ openStates m, pred y (t.eval y) = true := by
  intro y hy
  have ⟨hlen, hv⟩ := (mem_openStates_iff m y).mp hy
  rw [← validOpenFrom_false_eq] at hv
  simpa using BT.allLeaves_sound_open pred false m t [] hsh hall y hlen hv

theorem BT.allLeaves_cyclic_states (m : Nat) (t : BT) (pred : List Bool → Nat → Bool)
    (hsh : t.checkCyclicShape m = true) (hall : t.allLeaves pred [] = true) :
    ∀ y ∈ cyclicStates m, pred y (t.eval y) = true := by
  cases m with
  | zero => cases hsh
  | succ m1 =>
    cases m1 with
    | zero => cases hsh
    | succ m2 =>
      cases t with
      | leaf _ => cases hsh
      | only0 _ => cases hsh
      | both l r =>
        simp only [BT.checkCyclicShape, Bool.and_eq_true] at hsh
        simp only [BT.allLeaves, Bool.and_eq_true] at hall
        intro y hy
        have ⟨hlen, hv⟩ := (mem_cyclicStates_iff (m2 + 2) y).mp hy
        cases y with
        | nil => simp at hlen
        | cons b bs =>
          have hbs_len : bs.length = m2 + 1 := by simp at hlen; omega
          cases b
          · have hvo : validOpenFrom false bs = true := by
              rw [validOpenFrom_false_eq]
              simp only [validCyclicCol, validOpenCol_cons_false, List.headD, Bool.false_and,
                Bool.not_false, Bool.and_true] at hv
              exact hv
            have hres := BT.allLeaves_sound_open pred false (m2 + 1) l [false] hsh.1 hall.1 bs hbs_len hvo
            simpa [BT.eval] using hres
          · have hvo : validOpenEndZero true bs = true := by
              rw [validOpenEndZero_eq_open_and_last true bs (by omega)]
              have hgl : (true :: bs).getLastD false = bs.getLastD false := by
                cases bs with
                | nil => simp at hbs_len
                | cons _ _ => simp [List.getLastD]
              have hopen : validOpenCol (true :: bs) = validOpenFrom true bs := by
                have := validOpenFrom_false_eq (true :: bs)
                simp only [validOpenFrom, Bool.not_false, Bool.true_and] at this
                exact this.symm
              simp only [validCyclicCol, List.headD, Bool.true_and, hgl, hopen] at hv
              exact hv
            have hres := BT.allLeaves_sound_openEndZero pred true (m2 + 1) r [true] hsh.2 hall.2 bs hbs_len hvo
            simpa [BT.eval] using hres

/-! ### 4. Fast Orbit Representative Checking (Zero Trust Gap!) -/

/-- Simple binary trie of `Bool` for O(m) membership check of orbit representatives. -/
inductive BitSet where
  | empty
  | leaf
  | node (l r : BitSet)

def BitSet.mem : List Bool → BitSet → Bool
  | [], .leaf => true
  | false :: bs, .node l _ => BitSet.mem bs l
  | true :: bs, .node _ r => BitSet.mem bs r
  | _, _ => false

/-- Check `Q * (T v)(r) ≤ P * v(r)` for EVERY `r` stored in `repSet`! -/
def checkRepSetUp (Q P : Nat) (t : BT) (revPath : List Bool) : BitSet → Bool
  | .empty => true
  | .leaf =>
    let r := revPath.reverse
    Nat.ble (Q * t.sumCompat r) (P * t.eval r)
  | .node l r => checkRepSetUp Q P t (false :: revPath) l && checkRepSetUp Q P t (true :: revPath) r

/-- Check `P * v(r) ≤ Q * (T v)(r)` for EVERY `r` stored in `repSet`! -/
def checkRepSetLo (Q P : Nat) (t : BT) (revPath : List Bool) : BitSet → Bool
  | .empty => true
  | .leaf =>
    let r := revPath.reverse
    Nat.ble (P * t.eval r) (Q * t.sumCompat r)
  | .node l r => checkRepSetLo Q P t (false :: revPath) l && checkRepSetLo Q P t (true :: revPath) r

theorem checkRepSetUp_sound (Q P : Nat) (t : BT) :
    ∀ (s : BitSet) (revPath : List Bool),
      checkRepSetUp Q P t revPath s = true →
      ∀ (x : List Bool), s.mem x = true →
        Q * t.sumCompat (revPath.reverse ++ x) ≤ P * t.eval (revPath.reverse ++ x)
  | .empty, _, _, x, hx => by cases x <;> simp [BitSet.mem] at hx
  | .leaf, revPath, hchk, x, hx => by
    cases x with
    | nil =>
      simp only [List.append_nil]
      exact Nat.le_of_ble_eq_true hchk
    | cons _ _ => simp [BitSet.mem] at hx
  | .node l r, revPath, hchk, x, hx => by
    simp only [checkRepSetUp, Bool.and_eq_true] at hchk
    cases x with
    | nil => cases hx
    | cons b bs =>
      cases b
      · have heq : (false :: revPath).reverse ++ bs = revPath.reverse ++ (false :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact checkRepSetUp_sound Q P t l (false :: revPath) hchk.1 bs hx
      · have heq : (true :: revPath).reverse ++ bs = revPath.reverse ++ (true :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact checkRepSetUp_sound Q P t r (true :: revPath) hchk.2 bs hx

theorem checkRepSetLo_sound (Q P : Nat) (t : BT) :
    ∀ (s : BitSet) (revPath : List Bool),
      checkRepSetLo Q P t revPath s = true →
      ∀ (x : List Bool), s.mem x = true →
        P * t.eval (revPath.reverse ++ x) ≤ Q * t.sumCompat (revPath.reverse ++ x)
  | .empty, _, _, x, hx => by cases x <;> simp [BitSet.mem] at hx
  | .leaf, revPath, hchk, x, hx => by
    cases x with
    | nil =>
      simp only [List.append_nil]
      exact Nat.le_of_ble_eq_true hchk
    | cons _ _ => simp [BitSet.mem] at hx
  | .node l r, revPath, hchk, x, hx => by
    simp only [checkRepSetLo, Bool.and_eq_true] at hchk
    cases x with
    | nil => cases hx
    | cons b bs =>
      cases b
      · have heq : (false :: revPath).reverse ++ bs = revPath.reverse ++ (false :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact checkRepSetLo_sound Q P t l (false :: revPath) hchk.1 bs hx
      · have heq : (true :: revPath).reverse ++ bs = revPath.reverse ++ (true :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact checkRepSetLo_sound Q P t r (true :: revPath) hchk.2 bs hx

/-- Helper: check if any cyclic rotation of `y` (within `k` steps) or of `y.reverse` is in `repSet`. -/
def inRotOrbit (repSet : BitSet) : Nat → List Bool → Bool
  | 0, _ => false
  | k + 1, y => repSet.mem y || inRotOrbit repSet k (rot1 y)

def inDihedralOrbit (repSet : BitSet) (m : Nat) (y : List Bool) : Bool :=
  inRotOrbit repSet m y || inRotOrbit repSet m y.reverse

def rotN : Nat → List Bool → List Bool
  | 0, y => y
  | k + 1, y => rotN k (rot1 y)

theorem inRotOrbit_exists (repSet : BitSet) :
    ∀ (k : Nat) (y : List Bool), inRotOrbit repSet k y = true →
      ∃ j : Nat, repSet.mem (rotN j y) = true
  | 0, _, h => by cases h
  | k + 1, y, h => by
    simp only [inRotOrbit, Bool.or_eq_true] at h
    rcases h with h0 | hrest
    · exact ⟨0, h0⟩
    · rcases inRotOrbit_exists repSet k (rot1 y) hrest with ⟨j, hj⟩
      exact ⟨j + 1, hj⟩

theorem rotN_mem_cyclic (m : Nat) (hm : m ≥ 2) :
    ∀ (j : Nat) (x : List Bool), x ∈ cyclicStates m → rotN j x ∈ cyclicStates m
  | 0, x, hx => hx
  | j + 1, x, hx => by
    have ⟨hl, hv⟩ := (mem_cyclicStates_iff m x).mp hx
    have h1 : rot1 x ∈ cyclicStates m :=
      (mem_cyclicStates_iff m _).mpr ⟨by rw [rot1_length, hl], by rw [validCyclicCol_rot1 (hl ▸ hm), hv]⟩
    exact rotN_mem_cyclic m hm j (rot1 x) h1

theorem rotN_eval_eq (m : Nat) (hm : m ≥ 2) (v : List Bool → Nat)
    (hrot : ∀ y ∈ cyclicStates m, v (rot1 y) = v y) :
    ∀ (j : Nat) (x : List Bool), x ∈ cyclicStates m → v (rotN j x) = v x
  | 0, _, _ => rfl
  | j + 1, x, hx => by
    have ⟨hl, hv⟩ := (mem_cyclicStates_iff m x).mp hx
    have h1 : rot1 x ∈ cyclicStates m :=
      (mem_cyclicStates_iff m _).mpr ⟨by rw [rot1_length, hl], by rw [validCyclicCol_rot1 (hl ▸ hm), hv]⟩
    rw [rotN, rotN_eval_eq m hm v hrot j (rot1 x) h1, hrot x hx]

theorem rotN_matVec_eq (m : Nat) (hm : m ≥ 2) (v : List Bool → Nat)
    (hrot : ∀ y ∈ cyclicStates m, v (rot1 y) = v y) :
    ∀ (j : Nat) (x : List Bool), x ∈ cyclicStates m →
      matVecL (cyclicStates m) T_compat v (rotN j x) = matVecL (cyclicStates m) T_compat v x
  | 0, _, _ => rfl
  | j + 1, x, hx => by
    have ⟨hl, hv⟩ := (mem_cyclicStates_iff m x).mp hx
    have h1 : rot1 x ∈ cyclicStates m :=
      (mem_cyclicStates_iff m _).mpr ⟨by rw [rot1_length, hl], by rw [validCyclicCol_rot1 (hl ▸ hm), hv]⟩
    rw [rotN, rotN_matVec_eq m hm v hrot j (rot1 x) h1, matVec_cyclic_rot1_invar m hm v hrot hx]

/-! ### 5. Master Soundness Theorems (Connect Pure Kernel Bool Checks to `Bounds.lean`!) -/

theorem open_cert_up_sound (m Q P vMin S_v : Nat) (t : BT) (repSet : BitSet)
    (hsh : t.checkOpenShape false m = true)
    (hsum : t.sumLeaves ≤ S_v)
    (hleaves : t.allLeaves (fun y v =>
      Nat.ble vMin v &&
      (t.eval y.reverse == v) &&
      (repSet.mem y || repSet.mem y.reverse)) [] = true)
    (hreps : checkRepSetUp Q P t [] repSet = true) :
    (∀ x ∈ openStates m, vMin ≤ t.eval x) ∧
    (sumList t.eval (openStates m) ≤ S_v) ∧
    (∀ x ∈ openStates m, Q * matVecL (openStates m) T_compat t.eval x ≤ P * t.eval x) := by
  have hall := BT.allLeaves_open_states m t _ hsh hleaves
  have hvMin : ∀ x ∈ openStates m, vMin ≤ t.eval x := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1
  have hrev_eq : ∀ x ∈ openStates m, t.eval x.reverse = t.eval x := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hSv : sumList t.eval (openStates m) ≤ S_v := by
    rw [← BT.sumLeaves_eq_openStates m t hsh]; exact hsum
  refine ⟨hvMin, hSv, ?_⟩
  intro x hx
  have hxlen : x.length = m := (mem_openStates_iff m x).mp hx |>.1
  have h := hall x hx
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hmem | hmem_rev
  · have hr := checkRepSetUp_sound Q P t repSet [] hreps x hmem
    simp only [List.reverse_nil, List.nil_append] at hr
    rwa [BT.sumCompat_eq_matVec_open m t hsh x hxlen] at hr
  · have hr := checkRepSetUp_sound Q P t repSet [] hreps x.reverse hmem_rev
    simp only [List.reverse_nil, List.nil_append] at hr
    rw [BT.sumCompat_eq_matVec_open m t hsh x.reverse (by simp [hxlen]),
        matVec_open_rev_invar m t.eval hrev_eq hx, hrev_eq x hx] at hr
    exact hr

theorem open_cert_lo_sound (m Q P wMax S_w : Nat) (t : BT) (repSet : BitSet)
    (hsh : t.checkOpenShape false m = true)
    (hsum : S_w ≤ t.sumLeaves)
    (hleaves : t.allLeaves (fun y v =>
      Nat.ble v wMax &&
      (t.eval y.reverse == v) &&
      (repSet.mem y || repSet.mem y.reverse)) [] = true)
    (hreps : checkRepSetLo Q P t [] repSet = true) :
    (∀ x ∈ openStates m, t.eval x ≤ wMax) ∧
    (S_w ≤ sumList t.eval (openStates m)) ∧
    (∀ x ∈ openStates m, P * t.eval x ≤ Q * matVecL (openStates m) T_compat t.eval x) := by
  have hall := BT.allLeaves_open_states m t _ hsh hleaves
  have hwMax : ∀ x ∈ openStates m, t.eval x ≤ wMax := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1
  have hrev_eq : ∀ x ∈ openStates m, t.eval x.reverse = t.eval x := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hSw : S_w ≤ sumList t.eval (openStates m) := by
    rw [← BT.sumLeaves_eq_openStates m t hsh]; exact hsum
  refine ⟨hwMax, hSw, ?_⟩
  intro x hx
  have hxlen : x.length = m := (mem_openStates_iff m x).mp hx |>.1
  have h := hall x hx
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hmem | hmem_rev
  · have hr := checkRepSetLo_sound Q P t repSet [] hreps x hmem
    simp only [List.reverse_nil, List.nil_append] at hr
    rwa [BT.sumCompat_eq_matVec_open m t hsh x hxlen] at hr
  · have hr := checkRepSetLo_sound Q P t repSet [] hreps x.reverse hmem_rev
    simp only [List.reverse_nil, List.nil_append] at hr
    rw [BT.sumCompat_eq_matVec_open m t hsh x.reverse (by simp [hxlen]),
        matVec_open_rev_invar m t.eval hrev_eq hx, hrev_eq x hx] at hr
    exact hr

theorem cyclic_cert_up_sound (m Q P vMin S_v : Nat) (hm : m ≥ 2) (t : BT) (repSet : BitSet)
    (hsh : t.checkCyclicShape m = true)
    (hsum : t.sumLeaves ≤ S_v)
    (hleaves : t.allLeaves (fun y v =>
      Nat.ble vMin v &&
      (t.eval (rot1 y) == v) &&
      (t.eval y.reverse == v) &&
      inDihedralOrbit repSet m y) [] = true)
    (hreps : checkRepSetUp Q P t [] repSet = true) :
    (∀ x ∈ cyclicStates m, vMin ≤ t.eval x) ∧
    (sumList t.eval (cyclicStates m) ≤ S_v) ∧
    (∀ x ∈ cyclicStates m, Q * matVecL (cyclicStates m) T_compat t.eval x ≤ P * t.eval x) := by
  have hall := BT.allLeaves_cyclic_states m t _ hsh hleaves
  have hvMin : ∀ x ∈ cyclicStates m, vMin ≤ t.eval x := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1.1
  have hrot_eq : ∀ x ∈ cyclicStates m, t.eval (rot1 x) = t.eval x := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2
  have hrev_eq : ∀ x ∈ cyclicStates m, t.eval x.reverse = t.eval x := by
    intro x hx
    have h := hall x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hSv : sumList t.eval (cyclicStates m) ≤ S_v := by
    rw [← BT.sumLeaves_eq_cyclicStates m t hsh]; exact hsum
  refine ⟨hvMin, hSv, ?_⟩
  intro x hx
  have hxlen : x.length = m := (mem_cyclicStates_iff m x).mp hx |>.1
  have h := hall x hx
  simp only [Bool.and_eq_true, inDihedralOrbit, Bool.or_eq_true] at h
  rcases h.2 with hrot_orb | hrev_orb
  · rcases inRotOrbit_exists repSet m x hrot_orb with ⟨j, hj⟩
    have hr := checkRepSetUp_sound Q P t repSet [] hreps (rotN j x) hj
    simp only [List.reverse_nil, List.nil_append] at hr
    have hrmem := rotN_mem_cyclic m hm j x hx
    have hrlen : (rotN j x).length = m := (mem_cyclicStates_iff m _).mp hrmem |>.1
    rw [BT.sumCompat_eq_matVec_cyclic m t hsh (rotN j x) hrlen,
        rotN_matVec_eq m hm t.eval hrot_eq j x hx,
        rotN_eval_eq m hm t.eval hrot_eq j x hx] at hr
    exact hr
  · rcases inRotOrbit_exists repSet m x.reverse hrev_orb with ⟨j, hj⟩
    have hr := checkRepSetUp_sound Q P t repSet [] hreps (rotN j x.reverse) hj
    simp only [List.reverse_nil, List.nil_append] at hr
    have hxrev_mem : x.reverse ∈ cyclicStates m :=
      (mem_cyclicStates_iff m _).mpr ⟨by simp [hxlen], by
        rw [validCyclicCol_reverse (hxlen ▸ hm)]
        exact (mem_cyclicStates_iff m x).mp hx |>.2⟩
    have hrmem := rotN_mem_cyclic m hm j x.reverse hxrev_mem
    have hrlen : (rotN j x.reverse).length = m := (mem_cyclicStates_iff m _).mp hrmem |>.1
    rw [BT.sumCompat_eq_matVec_cyclic m t hsh (rotN j x.reverse) hrlen,
        rotN_matVec_eq m hm t.eval hrot_eq j x.reverse hxrev_mem,
        rotN_eval_eq m hm t.eval hrot_eq j x.reverse hxrev_mem,
        matVec_cyclic_rev_invar m hm t.eval hrev_eq hx,
        hrev_eq x hx] at hr
    exact hr

/-- Fast O(1)-search orbit verification using an explicit per-leaf witness tree `wt`:
    at each leaf `y` with value `v` and witness `code = 2*k + (if doRev then 1 else 0)`,
    checks directly that `rotN k (if doRev then y.reverse else y) ∈ repSet`! -/
def checkDihedralCode (repSet : BitSet) (code : Nat) (y : List Bool) : Bool :=
  if code % 2 == 0 then
    repSet.mem (rotN (code / 2) y)
  else
    repSet.mem (rotN (code / 2) y.reverse)

theorem checkDihedralCode_sound (repSet : BitSet) (code : Nat) (y : List Bool)
    (h : checkDihedralCode repSet code y = true) :
    (∃ j : Nat, repSet.mem (rotN j y) = true) ∨
    (∃ j : Nat, repSet.mem (rotN j y.reverse) = true) := by
  unfold checkDihedralCode at h
  by_cases he : (code % 2 == 0) = true
  · rw [if_pos he] at h; exact Or.inl ⟨code / 2, h⟩
  · rw [if_neg he] at h; exact Or.inr ⟨code / 2, h⟩

def BT.allLeavesWit (pred : List Bool → Nat → Nat → Bool) (revPath : List Bool) : BT → BT → Bool
  | .leaf v, .leaf w => pred revPath.reverse v w
  | .only0 l, .only0 wl => BT.allLeavesWit pred (false :: revPath) l wl
  | .both l r, .both wl wr =>
      BT.allLeavesWit pred (false :: revPath) l wl && BT.allLeavesWit pred (true :: revPath) r wr
  | _, _ => false

theorem BT.allLeavesWit_sound_open (pred : List Bool → Nat → Nat → Bool) :
    ∀ (prevOne : Bool) (m : Nat) (t wt : BT) (revPath : List Bool),
      t.checkOpenShape prevOne m = true →
      BT.allLeavesWit pred revPath t wt = true →
      ∀ (y : List Bool), y.length = m → validOpenFrom prevOne y = true →
        ∃ w : Nat, pred (revPath.reverse ++ y) (t.eval y) w = true
  | _, 0, .leaf v, .leaf w, revPath, _, hall, y, hy, _ => by
    cases y with
    | nil => exact ⟨w, by simpa [BT.eval] using hall⟩
    | cons _ _ => simp at hy
  | true, k + 1, .only0 l, .only0 wl, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases b
      · have heq : (false :: revPath).reverse ++ bs = revPath.reverse ++ (false :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact BT.allLeavesWit_sound_open pred false k l wl (false :: revPath) hsh hall bs (by simp at hy; omega) hv
      · cases hv
  | false, k + 1, .both l r, .both wl wr, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      simp only [BT.checkOpenShape, Bool.and_eq_true] at hsh
      simp only [BT.allLeavesWit, Bool.and_eq_true] at hall
      cases b
      · have heq : (false :: revPath).reverse ++ bs = revPath.reverse ++ (false :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact BT.allLeavesWit_sound_open pred false k l wl (false :: revPath) hsh.1 hall.1 bs (by simp at hy; omega) hv
      · simp only [validOpenFrom, Bool.not_false, Bool.true_and] at hv
        have heq : (true :: revPath).reverse ++ bs = revPath.reverse ++ (true :: bs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← heq]
        exact BT.allLeavesWit_sound_open pred true k r wr (true :: revPath) hsh.2 hall.2 bs (by simp at hy; omega) hv
  | _, 0, .leaf _, .only0 _, _, _, hall, _, _, _ => by cases hall
  | _, 0, .leaf _, .both _ _, _, _, hall, _, _, _ => by cases hall
  | _, 0, .only0 _, _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | _, 0, .both _ _, _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | _, _ + 1, .leaf _, _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | false, _ + 1, .only0 _, _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | true, _ + 1, .both _ _, _, _, h, _, _, _, _ => by simp [BT.checkOpenShape] at h
  | true, _ + 1, .only0 _, .leaf _, _, _, hall, _, _, _ => by cases hall
  | true, _ + 1, .only0 _, .both _ _, _, _, hall, _, _, _ => by cases hall
  | false, _ + 1, .both _ _, .leaf _, _, _, hall, _, _, _ => by cases hall
  | false, _ + 1, .both _ _, .only0 _, _, _, hall, _, _, _ => by cases hall

theorem BT.allLeavesWit_sound_openEndZero (pred : List Bool → Nat → Nat → Bool) :
    ∀ (prevOne : Bool) (m : Nat) (t wt : BT) (revPath : List Bool),
      t.checkOpenEndZeroShape prevOne m = true →
      BT.allLeavesWit pred revPath t wt = true →
      ∀ (y : List Bool), y.length = m → validOpenEndZero prevOne y = true →
        ∃ w : Nat, pred (revPath.reverse ++ y) (t.eval y) w = true
  | _, 0, .leaf v, .leaf w, revPath, _, hall, y, hy, _ => by
    cases y with
    | nil => exact ⟨w, by simpa [BT.eval] using hall⟩
    | cons _ _ => simp at hy
  | _, 1, .only0 (.leaf v), .only0 (.leaf w), revPath, _, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | cons _ _ => simp at hy
      | nil =>
        cases b
        · simp only [BT.allLeavesWit, List.reverse_cons] at hall
          exact ⟨w, by simpa [BT.eval] using hall⟩
        · cases hv
  | true, k + 2, .only0 l, .only0 wl, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | nil => simp at hy
      | cons b2 r2 =>
        have hlen : (b2 :: r2).length = k + 1 := by simp only [List.length_cons] at hy ⊢; omega
        cases b
        · have heq : (false :: revPath).reverse ++ (b2 :: r2) = revPath.reverse ++ (false :: b2 :: r2) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [← heq]
          exact BT.allLeavesWit_sound_openEndZero pred false (k + 1) l wl (false :: revPath)
            hsh hall (b2 :: r2) hlen hv
        · cases hv
  | false, k + 2, .both l r, .both wl wr, revPath, hsh, hall, y, hy, hv => by
    cases y with
    | nil => simp at hy
    | cons b bs =>
      cases bs with
      | nil => simp at hy
      | cons b2 r2 =>
        have hlen : (b2 :: r2).length = k + 1 := by simp only [List.length_cons] at hy ⊢; omega
        simp only [BT.checkOpenEndZeroShape, Bool.and_eq_true] at hsh
        simp only [BT.allLeavesWit, Bool.and_eq_true] at hall
        cases b
        · have heq : (false :: revPath).reverse ++ (b2 :: r2) = revPath.reverse ++ (false :: b2 :: r2) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [← heq]
          exact BT.allLeavesWit_sound_openEndZero pred false (k + 1) l wl (false :: revPath)
            hsh.1 hall.1 (b2 :: r2) hlen hv
        · simp only [validOpenEndZero, Bool.not_false, Bool.true_and] at hv
          have heq : (true :: revPath).reverse ++ (b2 :: r2) = revPath.reverse ++ (true :: b2 :: r2) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [← heq]
          exact BT.allLeavesWit_sound_openEndZero pred true (k + 1) r wr (true :: revPath)
            hsh.2 hall.2 (b2 :: r2) hlen hv
  | _, 0, .leaf _, .only0 _, _, _, hall, _, _, _ => by cases hall
  | _, 0, .leaf _, .both _ _, _, _, hall, _, _, _ => by cases hall
  | _, 0, .only0 _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 0, .both _ _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .leaf _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.only0 _), _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.both _ _), _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .both _ _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | _, 1, .only0 (.leaf _), .leaf _, _, _, hall, _, _, _ => by cases hall
  | _, 1, .only0 (.leaf _), .both _ _, _, _, hall, _, _, _ => by cases hall
  | _, 1, .only0 (.leaf _), .only0 (.only0 _), _, _, hall, _, _, _ => by cases hall
  | _, 1, .only0 (.leaf _), .only0 (.both _ _), _, _, hall, _, _, _ => by cases hall
  | _, _ + 2, .leaf _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | false, _ + 2, .only0 _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | true, _ + 2, .both _ _, _, _, h, _, _, _, _ => by simp [BT.checkOpenEndZeroShape] at h
  | true, _ + 2, .only0 _, .leaf _, _, _, hall, _, _, _ => by cases hall
  | true, _ + 2, .only0 _, .both _ _, _, _, hall, _, _, _ => by cases hall
  | false, _ + 2, .both _ _, .leaf _, _, _, hall, _, _, _ => by cases hall
  | false, _ + 2, .both _ _, .only0 _, _, _, hall, _, _, _ => by cases hall

theorem BT.allLeavesWit_cyclic_states (m : Nat) (t wt : BT) (pred : List Bool → Nat → Nat → Bool)
    (hsh : t.checkCyclicShape m = true) (hall : BT.allLeavesWit pred [] t wt = true) :
    ∀ y ∈ cyclicStates m, ∃ w : Nat, pred y (t.eval y) w = true := by
  cases m with
  | zero => cases hsh
  | succ m1 =>
    cases m1 with
    | zero => cases hsh
    | succ m2 =>
      cases t with
      | leaf _ => cases hsh
      | only0 _ => cases hsh
      | both l r =>
        cases wt with
        | leaf _ => cases hall
        | only0 _ => cases hall
        | both wl wr =>
          simp only [BT.checkCyclicShape, Bool.and_eq_true] at hsh
          simp only [BT.allLeavesWit, Bool.and_eq_true] at hall
          intro y hy
          have ⟨hlen, hv⟩ := (mem_cyclicStates_iff (m2 + 2) y).mp hy
          cases y with
          | nil => simp at hlen
          | cons b bs =>
            have hbs_len : bs.length = m2 + 1 := by simp at hlen; omega
            cases b
            · have hvo : validOpenFrom false bs = true := by
                rw [validOpenFrom_false_eq]
                simp only [validCyclicCol, validOpenCol_cons_false, List.headD, Bool.false_and,
                  Bool.not_false, Bool.and_true] at hv
                exact hv
              rcases BT.allLeavesWit_sound_open pred false (m2 + 1) l wl [false] hsh.1 hall.1 bs hbs_len hvo with ⟨w, hw⟩
              exact ⟨w, by simpa [BT.eval] using hw⟩
            · have hvo : validOpenEndZero true bs = true := by
                rw [validOpenEndZero_eq_open_and_last true bs (by omega)]
                have hgl : (true :: bs).getLastD false = bs.getLastD false := by
                  cases bs with
                  | nil => simp at hbs_len
                  | cons _ _ => simp [List.getLastD]
                have hopen : validOpenCol (true :: bs) = validOpenFrom true bs := by
                  have := validOpenFrom_false_eq (true :: bs)
                  simp only [validOpenFrom, Bool.not_false, Bool.true_and] at this
                  exact this.symm
                simp only [validCyclicCol, List.headD, Bool.true_and, hgl, hopen] at hv
                exact hv
              rcases BT.allLeavesWit_sound_openEndZero pred true (m2 + 1) r wr [true] hsh.2 hall.2 bs hbs_len hvo with ⟨w, hw⟩
              exact ⟨w, by simpa [BT.eval] using hw⟩

theorem cyclic_cert_up_wit_sound (m Q P vMin S_v : Nat) (hm : m ≥ 2) (t wt : BT) (repSet : BitSet)
    (hsh : t.checkCyclicShape m = true)
    (hsum : t.sumLeaves ≤ S_v)
    (hleaves : BT.allLeavesWit (fun y v w =>
      Nat.ble vMin v &&
      (t.eval (rot1 y) == v) &&
      (t.eval y.reverse == v) &&
      checkDihedralCode repSet w y) [] t wt = true)
    (hreps : checkRepSetUp Q P t [] repSet = true) :
    (∀ x ∈ cyclicStates m, vMin ≤ t.eval x) ∧
    (sumList t.eval (cyclicStates m) ≤ S_v) ∧
    (∀ x ∈ cyclicStates m, Q * matVecL (cyclicStates m) T_compat t.eval x ≤ P * t.eval x) := by
  have hall := BT.allLeavesWit_cyclic_states m t wt _ hsh hleaves
  have hvMin : ∀ x ∈ cyclicStates m, vMin ≤ t.eval x := by
    intro x hx
    rcases hall x hx with ⟨_, h⟩
    simp only [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1.1
  have hrot_eq : ∀ x ∈ cyclicStates m, t.eval (rot1 x) = t.eval x := by
    intro x hx
    rcases hall x hx with ⟨_, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2
  have hrev_eq : ∀ x ∈ cyclicStates m, t.eval x.reverse = t.eval x := by
    intro x hx
    rcases hall x hx with ⟨_, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hSv : sumList t.eval (cyclicStates m) ≤ S_v := by
    rw [← BT.sumLeaves_eq_cyclicStates m t hsh]; exact hsum
  refine ⟨hvMin, hSv, ?_⟩
  intro x hx
  have hxlen : x.length = m := (mem_cyclicStates_iff m x).mp hx |>.1
  rcases hall x hx with ⟨w, h⟩
  simp only [Bool.and_eq_true] at h
  rcases checkDihedralCode_sound repSet w x h.2 with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hr := checkRepSetUp_sound Q P t repSet [] hreps (rotN j x) hj
    simp only [List.reverse_nil, List.nil_append] at hr
    have hrmem := rotN_mem_cyclic m hm j x hx
    have hrlen : (rotN j x).length = m := (mem_cyclicStates_iff m _).mp hrmem |>.1
    rw [BT.sumCompat_eq_matVec_cyclic m t hsh (rotN j x) hrlen,
        rotN_matVec_eq m hm t.eval hrot_eq j x hx,
        rotN_eval_eq m hm t.eval hrot_eq j x hx] at hr
    exact hr
  · have hr := checkRepSetUp_sound Q P t repSet [] hreps (rotN j x.reverse) hj
    simp only [List.reverse_nil, List.nil_append] at hr
    have hxrev_mem : x.reverse ∈ cyclicStates m :=
      (mem_cyclicStates_iff m _).mpr ⟨by simp [hxlen], by
        rw [validCyclicCol_reverse (hxlen ▸ hm)]
        exact (mem_cyclicStates_iff m x).mp hx |>.2⟩
    have hrmem := rotN_mem_cyclic m hm j x.reverse hxrev_mem
    have hrlen : (rotN j x.reverse).length = m := (mem_cyclicStates_iff m _).mp hrmem |>.1
    rw [BT.sumCompat_eq_matVec_cyclic m t hsh (rotN j x.reverse) hrlen,
        rotN_matVec_eq m hm t.eval hrot_eq j x.reverse hxrev_mem,
        rotN_eval_eq m hm t.eval hrot_eq j x.reverse hxrev_mem,
        matVec_cyclic_rev_invar m hm t.eval hrev_eq hx,
        hrev_eq x hx] at hr
    exact hr

end HardSquare

/-
  HardCube3D/PureKernel3D.lean
  100% PURE LEAN 4 KERNEL 3D VERIFICATION:
    ZERO `sorry`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`.
    Every theorem in this file depends ONLY on `[propext, Classical.choice, Quot.sound]`.

  Proves:
    1. Exact first-principles 3D counts (OEIS A292702):
         `G 1 1 1 = 2`, `G 2 1 1 = 3`, `G 2 2 1 = 7`, `G 2 2 2 = 35`,
         `G 3 3 1 = 63`, `G 2 2 3 = 181`, `G 3 3 2 = 2021`, `G 3 3 3 = 70633`.
    2. Pure-Kernel 3D Lower Bound (`Open 3×3 / Open 3×1 + Cyl 1×4`, 75 total states):
         `∃ N0, ∀ N ≥ N0, 1429193 ^ (N^3) ≤ 1000000 ^ (N^3) * G N N N`
       and strict refutation of `κ_3 ≤ √2` (`C_3(1) > 1/2`):
         `∃ N0, ∀ N ≥ N0, 2 ^ (N^3) ≤ G N N N * G N N N`.
    3. Pure-Kernel 3D Upper Bound (`Torus 2×2`, `|S| = 7` states):
         `∃ N0, ∀ N ≥ N0, 1000000 ^ (N^3) * G N N N ≤ 1506903 ^ (N^3)`.
-/

import HardCube3D.Bounds3D

namespace HardCube3D.PureKernel

open HardSquare HardCube3D

/-! ### 0. Structurally Recursive List Helpers for Instant Pure-Kernel Reduction -/

/-- Structurally recursive lookup on an association list (reduces cleanly in kernel). -/
def assocLookup (pairs : List (Nat × Nat)) (k : Nat) : Nat :=
  match pairs with
  | [] => 0
  | (a, v) :: rest => if a == k then v else assocLookup rest k

/-- Pure-kernel transfer identities for `G a b 2` and `G a b 3`. -/
theorem quadOnes_one_eq_sum_matVec (S : List Nat) (hnd : S.Nodup) (T : Nat → Nat → Nat) :
    quadOnesL S (matPowL S T 1) = sumList (matVecL S T (fun _ => 1)) S := by
  unfold quadOnesL matVecL
  apply sumList_congr; intro x _
  apply sumList_congr; intro y hy
  have h1 : matPowL S T 1 x y = T x y := by
    simp only [matPowL]
    exact matMulL_id_right hnd T x hy
  rw [h1, Nat.mul_one]

theorem quadOnes_two_eq_sum_matVec2 (S : List Nat) (hnd : S.Nodup) (T : Nat → Nat → Nat) :
    quadOnesL S (matPowL S T 2) = sumList (matVecL S T (matVecL S T (fun _ => 1))) S := by
  unfold quadOnesL matVecL
  apply sumList_congr; intro x _
  have h1 : sumList (fun y => matPowL S T 2 x y) S =
      sumList (fun y => sumList (fun r => T x r * T r y) S) S := by
    apply sumList_congr; intro y hy
    simp only [matPowL, matMulL]
    apply sumList_congr; intro r _
    change T x r * matMulL S T matId r y = T x r * T r y
    rw [matMulL_id_right hnd T r hy]
  rw [h1, sumList_comm]
  apply sumList_congr; intro r _
  rw [← sumList_mul_left]
  apply sumList_congr; intro y _
  rw [Nat.mul_one]

/-! ### 1. Exact First-Principles 3D Independent-Set Counts (OEIS A292702) -/

theorem G_1_1_1 : G 1 1 1 = 2 := by decide
theorem G_2_1_1 : G 2 1 1 = 3 := by decide
theorem G_2_2_1 : G 2 2 1 = 7 := by decide
theorem G_2_2_2 : G 2 2 2 = 35 := by decide

theorem G_2_2_3 : G 2 2 3 = 181 := by
  unfold G
  rw [G3D_eq_transfer 2 2 2 false false, quadOnes_two_eq_sum_matVec2 _ (validSlices_nodup 2 2 false false)]
  decide

def pk_open3x3_list : List Nat :=
  [0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 20, 21, 32, 33, 34, 40, 42, 64, 65, 66, 68, 69, 80, 81, 84, 85, 96, 97, 98, 128, 129, 130, 132, 133, 136, 138, 140, 160, 161, 162, 168, 170, 256, 257, 258, 260, 261, 264, 266, 268, 272, 273, 276, 277, 320, 321, 322, 324, 325, 336, 337, 340, 341]

set_option maxRecDepth 4096 in
theorem validSlices_3_3_eq : validSlices 3 3 false false = pk_open3x3_list := by
  decide

theorem G_3_3_1 : G 3 3 1 = 63 := by
  unfold G
  rw [G3D_one_c_eq_validSlices_len 3 3 false false, validSlices_3_3_eq]
  decide

set_option maxRecDepth 8192 in
theorem G_3_3_2 : G 3 3 2 = 2021 := by
  unfold G
  rw [G3D_eq_transfer 3 3 1 false false, quadOnes_one_eq_sum_matVec _ (validSlices_nodup 3 3 false false)]
  rw [validSlices_3_3_eq]
  decide

def pk_open3x3_deg : List (Nat × Nat) :=
  [(0, 63), (1, 42), (2, 50), (4, 42), (5, 30), (8, 50), (10, 42), (12, 32), (16, 47), (17, 34), (20, 34), (21, 26), (32, 50), (33, 32), (34, 42), (40, 41), (42, 36), (64, 42), (65, 30), (66, 32), (68, 29), (69, 22), (80, 34), (81, 26), (84, 25), (85, 20), (96, 32), (97, 22), (98, 26), (128, 50), (129, 32), (130, 41), (132, 32), (133, 22), (136, 42), (138, 36), (140, 26), (160, 42), (161, 26), (162, 36), (168, 36), (170, 32), (256, 42), (257, 29), (258, 32), (260, 30), (261, 22), (264, 32), (266, 26), (268, 22), (272, 34), (273, 25), (276, 26), (277, 20), (320, 30), (321, 22), (322, 22), (324, 22), (325, 17), (336, 26), (337, 20), (340, 20), (341, 16)]

set_option maxRecDepth 8192 in
theorem pk_open3x3_deg_ok : ∀ x ∈ pk_open3x3_list,
    matVecL pk_open3x3_list T_bitCompat (fun _ => 1) x = assocLookup pk_open3x3_deg x := by
  intro x hx
  have hall : (pk_open3x3_list.all (fun y =>
      decide (matVecL pk_open3x3_list T_bitCompat (fun _ => 1) y = assocLookup pk_open3x3_deg y))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx)

set_option maxRecDepth 8192 in
theorem G_3_3_3 : G 3 3 3 = 70633 := by
  unfold G
  rw [G3D_eq_transfer 3 3 2 false false, quadOnes_two_eq_sum_matVec2 _ (validSlices_nodup 3 3 false false)]
  rw [validSlices_3_3_eq]
  have hsum_eq : sumList (matVecL pk_open3x3_list T_bitCompat (matVecL pk_open3x3_list T_bitCompat (fun _ => 1))) pk_open3x3_list =
      sumList (matVecL pk_open3x3_list T_bitCompat (assocLookup pk_open3x3_deg)) pk_open3x3_list := by
    apply sumList_congr; intro x _
    unfold matVecL
    apply sumList_congr; intro y hy
    change T_bitCompat x y * matVecL pk_open3x3_list T_bitCompat (fun _ => 1) y =
           T_bitCompat x y * assocLookup pk_open3x3_deg y
    rw [pk_open3x3_deg_ok y hy]
  rw [hsum_eq]
  decide

/-! ### 2. Pure-Kernel 3D Lower Bound (`Open 3×3 / Open 3×1 + Cyl 1×4`, ZERO `native_decide`) -/

def pk_open3x3_pairs : List (Nat × Nat) :=
  pk_open3x3_list.zip
    [1000000000, 717980392, 788416874, 717980392, 542266260, 788416874, 655364563, 546731678,
     773961353, 592066877, 592066877, 471642046, 788416874, 546731678, 655364563, 642156764,
     557172689, 717980392, 542266260, 546731678, 529940987, 418490711, 592066877, 471642046,
     459664908, 378784905, 546731678, 399733074, 441189885, 788416874, 546731678, 642156764,
     546731678, 399733074, 655364563, 557172689, 441189885, 655364563, 441189885, 557172689,
     557172689, 490853932, 717980392, 529940987, 546731678, 542266260, 418490711, 546731678,
     441189885, 399733074, 592066877, 459664908, 471642046, 378784905, 542266260, 418490711,
     399733074, 418490711, 335804919, 471642046, 378784905, 378784905, 313308489]
def pk_open3x3_vec : Nat → Nat := assocLookup pk_open3x3_pairs

def pk_open3x1_pairs : List (Nat × Nat) :=
  [(0, 1000000000), (1, 678001976), (2, 784081693), (4, 678001976), (5, 491295616)]
def pk_open3x1_vec : Nat → Nat := assocLookup pk_open3x1_pairs

def pk_cyl1x4_pairs : List (Nat × Nat) :=
  [(0, 1000000000), (1, 740597152), (2, 740597152), (4, 740597152),
   (5, 596968283), (8, 740597152), (10, 596968283)]
def pk_cyl1x4_vec : Nat → Nat := assocLookup pk_cyl1x4_pairs

def pk_torus2x2_pairs : List (Nat × Nat) :=
  [(0, 1000000000), (1, 740597152), (2, 740597152), (4, 740597152),
   (6, 596968283), (8, 740597152), (9, 596968283)]
def pk_torus2x2_vec : Nat → Nat := assocLookup pk_torus2x2_pairs

theorem pk_open3x3_wmax : ∀ x ∈ validSlices 3 3 false false, pk_open3x3_vec x ≤ 1000000000 := by
  rw [validSlices_3_3_eq]
  intro x hx
  have h : (pk_open3x3_list.all (fun y => decide (pk_open3x3_vec y ≤ 1000000000))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_open3x3_sum : 34403740539 ≤ sumList pk_open3x3_vec (validSlices 3 3 false false) := by
  rw [validSlices_3_3_eq]; decide

theorem pk_open3x3_cw : ∀ x ∈ validSlices 3 3 false false,
    34403740509 * pk_open3x3_vec x ≤
    1000000000 * matVecL (validSlices 3 3 false false) T_bitCompat pk_open3x3_vec x := by
  rw [validSlices_3_3_eq]
  intro x hx
  have h : (pk_open3x3_list.all (fun y =>
      decide (34403740509 * pk_open3x3_vec y ≤
              1000000000 * matVecL pk_open3x3_list T_bitCompat pk_open3x3_vec y))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_open3x1_vmin : ∀ x ∈ validSlices 3 1 false false, 491295616 ≤ pk_open3x1_vec x := by
  intro x hx
  have h : ((validSlices 3 1 false false).all (fun y => decide (491295616 ≤ pk_open3x1_vec y))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_open3x1_sum : sumList pk_open3x1_vec (validSlices 3 1 false false) ≤ 3631381261 := by decide

theorem pk_open3x1_cw : ∀ x ∈ validSlices 3 1 false false,
    1000000000 * matVecL (validSlices 3 1 false false) T_bitCompat pk_open3x1_vec x ≤
    3631381263 * pk_open3x1_vec x := by
  intro x hx
  have h : ((validSlices 3 1 false false).all (fun y =>
      decide (1000000000 * matVecL (validSlices 3 1 false false) T_bitCompat pk_open3x1_vec y ≤
              3631381263 * pk_open3x1_vec y))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_cyl1x4_vmin : ∀ x ∈ validSlices 1 4 false true, 596968283 ≤ pk_cyl1x4_vec x := by
  intro x hx
  have h : ((validSlices 1 4 false true).all (fun y => decide (596968283 ≤ pk_cyl1x4_vec y))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_cyl1x4_sum : sumList pk_cyl1x4_vec (validSlices 1 4 false true) ≤ 5156325174 := by decide

theorem pk_cyl1x4_cw : ∀ x ∈ validSlices 1 4 false true,
    1000000000 * matVecL (validSlices 1 4 false true) T_bitCompat pk_cyl1x4_vec x ≤
    5156325177 * pk_cyl1x4_vec x := by
  intro x hx
  have h : ((validSlices 1 4 false true).all (fun y =>
      decide (1000000000 * matVecL (validSlices 1 4 false true) T_bitCompat pk_cyl1x4_vec y ≤
              5156325177 * pk_cyl1x4_vec y))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_torus2x2_vmin : ∀ x ∈ validSlices 2 2 true true, 596968283 ≤ pk_torus2x2_vec x := by
  intro x hx
  have h : ((validSlices 2 2 true true).all (fun y => decide (596968283 ≤ pk_torus2x2_vec y))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem pk_torus2x2_sum : sumList pk_torus2x2_vec (validSlices 2 2 true true) ≤ 5156325174 := by decide

theorem pk_torus2x2_cw : ∀ x ∈ validSlices 2 2 true true,
    1000000000 * matVecL (validSlices 2 2 true true) T_bitCompat pk_torus2x2_vec x ≤
    5156325177 * pk_torus2x2_vec x := by
  intro x hx
  have h : ((validSlices 2 2 true true).all (fun y =>
      decide (1000000000 * matVecL (validSlices 2 2 true true) T_bitCompat pk_torus2x2_vec y ≤
              5156325177 * pk_torus2x2_vec y))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- **Pure-Kernel 3D Lower Bound (`κ_3 ≥ 1.429193`, ZERO `native_decide`):** -/
theorem pure_kernel_3d_lower_bound :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1429193 ^ (N * N * N) ≤ 1000000 ^ (N * N * N) * G N N N :=
  diagonal_lower_bound_3d_nat 0 0 2 (by decide)
    pk_open3x3_vec 34403740509 1000000000 1000000000 34403740539
    (by decide) (by decide) (by decide) (by decide) pk_open3x3_wmax pk_open3x3_sum pk_open3x3_cw
    pk_open3x1_vec 3631381263 1000000000 491295616 3631381261
    (by decide) (by decide) (by decide) (by decide) pk_open3x1_vmin pk_open3x1_sum pk_open3x1_cw
    pk_cyl1x4_vec 5156325177 1000000000 596968283 5156325174
    (by decide) (by decide) (by decide) (by decide) pk_cyl1x4_vmin pk_cyl1x4_sum pk_cyl1x4_cw
    1429193 1000000 (by decide) (by decide) (by decide)

/-- **Pure-Kernel Refutation of `κ_3 ≤ √2` (`C_3(1) > 1/2`, ZERO `native_decide`):** -/
theorem pure_kernel_3d_gt_sqrt2 :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      2 ^ (N * N * N) ≤ G N N N * G N N N := by
  obtain ⟨N0, hN0⟩ := pure_kernel_3d_lower_bound
  refine ⟨N0, fun N hN => ?_⟩
  have h := hN0 N hN
  have hsq := Nat.mul_le_mul h h
  have h2 : 2 * 1000000 ^ 2 ≤ 1429193 ^ 2 := by decide
  have hpow : (2 * 1000000 ^ 2) ^ (N * N * N) ≤ (1429193 ^ 2) ^ (N * N * N) :=
    nat_pow_le_pow_of_le h2
  have hlhs : (2 * 1000000 ^ 2) ^ (N * N * N) = (1000000 ^ (N * N * N) * 1000000 ^ (N * N * N)) * 2 ^ (N * N * N) := by
    rw [Nat.mul_pow, Nat.pow_two, Nat.mul_pow]; ac_rfl
  have hrhs : (1429193 ^ 2) ^ (N * N * N) = 1429193 ^ (N * N * N) * 1429193 ^ (N * N * N) := by
    rw [Nat.pow_two, Nat.mul_pow]
  have hcomb : (1000000 ^ (N * N * N) * 1000000 ^ (N * N * N)) * 2 ^ (N * N * N) ≤
      (1000000 ^ (N * N * N) * 1000000 ^ (N * N * N)) * (G N N N * G N N N) := by
    calc (1000000 ^ (N * N * N) * 1000000 ^ (N * N * N)) * 2 ^ (N * N * N)
        = (2 * 1000000 ^ 2) ^ (N * N * N) := hlhs.symm
      _ ≤ (1429193 ^ 2) ^ (N * N * N) := hpow
      _ = 1429193 ^ (N * N * N) * 1429193 ^ (N * N * N) := hrhs
      _ ≤ (1000000 ^ (N * N * N) * G N N N) * (1000000 ^ (N * N * N) * G N N N) := hsq
      _ = (1000000 ^ (N * N * N) * 1000000 ^ (N * N * N)) * (G N N N * G N N N) := by ac_rfl
  have hpos : 0 < 1000000 ^ (N * N * N) * 1000000 ^ (N * N * N) :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
  exact Nat.le_of_mul_le_mul_left hcomb hpos

/-- **Pure-Kernel 3D Upper Bound (`Torus 2×2`, `κ_3 ≤ 1.506903`, ZERO `native_decide`):** -/
theorem pure_kernel_3d_upper_bound_2x2 :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1000000 ^ (N * N * N) * G N N N ≤ 1506903 ^ (N * N * N) :=
  diagonal_upper_bound_3d_nat 1 1 (by decide) (by decide)
    pk_torus2x2_vec 5156325177 1000000000 596968283 5156325174
    (by decide) (by decide) (by decide) (by decide) pk_torus2x2_vmin pk_torus2x2_sum pk_torus2x2_cw
    1506903 1000000 (by decide) (by decide) (by decide)

/-! ### 3. Pure-Kernel Axiom Audit (ZERO `Lean.ofReduceBool`, ZERO `sorryAx`) -/
#print axioms G_1_1_1
#print axioms G_2_2_2
#print axioms G_3_3_1
#print axioms G_3_3_2
#print axioms G_3_3_3
#print axioms pure_kernel_3d_lower_bound
#print axioms pure_kernel_3d_gt_sqrt2
#print axioms pure_kernel_3d_upper_bound_2x2

end HardCube3D.PureKernel

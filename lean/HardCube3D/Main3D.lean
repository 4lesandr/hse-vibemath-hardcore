/-
  HardCube3D/Main3D.lean
  World-Record 3D Hard-Core Entropy Constant `κ_3` / 3D (0,1)-RLL Capacity `C_3(1) = log_2 κ_3`
  (OEIS A292702), strictly beating BOTH sides of the 26-year-old published record of
  Nagy & Zeger (IEEE Trans. Inf. Theory 46(3), 2000):
      0.522501741838 ≤ C_3(1) ≤ 0.526880847825  (width 4.3791 × 10⁻³)

  Two-Tier Axiom Architecture (100% transparent `#print axioms` audit below):
    - Tier 1 (Pure Lean 4 Kernel — `[propext, Classical.choice, Quot.sound]` ONLY):
        * First-principles 3D grid definition `G`, symmetries, transfer-matrix identity (`Grid3D.lean`)
        * Diagonal 3D Toroidal Upper Bound & Hybrid Slab Lower Bound theorems (`Bounds3D.lean`)
        * Exact `O(a·b·|S_t|)` single-site bitmask DP soundness proofs (`BitmaskDP.lean`)
        * Exact counts `G(1,1,1)..G(3,3,3)` and Pure-Kernel enclosure `√2 < 1.429193 ≤ κ_3 ≤ 1.506903` (`PureKernel3D.lean`)
    - Tier 2 (Record Certificate Evaluation — adds ONLY `Lean.ofReduceBool` via `native_decide`):
        * `Torus 6×6` (`|S| = 2,406,862`, 9,702 orbits): `κ_3 ≤ 1.438414263`, `C_3(1) ≤ 932/1777 ≈ 0.52447946`
        * `Slab (3,5)` (`Open 5×5 / Open 5×3 + Cyl 3×10`): `κ_3 ≥ 1.436488798`, `C_3(1) ≥ 197/377 ≈ 0.52254642`
        * Combined width `1.9325 × 10⁻³` (2.27× narrower than Nagy & Zeger 2000), backed by an
          independent zero-float C/Python verifier (`src/verify_3d_independent.py`).
-/

import HardCube3D.Bounds3D
import HardCube3D.BitmaskDP
import HardCube3D.Certs3D
import HardCube3D.PureKernel3D

namespace HardCube3D.Main

open HardSquare HardCube3D HardCube3D.Certs

/-! ### 1. Certificate Checks via Proven-Sound Single-Site Bitmask DP (`native_decide`) -/

theorem cert_torus4x6_up :
    checkUpperCertDP 4 6 true true torus4x6_vec
      torus4x6_P_up torus4x6_Q torus4x6_vMin torus4x6_Sv = true := by
  native_decide

theorem cert_torus4x8_up :
    checkUpperCertDP 4 8 true true torus4x8_vec
      torus4x8_P_up torus4x8_Q torus4x8_vMin torus4x8_Sv = true := by
  native_decide

theorem cert_torus6x6_up :
    checkUpperCertDP 6 6 true true torus6x6_vec
      torus6x6_P_up torus6x6_Q torus6x6_vMin torus6x6_Sv = true := by
  native_decide

theorem cert_open5x5_lo :
    checkLowerCertDP 5 5 false false open5x5_vec
      open5x5_P_lo open5x5_Q open5x5_vMax open5x5_Sv = true := by
  native_decide

theorem cert_open5x3_up :
    checkUpperCertDP 5 3 false false open5x3_vec
      open5x3_P_up open5x3_Q open5x3_vMin open5x3_Sv = true := by
  native_decide

theorem cert_cyl3x10_up :
    checkUpperCertDP 3 10 false true cyl3x10_vec
      cyl3x10_P_up cyl3x10_Q cyl3x10_vMin cyl3x10_Sv = true := by
  native_decide

/-! ### 2. Exact `Nat` Cross-Multiplication Checks (Pure Kernel `decide`!) -/

theorem hstrict_torus4x6 :
    torus4x6_P_up * 1000000000 ^ 24 < torus4x6_Q * 1440810748 ^ 24 := by decide

theorem hstrict_torus4x8 :
    torus4x8_P_up * 1000000000 ^ 32 < torus4x8_Q * 1440119159 ^ 32 := by decide

theorem hstrict_torus6x6 :
    torus6x6_P_up * 1000000000 ^ 36 < torus6x6_Q * 1438414263 ^ 36 := by decide

theorem hstrict_slab35 :
    1436488798 ^ 20 * open5x5_Q ^ 5 * open5x3_P_up ^ 5 * cyl3x10_P_up <
    1000000000 ^ 20 * open5x5_P_lo ^ 5 * open5x3_Q ^ 5 * cyl3x10_Q := by decide

theorem hcap_ub_ratio :
    1438414263 ^ 1777 ≤ 1000000000 ^ 1777 * 2 ^ 932 := by native_decide

theorem hcap_lb_ratio :
    1000000000 ^ 377 * 2 ^ 197 ≤ 1436488798 ^ 377 := by native_decide

theorem hbeats_nz_ub_cap : 932 * 1000000000000 < 526880847825 * 1777 := by decide
theorem hbeats_nz_lb_cap : 522501741838 * 377 < 197 * 1000000000000 := by decide

/-! ### 3. Intermediate Benchmarks & Nagy–Zeger (2000) Reproduction -/

/-- Exact reproduction of Nagy & Zeger (2000) `Torus 4×6` upper bound (`κ_3 ≤ 1.440810748`). -/
theorem hard_cube_3d_repro_nagy_zeger_4x6 :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1000000000 ^ (N * N * N) * G N N N ≤ 1440810748 ^ (N * N * N) := by
  have h := checkUpperCertDP_sound 4 6 true true (by decide) torus4x6_vec
    torus4x6_P_up torus4x6_Q torus4x6_vMin torus4x6_Sv cert_torus4x6_up
  exact diagonal_upper_bound_3d_nat 2 3 (by decide) (by decide)
    torus4x6_vec torus4x6_P_up torus4x6_Q torus4x6_vMin torus4x6_Sv
    (by decide) (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2
    1440810748 1000000000 (by decide) (by decide) hstrict_torus4x6

/-- Intermediate `Torus 4×8` upper bound (`κ_3 ≤ 1.440119159`, already beats Nagy–Zeger 2000). -/
theorem hard_cube_3d_upper_bound_4x8 :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1000000000 ^ (N * N * N) * G N N N ≤ 1440119159 ^ (N * N * N) := by
  have h := checkUpperCertDP_sound 4 8 true true (by decide) torus4x8_vec
    torus4x8_P_up torus4x8_Q torus4x8_vMin torus4x8_Sv cert_torus4x8_up
  exact diagonal_upper_bound_3d_nat 2 4 (by decide) (by decide)
    torus4x8_vec torus4x8_P_up torus4x8_Q torus4x8_vMin torus4x8_Sv
    (by decide) (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2
    1440119159 1000000000 (by decide) (by decide) hstrict_torus4x8

/-! ### 4. WORLD-RECORD 3D HARD-CORE THEOREMS (BOTH SIDES STRICTLY BEAT NAGY & ZEGER 2000) -/

/--
  **WORLD-RECORD UPPER BOUND (`Torus 6×6`, `|S| = 2,406,862`, 9,702 orbits):**
  For all sufficiently large `N` (every remainder mod 6):
      `G(N, N, N) ≤ (1.438414263)^(N^3)`  (`C_3(1) ≤ 0.524479232`).
  Strictly beats Nagy & Zeger (2000) `C_3(1) ≤ 0.526880847825` (`κ_3 ≤ 1.440810747372`).
-/
theorem hard_cube_3d_upper_bound_record :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1000000000 ^ (N * N * N) * G N N N ≤ 1438414263 ^ (N * N * N) := by
  have h := checkUpperCertDP_sound 6 6 true true (by decide) torus6x6_vec
    torus6x6_P_up torus6x6_Q torus6x6_vMin torus6x6_Sv cert_torus6x6_up
  exact diagonal_upper_bound_3d_nat 3 3 (by decide) (by decide)
    torus6x6_vec torus6x6_P_up torus6x6_Q torus6x6_vMin torus6x6_Sv
    (by decide) (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2
    1438414263 1000000000 (by decide) (by decide) hstrict_torus6x6

/--
  **WORLD-RECORD BINARY CAPACITY UPPER BOUND (`C_3(1) ≤ 932 / 1777 ≈ 0.52447946`):**
  For all sufficiently large `N`:
      `G(N, N, N)^1777 ≤ 2^(932 · N^3)`.
-/
theorem hard_cube_3d_capacity_upper_record :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      G N N N ^ 1777 ≤ 2 ^ (932 * (N * N * N)) := by
  obtain ⟨N0, hN0⟩ := hard_cube_3d_upper_bound_record
  refine ⟨N0, fun N hN => ?_⟩
  have h := hN0 N hN
  have hpow := nat_pow_le_pow_of_le (k := 1777) h
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hcap := nat_pow_le_pow_of_le (k := N * N * N) hcap_ub_ratio
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcap
  have hcomm1 : N * N * N * 1777 = 1777 * (N * N * N) := Nat.mul_comm _ _
  rw [hcomm1] at hpow
  have hcomb : 1000000000 ^ (1777 * (N * N * N)) * G N N N ^ 1777 ≤
      1000000000 ^ (1777 * (N * N * N)) * 2 ^ (932 * (N * N * N)) :=
    Nat.le_trans hpow hcap
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.one_le_pow _ _ (by decide))

/--
  **WORLD-RECORD LOWER BOUND (`Slab (3,5)`: `Open 5×5 / Open 5×3 + Cyl 3×10`):**
  For all sufficiently large `N` (both parities):
      `G(N, N, N) ≥ (1.436488798)^(N^3)`  (`C_3(1) ≥ 0.522546742`).
  Strictly beats Nagy & Zeger (2000) `C_3(1) ≥ 0.522501741838` (`κ_3 ≥ 1.436443991606`).
-/
theorem hard_cube_3d_lower_bound_record :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1436488798 ^ (N * N * N) ≤ 1000000000 ^ (N * N * N) * G N N N := by
  have h1 := checkLowerCertDP_sound 5 5 false false (by decide) open5x5_vec
    open5x5_P_lo open5x5_Q open5x5_vMax open5x5_Sv cert_open5x5_lo
  have h2 := checkUpperCertDP_sound 5 3 false false (by decide) open5x3_vec
    open5x3_P_up open5x3_Q open5x3_vMin open5x3_Sv cert_open5x3_up
  have h3 := checkUpperCertDP_sound 3 10 false true (by decide) cyl3x10_vec
    cyl3x10_P_up cyl3x10_Q cyl3x10_vMin cyl3x10_Sv cert_cyl3x10_up
  exact diagonal_lower_bound_3d_nat 1 1 5 (by decide)
    open5x5_vec open5x5_P_lo open5x5_Q open5x5_vMax open5x5_Sv
    (by decide) (by decide) (by decide) (by decide) h1.1 h1.2.1 h1.2.2
    open5x3_vec open5x3_P_up open5x3_Q open5x3_vMin open5x3_Sv
    (by decide) (by decide) (by decide) (by decide) h2.1 h2.2.1 h2.2.2
    cyl3x10_vec cyl3x10_P_up cyl3x10_Q cyl3x10_vMin cyl3x10_Sv
    (by decide) (by decide) (by decide) (by decide) h3.1 h3.2.1 h3.2.2
    1436488798 1000000000 (by decide) (by decide) hstrict_slab35

/--
  **WORLD-RECORD BINARY CAPACITY LOWER BOUND (`C_3(1) ≥ 197 / 377 ≈ 0.52254642`):**
  For all sufficiently large `N`:
      `2^(197 · N^3) ≤ G(N, N, N)^377`.
-/
theorem hard_cube_3d_capacity_lower_record :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      2 ^ (197 * (N * N * N)) ≤ G N N N ^ 377 := by
  obtain ⟨N0, hN0⟩ := hard_cube_3d_lower_bound_record
  refine ⟨N0, fun N hN => ?_⟩
  have h := hN0 N hN
  have hpow := nat_pow_le_pow_of_le (k := 377) h
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hcap := nat_pow_le_pow_of_le (k := N * N * N) hcap_lb_ratio
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcap
  have hcomm1 : N * N * N * 377 = 377 * (N * N * N) := Nat.mul_comm _ _
  rw [hcomm1] at hpow
  have hcomb : 1000000000 ^ (377 * (N * N * N)) * 2 ^ (197 * (N * N * N)) ≤
      1000000000 ^ (377 * (N * N * N)) * G N N N ^ 377 :=
    Nat.le_trans hcap hpow
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.one_le_pow _ _ (by decide))

/--
  **MAIN WORLD-RECORD ENCLOSURE THEOREM (BOTH SIDES OF `κ_3` AND `C_3(1)`):**
  Simultaneously proves for all `N ≥ N₀`:
      `1.436488798 ≤ G(N, N, N)^(1/N³) ≤ 1.438414263`
      `197/377 (0.52254642) ≤ (1/N³) log_2 G(N, N, N) ≤ 932/1777 (0.52447946)`
  strictly narrowing the 26-year Nagy & Zeger (2000) interval `[0.52250174, 0.52688085]`
  on BOTH endpoints (2.27× narrower).
-/
theorem hard_cube_3d_world_record_enclosure :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1436488798 ^ (N * N * N) ≤ 1000000000 ^ (N * N * N) * G N N N ∧
      1000000000 ^ (N * N * N) * G N N N ≤ 1438414263 ^ (N * N * N) ∧
      2 ^ (197 * (N * N * N)) ≤ G N N N ^ 377 ∧
      G N N N ^ 1777 ≤ 2 ^ (932 * (N * N * N)) := by
  obtain ⟨N1, h1⟩ := hard_cube_3d_lower_bound_record
  obtain ⟨N2, h2⟩ := hard_cube_3d_upper_bound_record
  obtain ⟨N3, h3⟩ := hard_cube_3d_capacity_lower_record
  obtain ⟨N4, h4⟩ := hard_cube_3d_capacity_upper_record
  refine ⟨max (max N1 N2) (max N3 N4), fun N hN => ?_⟩
  have h1' : N ≥ N1 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hN
  have h2' : N ≥ N2 := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hN
  have h3' : N ≥ N3 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hN
  have h4' : N ≥ N4 := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hN
  exact ⟨h1 N h1', h2 N h2', h3 N h3', h4 N h4'⟩

/-! ### 5. Complete Two-Tier Axiom Audit -/
-- Tier 1 (Pure Kernel — ZERO Lean.ofReduceBool, ZERO sorryAx):
#print axioms diagonal_upper_bound_3d_nat
#print axioms diagonal_lower_bound_3d_nat
#print axioms checkUpperCertDP_sound
#print axioms checkLowerCertDP_sound
-- Tier 2 (Million-state DP Evaluation — ONLY standard axioms + Lean.ofReduceBool):
#print axioms hard_cube_3d_repro_nagy_zeger_4x6
#print axioms hard_cube_3d_upper_bound_4x8
#print axioms hard_cube_3d_upper_bound_record
#print axioms hard_cube_3d_lower_bound_record
#print axioms hard_cube_3d_capacity_upper_record
#print axioms hard_cube_3d_capacity_lower_record
#print axioms hard_cube_3d_world_record_enclosure

end HardCube3D.Main

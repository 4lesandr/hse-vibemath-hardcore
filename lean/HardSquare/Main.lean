/-
  HardSquare/Main.lean
  Top-level standalone Pure Lean 4.20.0 (`Init`-only, ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`) formal verification of rigorous two-sided asymptotic bounds
  on the 2D Hard-Square Entropy Constant:
      κ = lim_{N → ∞} F(N, N)^(1 / N²),
  where `F m n` is defined from first principles as the number of independent sets
  in the rectangular grid graph `P_m □ P_n`.
-/

import HardSquare.CertOpen11
import HardSquare.CertOpen13
import HardSquare.CertPer16

namespace HardSquare

/-! ### 1. Exact Small Grid Counts (Verified Directly Against First-Principles `F m n`) -/

theorem F_1_1 : F 1 1 = 2 := rfl
theorem F_2_2 : F 2 2 = 7 := rfl
theorem F_3_3 : F 3 3 = 63 := by
  rw [F_eq_open_transfer 3 2]; rfl

theorem F_4_4 : F 4 4 = 1234 := by
  rw [F_eq_open_transfer 4 3]; rfl

theorem F_5_5 : F 5 5 = 55447 := by
  rw [F_eq_open_transfer 5 4]; rfl

theorem Zcyl_2_2 : Zcyl 2 2 = 7 := by
  rw [Zcyl_eq_per_transfer 2 1]; rfl

theorem Zcyl_3_3 : Zcyl 3 3 = 43 := by
  rw [Zcyl_eq_per_transfer 3 2]; rfl

theorem Zcyl_4_2 : Zcyl 4 2 = 35 := by
  rw [Zcyl_eq_per_transfer 4 1]; rfl

/-- Minimal counterexample to open-strip log-convexity at EVEN width `m = 2`:
    `F(2, 1) * F(6, 1) = 3 * 21 = 63 < 64 = 8^2 = F(4, 1)^2`. -/
theorem even_width_open_log_convexity_counterexample :
    F 2 1 * F 6 1 < F 4 1 * F 4 1 := by
  rw [F_symm 2 1, F_eq_open_transfer 1 1,
      F_symm 6 1, F_eq_open_transfer 1 5,
      F_symm 4 1, F_eq_open_transfer 1 3]
  decide

/-! ### 2. Certified Two-Sided Asymptotic Bounds for ALL Sufficiently Large `N ≥ N₀` -/

/--
  **Theorem 1 (Certified Lower Bound, Open Odd-Width Pair `(11, 13)`):**
  There exists `N₀` such that for ALL `N ≥ N₀` (both even and odd),
    `150304808247377 ^ (N * N) ≤ 100000000000000 ^ (N * N) * F N N`,
  i.e., `liminf_{N → ∞} F(N, N)^(1 / N²) ≥ 1.50304808247377` (12 exact digits,
  improving Calkin & Wilf 1998 lower bound error by > 192,000×).
-/
theorem hard_square_lower_bound :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      150304808247377 ^ (N * N) ≤ 100000000000000 ^ (N * N) * F N N := by
  have h11 := CertOpen11.certified
  have h13 := CertOpen13.certified
  exact diagonal_lower_bound_nat 5
    CertOpen11.tree.eval CertOpen11.P CertOpen11.Q CertOpen11.boundVal CertOpen11.S_val
    (by decide) (by decide) h11.1 h11.2.1 (by decide) h11.2.2
    CertOpen13.tree.eval CertOpen13.P CertOpen13.Q CertOpen13.boundVal CertOpen13.S_val
    (by decide) (by decide) h13.1 h13.2.1 (by decide) h13.2.2
    150304808247377 100000000000000 (by decide) (by decide) (by decide)

/--
  **Theorem 2 (Certified Upper Bound, Periodic Even Width `2p = 16`, `D_16` Symmetry):**
  There exists `N₀` such that for ALL `N ≥ N₀` (all remainders mod 16),
    `1000000000000 ^ (N * N) * F N N ≤ 1503048147378 ^ (N * N)`,
  i.e., `limsup_{N → ∞} F(N, N)^(1 / N²) ≤ 1.503048147378` (error `+6.49e-8`,
  improving Calkin & Wilf 1998 upper bound error by > 7,190×).
-/
theorem hard_square_upper_bound :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      1000000000000 ^ (N * N) * F N N ≤ 1503048147378 ^ (N * N) := by
  have h16 := CertPer16.certified
  exact diagonal_upper_bound_nat 8 (by decide)
    CertPer16.tree.eval CertPer16.P CertPer16.Q CertPer16.vMin CertPer16.S_v
    (by decide) (by decide) (by decide) (by decide) h16.1 h16.2.1 (by decide) h16.2.2
    1503048147378 1000000000000 (by decide) (by decide) (by decide)

/-! ### 3. Formal Pure-`Nat` Refutations of Classical & Plausible Closed-Form Candidates -/

theorem nat_pow_lt_pow_of_lt {a b k : Nat} (h : a < b) (hk : k ≥ 1) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have ha_le : a ^ (k' + 1) ≤ b ^ (k' + 1) := Nat.le_of_lt ih'
      have hb_pos : 0 < b := by omega
      calc a ^ (k' + 1) * a ≤ b ^ (k' + 1) * a := Nat.mul_le_mul_right a ha_le
        _ < b ^ (k' + 1) * b := Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero (by
            intro hz; have := Nat.one_le_pow (k' + 1) b hb_pos; omega))

/-- **Refutation 1:** `κ ≠ 3/2` (`3^(N²) < 2^(N²) * F(N, N)` for all `N ≥ N₀`). -/
theorem refute_three_halves :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → 3 ^ (N * N) < 2 ^ (N * N) * F N N := by
  rcases hard_square_lower_bound with ⟨N0, hN0⟩
  refine ⟨max N0 1, ?_⟩
  intro N hN
  have hN1 : N ≥ 1 := Nat.le_trans (Nat.le_max_right N0 1) hN
  have hNN : N * N ≥ 1 := Nat.mul_le_mul hN1 hN1
  have hlb := hN0 N (Nat.le_trans (Nat.le_max_left N0 1) hN)
  have hcmp : (3 * 100000000000000) ^ (N * N) < (2 * 150304808247377) ^ (N * N) :=
    nat_pow_lt_pow_of_lt (by decide) hNN
  rw [Nat.mul_pow, Nat.mul_pow] at hcmp
  have hpos : 0 < 100000000000000 ^ (N * N) := Nat.one_le_pow _ _ (by decide)
  have hmul : 100000000000000 ^ (N * N) * 3 ^ (N * N) <
      100000000000000 ^ (N * N) * (2 ^ (N * N) * F N N) := by
    calc 100000000000000 ^ (N * N) * 3 ^ (N * N)
        = 3 ^ (N * N) * 100000000000000 ^ (N * N) := Nat.mul_comm _ _
      _ < 2 ^ (N * N) * 150304808247377 ^ (N * N) := hcmp
      _ ≤ 2 ^ (N * N) * (100000000000000 ^ (N * N) * F N N) := Nat.mul_le_mul_left _ hlb
      _ = 100000000000000 ^ (N * N) * (2 ^ (N * N) * F N N) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Refutation 2:** `κ ≠ 5^(1/4)` (`5^(N²) < F(N, N)^4` for all `N ≥ N₀`). -/
theorem refute_fourth_root_five :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → 5 ^ (N * N) < F N N ^ 4 := by
  rcases refute_three_halves with ⟨N0, hN0⟩
  refine ⟨max N0 1, ?_⟩
  intro N hN
  have hN1 : N ≥ 1 := Nat.le_trans (Nat.le_max_right N0 1) hN
  have hNN : N * N ≥ 1 := Nat.mul_le_mul hN1 hN1
  have h32 := hN0 N (Nat.le_trans (Nat.le_max_left N0 1) hN)
  have hpow4 : (3 ^ 4) ^ (N * N) < (2 ^ 4) ^ (N * N) * F N N ^ 4 := by
    have h1 : (3 ^ (N * N)) ^ 4 < (2 ^ (N * N) * F N N) ^ 4 :=
      nat_pow_lt_pow_of_lt h32 (by decide)
    have hL : (3 ^ (N * N)) ^ 4 = (3 ^ 4) ^ (N * N) := by
      rw [← Nat.pow_mul, Nat.mul_comm (N * N) 4, Nat.pow_mul]
    have hR : (2 ^ (N * N) * F N N) ^ 4 = (2 ^ 4) ^ (N * N) * F N N ^ 4 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (N * N) 4, Nat.pow_mul]
    rwa [hL, hR] at h1
  -- 3^4 = 81 > 80 = 2^4 * 5
  have h5 : (2 ^ 4 * 5) ^ (N * N) < (3 ^ 4) ^ (N * N) := nat_pow_lt_pow_of_lt (by decide) hNN
  rw [Nat.mul_pow] at h5
  have hmul : (2 ^ 4) ^ (N * N) * 5 ^ (N * N) < (2 ^ 4) ^ (N * N) * F N N ^ 4 :=
    Nat.lt_trans h5 hpow4
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Refutation 3:** `κ ≠ 3/2 + 1/328 = 493/328 = 1.5030487804878...` (a 6-digit near-miss!).
    Strictly refuted by our periodic upper bound (`328^(N²) * F(N, N) < 493^(N²)` for all `N ≥ N₀`). -/
theorem refute_493_over_328 :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → 328 ^ (N * N) * F N N < 493 ^ (N * N) := by
  rcases hard_square_upper_bound with ⟨N0, hN0⟩
  refine ⟨max N0 1, ?_⟩
  intro N hN
  have hN1 : N ≥ 1 := Nat.le_trans (Nat.le_max_right N0 1) hN
  have hNN : N * N ≥ 1 := Nat.mul_le_mul hN1 hN1
  have hub := hN0 N (Nat.le_trans (Nat.le_max_left N0 1) hN)
  have hcmp : (328 * 1503048147378) ^ (N * N) < (493 * 1000000000000) ^ (N * N) :=
    nat_pow_lt_pow_of_lt (by decide) hNN
  rw [Nat.mul_pow, Nat.mul_pow] at hcmp
  have hmul : 1000000000000 ^ (N * N) * (328 ^ (N * N) * F N N) <
      1000000000000 ^ (N * N) * 493 ^ (N * N) := by
    calc 1000000000000 ^ (N * N) * (328 ^ (N * N) * F N N)
        = 328 ^ (N * N) * (1000000000000 ^ (N * N) * F N N) := by ac_rfl
      _ ≤ 328 ^ (N * N) * 1503048147378 ^ (N * N) := Nat.mul_le_mul_left _ hub
      _ < 493 ^ (N * N) * 1000000000000 ^ (N * N) := hcmp
      _ = 1000000000000 ^ (N * N) * 493 ^ (N * N) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Refutation 4:** `κ < 1618/1000 < φ = (1 + √5)/2` (proved via `1618² < 1618·1000 + 1000²`). -/
theorem refute_golden_ratio :
    (1618 * 1618 < 1618 * 1000 + 1000 * 1000) ∧
    (∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → 1000 ^ (N * N) * F N N < 1618 ^ (N * N)) := by
  refine ⟨by decide, ?_⟩
  rcases hard_square_upper_bound with ⟨N0, hN0⟩
  refine ⟨max N0 1, ?_⟩
  intro N hN
  have hN1 : N ≥ 1 := Nat.le_trans (Nat.le_max_right N0 1) hN
  have hNN : N * N ≥ 1 := Nat.mul_le_mul hN1 hN1
  have hub := hN0 N (Nat.le_trans (Nat.le_max_left N0 1) hN)
  have hcmp : (1000 * 1503048147378) ^ (N * N) < (1618 * 1000000000000) ^ (N * N) :=
    nat_pow_lt_pow_of_lt (by decide) hNN
  rw [Nat.mul_pow, Nat.mul_pow] at hcmp
  have hmul : 1000000000000 ^ (N * N) * (1000 ^ (N * N) * F N N) <
      1000000000000 ^ (N * N) * 1618 ^ (N * N) := by
    calc 1000000000000 ^ (N * N) * (1000 ^ (N * N) * F N N)
        = 1000 ^ (N * N) * (1000000000000 ^ (N * N) * F N N) := by ac_rfl
      _ ≤ 1000 ^ (N * N) * 1503048147378 ^ (N * N) := Nat.mul_le_mul_left _ hub
      _ < 1618 ^ (N * N) * 1000000000000 ^ (N * N) := hcmp
      _ = 1000000000000 ^ (N * N) * 1618 ^ (N * N) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### 4. Axiom Audit (Must Contain NO `sorryAx`, NO `Lean.ofReduceBool`, NO Custom Axioms!) -/

#print axioms F_submul_left
#print axioms F_5_5
#print axioms hard_square_lower_bound
#print axioms hard_square_upper_bound
#print axioms refute_three_halves
#print axioms refute_fourth_root_five
#print axioms refute_493_over_328
#print axioms refute_golden_ratio

end HardSquare

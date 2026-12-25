/-
  HardCube3D/Bounds3D.lean
  Pure Lean 4.20.0 (`Init`-only, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)
  finite and diagonal cubic (`N * N * N`) asymptotic bounds for the 3D Hard-Core
  model `G N N N`:
    - `finite_upper_bound_c` & `finite_upper_bound_3d` (2-axis Cauchy-Schwarz + Frobenius)
    - `diagonal_upper_bound_3d_nat` (3D Toroidal `C_{2p} □ C_{2q}` UB for ALL `N ≥ N₀`)
    - `finite_lower_bound_c` (general odd-width log-convexity along any open axis)
    - `diagonal_lower_bound_3d_nat` (3D Hybrid Slab `(a₀, a₁)` LB for ALL `N ≥ N₀`)
-/

import HardCube3D.Grid3D

namespace HardCube3D

open HardSquare

/-! ### 1. Power Helpers in Pure `Nat` -/

theorem nat_pow_le_pow_of_le {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem nat_pow_mono_exp {a k1 k2 : Nat} (ha : a ≥ 1) (h : k1 ≤ k2) : a ^ k1 ≤ a ^ k2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  have hd : 1 ≤ a ^ d := Nat.one_le_pow d a ha
  calc a ^ k1 = a ^ k1 * 1 := (Nat.mul_one _).symm
    _ ≤ a ^ k1 * a ^ d := Nat.mul_le_mul_left _ hd

theorem ceil_div_bounds (n d : Nat) (hn : n ≥ 1) (hd : d ≥ 1) :
    n ≤ d * ((n + d - 1) / d) ∧ d * ((n + d - 1) / d) ≤ n + d ∧ (n + d - 1) / d ≥ 1 := by
  have hmod : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
  have hlt : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) (by omega)
  have hpos : (n + d - 1) / d ≥ 1 := Nat.div_pos (by omega) (by omega)
  refine ⟨?_, ?_, hpos⟩
  · omega
  · omega

/-- Cubic Bernoulli wrapper: if `L < U`, `L ≥ 1`, `C ≥ 1`, and `E ≥ N * N * (C * L)`,
    then `C ^ (N * N) * L ^ E ≤ U ^ E`. -/
theorem bernoulli_cubic {U L C N E : Nat} (hLU : L < U) (hL : L ≥ 1) (hC : C ≥ 1)
    (hE : E ≥ N * N * (C * L)) : C ^ (N * N) * L ^ E ≤ U ^ E := by
  let r := C * L
  have hbern : C * L ^ r ≤ U ^ r := bernoulli_nat hLU hL hC (Nat.le_refl _)
  have hpow : (C * L ^ r) ^ (N * N) ≤ (U ^ r) ^ (N * N) := nat_pow_le_pow_of_le hbern
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hE
  rw [hd, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  have hr_comm : r * (N * N) = N * N * r := Nat.mul_comm _ _
  rw [hr_comm] at hpow
  exact Nat.mul_le_mul hpow (nat_pow_le_pow_of_le (Nat.le_of_lt hLU))

/-! ### 2. Generalized Finite Upper Bound Along Axis `c` and 3D Toroidal Upper Bound -/

/-- Along axis `c`, for ANY boundary flags `(pa, pb)` and `p ≥ 1, k ≥ 1`:
    `G3D a b (2*p*k) pa pb false ≤ G3D a b 1 pa pb false * (G3D a b (2*p) pa pb true)^k`. -/
theorem finite_upper_bound_c (a b p k : Nat) (pa pb : Bool) (hp : p ≥ 1) (hk : k ≥ 1) :
    G3D a b (2 * p * k) pa pb false ≤
      G3D a b 1 pa pb false * (G3D a b (2 * p) pa pb true) ^ k := by
  let S := validSlices a b pa pb
  have hSnd : S.Nodup := validSlices_nodup a b pa pb
  have hsym : ∀ x ∈ S, ∀ y ∈ S, T_bitCompat x y = T_bitCompat y x :=
    fun x _ y _ => T_bitCompat_symm x y
  have h1 : G3D a b (2 * p * k) pa pb false ≤ G3D a b (2 * p * k + 1) pa pb false :=
    G3D_mono_c a b (2 * p * k) pa pb
  have h2 : G3D a b (2 * p * k + 1) pa pb false =
      quadOnesL S (matPowL S T_bitCompat (2 * (p * k))) := by
    rw [G3D_eq_transfer a b (2 * p * k) pa pb, Nat.mul_assoc 2 p k]
  let B := matPowL S T_bitCompat p
  have hBsym : ∀ x ∈ S, ∀ y ∈ S, B x y = B y x :=
    fun x hx y hy => matPowL_symm hSnd T_bitCompat hsym p hx hy
  have h3 : quadOnesL S (matPowL S T_bitCompat (2 * (p * k))) =
      dotL S (matVecL S (matPowL S B k) (fun _ => 1)) (matVecL S (matPowL S B k) (fun _ => 1)) := by
    rw [quadOnes_pow_even_eq_norm hSnd T_bitCompat hsym (p * k)]
    have hvec_eq : ∀ i ∈ S, matVecL S (matPowL S T_bitCompat (p * k)) (fun _ => 1) i =
        matVecL S (matPowL S B k) (fun _ => 1) i := by
      intro i hi
      apply sumList_congr; intro j _
      rw [matPowL_mul hSnd T_bitCompat p k hi]
    apply sumList_congr; intro i hi
    rw [hvec_eq i hi]
  have h4 : dotL S (matVecL S (matPowL S B k) (fun _ => 1)) (matVecL S (matPowL S B k) (fun _ => 1)) ≤
      frobSqL S (matPowL S B k) * dotL S (fun _ => 1) (fun _ => 1) :=
    matVec_norm_le_frob S (matPowL S B k) (fun _ => 1)
  have hones : dotL S (fun _ => 1) (fun _ => 1) = G3D a b 1 pa pb false := by
    unfold dotL
    simp only [Nat.mul_one, sumList_const]
    rw [G3D_one_c_eq_validSlices_len]
  have h5 : frobSqL S (matPowL S B k) ≤ (traceL S (matMulL S B B)) ^ k :=
    symm_pow_frob_le hSnd B hBsym k hk
  have htr : traceL S (matMulL S B B) = G3D a b (2 * p) pa pb true := by
    rw [G3D_eq_trace a b (2 * p) pa pb (by omega)]
    apply sumList_congr; intro i hi
    have h2p : 2 * p = p + p := by omega
    rw [h2p, matPowL_add hSnd T_bitCompat p p hi]
  calc G3D a b (2 * p * k) pa pb false
      ≤ G3D a b (2 * p * k + 1) pa pb false := h1
    _ = dotL S (matVecL S (matPowL S B k) (fun _ => 1)) (matVecL S (matPowL S B k) (fun _ => 1)) := h2.trans h3
    _ ≤ frobSqL S (matPowL S B k) * dotL S (fun _ => 1) (fun _ => 1) := h4
    _ = G3D a b 1 pa pb false * frobSqL S (matPowL S B k) := by rw [hones, Nat.mul_comm]
    _ ≤ G3D a b 1 pa pb false * (traceL S (matMulL S B B)) ^ k := Nat.mul_le_mul_left _ h5
    _ = G3D a b 1 pa pb false * (G3D a b (2 * p) pa pb true) ^ k := by rw [htr]

/-- **3D Toroidal Finite Upper Bound:** for all `p, q, k, l ≥ 1` and `c`:
    `G (2*p*k) (2*q*l) c ≤ G 1 (2*q*l) c * (Gcyl1 (2*p) 1 c)^k * (Gtor12 (2*p) (2*q) c)^(k * l)`. -/
theorem finite_upper_bound_3d (p q k l c : Nat) (hp : p ≥ 1) (hq : q ≥ 1) (hk : k ≥ 1) (hl : l ≥ 1) :
    G (2 * p * k) (2 * q * l) c ≤
      G 1 (2 * q * l) c * (Gcyl1 (2 * p) 1 c) ^ k * (Gtor12 (2 * p) (2 * q) c) ^ (k * l) := by
  unfold G Gcyl1 Gtor12
  -- Step 1: fold axis 1 via G3D_swap_ac
  have h1 : G3D (2 * p * k) (2 * q * l) c false false false ≤
      G3D 1 (2 * q * l) c false false false * (G3D (2 * p) (2 * q * l) c true false false) ^ k := by
    rw [G3D_swap_ac (2 * p * k) (2 * q * l) c,
        G3D_swap_ac 1 (2 * q * l) c,
        G3D_swap_ac (2 * p) (2 * q * l) c]
    exact finite_upper_bound_c c (2 * q * l) p k false false hp hk
  -- Step 2: fold axis 2 on Gcyl1 (2*p) (2*q*l) c via G3D_swap_bc
  have h2 : G3D (2 * p) (2 * q * l) c true false false ≤
      G3D (2 * p) 1 c true false false * (G3D (2 * p) (2 * q) c true true false) ^ l := by
    rw [G3D_swap_bc (2 * p) (2 * q * l) c,
        G3D_swap_bc (2 * p) 1 c,
        G3D_swap_bc (2 * p) (2 * q) c]
    exact finite_upper_bound_c (2 * p) c q l true false hq hl
  have h2k : (G3D (2 * p) (2 * q * l) c true false false) ^ k ≤
      (G3D (2 * p) 1 c true false false) ^ k * (G3D (2 * p) (2 * q) c true true false) ^ (k * l) := by
    have := nat_pow_le_pow_of_le (k := k) h2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm l k] at this
    exact this
  calc G3D (2 * p * k) (2 * q * l) c false false false
      ≤ G3D 1 (2 * q * l) c false false false * (G3D (2 * p) (2 * q * l) c true false false) ^ k := h1
    _ ≤ G3D 1 (2 * q * l) c false false false *
          ((G3D (2 * p) 1 c true false false) ^ k * (G3D (2 * p) (2 * q) c true true false) ^ (k * l)) :=
        Nat.mul_le_mul_left _ h2k
    _ = G3D 1 (2 * q * l) c false false false * (G3D (2 * p) 1 c true false false) ^ k *
          (G3D (2 * p) (2 * q) c true true false) ^ (k * l) := (Nat.mul_assoc _ _ _).symm

/-! ### 3. 3D Diagonal Toroidal Upper Bound in Pure `Nat` (`∀ N ≥ N₀`) -/

/--
  **Theorem UB-3D (Diagonal Toroidal Upper Bound in Pure `Nat`):**
  Given even torus dimensions `(2*p, 2*q)` (`p, q ≥ 1`), an upper Collatz-Wielandt
  certificate `(v, P, Q, vMin, S_v)` on `T^{tor}_{2p, 2q}`, and positive integers `A, B`
  satisfying the single pure-`Nat` condition:
      `P * B ^ (4 * p * q) < Q * A ^ (4 * p * q)`,
  there exists `N₀` such that for ALL `N ≥ N₀` (all remainders mod `2*p` and `2*q`):
      `B ^ (N * N * N) * G N N N ≤ A ^ (N * N * N)`.
-/
theorem diagonal_upper_bound_3d_nat
    (p q : Nat) (hp : p ≥ 1) (hq : q ≥ 1)
    (v : Nat → Nat) (P Q vMin S_v : Nat)
    (hvMin_pos : vMin ≥ 1) (hP_pos : P ≥ 1) (hQ_pos : Q ≥ 1) (hSv_pos : S_v ≥ 1)
    (hvMin : ∀ x ∈ validSlices (2 * p) (2 * q) true true, vMin ≤ v x)
    (hSv : sumList v (validSlices (2 * p) (2 * q) true true) ≤ S_v)
    (hcert : ∀ x ∈ validSlices (2 * p) (2 * q) true true,
      Q * matVecL (validSlices (2 * p) (2 * q) true true) T_bitCompat v x ≤ P * v x)
    (A B : Nat) (hA : A ≥ 1) (hB : B ≥ 1)
    (hstrict : P * B ^ (4 * p * q) < Q * A ^ (4 * p * q)) :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → B ^ (N * N * N) * G N N N ≤ A ^ (N * N * N) := by
  let M := 4 * p * q
  let L := P * B ^ M
  let U := Q * A ^ M
  have hLU : L < U := hstrict
  have hL : L ≥ 1 := Nat.mul_pos hP_pos (Nat.one_le_pow M B hB)
  -- Explicit base constant C bounding all O(N^2) prefactors:
  -- For N ≥ max (2*p) (2*q): k ≤ N, l ≤ N, 2*p*k ≤ 2*N, 2*q*l ≤ 2*N,
  -- δ = 4*p*q*k*l*N - N^3 ≤ (2*p + 2*q + 4*p*q) * N^2.
  let cExp := 2 * p + 2 * q + 4 * p * q
  let C := 2 ^ 4 * (Q * S_v) * A ^ cExp
  have hC : C ≥ 1 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hQ_pos hSv_pos)) (Nat.one_le_pow _ A hA)
  let N0 := max (max (2 * p) (2 * q)) (4 * p * q * (C * L) + 1)
  refine ⟨N0, ?_⟩
  intro N hN
  have hN2p : N ≥ 2 * p := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hN
  have hN2q : N ≥ 2 * q := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hN
  have hNbig : N ≥ 4 * p * q * (C * L) + 1 := Nat.le_trans (Nat.le_max_right _ _) hN
  have hN1 : N ≥ 1 := by omega
  obtain ⟨t, ht_eq⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
  let k := (N + 2 * p - 1) / (2 * p)
  let l := (N + 2 * q - 1) / (2 * q)
  have hk_b := ceil_div_bounds N (2 * p) hN1 (by omega)
  have hl_b := ceil_div_bounds N (2 * q) hN1 (by omega)
  have hk_ge : N ≤ 2 * p * k := hk_b.1
  have hk_le : 2 * p * k ≤ N + 2 * p := hk_b.2.1
  have hl_ge : N ≤ 2 * q * l := hl_b.1
  have hl_le : 2 * q * l ≤ N + 2 * q := hl_b.2.1
  have hk1 : k ≥ 1 := hk_b.2.2
  have hl1 : l ≥ 1 := hl_b.2.2
  have hk_le_N : k ≤ N := by
    have : 2 * p * k ≤ 2 * p * N := by
      have h2p : 2 * p ≥ 2 := by omega
      have : N + 2 * p ≤ 2 * N := by omega
      have : 2 * N ≤ 2 * p * N := Nat.mul_le_mul_right N h2p
      omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hl_le_N : l ≤ N := by
    have : 2 * q * l ≤ 2 * q * N := by
      have h2q : 2 * q ≥ 2 := by omega
      have : N + 2 * q ≤ 2 * N := by omega
      have : 2 * N ≤ 2 * q * N := Nat.mul_le_mul_right N h2q
      omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hkl_le : k * l ≤ N * N := Nat.mul_le_mul hk_le_N hl_le_N
  -- Step 1: Monotonicity + finite_upper_bound_3d
  have hmono : G N N N ≤ G (2 * p * k) (2 * q * l) N := by
    unfold G
    exact Nat.le_trans (G3D_mono_a_le false false hk_ge) (G3D_mono_b_le false false hl_ge)
  have hfin := finite_upper_bound_3d p q k l N hp hq hk1 hl1
  -- Step 2: Bound G 1 (2*q*l) N and Gcyl1 (2*p) 1 N ^ k by powers of 2
  have hb1 : G 1 (2 * q * l) N ≤ 2 ^ (2 * (N * N)) := by
    unfold G
    have h := G3D_le_two_pow 1 (2 * q * l) N false false false
    refine Nat.le_trans h (nat_pow_mono_exp (by decide) ?_)
    have : 1 * (2 * q * l) ≤ 2 * N := by rw [Nat.one_mul]; omega
    calc N * (1 * (2 * q * l)) ≤ N * (2 * N) := Nat.mul_le_mul_left N this
      _ = 2 * (N * N) := by rw [Nat.mul_left_comm]
  have hb2 : (Gcyl1 (2 * p) 1 N) ^ k ≤ 2 ^ (2 * (N * N)) := by
    unfold Gcyl1
    have h := G3D_le_two_pow (2 * p) 1 N true false false
    have hkpow : (G3D (2 * p) 1 N true false false) ^ k ≤ (2 ^ (N * (2 * p * 1))) ^ k :=
      nat_pow_le_pow_of_le h
    rw [← Nat.pow_mul] at hkpow
    refine Nat.le_trans hkpow (nat_pow_mono_exp (by decide) ?_)
    have : 2 * p * 1 * k = 2 * p * k := by rw [Nat.mul_one]
    calc N * (2 * p * 1) * k = N * (2 * p * 1 * k) := Nat.mul_assoc _ _ _
      _ = N * (2 * p * k) := by rw [this]
      _ ≤ N * (2 * N) := Nat.mul_le_mul_left N (by omega)
      _ = 2 * (N * N) := by rw [Nat.mul_left_comm]
  -- Step 3: Apply Collatz-Wielandt upper certificate on Gtor12 (2*p) (2*q) N
  have htor : Q ^ t * Gtor12 (2 * p) (2 * q) N ≤ S_v * P ^ t := by
    have hcw := cw_upper_quad (validSlices_nodup (2 * p) (2 * q) true true)
      T_bitCompat v P Q vMin S_v hvMin hSv hcert t
    unfold Gtor12
    rw [ht_eq, G3D_eq_transfer (2 * p) (2 * q) t true true]
    have hdrop : Q ^ t * quadOnesL (validSlices (2 * p) (2 * q) true true)
        (matPowL (validSlices (2 * p) (2 * q) true true) T_bitCompat t) ≤
        vMin * Q ^ t * quadOnesL (validSlices (2 * p) (2 * q) true true)
        (matPowL (validSlices (2 * p) (2 * q) true true) T_bitCompat t) := by
      rw [Nat.mul_assoc]
      have h1 : 1 * (Q ^ t * quadOnesL (validSlices (2 * p) (2 * q) true true)
          (matPowL (validSlices (2 * p) (2 * q) true true) T_bitCompat t)) ≤
          vMin * (Q ^ t * quadOnesL (validSlices (2 * p) (2 * q) true true)
          (matPowL (validSlices (2 * p) (2 * q) true true) T_bitCompat t)) :=
        Nat.mul_le_mul_right _ hvMin_pos
      simpa [Nat.one_mul] using h1
    exact Nat.le_trans hdrop hcw
  -- Pad exponent t -> N = t + 1 cleanly!
  let E := k * l * N
  have htor_kl : Q ^ E * (Gtor12 (2 * p) (2 * q) N) ^ (k * l) ≤ (Q * S_v) ^ (N * N) * P ^ E := by
    have hpow := nat_pow_le_pow_of_le (k := k * l) htor
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have hE_eq : E = t * (k * l) + k * l := by
      dsimp only [E]; rw [ht_eq, Nat.mul_add, Nat.mul_one, Nat.mul_comm (k * l) t]
    have hP_le : P ^ (t * (k * l)) ≤ P ^ E := nat_pow_mono_exp hP_pos (by omega)
    have hQS : Q ^ (k * l) * S_v ^ (k * l) ≤ (Q * S_v) ^ (N * N) := by
      rw [← Nat.mul_pow]
      exact nat_pow_mono_exp (Nat.mul_pos hQ_pos hSv_pos) hkl_le
    calc Q ^ E * (Gtor12 (2 * p) (2 * q) N) ^ (k * l)
        = Q ^ (k * l) * (Q ^ (t * (k * l)) * (Gtor12 (2 * p) (2 * q) N) ^ (k * l)) := by
            rw [hE_eq, Nat.pow_add, Nat.mul_comm (Q ^ (t * (k * l))), Nat.mul_assoc]
      _ ≤ Q ^ (k * l) * (S_v ^ (k * l) * P ^ (t * (k * l))) := Nat.mul_le_mul_left _ hpow
      _ = (Q ^ (k * l) * S_v ^ (k * l)) * P ^ (t * (k * l)) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (Q * S_v) ^ (N * N) * P ^ E := Nat.mul_le_mul hQS hP_le
  -- Combine Steps 1-3:
  have hmain : Q ^ E * G N N N ≤ (2 ^ 4 * (Q * S_v)) ^ (N * N) * P ^ E := by
    have hcomb1 : Q ^ E * G N N N ≤
        G 1 (2 * q * l) N * (Gcyl1 (2 * p) 1 N) ^ k * (Q ^ E * (Gtor12 (2 * p) (2 * q) N) ^ (k * l)) := by
      have := Nat.mul_le_mul_left (Q ^ E) (Nat.le_trans hmono hfin)
      have hrearr : Q ^ E * (G 1 (2 * q * l) N * (Gcyl1 (2 * p) 1 N) ^ k * (Gtor12 (2 * p) (2 * q) N) ^ (k * l)) =
          G 1 (2 * q * l) N * (Gcyl1 (2 * p) 1 N) ^ k * (Q ^ E * (Gtor12 (2 * p) (2 * q) N) ^ (k * l)) := by ac_rfl
      rwa [hrearr] at this
    have h2pow : 2 ^ (2 * (N * N)) * 2 ^ (2 * (N * N)) = (2 ^ 4) ^ (N * N) := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
      congr 1; omega
    calc Q ^ E * G N N N
        ≤ G 1 (2 * q * l) N * (Gcyl1 (2 * p) 1 N) ^ k * (Q ^ E * (Gtor12 (2 * p) (2 * q) N) ^ (k * l)) := hcomb1
      _ ≤ 2 ^ (2 * (N * N)) * 2 ^ (2 * (N * N)) * ((Q * S_v) ^ (N * N) * P ^ E) :=
          Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) htor_kl
      _ = (2 ^ 4 * (Q * S_v)) ^ (N * N) * P ^ E := by
          rw [h2pow, ← Nat.mul_assoc, ← Nat.mul_pow]
  -- Step 4: Compare M * E = (2*p*k)*(2*q*l)*N against N^3
  have hME_eq : M * E = (2 * p * k) * (2 * q * l) * N := by
    dsimp only [M, E]
    have h4 : 4 * p * q = (2 * p) * (2 * q) := by
      calc 4 * p * q = (2 * 2) * p * q := rfl
        _ = (2 * p) * (2 * q) := by ac_rfl
    rw [h4]; ac_rfl
  have hME_ge : N * N * N ≤ M * E := by
    rw [hME_eq]
    exact Nat.mul_le_mul_right N (Nat.mul_le_mul hk_ge hl_ge)
  obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hME_ge
  have hδ_le : δ ≤ cExp * (N * N) := by
    have hprod : (2 * p * k) * (2 * q * l) ≤ (N + 2 * p) * (N + 2 * q) :=
      Nat.mul_le_mul hk_le hl_le
    have hexp : (N + 2 * p) * (N + 2 * q) = N * N + (2 * p + 2 * q) * N + 4 * p * q := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
      have h4 : 2 * p * (2 * q) = 4 * p * q := by
        calc 2 * p * (2 * q) = (2 * 2) * p * q := by ac_rfl
          _ = 4 * p * q := rfl
      have hcomm : 2 * p * N = 2 * p * N := rfl
      have hcomm2 : N * (2 * q) = 2 * q * N := Nat.mul_comm _ _
      rw [h4, hcomm2]; omega
    have h1 : (2 * p * k) * (2 * q * l) * N ≤ (N * N + (2 * p + 2 * q) * N + 4 * p * q) * N := by
      rw [← hexp]; exact Nat.mul_le_mul_right N hprod
    have h2 : (N * N + (2 * p + 2 * q) * N + 4 * p * q) * N =
        N * N * N + (2 * p + 2 * q) * (N * N) + 4 * p * q * N := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (2 * p + 2 * q) N N]
    have h3 : 4 * p * q * N ≤ 4 * p * q * (N * N) :=
      Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_left N hN1
        simpa [Nat.mul_one] using this)
    have h4 : (2 * p + 2 * q) * (N * N) + 4 * p * q * (N * N) = cExp * (N * N) := by
      dsimp only [cExp]; rw [Nat.add_mul (2 * p + 2 * q)]
    rw [hME_eq] at hδ
    omega
  -- Step 5: Verify E ≥ N * N * (C * L) so bernoulli_cubic applies!
  have hE_ge : E ≥ N * N * (C * L) := by
    have hM_pos : M > 0 := Nat.mul_pos (Nat.mul_pos (by decide) hp) hq
    have h1 : M * (N * N * (C * L)) ≤ M * E := by
      calc M * (N * N * (C * L)) = N * N * (M * (C * L)) := by ac_rfl
        _ ≤ N * N * N := Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
        _ ≤ M * E := hME_ge
    exact Nat.le_of_mul_le_mul_left h1 hM_pos
  have hbern : C ^ (N * N) * L ^ E ≤ U ^ E := bernoulli_cubic hLU hL hC hE_ge
  -- Step 6: Finish by multiplying by Q^E * A^δ and cancelling!
  have hAδ_le : A ^ δ ≤ (A ^ cExp) ^ (N * N) := by
    rw [← Nat.pow_mul]
    exact nat_pow_mono_exp hA hδ_le
  have hfull : Q ^ E * A ^ δ * (B ^ (N * N * N) * G N N N) ≤ Q ^ E * A ^ δ * A ^ (N * N * N) := by
    calc Q ^ E * A ^ δ * (B ^ (N * N * N) * G N N N)
        = A ^ δ * B ^ (N * N * N) * (Q ^ E * G N N N) := by ac_rfl
      _ ≤ (A ^ cExp) ^ (N * N) * B ^ (M * E) * ((2 ^ 4 * (Q * S_v)) ^ (N * N) * P ^ E) :=
          Nat.mul_le_mul (Nat.mul_le_mul hAδ_le (nat_pow_mono_exp hB hME_ge)) hmain
      _ = ((2 ^ 4 * (Q * S_v)) ^ (N * N) * (A ^ cExp) ^ (N * N)) * (P ^ E * B ^ (M * E)) := by ac_rfl
      _ = C ^ (N * N) * L ^ E := by
          rw [← Nat.mul_pow, Nat.pow_mul B M E, ← Nat.mul_pow]
      _ ≤ U ^ E := hbern
      _ = Q ^ E * A ^ (M * E) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ = Q ^ E * (A ^ (N * N * N) * A ^ δ) := by rw [hδ, Nat.pow_add]
      _ = Q ^ E * A ^ δ * A ^ (N * N * N) := by ac_rfl
  have hpos_QA : 0 < Q ^ E * A ^ δ :=
    Nat.mul_pos (Nat.one_le_pow E Q hQ_pos) (Nat.one_le_pow δ A hA)
  exact Nat.le_of_mul_le_mul_left hfull hpos_QA

/-! ### 4. Generalized Odd-Width Log-Convexity Along Axis `c` -/

theorem odd_log_convex_c (a b : Nat) (pa pb : Bool) :
    ∀ j : Nat, j ≥ 1 →
      G3D a b (2 * j + 1) pa pb false * G3D a b (2 * j + 1) pa pb false ≤
      G3D a b (2 * (j - 1) + 1) pa pb false * G3D a b (2 * (j + 1) + 1) pa pb false := by
  intro j hj
  let S := validSlices a b pa pb
  have hSnd : S.Nodup := validSlices_nodup a b pa pb
  have hsym : ∀ x ∈ S, ∀ y ∈ S, T_bitCompat x y = T_bitCompat y x :=
    fun x _ y _ => T_bitCompat_symm x y
  have hfk : ∀ k : Nat, G3D a b (2 * k + 1) pa pb false =
      dotL S (matVecL S (matPowL S T_bitCompat k) (fun _ => 1))
             (matVecL S (matPowL S T_bitCompat k) (fun _ => 1)) := by
    intro k
    rw [G3D_eq_transfer a b (2 * k) pa pb]
    exact quadOnes_pow_even_eq_norm hSnd T_bitCompat hsym k
  have hmid : G3D a b (2 * j + 1) pa pb false =
      dotL S (matVecL S (matPowL S T_bitCompat (j - 1)) (fun _ => 1))
             (matVecL S (matPowL S T_bitCompat (j + 1)) (fun _ => 1)) := by
    rw [G3D_eq_transfer a b (2 * j) pa pb]
    have hsplit : 2 * j = (j - 1) + (j + 1) := by omega
    rw [hsplit]
    unfold quadOnesL dotL matVecL
    have hpow : sumList (fun i => sumList (fun k => matPowL S T_bitCompat ((j - 1) + (j + 1)) i k) S) S =
        sumList (fun i => sumList (fun k =>
          sumList (fun r => matPowL S T_bitCompat (j - 1) i r * matPowL S T_bitCompat (j + 1) r k) S) S) S := by
      apply sumList_congr; intro i hi
      apply sumList_congr; intro k _
      exact matPowL_add hSnd T_bitCompat (j - 1) (j + 1) hi
    rw [hpow]
    calc sumList (fun i => sumList (fun k =>
            sumList (fun r => matPowL S T_bitCompat (j - 1) i r * matPowL S T_bitCompat (j + 1) r k) S) S) S
        = sumList (fun i => sumList (fun r =>
            sumList (fun k => matPowL S T_bitCompat (j - 1) i r * matPowL S T_bitCompat (j + 1) r k) S) S) S := by
            apply sumList_congr; intro i _; exact sumList_comm _ S S
      _ = sumList (fun r => sumList (fun i =>
            sumList (fun k => matPowL S T_bitCompat (j - 1) i r * matPowL S T_bitCompat (j + 1) r k) S) S) S :=
            sumList_comm _ S S
      _ = sumList (fun r =>
            (sumList (fun i => matPowL S T_bitCompat (j - 1) r i * 1) S) *
            (sumList (fun k => matPowL S T_bitCompat (j + 1) r k * 1) S)) S := by
            apply sumList_congr; intro r hr
            calc sumList (fun i => sumList (fun k => matPowL S T_bitCompat (j - 1) i r * matPowL S T_bitCompat (j + 1) r k) S) S
                = sumList (fun i => matPowL S T_bitCompat (j - 1) i r * sumList (fun k => matPowL S T_bitCompat (j + 1) r k) S) S := by
                    apply sumList_congr; intro i _; rw [sumList_mul_left]
              _ = (sumList (fun i => matPowL S T_bitCompat (j - 1) i r) S) * (sumList (fun k => matPowL S T_bitCompat (j + 1) r k) S) := by
                    rw [sumList_mul_right]
              _ = _ := by
                    congr 1
                    · apply sumList_congr; intro i hi
                      rw [matPowL_symm hSnd T_bitCompat hsym (j - 1) hi hr, Nat.mul_one]
                    · apply sumList_congr; intro k _
                      rw [Nat.mul_one]
  rw [hmid, hfk (j - 1), hfk (j + 1)]
  exact cauchy_schwarz_list S
    (matVecL S (matPowL S T_bitCompat (j - 1)) (fun _ => 1))
    (matVecL S (matPowL S T_bitCompat (j + 1)) (fun _ => 1))

theorem finite_lower_bound_c (a b r q : Nat) (pa pb : Bool) :
    G3D a b (2 * r + 3) pa pb false ^ q ≤
      G3D a b (2 * r + 1) pa pb false ^ q * G3D a b (2 * r + 1 + 2 * q) pa pb false := by
  have h := log_convex_seq_simple (a := fun k => G3D a b (2 * k + 1) pa pb false)
    (fun k => G3D_pos a b (2 * k + 1) pa pb false)
    (odd_log_convex_c a b pa pb) r q
  have h1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
  have h2 : 2 * (r + q) + 1 = 2 * r + 1 + 2 * q := by omega
  rw [h1, h2] at h
  exact h

/-! ### 5. 3D Diagonal Hybrid Slab Lower Bound in Pure `Nat` (`∀ N ≥ N₀`) -/

/--
  **Theorem LB-3D (Diagonal Hybrid Slab Lower Bound in Pure `Nat`):**
  For odd slab thicknesses `a₀ = 2*r + 1`, `a₁ = 2*r + 3`, odd open strip widths
  `b₀ = 2*s + 1`, `b₁ = 2*s + 3`, and even cylinder circumference `2*p` (`p ≥ 1`),
  given:
    1. A lower Collatz-Wielandt certificate `(w_hi, P_hi, Q_hi)` on `Open (a₁, b₁)`,
    2. An upper Collatz-Wielandt certificate `(v_lo, P_lo, Q_lo)` on `Open (a₁, b₀)`,
    3. An upper Collatz-Wielandt certificate `(v_den, P_den, Q_den)` on `Cyl (a₀, 2*p)`,
  and positive integers `A, B` satisfying the single pure-`Nat` cross-multiplication:
      `A ^ (4 * p) * Q_hi ^ p * P_lo ^ p * P_den < B ^ (4 * p) * P_hi ^ p * Q_lo ^ p * Q_den`,
  there exists `N₀` such that for ALL `N ≥ N₀` (both parities):
      `A ^ (N * N * N) ≤ B ^ (N * N * N) * G N N N`.
-/
theorem diagonal_lower_bound_3d_nat
    (r s p : Nat) (hp : p ≥ 1)
    -- 1. Lower CW cert on Open (2*r+3, 2*s+3)
    (w_hi : Nat → Nat) (P_hi Q_hi wMax_hi S_hi : Nat)
    (hP_hi_pos : P_hi ≥ 1) (hQ_hi_pos : Q_hi ≥ 1) (hwMax_hi_pos : wMax_hi ≥ 1) (hS_hi_pos : S_hi ≥ 1)
    (hwMax_hi : ∀ x ∈ validSlices (2 * r + 3) (2 * s + 3) false false, w_hi x ≤ wMax_hi)
    (hS_hi : S_hi ≤ sumList w_hi (validSlices (2 * r + 3) (2 * s + 3) false false))
    (hcert_hi : ∀ x ∈ validSlices (2 * r + 3) (2 * s + 3) false false,
      P_hi * w_hi x ≤ Q_hi * matVecL (validSlices (2 * r + 3) (2 * s + 3) false false) T_bitCompat w_hi x)
    -- 2. Upper CW cert on Open (2*r+3, 2*s+1)
    (v_lo : Nat → Nat) (P_lo Q_lo vMin_lo S_lo : Nat)
    (hP_lo_pos : P_lo ≥ 1) (hQ_lo_pos : Q_lo ≥ 1) (hvMin_lo_pos : vMin_lo ≥ 1) (hS_lo_pos : S_lo ≥ 1)
    (hvMin_lo : ∀ x ∈ validSlices (2 * r + 3) (2 * s + 1) false false, vMin_lo ≤ v_lo x)
    (hS_lo : sumList v_lo (validSlices (2 * r + 3) (2 * s + 1) false false) ≤ S_lo)
    (hcert_lo : ∀ x ∈ validSlices (2 * r + 3) (2 * s + 1) false false,
      Q_lo * matVecL (validSlices (2 * r + 3) (2 * s + 1) false false) T_bitCompat v_lo x ≤ P_lo * v_lo x)
    -- 3. Upper CW cert on Cyl (2*r+1, 2*p)
    (v_den : Nat → Nat) (P_den Q_den vMin_den S_den : Nat)
    (hP_den_pos : P_den ≥ 1) (hQ_den_pos : Q_den ≥ 1) (hvMin_den_pos : vMin_den ≥ 1) (hS_den_pos : S_den ≥ 1)
    (hvMin_den : ∀ x ∈ validSlices (2 * r + 1) (2 * p) false true, vMin_den ≤ v_den x)
    (hS_den : sumList v_den (validSlices (2 * r + 1) (2 * p) false true) ≤ S_den)
    (hcert_den : ∀ x ∈ validSlices (2 * r + 1) (2 * p) false true,
      Q_den * matVecL (validSlices (2 * r + 1) (2 * p) false true) T_bitCompat v_den x ≤ P_den * v_den x)
    -- Target rational bound A / B
    (A B : Nat) (hA : A ≥ 1) (hB : B ≥ 1)
    (hstrict : A ^ (4 * p) * Q_hi ^ p * P_lo ^ p * P_den <
               B ^ (4 * p) * P_hi ^ p * Q_lo ^ p * Q_den) :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → A ^ (N * N * N) ≤ B ^ (N * N * N) * G N N N := by
  let a0 := 2 * r + 1
  let a1 := 2 * r + 3
  let b0 := 2 * s + 1
  let b1 := 2 * s + 3
  let L := A ^ (4 * p) * Q_hi ^ p * P_lo ^ p * P_den
  let U := B ^ (4 * p) * P_hi ^ p * Q_lo ^ p * Q_den
  have hLU : L < U := hstrict
  have hL : L ≥ 1 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ A hA) (Nat.one_le_pow _ Q_hi hQ_hi_pos))
      (Nat.one_le_pow _ P_lo hP_lo_pos)) hP_den_pos
  -- Coarse explicit O(N^2) prefactor constant C:
  let cA := a0 + b0 + 2 * p + 4
  let cPQ := b0 + 2 * p
  let C := (wMax_hi * S_lo) * (2 ^ a0 * S_den) * (P_hi * Q_lo) ^ cPQ * A ^ cA
  have hC : C ≥ 1 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwMax_hi_pos hS_lo_pos)
      (Nat.mul_pos (Nat.two_pow_pos a0) hS_den_pos))
      (Nat.one_le_pow _ _ (Nat.mul_pos hP_hi_pos hQ_lo_pos)))
      (Nat.one_le_pow _ A hA)
  -- Choose N0 large enough that 2*q1 ≥ N/2, 2*p*k2 ≥ N/2, t ≥ N/2, so 4*p*E ≥ N^3/8 ≥ 4*p*N^2*(C*L)
  let N0 := max (2 * (a0 + b0 + 2 * p + 4)) (32 * p * (C * L) + 1)
  refine ⟨N0, ?_⟩
  intro N hN
  have hNsmall : N ≥ 2 * (a0 + b0 + 2 * p + 4) := Nat.le_trans (Nat.le_max_left _ _) hN
  have hNbig : N ≥ 32 * p * (C * L) + 1 := Nat.le_trans (Nat.le_max_right _ _) hN
  obtain ⟨t, ht_eq⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
  let q1 := (N - a0) / 2
  let q2 := (N - b0 - 2 * p) / 2
  let b := b0 + 2 * q2
  have ha_le : a0 + 2 * q1 ≤ N := by omega
  have hb_le : b ≤ N := by omega
  have hq1_le : q1 ≤ N := by omega
  have hq2_le : q2 ≤ N := by omega
  have h2q1_ge : N ≤ 2 * q1 + a0 + 1 := by omega
  have hb_ge : N ≤ b + 2 * p + 1 := by omega
  let k2 := (b + 2 * p - 1) / (2 * p)
  have hk2_b := ceil_div_bounds b (2 * p) (by omega) (by omega)
  have hk2_ge : b ≤ 2 * p * k2 := hk2_b.1
  have hk2_le : 2 * p * k2 ≤ b + 2 * p := hk2_b.2.1
  have h2pk2_le_N : 2 * p * k2 ≤ N := by omega
  have hk2_1 : k2 ≥ 1 := hk2_b.2.2
  have hk2_le_N : k2 ≤ N := by
    have : 2 * p * k2 ≤ 2 * p * N := by
      have h2p : 2 * p ≥ 2 := by omega
      have : b + 2 * p ≤ 2 * N := by omega
      have : 2 * N ≤ 2 * p * N := Nat.mul_le_mul_right N h2p
      omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- Step 1: Axis 1 log-convexity + monotonicity: G a1 b N ^ q1 ≤ G a0 b N ^ q1 * G N N N
  have hstep1 : G a1 b N ^ q1 ≤ G a0 b N ^ q1 * G N N N := by
    have hlc : G a1 b N ^ q1 ≤ G a0 b N ^ q1 * G (a0 + 2 * q1) b N := by
      unfold G
      rw [G3D_swap_ac a1 b N, G3D_swap_ac a0 b N, G3D_swap_ac (a0 + 2 * q1) b N]
      exact finite_lower_bound_c N b r q1 false false
    have hm : G (a0 + 2 * q1) b N ≤ G N N N := by
      unfold G
      exact Nat.le_trans (G3D_mono_a_le false false ha_le) (G3D_mono_b_le false false hb_le)
    exact Nat.le_trans hlc (Nat.mul_le_mul_left _ hm)
  -- Step 2: Axis 2 log-convexity on G a1 b N: G a1 b1 N ^ q2 ≤ G a1 b0 N ^ q2 * G a1 b N
  have hstep2 : G a1 b1 N ^ q2 ≤ G a1 b0 N ^ q2 * G a1 b N := by
    unfold G
    rw [G3D_swap_bc a1 b1 N, G3D_swap_bc a1 b0 N, G3D_swap_bc a1 b N]
    exact finite_lower_bound_c a1 N s q2 false false
  -- Step 3: Axis 2 periodic cylinder UB on G a0 b N
  have hstep3 : G a0 b N ≤ G a0 1 N * Gcyl2 a0 (2 * p) N ^ k2 := by
    unfold G Gcyl2
    have hm : G3D a0 b N false false false ≤ G3D a0 (2 * p * k2) N false false false :=
      G3D_mono_b_le false false hk2_ge
    refine Nat.le_trans hm ?_
    rw [G3D_swap_bc a0 (2 * p * k2) N, G3D_swap_bc a0 1 N, G3D_swap_bc a0 (2 * p) N]
    exact finite_upper_bound_c a0 N p k2 false false hp hk2_1
  -- Combine Steps 1, 2, 3:
  have hcomb_geom : G a1 b1 N ^ (q1 * q2) ≤
      G a1 b0 N ^ (q1 * q2) * G a0 1 N ^ q1 * Gcyl2 a0 (2 * p) N ^ (q1 * k2) * G N N N := by
    have h2q1 := nat_pow_le_pow_of_le (k := q1) hstep2
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q2 q1] at h2q1
    have h3q1 := nat_pow_le_pow_of_le (k := q1) hstep3
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k2 q1] at h3q1
    calc G a1 b1 N ^ (q1 * q2)
        ≤ G a1 b0 N ^ (q1 * q2) * G a1 b N ^ q1 := h2q1
      _ ≤ G a1 b0 N ^ (q1 * q2) * (G a0 b N ^ q1 * G N N N) := Nat.mul_le_mul_left _ hstep1
      _ ≤ G a1 b0 N ^ (q1 * q2) * ((G a0 1 N ^ q1 * Gcyl2 a0 (2 * p) N ^ (q1 * k2)) * G N N N) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3q1)
      _ = G a1 b0 N ^ (q1 * q2) * G a0 1 N ^ q1 * Gcyl2 a0 (2 * p) N ^ (q1 * k2) * G N N N := by ac_rfl
  -- Step 4: Plug in the 3 Collatz-Wielandt certificates at length N = t + 1
  have hcw_hi : P_hi ^ t ≤ wMax_hi * Q_hi ^ t * G a1 b1 N := by
    have h := cw_lower_quad (validSlices_nodup a1 b1 false false) T_bitCompat w_hi P_hi Q_hi wMax_hi S_hi
      hwMax_hi hS_hi hcert_hi t
    unfold G
    rw [ht_eq, G3D_eq_transfer a1 b1 t false false]
    have h1 : P_hi ^ t ≤ S_hi * P_hi ^ t := by
      have := Nat.mul_le_mul_right (P_hi ^ t) hS_hi_pos; simpa [Nat.one_mul] using this
    exact Nat.le_trans h1 h
  have hcw_lo : Q_lo ^ t * G a1 b0 N ≤ S_lo * P_lo ^ t := by
    have h := cw_upper_quad (validSlices_nodup a1 b0 false false) T_bitCompat v_lo P_lo Q_lo vMin_lo S_lo
      hvMin_lo hS_lo hcert_lo t
    unfold G
    rw [ht_eq, G3D_eq_transfer a1 b0 t false false]
    have h1 : Q_lo ^ t * quadOnesL (validSlices a1 b0 false false)
        (matPowL (validSlices a1 b0 false false) T_bitCompat t) ≤
        vMin_lo * Q_lo ^ t * quadOnesL (validSlices a1 b0 false false)
        (matPowL (validSlices a1 b0 false false) T_bitCompat t) := by
      rw [Nat.mul_assoc]
      have := Nat.mul_le_mul_right (Q_lo ^ t * quadOnesL (validSlices a1 b0 false false)
        (matPowL (validSlices a1 b0 false false) T_bitCompat t)) hvMin_lo_pos
      simpa [Nat.one_mul] using this
    exact Nat.le_trans h1 h
  have hcw_den : Q_den ^ t * Gcyl2 a0 (2 * p) N ≤ S_den * P_den ^ t := by
    have h := cw_upper_quad (validSlices_nodup a0 (2 * p) false true) T_bitCompat v_den P_den Q_den vMin_den S_den
      hvMin_den hS_den hcert_den t
    unfold Gcyl2
    rw [ht_eq, G3D_eq_transfer a0 (2 * p) t false true]
    have h1 : Q_den ^ t * quadOnesL (validSlices a0 (2 * p) false true)
        (matPowL (validSlices a0 (2 * p) false true) T_bitCompat t) ≤
        vMin_den * Q_den ^ t * quadOnesL (validSlices a0 (2 * p) false true)
        (matPowL (validSlices a0 (2 * p) false true) T_bitCompat t) := by
      rw [Nat.mul_assoc]
      have := Nat.mul_le_mul_right (Q_den ^ t * quadOnesL (validSlices a0 (2 * p) false true)
        (matPowL (validSlices a0 (2 * p) false true) T_bitCompat t)) hvMin_den_pos
      simpa [Nat.one_mul] using this
    exact Nat.le_trans h1 h
  have hb_a01 : G a0 1 N ^ q1 ≤ (2 ^ a0) ^ (N * N) := by
    unfold G
    have h := G3D_le_two_pow a0 1 N false false false
    have hpow := nat_pow_le_pow_of_le (k := q1) h
    rw [← Nat.pow_mul, Nat.mul_one] at hpow
    rw [← Nat.pow_mul]
    refine Nat.le_trans hpow (nat_pow_mono_exp (by decide) ?_)
    calc N * a0 * q1 = a0 * (N * q1) := by ac_rfl
      _ ≤ a0 * (N * N) := Nat.mul_le_mul_left a0 (Nat.mul_le_mul_left N hq1_le)
  -- Raise CW inequalities and combine with hcomb_geom!
  let M1 := q1 * q2
  let M2 := q1 * k2
  let E := M2 * t
  have hM1_le : M1 ≤ N * N := Nat.mul_le_mul hq1_le hq2_le
  have hM2_le : M2 ≤ N * N := Nat.mul_le_mul hq1_le hk2_le_N
  have hp_hi := nat_pow_le_pow_of_le (k := M1) hcw_hi
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp_hi
  have hp_lo := nat_pow_le_pow_of_le (k := M1) hcw_lo
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp_lo
  have hp_den := nat_pow_le_pow_of_le (k := M2) hcw_den
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp_den
  have hcomb_cw : (P_hi * Q_lo) ^ (M1 * t) * Q_den ^ E ≤
      (wMax_hi * S_lo) ^ (N * N) * (2 ^ a0 * S_den) ^ (N * N) *
      (Q_hi * P_lo) ^ (M1 * t) * P_den ^ E * G N N N := by
    have htM1 : t * M1 = M1 * t := Nat.mul_comm t M1
    have htM2 : t * M2 = E := Nat.mul_comm t M2
    rw [htM1] at hp_hi hp_lo
    rw [htM2] at hp_den
    have hmul1 : Q_lo ^ (M1 * t) * Q_den ^ E * P_hi ^ (M1 * t) ≤
        wMax_hi ^ M1 * Q_hi ^ (M1 * t) * (Q_lo ^ (M1 * t) * G a1 b0 N ^ M1) *
        G a0 1 N ^ q1 * (Q_den ^ E * Gcyl2 a0 (2 * p) N ^ M2) * G N N N := by
      have h1 := Nat.mul_le_mul_left (Q_lo ^ (M1 * t) * Q_den ^ E) hp_hi
      have h2 := Nat.mul_le_mul_left (Q_lo ^ (M1 * t) * Q_den ^ E * (wMax_hi ^ M1 * Q_hi ^ (M1 * t))) hcomb_geom
      have hrearr1 : Q_lo ^ (M1 * t) * Q_den ^ E * (wMax_hi ^ M1 * Q_hi ^ (M1 * t) * G a1 b1 N ^ M1) =
          Q_lo ^ (M1 * t) * Q_den ^ E * (wMax_hi ^ M1 * Q_hi ^ (M1 * t)) * G a1 b1 N ^ M1 := by ac_rfl
      have hrearr2 : Q_lo ^ (M1 * t) * Q_den ^ E * (wMax_hi ^ M1 * Q_hi ^ (M1 * t)) *
          (G a1 b0 N ^ M1 * G a0 1 N ^ q1 * Gcyl2 a0 (2 * p) N ^ M2 * G N N N) =
          wMax_hi ^ M1 * Q_hi ^ (M1 * t) * (Q_lo ^ (M1 * t) * G a1 b0 N ^ M1) *
          G a0 1 N ^ q1 * (Q_den ^ E * Gcyl2 a0 (2 * p) N ^ M2) * G N N N := by ac_rfl
      rw [hrearr1] at h1
      exact Nat.le_trans h1 (hrearr2 ▸ h2)
    have hmul2 : wMax_hi ^ M1 * Q_hi ^ (M1 * t) * (Q_lo ^ (M1 * t) * G a1 b0 N ^ M1) *
        G a0 1 N ^ q1 * (Q_den ^ E * Gcyl2 a0 (2 * p) N ^ M2) * G N N N ≤
        wMax_hi ^ M1 * Q_hi ^ (M1 * t) * (S_lo ^ M1 * P_lo ^ (M1 * t)) *
        (2 ^ a0) ^ (N * N) * (S_den ^ M2 * P_den ^ E) * G N N N := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ hp_lo
        · exact hb_a01
      · exact hp_den
    have hws : wMax_hi ^ M1 * S_lo ^ M1 ≤ (wMax_hi * S_lo) ^ (N * N) := by
      rw [← Nat.mul_pow]; exact nat_pow_mono_exp (Nat.mul_pos hwMax_hi_pos hS_lo_pos) hM1_le
    have h2s : (2 ^ a0) ^ (N * N) * S_den ^ M2 ≤ (2 ^ a0 * S_den) ^ (N * N) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (nat_pow_mono_exp hS_den_pos hM2_le)
    calc (P_hi * Q_lo) ^ (M1 * t) * Q_den ^ E
        = Q_lo ^ (M1 * t) * Q_den ^ E * P_hi ^ (M1 * t) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ wMax_hi ^ M1 * Q_hi ^ (M1 * t) * (S_lo ^ M1 * P_lo ^ (M1 * t)) *
            (2 ^ a0) ^ (N * N) * (S_den ^ M2 * P_den ^ E) * G N N N := Nat.le_trans hmul1 hmul2
      _ = (wMax_hi ^ M1 * S_lo ^ M1) * ((2 ^ a0) ^ (N * N) * S_den ^ M2) *
            ((Q_hi ^ (M1 * t) * P_lo ^ (M1 * t)) * P_den ^ E * G N N N) := by ac_rfl
      _ ≤ (wMax_hi * S_lo) ^ (N * N) * (2 ^ a0 * S_den) ^ (N * N) *
            ((Q_hi * P_lo) ^ (M1 * t) * P_den ^ E * G N N N) := by
          rw [Nat.mul_pow Q_hi P_lo]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hws h2s)
      _ = (wMax_hi * S_lo) ^ (N * N) * (2 ^ a0 * S_den) ^ (N * N) *
            (Q_hi * P_lo) ^ (M1 * t) * P_den ^ E * G N N N := by ac_rfl
  -- Step 5: Compare M1 * t vs p * E, and 4 * p * E vs N^3!
  have hM1_le_pE : M1 * t ≤ p * E := by
    have h1 : q2 ≤ p * k2 := by
      have h2 : 2 * q2 ≤ 2 * (p * k2) := by rw [← Nat.mul_assoc]; omega
      omega
    have h2 : M1 ≤ p * M2 := by
      dsimp only [M1, M2]
      calc q1 * q2 ≤ q1 * (p * k2) := Nat.mul_le_mul_left q1 h1
        _ = p * (q1 * k2) := by ac_rfl
    dsimp only [E]
    calc M1 * t ≤ (p * M2) * t := Nat.mul_le_mul_right t h2
      _ = p * (M2 * t) := Nat.mul_assoc p M2 t
  obtain ⟨dPQ, hdPQ⟩ := Nat.exists_eq_add_of_le hM1_le_pE
  have hdPQ_le : dPQ ≤ cPQ * (N * N) := by
    have h1 : p * k2 ≤ q2 + cPQ := by
      have h2 : 2 * (p * k2) ≤ 2 * (q2 + cPQ) := by
        rw [← Nat.mul_assoc, Nat.mul_add]; dsimp only [cPQ]; omega
      omega
    have h2 : p * M2 ≤ M1 + cPQ * q1 := by
      dsimp only [M1, M2]
      calc p * (q1 * k2) = q1 * (p * k2) := by ac_rfl
        _ ≤ q1 * (q2 + cPQ) := Nat.mul_le_mul_left q1 h1
        _ = q1 * q2 + cPQ * q1 := by rw [Nat.mul_add, Nat.mul_comm q1 cPQ]
    have h3 : p * E ≤ M1 * t + cPQ * (q1 * t) := by
      dsimp only [E]
      calc p * (M2 * t) = (p * M2) * t := (Nat.mul_assoc _ _ _).symm
        _ ≤ (M1 + cPQ * q1) * t := Nat.mul_le_mul_right t h2
        _ = M1 * t + cPQ * (q1 * t) := by rw [Nat.add_mul, Nat.mul_assoc cPQ q1 t]
    have h4 : q1 * t ≤ N * N := Nat.mul_le_mul hq1_le (by omega)
    have h5 : cPQ * (q1 * t) ≤ cPQ * (N * N) := Nat.mul_le_mul_left cPQ h4
    omega
  -- Step 6: Compare 4*p*E = (2*q1)*(2*p*k2)*t against N^3 (always ≤ N^3 since 2*p*k2 ≤ N!)
  have h4pE_eq : 4 * p * E = (2 * q1) * (2 * p * k2) * t := by
    dsimp only [E, M2]
    have h4 : 4 * p = 2 * (2 * p) := by omega
    rw [h4]; ac_rfl
  have h4pE_le : 4 * p * E ≤ N * N * N := by
    rw [h4pE_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2pk2_le_N) (by omega)
  obtain ⟨dA, hdA⟩ := Nat.exists_eq_add_of_le h4pE_le
  have hdA_le : dA ≤ cA * (N * N) := by
    -- N^3 - (2*q1)*(2*p*k2)*t ≤ ((N - 2*q1) + (N - 2*p*k2) + (N - t)) * N^2 ≤ cA * N^2
    have h1 : N * N * N ≤ (2 * q1) * N * N + (a0 + 1) * (N * N) := by
      have hsub := Nat.mul_le_mul_right (N * N) h2q1_ge
      rw [Nat.add_mul, Nat.add_mul] at hsub
      have hcomm : (2 * q1) * (N * N) = (2 * q1) * N * N := (Nat.mul_assoc _ _ _).symm
      have hcomm2 : (a0 + 1) * (N * N) = a0 * (N * N) + 1 * (N * N) := Nat.add_mul a0 1 (N * N)
      rw [← Nat.mul_assoc] at hsub
      omega
    have h2 : (2 * q1) * N * N ≤ (2 * q1) * (2 * p * k2) * N + (2 * p + 1) * (N * N) := by
      have hbk : N ≤ 2 * p * k2 + (2 * p + 1) := by omega
      have hm := Nat.mul_le_mul_left (2 * q1) hbk
      rw [Nat.mul_add] at hm
      have hm2 := Nat.mul_le_mul_right N hm
      rw [Nat.add_mul] at hm2
      have hbound : (2 * q1) * (2 * p + 1) * N ≤ (2 * p + 1) * (N * N) := by
        calc (2 * q1) * (2 * p + 1) * N = (2 * p + 1) * ((2 * q1) * N) := by ac_rfl
          _ ≤ (2 * p + 1) * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N (by omega))
      omega
    have h3 : (2 * q1) * (2 * p * k2) * N ≤ (2 * q1) * (2 * p * k2) * t + 1 * (N * N) := by
      have hbound : (2 * q1) * (2 * p * k2) ≤ N * N := Nat.mul_le_mul (by omega) h2pk2_le_N
      have hsplit : (2 * q1) * (2 * p * k2) * N = (2 * q1) * (2 * p * k2) * t + (2 * q1) * (2 * p * k2) := by
        calc (2 * q1) * (2 * p * k2) * N
            = (2 * q1) * (2 * p * k2) * (t + 1) := congrArg ((2 * q1) * (2 * p * k2) * ·) ht_eq
          _ = (2 * q1) * (2 * p * k2) * t + (2 * q1) * (2 * p * k2) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hsum : (a0 + 1) * (N * N) + (2 * p + 1) * (N * N) + 1 * (N * N) ≤ cA * (N * N) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right (N * N) (by dsimp only [cA]; omega)
    rw [h4pE_eq] at hdA
    omega
  -- Step 7: Show E ≥ N * N * (C * L) so bernoulli_cubic applies!
  have hE_ge : E ≥ N * N * (C * L) := by
    have h2q1_half : N ≤ 2 * (2 * q1) := by omega
    have h2pk2_half : N ≤ 2 * (2 * p * k2) := by omega
    have ht_half : N ≤ 2 * t := by omega
    have hcube : N * N * N ≤ 8 * (4 * p * E) := by
      rw [h4pE_eq]
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul h2q1_half h2pk2_half) ht_half
      have hrearr : (2 * (2 * q1)) * (2 * (2 * p * k2)) * (2 * t) =
          8 * ((2 * q1) * (2 * p * k2) * t) := by
        calc (2 * (2 * q1)) * (2 * (2 * p * k2)) * (2 * t)
            = (2 * 2 * 2) * ((2 * q1) * (2 * p * k2) * t) := by ac_rfl
          _ = 8 * ((2 * q1) * (2 * p * k2) * t) := rfl
      rwa [hrearr] at hprod
    have h32p_pos : 32 * p > 0 := by omega
    have hcmp : (32 * p) * (N * N * (C * L)) ≤ (32 * p) * E := by
      calc (32 * p) * (N * N * (C * L))
          = N * N * (32 * p * (C * L)) := by ac_rfl
        _ ≤ N * N * N := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 8 * (4 * p * E) := hcube
        _ = (32 * p) * E := by
            have h32 : 8 * 4 = 32 := rfl
            calc 8 * (4 * p * E) = (8 * 4) * p * E := by ac_rfl
              _ = (32 * p) * E := by rw [h32]
    exact Nat.le_of_mul_le_mul_left hcmp h32p_pos
  have hbern : C ^ (N * N) * L ^ E ≤ U ^ E := bernoulli_cubic hLU hL hC hE_ge
  -- Step 8: Assemble final inequality and cancel `(P_hi * Q_lo) ^ (p * E) * Q_den ^ E > 0`!
  have hPQ_pos : 0 < P_hi * Q_lo := Nat.mul_pos hP_hi_pos hQ_lo_pos
  have hPQ_d : (P_hi * Q_lo) ^ dPQ ≤ ((P_hi * Q_lo) ^ cPQ) ^ (N * N) := by
    rw [← Nat.pow_mul]; exact nat_pow_mono_exp hPQ_pos hdPQ_le
  have hAd : A ^ dA ≤ (A ^ cA) ^ (N * N) := by
    rw [← Nat.pow_mul]; exact nat_pow_mono_exp hA hdA_le
  have hQP_le : (Q_hi * P_lo) ^ (M1 * t) ≤ (Q_hi * P_lo) ^ (p * E) :=
    nat_pow_mono_exp (Nat.mul_pos hQ_hi_pos hP_lo_pos) hM1_le_pE
  have hU_expand : U ^ E = B ^ (4 * p * E) * (P_hi * Q_lo) ^ (p * E) * Q_den ^ E := by
    dsimp only [U]
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow]
    ac_rfl
  have hL_expand : L ^ E = A ^ (4 * p * E) * (Q_hi * P_lo) ^ (p * E) * P_den ^ E := by
    dsimp only [L]
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow]
    ac_rfl
  have hC_expand : C ^ (N * N) =
      (wMax_hi * S_lo) ^ (N * N) * (2 ^ a0 * S_den) ^ (N * N) *
      ((P_hi * Q_lo) ^ cPQ) ^ (N * N) * (A ^ cA) ^ (N * N) := by
    dsimp only [C]
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  have hfull : (P_hi * Q_lo) ^ (p * E) * Q_den ^ E * A ^ (N * N * N) ≤
               (P_hi * Q_lo) ^ (p * E) * Q_den ^ E * (B ^ (N * N * N) * G N N N) := by
    calc (P_hi * Q_lo) ^ (p * E) * Q_den ^ E * A ^ (N * N * N)
        = (P_hi * Q_lo) ^ dPQ * A ^ dA * A ^ (4 * p * E) *
            ((P_hi * Q_lo) ^ (M1 * t) * Q_den ^ E) := by
            rw [hdPQ, hdA, Nat.pow_add, Nat.pow_add]; ac_rfl
      _ ≤ ((P_hi * Q_lo) ^ cPQ) ^ (N * N) * (A ^ cA) ^ (N * N) * A ^ (4 * p * E) *
            ((wMax_hi * S_lo) ^ (N * N) * (2 ^ a0 * S_den) ^ (N * N) *
             (Q_hi * P_lo) ^ (M1 * t) * P_den ^ E * G N N N) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hPQ_d hAd)) hcomb_cw
      _ ≤ ((P_hi * Q_lo) ^ cPQ) ^ (N * N) * (A ^ cA) ^ (N * N) * A ^ (4 * p * E) *
            ((wMax_hi * S_lo) ^ (N * N) * (2 ^ a0 * S_den) ^ (N * N) *
             (Q_hi * P_lo) ^ (p * E) * P_den ^ E * G N N N) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hQP_le
      _ = (C ^ (N * N) * L ^ E) * G N N N := by
            rw [hC_expand, hL_expand]; ac_rfl
      _ ≤ U ^ E * G N N N := Nat.mul_le_mul_right _ hbern
      _ = (P_hi * Q_lo) ^ (p * E) * Q_den ^ E * (B ^ (4 * p * E) * G N N N) := by
            rw [hU_expand]; ac_rfl
      _ ≤ (P_hi * Q_lo) ^ (p * E) * Q_den ^ E * (B ^ (N * N * N) * G N N N) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (nat_pow_mono_exp hB h4pE_le))
  have hcancel_pos : 0 < (P_hi * Q_lo) ^ (p * E) * Q_den ^ E :=
    Nat.mul_pos (Nat.one_le_pow _ _ hPQ_pos) (Nat.one_le_pow _ _ hQ_den_pos)
  exact Nat.le_of_mul_le_mul_left hfull hcancel_pos

end HardCube3D

/-
  HardSquare/Bounds.lean
  Pure-`Nat` finite bounds (`L6`, open odd-width `L7`) and diagonal asymptotic
  enclosure theorems (`diagonal_lower_bound_nat`, `diagonal_upper_bound_nat`)
  for ALL sufficiently large `N ≥ N₀` (no iterated limits, no `Real`, no `Int`).
-/

import HardSquare.Grid

namespace HardSquare

/-! ### 1. Finite Upper Bound (`L6`): `F (2*p*k) n ≤ F 1 n * (Zcyl (2*p) n)^k` -/

theorem F_one_eq_openStates_len (n : Nat) : F 1 n = (openStates n).length := by
  rw [F_symm 1 n, F_eq_open_transfer n 0]
  unfold quadOnesL
  have hS := openStates_nodup n
  have hrow : ∀ i ∈ openStates n, sumList (fun j => matPowL (openStates n) T_compat 0 i j) (openStates n) = 1 := by
    intro i hi
    simp only [matPowL, matId]
    have hdelta : ∀ (l : List (List Bool)) (x : List Bool), l.Nodup → x ∈ l →
        sumList (fun j => if x = j then 1 else 0) l = 1 := by
      intro l x hnd hmem
      induction l with
      | nil => cases hmem
      | cons a as iha =>
        have ⟨ha_not, has⟩ := List.nodup_cons.mp hnd
        simp only [sumList]
        by_cases hxa : x = a
        · subst hxa
          rw [if_pos rfl]
          have hz : sumList (fun j => if x = j then 1 else 0) as = 0 := by
            rw [sumList_congr (g := fun _ => 0)]
            · exact sumList_zero _
            · intro y hy
              have hne : x ≠ y := fun h => ha_not (h ▸ hy)
              simp [hne]
          rw [hz, Nat.add_zero]
        · have hxas : x ∈ as := by
            cases hmem with
            | head => exact absurd rfl hxa
            | tail _ h => exact h
          rw [if_neg hxa, Nat.zero_add]
          exact iha has hxas
    exact hdelta (openStates n) i hS hi
  rw [sumList_congr hrow, sumList_const, Nat.mul_one]

/-- `L6`: For all `p ≥ 1`, `k ≥ 1`, `n : Nat`,
    `F (2 * p * k) n ≤ F 1 n * (Zcyl (2 * p) n) ^ k`. -/
theorem finite_upper_bound (p k n : Nat) (hp : p ≥ 1) (hk : k ≥ 1) :
    F (2 * p * k) n ≤ F 1 n * (Zcyl (2 * p) n) ^ k := by
  let S := openStates n
  have hSnd : S.Nodup := openStates_nodup n
  have hsym : ∀ x ∈ S, ∀ y ∈ S, T_compat x y = T_compat y x :=
    fun x _ y _ => T_compat_symm x y
  -- Step 1: F (2*p*k) n ≤ F (2*p*k + 1) n = 1^T (T_n^open)^(2*p*k) 1
  have h1 : F (2 * p * k) n ≤ F (2 * p * k + 1) n := F_mono_left (2 * p * k) n
  have h2 : F (2 * p * k + 1) n = quadOnesL S (matPowL S T_compat (2 * (p * k))) := by
    rw [F_symm (2 * p * k + 1) n, F_eq_open_transfer n (2 * p * k)]
    have hmul : 2 * p * k = 2 * (p * k) := Nat.mul_assoc 2 p k
    rw [hmul]
  -- Step 2: quadOnesL S (A^(2*p*k)) = ||B^k 1||_2^2 where B = A^p
  let B := matPowL S T_compat p
  have hBsym : ∀ x ∈ S, ∀ y ∈ S, B x y = B y x :=
    fun x hx y hy => matPowL_symm hSnd T_compat hsym p hx hy
  have h3 : quadOnesL S (matPowL S T_compat (2 * (p * k))) =
      dotL S (matVecL S (matPowL S B k) (fun _ => 1)) (matVecL S (matPowL S B k) (fun _ => 1)) := by
    rw [quadOnes_pow_even_eq_norm hSnd T_compat hsym (p * k)]
    have hvec_eq : ∀ i ∈ S, matVecL S (matPowL S T_compat (p * k)) (fun _ => 1) i =
        matVecL S (matPowL S B k) (fun _ => 1) i := by
      intro i hi
      apply sumList_congr; intro j _
      rw [matPowL_mul hSnd T_compat p k hi]
    apply sumList_congr; intro i hi
    rw [hvec_eq i hi]
  -- Step 3: ||B^k 1||_2^2 ≤ ||B^k||_F^2 * ||1||_2^2
  have h4 : dotL S (matVecL S (matPowL S B k) (fun _ => 1)) (matVecL S (matPowL S B k) (fun _ => 1)) ≤
      frobSqL S (matPowL S B k) * dotL S (fun _ => 1) (fun _ => 1) :=
    matVec_norm_le_frob S (matPowL S B k) (fun _ => 1)
  have hones : dotL S (fun _ => 1) (fun _ => 1) = F 1 n := by
    unfold dotL
    simp only [Nat.mul_one, sumList_const]
    rw [F_one_eq_openStates_len]
  -- Step 4: ||B^k||_F^2 ≤ (Tr(B^2))^k and Tr(B^2) = Tr(A^(2p)) = Zcyl(2p, n)
  have h5 : frobSqL S (matPowL S B k) ≤ (traceL S (matMulL S B B)) ^ k :=
    symm_pow_frob_le hSnd B hBsym k hk
  have htr : traceL S (matMulL S B B) = Zcyl (2 * p) n := by
    rw [Zcyl_eq_open_trace (2 * p) n (by omega)]
    apply sumList_congr; intro i hi
    have h2p : 2 * p = p + p := by omega
    rw [h2p, matPowL_add hSnd T_compat p p hi]
  calc F (2 * p * k) n
      ≤ F (2 * p * k + 1) n := h1
    _ = dotL S (matVecL S (matPowL S B k) (fun _ => 1)) (matVecL S (matPowL S B k) (fun _ => 1)) := h2.trans h3
    _ ≤ frobSqL S (matPowL S B k) * dotL S (fun _ => 1) (fun _ => 1) := h4
    _ = F 1 n * frobSqL S (matPowL S B k) := by rw [hones, Nat.mul_comm]
    _ ≤ F 1 n * (traceL S (matMulL S B B)) ^ k := Nat.mul_le_mul_left _ h5
    _ = F 1 n * (Zcyl (2 * p) n) ^ k := by rw [htr]

/-! ### 2. Finite Lower Bound (Open Odd-Width Strips): `F(2r+3, n)^q ≤ F(2r+1, n)^q * F(2r+1+2q, n)` -/

theorem open_odd_log_convex (n : Nat) :
    ∀ j : Nat, j ≥ 1 →
      F (2 * j + 1) n * F (2 * j + 1) n ≤ F (2 * (j - 1) + 1) n * F (2 * (j + 1) + 1) n := by
  intro j hj
  let S := openStates n
  have hSnd : S.Nodup := openStates_nodup n
  have hsym : ∀ x ∈ S, ∀ y ∈ S, T_compat x y = T_compat y x :=
    fun x _ y _ => T_compat_symm x y
  -- f_k = F (2*k + 1) n = ||A^k 1||_2^2
  have hfk : ∀ k : Nat, F (2 * k + 1) n =
      dotL S (matVecL S (matPowL S T_compat k) (fun _ => 1))
             (matVecL S (matPowL S T_compat k) (fun _ => 1)) := by
    intro k
    rw [F_symm (2 * k + 1) n, F_eq_open_transfer n (2 * k)]
    exact quadOnes_pow_even_eq_norm hSnd T_compat hsym k
  -- Also F (2*j + 1) n = <A^(j-1) 1, A^(j+1) 1>
  have hmid : F (2 * j + 1) n =
      dotL S (matVecL S (matPowL S T_compat (j - 1)) (fun _ => 1))
             (matVecL S (matPowL S T_compat (j + 1)) (fun _ => 1)) := by
    rw [F_symm (2 * j + 1) n, F_eq_open_transfer n (2 * j)]
    have hsplit : 2 * j = (j - 1) + (j + 1) := by omega
    rw [hsplit]
    unfold quadOnesL dotL matVecL
    have hpow : sumList (fun i => sumList (fun k => matPowL S T_compat ((j - 1) + (j + 1)) i k) S) S =
        sumList (fun i => sumList (fun k =>
          sumList (fun r => matPowL S T_compat (j - 1) i r * matPowL S T_compat (j + 1) r k) S) S) S := by
      apply sumList_congr; intro i hi
      apply sumList_congr; intro k _
      exact matPowL_add hSnd T_compat (j - 1) (j + 1) hi
    rw [hpow]
    calc sumList (fun i => sumList (fun k =>
            sumList (fun r => matPowL S T_compat (j - 1) i r * matPowL S T_compat (j + 1) r k) S) S) S
        = sumList (fun i => sumList (fun r =>
            sumList (fun k => matPowL S T_compat (j - 1) i r * matPowL S T_compat (j + 1) r k) S) S) S := by
            apply sumList_congr; intro i _; exact sumList_comm _ S S
      _ = sumList (fun r => sumList (fun i =>
            sumList (fun k => matPowL S T_compat (j - 1) i r * matPowL S T_compat (j + 1) r k) S) S) S :=
            sumList_comm _ S S
      _ = sumList (fun r =>
            (sumList (fun i => matPowL S T_compat (j - 1) r i * 1) S) *
            (sumList (fun k => matPowL S T_compat (j + 1) r k * 1) S)) S := by
            apply sumList_congr; intro r hr
            calc sumList (fun i => sumList (fun k => matPowL S T_compat (j - 1) i r * matPowL S T_compat (j + 1) r k) S) S
                = sumList (fun i => matPowL S T_compat (j - 1) i r * sumList (fun k => matPowL S T_compat (j + 1) r k) S) S := by
                    apply sumList_congr; intro i _; rw [sumList_mul_left]
              _ = (sumList (fun i => matPowL S T_compat (j - 1) i r) S) * (sumList (fun k => matPowL S T_compat (j + 1) r k) S) := by
                    rw [sumList_mul_right]
              _ = _ := by
                    congr 1
                    · apply sumList_congr; intro i hi
                      rw [matPowL_symm hSnd T_compat hsym (j - 1) hi hr, Nat.mul_one]
                    · apply sumList_congr; intro k _
                      rw [Nat.mul_one]
  rw [hmid, hfk (j - 1), hfk (j + 1)]
  exact cauchy_schwarz_list S
    (matVecL S (matPowL S T_compat (j - 1)) (fun _ => 1))
    (matVecL S (matPowL S T_compat (j + 1)) (fun _ => 1))

/-- Finite open-strip lower bound (zero truncated subtraction!). -/
theorem finite_lower_bound_open (r q n : Nat) :
    F (2 * r + 3) n ^ q ≤ F (2 * r + 1) n ^ q * F (2 * r + 1 + 2 * q) n := by
  have h := log_convex_seq_simple (a := fun k => F (2 * k + 1) n)
    (fun k => F_pos (2 * k + 1) n)
    (open_odd_log_convex n) r q
  have h1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
  have h2 : 2 * (r + q) + 1 = 2 * r + 1 + 2 * q := by omega
  rw [h1, h2] at h
  exact h

/-! ### 3. Diagonal Asymptotic Theorem LB (Pure `Nat`, Simplified Without Squaring — Round 10) -/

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

/--
  **Theorem LB (Diagonal Lower Bound in Pure `Nat`):**
  Given odd strip width `m = 2*r + 1`, an upper Collatz-Wielandt certificate on `T_m^open`
  (`v`, `P_up`, `Q_up`), a lower Collatz-Wielandt certificate on `T_{m+2}^open` (`w`, `P_lo`, `Q_lo`),
  and positive integers `A, B` with `A^2 * Q_lo * P_up < B^2 * P_lo * Q_up`,
  there exists an explicit `N₀` such that for ALL `N ≥ N₀` (both even and odd!),
    `A ^ (N * N) ≤ B ^ (N * N) * F N N`.
-/
theorem diagonal_lower_bound_nat
    (r : Nat)
    (v : List Bool → Nat) (P_up Q_up vMin S_v : Nat)
    (hvMin_pos : vMin ≥ 1) (hP_up_pos : P_up ≥ 1)
    (hvMin : ∀ x ∈ openStates (2 * r + 1), vMin ≤ v x)
    (hSv : sumList v (openStates (2 * r + 1)) ≤ S_v) (hSv_pos : S_v ≥ 1)
    (hcert_up : ∀ x ∈ openStates (2 * r + 1), Q_up * matVecL (openStates (2 * r + 1)) T_compat v x ≤ P_up * v x)
    (w : List Bool → Nat) (P_lo Q_lo wMax S_w : Nat)
    (hwMax_pos : wMax ≥ 1) (hQ_lo_pos : Q_lo ≥ 1)
    (hwMax : ∀ x ∈ openStates (2 * r + 3), w x ≤ wMax)
    (hSw : S_w ≤ sumList w (openStates (2 * r + 3))) (hSw_pos : S_w ≥ 1)
    (hcert_lo : ∀ x ∈ openStates (2 * r + 3), P_lo * w x ≤ Q_lo * matVecL (openStates (2 * r + 3)) T_compat w x)
    (A B : Nat) (hA : A ≥ 1) (hB : B ≥ 1)
    (hstrict : A * A * Q_lo * P_up < B * B * P_lo * Q_up) :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → A ^ (N * N) ≤ B ^ (N * N) * F N N := by
  let m := 2 * r + 1
  let U := B * B * P_lo * Q_up
  let L := A * A * Q_lo * P_up
  let K := S_v * wMax * A ^ (m + 2)
  let s := K * L
  refine ⟨m + 3 + 2 * s, ?_⟩
  intro N hN
  -- Write N = t + 1
  obtain ⟨t, ht_eq⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
  -- Divide N - m by 2: N = m + 2*q + u with u ∈ {0, 1}
  let q := (N - m) / 2
  let u := (N - m) % 2
  have hNu : N = m + 2 * q + u := by omega
  have hu : u ≤ 1 := by omega
  -- Monotonicity handles both parities of N!
  have hmono : F (m + 2 * q) N ≤ F N N := F_mono_left_le (by omega)
  -- Strip bounds at length N = t + 1
  have hstrip_up : vMin * Q_up ^ t * F m N ≤ S_v * P_up ^ t := by
    rw [ht_eq, F_eq_open_transfer m t]
    exact cw_upper_quad (openStates_nodup m) T_compat v P_up Q_up vMin S_v hvMin hSv hcert_up t
  have hstrip_lo : S_w * P_lo ^ t ≤ wMax * Q_lo ^ t * F (2 * r + 3) N := by
    rw [ht_eq, F_eq_open_transfer (2 * r + 3) t]
    exact cw_lower_quad (openStates_nodup (2 * r + 3)) T_compat w P_lo Q_lo wMax S_w hwMax hSw hcert_lo t
  -- Combine with finite_lower_bound_open
  have hfin : F (2 * r + 3) N ^ q ≤ F m N ^ q * F N N :=
    Nat.le_trans (finite_lower_bound_open r q N) (Nat.mul_le_mul_left _ hmono)
  -- Multiply into one clean Nat inequality:
  -- (vMin * S_w)^q * (Q_up * P_lo)^(q*t) ≤ (S_v * wMax)^q * (P_up * Q_lo)^(q*t) * F N N
  have hcomb : (vMin * S_w) ^ q * (Q_up * P_lo) ^ (q * t) ≤
      (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * F N N := by
    have hpow_up : (vMin * Q_up ^ t) ^ q * F m N ^ q ≤ (S_v * P_up ^ t) ^ q := by
      rw [← Nat.mul_pow]
      exact nat_pow_le_pow_of_le hstrip_up
    have hpow_lo : (S_w * P_lo ^ t) ^ q ≤ (wMax * Q_lo ^ t) ^ q * F (2 * r + 3) N ^ q := by
      rw [← Nat.mul_pow]
      exact nat_pow_le_pow_of_le hstrip_lo
    have hstep1 : (vMin * Q_up ^ t) ^ q * (S_w * P_lo ^ t) ^ q ≤
        (vMin * Q_up ^ t) ^ q * ((wMax * Q_lo ^ t) ^ q * F (2 * r + 3) N ^ q) :=
      Nat.mul_le_mul_left _ hpow_lo
    have hstep2 : (vMin * Q_up ^ t) ^ q * ((wMax * Q_lo ^ t) ^ q * F (2 * r + 3) N ^ q) ≤
        (wMax * Q_lo ^ t) ^ q * ((vMin * Q_up ^ t) ^ q * F m N ^ q * F N N) := by
      have hl : (vMin * Q_up ^ t) ^ q * ((wMax * Q_lo ^ t) ^ q * F (2 * r + 3) N ^ q) =
          (wMax * Q_lo ^ t) ^ q * ((vMin * Q_up ^ t) ^ q * F (2 * r + 3) N ^ q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((vMin * Q_up ^ t) ^ q), Nat.mul_assoc]
      rw [hl]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hfin
    have hstep3 : (wMax * Q_lo ^ t) ^ q * ((vMin * Q_up ^ t) ^ q * F m N ^ q * F N N) ≤
        (wMax * Q_lo ^ t) ^ q * ((S_v * P_up ^ t) ^ q * F N N) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ hpow_up
    have htr := Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)
    -- Rewrite both sides in terms of (q * t)
    have hL : (vMin * Q_up ^ t) ^ q * (S_w * P_lo ^ t) ^ q =
        (vMin * S_w) ^ q * (Q_up * P_lo) ^ (q * t) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
          ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t q]
      ac_rfl
    have hR : (wMax * Q_lo ^ t) ^ q * ((S_v * P_up ^ t) ^ q * F N N) =
        (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * F N N := by
      rw [← Nat.mul_assoc]
      congr 1
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
          ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t q]
      ac_rfl
    rw [← hL, ← hR]
    exact htr
  -- Decompose N * N = 2 * (q * t) + d with d ≤ (m + 2) * N (NO squaring needed!)
  have hd_eq : 2 * (q * t) + ((m + u) * t + N) = N * N := by
    have hNsq : N * N = N * t + N := by
      calc N * N = N * (t + 1) := by rw [ht_eq]
        _ = N * t + N := by rw [Nat.mul_add, Nat.mul_one]
    have hNt : N * t = 2 * (q * t) + (m + u) * t := by
      calc N * t = (2 * q + (m + u)) * t := by congr 1; omega
        _ = (2 * q) * t + (m + u) * t := Nat.add_mul _ _ _
        _ = 2 * (q * t) + (m + u) * t := by rw [Nat.mul_assoc]
    omega
  let d := (m + u) * t + N
  have hd_le : d ≤ (m + 2) * N := by
    have h1 : (m + u) * t ≤ (m + 1) * N := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (m + 1) * N + N = (m + 2) * N := by
      have : (m + 2) * N = (m + 1) * N + 1 * N := Nat.add_mul (m + 1) 1 N
      omega
    omega
  -- Show q * t ≥ s * N so Bernoulli gives U^(q*t) ≥ K^N * L^(q*t)!
  have hqt_ge : s * N ≤ q * t := by
    have hq_ge : q ≥ s + 1 := by omega
    have ht_ge : t ≥ s := by omega
    calc s * N = s * (t + 1) := by rw [ht_eq]
      _ = s * t + s := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ s * t + t := Nat.add_le_add_left ht_ge _
      _ = (s + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * t := Nat.mul_le_mul_right t hq_ge
  have hL_pos : L ≥ 1 := by
    have h1 : 1 ≤ A * A := Nat.mul_le_mul hA hA
    have h2 : 1 ≤ A * A * Q_lo := Nat.mul_le_mul h1 hQ_lo_pos
    exact Nat.mul_le_mul h2 hP_up_pos
  have hK_pos : K ≥ 1 := by
    have h1 : 1 ≤ S_v * wMax := Nat.mul_le_mul hSv_pos hwMax_pos
    have h2 : 1 ≤ A ^ (m + 2) := Nat.one_le_pow _ _ hA
    exact Nat.mul_le_mul h1 h2
  have hbern_s : K * L ^ s ≤ U ^ s := bernoulli_nat hstrict hL_pos hK_pos (Nat.le_refl s)
  have hbern_sN : K ^ N * L ^ (s * N) ≤ U ^ (s * N) := by
    have hpow := nat_pow_le_pow_of_le (k := N) hbern_s
    rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hbern_qt : K ^ N * L ^ (q * t) ≤ U ^ (q * t) := by
    obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hqt_ge
    rw [hrem, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul hbern_sN (nat_pow_le_pow_of_le (Nat.le_of_lt hstrict))
  -- Bound right prefactor: (S_v * wMax)^q * A^d ≤ K^N
  have hpref : (S_v * wMax) ^ q * A ^ d ≤ K ^ N := by
    have hq_le_N : q ≤ N := by omega
    have h1 : (S_v * wMax) ^ q ≤ (S_v * wMax) ^ N :=
      nat_pow_mono_exp (Nat.mul_le_mul hSv_pos hwMax_pos) hq_le_N
    have h2 : A ^ d ≤ (A ^ (m + 2)) ^ N := by
      rw [← Nat.pow_mul]
      exact nat_pow_mono_exp hA hd_le
    calc (S_v * wMax) ^ q * A ^ d
        ≤ (S_v * wMax) ^ N * (A ^ (m + 2)) ^ N := Nat.mul_le_mul h1 h2
      _ = K ^ N := (Nat.mul_pow _ _ N).symm
  -- Left prefactor ≥ 1
  have hlpref : 1 ≤ (vMin * S_w) ^ q * B ^ d :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ (Nat.mul_le_mul hvMin_pos hSw_pos)) (Nat.one_le_pow _ _ hB)
  -- Therefore: (S_v * wMax)^q * (P_up * Q_lo)^(q*t) * A^(N*N) ≤ (vMin * S_w)^q * (Q_up * P_lo)^(q*t) * B^(N*N)
  have hmain_cmp : (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * A ^ (N * N) ≤
      (vMin * S_w) ^ q * (Q_up * P_lo) ^ (q * t) * B ^ (N * N) := by
    have hA_split : (P_up * Q_lo) ^ (q * t) * A ^ (N * N) = A ^ d * L ^ (q * t) := by
      have hL_pow : L ^ (q * t) = A ^ (2 * (q * t)) * (P_up * Q_lo) ^ (q * t) := by
        dsimp only [L]
        rw [Nat.pow_mul A 2 (q * t), Nat.pow_two, ← Nat.mul_pow (A * A) (P_up * Q_lo) (q * t)]
        congr 1; ac_rfl
      rw [← hd_eq, Nat.pow_add A (2 * (q * t)) d, hL_pow]
      ac_rfl
    have hB_split : (Q_up * P_lo) ^ (q * t) * B ^ (N * N) = B ^ d * U ^ (q * t) := by
      have hU_pow : U ^ (q * t) = B ^ (2 * (q * t)) * (Q_up * P_lo) ^ (q * t) := by
        dsimp only [U]
        rw [Nat.pow_mul B 2 (q * t), Nat.pow_two, ← Nat.mul_pow (B * B) (Q_up * P_lo) (q * t)]
        congr 1; ac_rfl
      rw [← hd_eq, Nat.pow_add B (2 * (q * t)) d, hU_pow]
      ac_rfl
    rw [Nat.mul_assoc ((S_v * wMax) ^ q), hA_split, ← Nat.mul_assoc,
        Nat.mul_assoc ((vMin * S_w) ^ q), hB_split, ← Nat.mul_assoc]
    calc (S_v * wMax) ^ q * A ^ d * L ^ (q * t)
        ≤ K ^ N * L ^ (q * t) := Nat.mul_le_mul_right _ hpref
      _ ≤ U ^ (q * t) := hbern_qt
      _ = 1 * U ^ (q * t) := (Nat.one_mul _).symm
      _ ≤ (vMin * S_w) ^ q * B ^ d * U ^ (q * t) := Nat.mul_le_mul_right _ hlpref
  -- Cancel common positive factor C := (S_v * wMax)^q * (P_up * Q_lo)^(q*t) ≥ 1
  have hC_pos : 0 < (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) := by
    have h1 : 1 ≤ (S_v * wMax) ^ q := Nat.one_le_pow _ _ (Nat.mul_le_mul hSv_pos hwMax_pos)
    have h2 : 1 ≤ (P_up * Q_lo) ^ (q * t) := Nat.one_le_pow _ _ (Nat.mul_le_mul hP_up_pos hQ_lo_pos)
    have := Nat.mul_le_mul h1 h2; omega
  have hfinal_mul : (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * A ^ (N * N) ≤
      (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * (B ^ (N * N) * F N N) := by
    calc (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * A ^ (N * N)
        ≤ (vMin * S_w) ^ q * (Q_up * P_lo) ^ (q * t) * B ^ (N * N) := hmain_cmp
      _ ≤ ((S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * F N N) * B ^ (N * N) :=
            Nat.mul_le_mul_right _ hcomb
      _ = (S_v * wMax) ^ q * (P_up * Q_lo) ^ (q * t) * (B ^ (N * N) * F N N) := by
            rw [Nat.mul_assoc, Nat.mul_comm (F N N) (B ^ (N * N))]
  exact Nat.le_of_mul_le_mul_left hfinal_mul hC_pos

/-! ### 4. Diagonal Asymptotic Theorem UB (Pure `Nat`, All `N ≥ N₀` Including Non-Multiples of `2p`) -/

/--
  **Theorem UB (Diagonal Upper Bound in Pure `Nat`):**
  Given even periodic width `2*p` (`p ≥ 1`), an upper Collatz-Wielandt certificate on `T_{2p}^per`
  (`v`, `P`, `Q`), and positive integers `A, B` with `B^(2p) * P < A^(2p) * Q`,
  there exists an explicit `N₀` such that for ALL `N ≥ N₀` (including non-multiples of `2p`!),
    `B ^ (N * N) * F N N ≤ A ^ (N * N)`.
-/
theorem diagonal_upper_bound_nat
    (p : Nat) (hp : p ≥ 1)
    (v : List Bool → Nat) (P Q vMin S_v : Nat)
    (hvMin_pos : vMin ≥ 1) (hP_pos : P ≥ 1) (hQ_pos : Q ≥ 1) (hPQ : Q ≤ P)
    (hvMin : ∀ x ∈ cyclicStates (2 * p), vMin ≤ v x)
    (hSv : sumList v (cyclicStates (2 * p)) ≤ S_v) (hSv_pos : S_v ≥ 1)
    (hcert : ∀ x ∈ cyclicStates (2 * p), Q * matVecL (cyclicStates (2 * p)) T_compat v x ≤ P * v x)
    (A B : Nat) (hA : A ≥ 1) (hB : B ≥ 1)
    (hstrict : B ^ (2 * p) * P < A ^ (2 * p) * Q) :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → B ^ (N * N) * F N N ≤ A ^ (N * N) := by
  let U := A ^ (2 * p) * Q
  let L := B ^ (2 * p) * P
  let K := 2 * S_v * A ^ (2 * p - 1)
  let s := K * L
  refine ⟨2 * p * s, ?_⟩
  intro N hN
  have hL_pos : L ≥ 1 := Nat.mul_le_mul (Nat.one_le_pow _ _ hB) hP_pos
  have hK_pos : K ≥ 1 := by
    have h1 : 1 ≤ 2 * S_v := by omega
    exact Nat.mul_le_mul h1 (Nat.one_le_pow _ _ hA)
  have hs_pos : s ≥ 1 := Nat.mul_le_mul hK_pos hL_pos
  have hN_pos : N ≥ 1 := by
    have : 2 * 1 * 1 ≤ 2 * p * s := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hs_pos
    omega
  obtain ⟨t, ht_eq⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
  -- Choose k = (N - 1) / (2*p) + 1 so 2*p*k = N + r with 0 ≤ r ≤ 2*p - 1 and 1 ≤ k ≤ N
  let k := (N - 1) / (2 * p) + 1
  have hk_pos : k ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h2pk_ge : 2 * p * k ≥ N := by
    have hdiv := Nat.div_add_mod (N - 1) (2 * p)
    have hmod : (N - 1) % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
    have hexp : 2 * p * k = 2 * p * ((N - 1) / (2 * p)) + 2 * p := by
      dsimp only [k]; rw [Nat.mul_add, Nat.mul_one]
    omega
  let r := 2 * p * k - N
  have hr_eq : 2 * p * k = N + r := by omega
  have hr_le : r ≤ 2 * p - 1 := by
    have hdiv := Nat.div_add_mod (N - 1) (2 * p)
    have hexp : 2 * p * k = 2 * p * ((N - 1) / (2 * p)) + 2 * p := by
      dsimp only [k]; rw [Nat.mul_add, Nat.mul_one]
    omega
  have hk_le_N : k ≤ N := by
    have h1 : (N - 1) / (2 * p) ≤ N - 1 := Nat.div_le_self (N - 1) (2 * p)
    omega
  have hk_ge_s : k ≥ s := by
    have : 2 * p * s ≤ 2 * p * k := Nat.le_trans hN h2pk_ge
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- Strip upper bound: vMin * Q^N * Zcyl(2p, N) ≤ S_v * P^N (using Q ≤ P!)
  have hstrip : vMin * Q ^ N * Zcyl (2 * p) N ≤ S_v * P ^ N := by
    have hc := cw_upper_quad (cyclicStates_nodup (2 * p)) T_compat v P Q vMin S_v hvMin hSv hcert t
    rw [← Zcyl_eq_per_transfer (2 * p) t, ← ht_eq] at hc
    have hQmul := Nat.mul_le_mul_left Q hc
    have hLHS : Q * (vMin * Q ^ t * Zcyl (2 * p) N) = vMin * Q ^ N * Zcyl (2 * p) N := by
      rw [ht_eq, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm Q vMin,
          Nat.mul_assoc vMin Q (Q ^ t), Nat.mul_comm Q (Q ^ t)]
    have hRHS : Q * (S_v * P ^ t) ≤ S_v * P ^ N := by
      rw [ht_eq, Nat.pow_succ]
      calc Q * (S_v * P ^ t) = S_v * (P ^ t * Q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm Q S_v, Nat.mul_assoc, Nat.mul_comm Q (P ^ t)]
        _ ≤ S_v * (P ^ t * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPQ)
    exact Nat.le_trans (hLHS ▸ hQmul) hRHS
  -- Combine with F(N,N) ≤ F(2pk, N) ≤ F(1, N) * Zcyl(2p, N)^k and F(1, N) ≤ 2^N
  have hF_ub : vMin ^ k * Q ^ (k * N) * F N N ≤ 2 ^ N * S_v ^ k * P ^ (k * N) := by
    have hmono : F N N ≤ F (2 * p * k) N := F_mono_left_le h2pk_ge
    have hL6 : F (2 * p * k) N ≤ F 1 N * Zcyl (2 * p) N ^ k := finite_upper_bound p k N hp hk_pos
    have hF1 : F 1 N ≤ 2 ^ N := F_one_le_two_pow N
    have hpow : vMin ^ k * Q ^ (k * N) * Zcyl (2 * p) N ^ k ≤ S_v ^ k * P ^ (k * N) := by
      have h1 := nat_pow_le_pow_of_le (k := k) hstrip
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm N k] at h1
      exact h1
    calc vMin ^ k * Q ^ (k * N) * F N N
        ≤ vMin ^ k * Q ^ (k * N) * (F 1 N * Zcyl (2 * p) N ^ k) :=
          Nat.mul_le_mul_left _ (Nat.le_trans hmono hL6)
      _ = F 1 N * (vMin ^ k * Q ^ (k * N) * Zcyl (2 * p) N ^ k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (vMin ^ k * Q ^ (k * N)) (F 1 N), Nat.mul_assoc]
      _ ≤ 2 ^ N * (S_v ^ k * P ^ (k * N)) := Nat.mul_le_mul hF1 hpow
      _ = 2 ^ N * S_v ^ k * P ^ (k * N) := (Nat.mul_assoc _ _ _).symm
  -- Bernoulli: U^k ≥ K * L^k, raised to N gives U^(k*N) ≥ K^N * L^(k*N)!
  have hbern_k : K * L ^ k ≤ U ^ k := bernoulli_nat hstrict hL_pos hK_pos hk_ge_s
  have hbern_kN : K ^ N * L ^ (k * N) ≤ U ^ (k * N) := by
    have hpow := nat_pow_le_pow_of_le (k := N) hbern_k
    rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  -- Prefactor: 2^N * S_v^k * A^(r*N) ≤ K^N
  have hpref : 2 ^ N * S_v ^ k * A ^ (r * N) ≤ K ^ N := by
    have h1 : S_v ^ k ≤ S_v ^ N := nat_pow_mono_exp hSv_pos hk_le_N
    have h2 : A ^ (r * N) ≤ (A ^ (2 * p - 1)) ^ N := by
      rw [← Nat.pow_mul]
      exact nat_pow_mono_exp hA (Nat.mul_le_mul_right N hr_le)
    calc 2 ^ N * S_v ^ k * A ^ (r * N)
        ≤ 2 ^ N * S_v ^ N * (A ^ (2 * p - 1)) ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = (2 * S_v) ^ N * (A ^ (2 * p - 1)) ^ N := by rw [Nat.mul_pow]
      _ = K ^ N := (Nat.mul_pow _ _ N).symm
  -- Cancel common positive factor C := vMin^k * Q^(k*N) * B^(r*N) * A^(r*N) ≥ 1
  have h2pkN : 2 * p * (k * N) = N * N + r * N := by
    calc 2 * p * (k * N) = (2 * p * k) * N := (Nat.mul_assoc _ _ _).symm
      _ = (N + r) * N := by rw [hr_eq]
      _ = N * N + r * N := Nat.add_mul _ _ _
  have hC_pos : 0 < vMin ^ k * Q ^ (k * N) * B ^ (r * N) * A ^ (r * N) := by
    have h1 := Nat.one_le_pow k vMin hvMin_pos
    have h2 := Nat.one_le_pow (k * N) Q hQ_pos
    have h3 := Nat.one_le_pow (r * N) B hB
    have h4 := Nat.one_le_pow (r * N) A hA
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    omega
  have hmain : vMin ^ k * Q ^ (k * N) * B ^ (r * N) * A ^ (r * N) * (B ^ (N * N) * F N N) ≤
      vMin ^ k * Q ^ (k * N) * B ^ (r * N) * A ^ (r * N) * A ^ (N * N) := by
    have hLHS_eq : vMin ^ k * Q ^ (k * N) * B ^ (r * N) * A ^ (r * N) * (B ^ (N * N) * F N N) =
        B ^ (2 * p * (k * N)) * A ^ (r * N) * (vMin ^ k * Q ^ (k * N) * F N N) := by
      rw [h2pkN, Nat.pow_add B (N * N) (r * N)]
      ac_rfl
    have hRHS_eq : vMin ^ k * Q ^ (k * N) * B ^ (r * N) * A ^ (r * N) * A ^ (N * N) =
        vMin ^ k * B ^ (r * N) * U ^ (k * N) := by
      have hU_exp : U ^ (k * N) = A ^ (N * N) * A ^ (r * N) * Q ^ (k * N) := by
        dsimp only [U]
        rw [Nat.mul_pow, ← Nat.pow_mul, h2pkN, Nat.pow_add A (N * N) (r * N)]
      rw [hU_exp]
      ac_rfl
    have hmid_eq : B ^ (2 * p * (k * N)) * A ^ (r * N) * (2 ^ N * S_v ^ k * P ^ (k * N)) =
        2 ^ N * S_v ^ k * A ^ (r * N) * L ^ (k * N) := by
      have hL_exp : L ^ (k * N) = B ^ (2 * p * (k * N)) * P ^ (k * N) := by
        dsimp only [L]
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [hL_exp]
      ac_rfl
    have h1_le : 1 ≤ vMin ^ k * B ^ (r * N) :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ hvMin_pos) (Nat.one_le_pow _ _ hB)
    rw [hLHS_eq, hRHS_eq]
    calc B ^ (2 * p * (k * N)) * A ^ (r * N) * (vMin ^ k * Q ^ (k * N) * F N N)
        ≤ B ^ (2 * p * (k * N)) * A ^ (r * N) * (2 ^ N * S_v ^ k * P ^ (k * N)) :=
          Nat.mul_le_mul_left _ hF_ub
      _ = 2 ^ N * S_v ^ k * A ^ (r * N) * L ^ (k * N) := hmid_eq
      _ ≤ K ^ N * L ^ (k * N) := Nat.mul_le_mul_right _ hpref
      _ ≤ U ^ (k * N) := hbern_kN
      _ = 1 * U ^ (k * N) := (Nat.one_mul _).symm
      _ ≤ vMin ^ k * B ^ (r * N) * U ^ (k * N) := Nat.mul_le_mul_right _ h1_le
  exact Nat.le_of_mul_le_mul_left hmain hC_pos

end HardSquare

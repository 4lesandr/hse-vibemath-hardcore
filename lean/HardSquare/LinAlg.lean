/-
  HardSquare/LinAlg.lean
  Pure Lean 4 (Init-only, zero Mathlib) finite linear algebra over `Nat`,
  Cauchy-Schwarz, Frobenius submultiplicativity, log-convexity without
  truncated subtraction, Bernoulli's inequality, and Collatz-Wielandt lifting.
-/

namespace HardSquare

/-! ### 1. Finite sums over `Fin n` in pure `Nat` -/

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_const (n c : Nat) : sumFin (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero n
  | succ m ih =>
    simp only [sumFin, ih]
    symm
    exact sumFin_add (fun j => sumFin (fun i : Fin m => f i.castSucc j)) (fun j => f (Fin.last m) j)

theorem sumFin_le_of_mem {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin]
    by_cases h : i.1 < n
    · have hi : i = (⟨i.1, h⟩ : Fin n).castSucc := by
        cases i; rfl
      rw [hi]
      exact Nat.le_trans (ih (fun j => f j.castSucc) ⟨i.1, h⟩) (Nat.le_add_right _ _)
    · have hi : i = Fin.last n := by
        cases i with
        | mk v hv =>
          have hge : ¬ v < n := h
          have hvn : v = n := by omega
          subst hvn; rfl
      rw [hi]
      exact Nat.le_add_left _ _

/-! ### 2. Bijection invariance of `sumFin` via `List` or explicit swap/involution -/

-- Helper: sum of `f` over a list
def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem sumList_append {α : Type} (f : α → Nat) (l1 l2 : List α) :
    sumList f (l1 ++ l2) = sumList f l1 + sumList f l2 := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_map {α β : Type} (g : α → β) (f : β → Nat) (l : List α) :
    sumList f (l.map g) = sumList (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]

theorem sumList_congr {α : Type} {f g : α → Nat} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : sumList f l = sumList g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumList_le {α : Type} {f g : α → Nat} {l : List α}
    (h : ∀ x ∈ l, f x ≤ g x) : sumList f l ≤ sumList g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumList_add {α : Type} (f g : α → Nat) (l : List α) :
    sumList (fun x => f x + g x) l = sumList f l + sumList g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, ih]
    omega

theorem sumList_mul_left {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    sumList (fun x => c * f x) l = c * sumList f l := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.mul_add]

theorem sumList_mul_right {α : Type} (f : α → Nat) (c : Nat) (l : List α) :
    sumList (fun x => f x * c) l = sumList f l * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_mul]

theorem sumList_comm {α β : Type} (f : α → β → Nat) (la : List α) (lb : List β) :
    sumList (fun a => sumList (fun b => f a b) lb) la =
    sumList (fun b => sumList (fun a => f a b) la) lb := by
  induction la with
  | nil =>
    simp only [sumList]
    induction lb with
    | nil => rfl
    | cons b bs ihb => rw [sumList, ← ihb]
  | cons a as ih =>
    simp only [sumList, ih]
    rw [← sumList_add]

theorem sumList_zero {α : Type} (l : List α) : sumList (fun _ : α => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [sumList, ih]

theorem sumList_const {α : Type} (c : Nat) (l : List α) :
    sumList (fun _ : α => c) l = l.length * c := by
  induction l with
  | nil =>
    change 0 = 0 * c
    exact (Nat.zero_mul c).symm
  | cons _ xs ih =>
    rw [sumList, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumList_le_of_mem {α : Type} (f : α → Nat) {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ sumList f l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [sumList]
    cases hx with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

-- Sum invariance under a bijection between Nodup lists (for symmetry & transpose proofs!)
theorem sumList_erase_add {α : Type} [DecidableEq α] (f : α → Nat) {l : List α} {x : α}
    (hx : x ∈ l) : sumList f l = f x + sumList f (l.erase x) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [sumList, List.erase_cons_head]
    · have hxys : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hyx
        | tail _ h => exact h
      have hbeq : (y == x) = false := beq_false_of_ne hyx
      have her : (y :: ys).erase x = y :: ys.erase x := by
        simp [List.erase_cons, hbeq]
      rw [her, sumList, sumList, ih hxys]
      omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hsub => by
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hx2 : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hx_not (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hle := nodup_length_le_of_subset hnd_xs hsub'
    have hlen : (l2.erase x).length + 1 = l2.length := by
      have := List.length_erase_of_mem hx2
      have hpos : 0 < l2.length := List.length_pos_of_mem hx2
      omega
    simp only [List.length_cons]
    omega

theorem sumList_perm_of_nodup_same_mem {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      sumList f l1 = sumList f l2
  | [], l2, _, _, hmem => by
    cases l2 with
    | nil => rfl
    | cons y _ =>
      have := (hmem y).mpr (List.mem_cons_self ..)
      cases this
  | x :: xs, l2, hnd1, hnd2, hmem => by
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd1).2
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd1).1
    have hx2 : x ∈ l2 := (hmem x).mp (List.mem_cons_self ..)
    have hnd_er : (l2.erase x).Nodup := hnd2.erase x
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => hx_not (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr ((hmem y).mp (List.mem_cons_of_mem _ hy))
      · intro hy
        have hne : y ≠ x := fun h => by
          subst h
          exact hnd2.not_mem_erase hy
        have hy2 : y ∈ l2 := List.mem_of_mem_erase hy
        have hy1 : y ∈ x :: xs := (hmem y).mpr hy2
        cases hy1 with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    rw [sumList, sumList_erase_add f hx2, sumList_perm_of_nodup_same_mem f hnd_xs hnd_er hmem']

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a1 ∈ l, ∀ a2 ∈ l, f a1 = f a2 → a1 = a2) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on hnd_xs (fun a1 ha1 a2 ha2 h =>
      hinj a1 (List.mem_cons_of_mem _ ha1) a2 (List.mem_cons_of_mem _ ha2) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) heq
    exact hx_not (hxy ▸ hy)

theorem sumList_bij {α β : Type} [DecidableEq β]
    (la : List α) (lb : List β) (g : α → β) (ginv : β → α)
    (hnda : la.Nodup) (hndb : lb.Nodup)
    (hg_mem : ∀ a ∈ la, g a ∈ lb)
    (hginv_mem : ∀ b ∈ lb, ginv b ∈ la)
    (hleft : ∀ a ∈ la, ginv (g a) = a)
    (hright : ∀ b ∈ lb, g (ginv b) = b)
    (f : β → Nat) :
    sumList (fun a => f (g a)) la = sumList f lb := by
  rw [← sumList_map]
  apply sumList_perm_of_nodup_same_mem
  · refine nodup_map_on hnda ?_
    intro a1 ha1 a2 ha2 heq
    have := congrArg ginv heq
    rw [hleft a1 ha1, hleft a2 ha2] at this
    exact this
  · exact hndb
  · intro b
    constructor
    · intro hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact hg_mem a ha
    · intro hb
      exact List.mem_map.mpr ⟨ginv b, hginv_mem b hb, hright b hb⟩

/-! ### 3. Pure-`Nat` Cauchy-Schwarz & Frobenius Submultiplicativity -/

theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc : c * a = a * c := Nat.mul_comm c a
    have hexp : a * a + (a + c) * (a + c) = 2 * (a * (a + c)) + c * c := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, hc]
      omega
    omega
  · have h' : b ≤ a := by omega
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h'
    have hc : c * b = b * c := Nat.mul_comm c b
    have hexp : (b + c) * (b + c) + b * b = 2 * ((b + c) * b) + c * c := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, hc]
      omega
    omega

theorem cauchy_schwarz_list {α : Type} (l : List α) (x y : α → Nat) :
    (sumList (fun i => x i * y i) l) * (sumList (fun i => x i * y i) l) ≤
    (sumList (fun i => x i * x i) l) * (sumList (fun i => y i * y i) l) := by
  have h1 :
      2 * ((sumList (fun i => x i * y i) l) * (sumList (fun i => x i * y i) l)) =
      sumList (fun u => sumList (fun v => 2 * ((x u * y v) * (x v * y u))) l) l := by
    have hsq : (sumList (fun i => x i * y i) l) * (sumList (fun i => x i * y i) l) =
        sumList (fun u => sumList (fun v => (x u * y u) * (x v * y v)) l) l := by
      rw [← sumList_mul_right]
      apply sumList_congr
      intro u _
      rw [← sumList_mul_left]
    rw [hsq, ← sumList_mul_left]
    apply sumList_congr
    intro u _
    rw [← sumList_mul_left]
    apply sumList_congr
    intro v _
    have hrearr : (x u * y u) * (x v * y v) = (x u * y v) * (x v * y u) := by
      calc (x u * y u) * (x v * y v)
          = x u * (y u * (x v * y v)) := by rw [Nat.mul_assoc]
        _ = x u * (y v * (x v * y u)) := by
            congr 1
            calc y u * (x v * y v) = y u * (y v * x v) := by rw [Nat.mul_comm (x v) (y v)]
              _ = (y u * y v) * x v := by rw [Nat.mul_assoc]
              _ = (y v * y u) * x v := by rw [Nat.mul_comm (y u) (y v)]
              _ = y v * (y u * x v) := by rw [Nat.mul_assoc]
              _ = y v * (x v * y u) := by rw [Nat.mul_comm (y u) (x v)]
        _ = (x u * y v) * (x v * y u) := by rw [Nat.mul_assoc]
    rw [hrearr]
  have h2 :
      sumList (fun u => sumList (fun v => 2 * ((x u * y v) * (x v * y u))) l) l ≤
      sumList (fun u => sumList (fun v => (x u * y v) * (x u * y v) + (x v * y u) * (x v * y u)) l) l := by
    apply sumList_le; intro u _
    apply sumList_le; intro v _
    exact nat_two_mul_le_sq_add_sq (x u * y v) (x v * y u)
  have h3 :
      sumList (fun u => sumList (fun v => (x u * y v) * (x u * y v) + (x v * y u) * (x v * y u)) l) l =
      2 * ((sumList (fun i => x i * x i) l) * (sumList (fun i => y i * y i) l)) := by
    have hsplit :
        sumList (fun u => sumList (fun v => (x u * y v) * (x u * y v) + (x v * y u) * (x v * y u)) l) l =
        sumList (fun u => sumList (fun v => (x u * x u) * (y v * y v)) l) l +
        sumList (fun u => sumList (fun v => (x v * x v) * (y u * y u)) l) l := by
      have hcongr : ∀ u v,
          (x u * y v) * (x u * y v) + (x v * y u) * (x v * y u) =
          (x u * x u) * (y v * y v) + (x v * x v) * (y u * y u) := by
        intro u v
        have ha : ∀ a b : Nat, (a * b) * (a * b) = (a * a) * (b * b) := by
          intro a b
          calc (a * b) * (a * b) = a * (b * (a * b)) := Nat.mul_assoc _ _ _
            _ = a * ((b * a) * b) := by rw [Nat.mul_assoc]
            _ = a * ((a * b) * b) := by rw [Nat.mul_comm b a]
            _ = a * (a * (b * b)) := by rw [Nat.mul_assoc]
            _ = (a * a) * (b * b) := (Nat.mul_assoc _ _ _).symm
        rw [ha (x u) (y v), ha (x v) (y u)]
      calc _ = sumList (fun u => sumList (fun v => (x u * x u) * (y v * y v) + (x v * x v) * (y u * y u)) l) l := by
                apply sumList_congr; intro u _; apply sumList_congr; intro v _; exact hcongr u v
        _ = sumList (fun u => sumList (fun v => (x u * x u) * (y v * y v)) l +
                              sumList (fun v => (x v * x v) * (y u * y u)) l) l := by
                apply sumList_congr; intro u _; exact sumList_add _ _ l
        _ = _ := sumList_add _ _ l
    rw [hsplit]
    have hterm1 : sumList (fun u => sumList (fun v => (x u * x u) * (y v * y v)) l) l =
        (sumList (fun i => x i * x i) l) * (sumList (fun i => y i * y i) l) := by
      rw [← sumList_mul_right]
      apply sumList_congr; intro u _
      rw [sumList_mul_left]
    have hterm2 : sumList (fun u => sumList (fun v => (x v * x v) * (y u * y u)) l) l =
        (sumList (fun i => x i * x i) l) * (sumList (fun i => y i * y i) l) := by
      rw [sumList_comm]
      exact hterm1
    rw [hterm1, hterm2, Nat.two_mul]
  omega

/-! ### 4. List-indexed Matrices over `Nat` (works seamlessly with arbitrary finite state lists!) -/

def dotL {α : Type} (l : List α) (u v : α → Nat) : Nat :=
  sumList (fun i => u i * v i) l

def matVecL {α : Type} (l : List α) (M : α → α → Nat) (v : α → Nat) (i : α) : Nat :=
  sumList (fun j => M i j * v j) l

def matMulL {α : Type} (l : List α) (A B : α → α → Nat) (i j : α) : Nat :=
  sumList (fun k => A i k * B k j) l

def matId [DecidableEq α] (i j : α) : Nat :=
  if i = j then 1 else 0

def matPowL {α : Type} [DecidableEq α] (l : List α) (A : α → α → Nat) : Nat → α → α → Nat
  | 0 => matId
  | t + 1 => matMulL l A (matPowL l A t)

def traceL {α : Type} (l : List α) (A : α → α → Nat) : Nat :=
  sumList (fun i => A i i) l

def frobSqL {α : Type} (l : List α) (A : α → α → Nat) : Nat :=
  sumList (fun i => sumList (fun j => A i j * A i j) l) l

def quadOnesL {α : Type} (l : List α) (A : α → α → Nat) : Nat :=
  sumList (fun i => sumList (fun j => A i j) l) l

theorem matMulL_assoc {α : Type} (l : List α) (A B C : α → α → Nat) (i j : α) :
    matMulL l (matMulL l A B) C i j = matMulL l A (matMulL l B C) i j := by
  simp only [matMulL]
  calc sumList (fun k => sumList (fun r => A i r * B r k) l * C k j) l
      = sumList (fun k => sumList (fun r => (A i r * B r k) * C k j) l) l := by
          apply sumList_congr; intro k _; rw [← sumList_mul_right]
    _ = sumList (fun r => sumList (fun k => A i r * (B r k * C k j)) l) l := by
          rw [sumList_comm]
          apply sumList_congr; intro r _; apply sumList_congr; intro k _
          exact Nat.mul_assoc _ _ _
    _ = sumList (fun r => A i r * sumList (fun k => B r k * C k j) l) l := by
          apply sumList_congr; intro r _; rw [sumList_mul_left]

theorem matMulL_id_left {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (A : α → α → Nat) {i : α} (hi : i ∈ l) (j : α) :
    matMulL l matId A i j = A i j := by
  simp only [matMulL, matId]
  rw [sumList_erase_add _ hi]
  simp only [↓reduceIte, Nat.one_mul]
  have hzero : sumList (fun k => (if i = k then 1 else 0) * A k j) (l.erase i) = 0 := by
    have : sumList (fun k => (if i = k then 1 else 0) * A k j) (l.erase i) =
        sumList (fun _ => 0) (l.erase i) := by
      apply sumList_congr
      intro k hk
      have hne : i ≠ k := fun h => by
        subst h
        exact hnd.not_mem_erase hk
      simp [hne]
    rw [this, sumList_zero]
  omega

theorem matMulL_id_right {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (A : α → α → Nat) (i : α) {j : α} (hj : j ∈ l) :
    matMulL l A matId i j = A i j := by
  simp only [matMulL, matId]
  rw [sumList_erase_add _ hj]
  simp only [↓reduceIte, Nat.mul_one]
  have hzero : sumList (fun k => A i k * (if k = j then 1 else 0)) (l.erase j) = 0 := by
    have : sumList (fun k => A i k * (if k = j then 1 else 0)) (l.erase j) =
        sumList (fun _ => 0) (l.erase j) := by
      apply sumList_congr
      intro k hk
      have hne : k ≠ j := fun h => by
        subst h
        exact hnd.not_mem_erase hk
      simp [hne]
    rw [this, sumList_zero]
  omega

theorem matMulL_congr {α : Type} (l : List α) {A A' B B' : α → α → Nat}
    (hA : ∀ i ∈ l, ∀ k ∈ l, A i k = A' i k)
    (hB : ∀ k ∈ l, ∀ j ∈ l, B k j = B' k j)
    {i j : α} (hi : i ∈ l) (hj : j ∈ l) :
    matMulL l A B i j = matMulL l A' B' i j := by
  apply sumList_congr
  intro k hk
  rw [hA i hi k hk, hB k hk j hj]

theorem matPowL_add {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (A : α → α → Nat) (a b : Nat) {i j : α} (hi : i ∈ l) :
    matPowL l A (a + b) i j = matMulL l (matPowL l A a) (matPowL l A b) i j := by
  induction a generalizing i with
  | zero =>
    simp only [Nat.zero_add, matPowL]
    symm
    exact matMulL_id_left hnd (matPowL l A b) hi j
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc, matPowL, matPowL, matMulL_assoc]
    apply sumList_congr
    intro k hk
    rw [ih hk]

theorem matPowL_symm {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (A : α → α → Nat) (hsym : ∀ x ∈ l, ∀ y ∈ l, A x y = A y x)
    (k : Nat) {i j : α} (hi : i ∈ l) (hj : j ∈ l) :
    matPowL l A k i j = matPowL l A k j i := by
  induction k generalizing i j with
  | zero =>
    simp only [matPowL, matId]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  | succ k ih =>
    have h1 : matPowL l A (k + 1) i j = matMulL l A (matPowL l A k) i j := rfl
    have h2 : matPowL l A (k + 1) j i = matMulL l (matPowL l A k) A j i := by
      rw [matPowL_add hnd A k 1 hj]
      apply sumList_congr
      intro r hr
      congr 1
      change matPowL l A 1 r i = A r i
      exact matMulL_id_right hnd A r hi
    rw [h1, h2]
    apply sumList_congr
    intro r hr
    rw [hsym i hi r hr, ih hr hj, Nat.mul_comm]

theorem traceL_mul_symm {α : Type} (l : List α) (A : α → α → Nat)
    (hsym : ∀ x ∈ l, ∀ y ∈ l, A x y = A y x) :
    traceL l (matMulL l A A) = frobSqL l A := by
  apply sumList_congr
  intro i hi
  apply sumList_congr
  intro j hj
  rw [hsym j hj i hi]

theorem frob_submul_list {α : Type} (l : List α) (X Y : α → α → Nat) :
    frobSqL l (matMulL l X Y) ≤ frobSqL l X * frobSqL l Y := by
  have hstep : frobSqL l (matMulL l X Y) ≤
      sumList (fun i => sumList (fun j =>
        (sumList (fun r => X i r * X i r) l) * (sumList (fun s => Y s j * Y s j) l)) l) l := by
    apply sumList_le; intro i _
    apply sumList_le; intro j _
    exact cauchy_schwarz_list l (fun r => X i r) (fun r => Y r j)
  have hrhs : sumList (fun i => sumList (fun j =>
        (sumList (fun r => X i r * X i r) l) * (sumList (fun s => Y s j * Y s j) l)) l) l =
      frobSqL l X * frobSqL l Y := by
    calc _ = sumList (fun i => (sumList (fun r => X i r * X i r) l) *
                sumList (fun j => sumList (fun s => Y s j * Y s j) l) l) l := by
              apply sumList_congr; intro i _; rw [sumList_mul_left]
      _ = (sumList (fun i => sumList (fun r => X i r * X i r) l) l) *
          (sumList (fun j => sumList (fun s => Y s j * Y s j) l) l) := by
              rw [sumList_mul_right]
      _ = frobSqL l X * frobSqL l Y := by
              congr 1
              exact sumList_comm (fun s j => Y s j * Y s j) l l |>.symm
  omega

theorem matVec_norm_le_frob {α : Type} (l : List α) (M : α → α → Nat) (u : α → Nat) :
    dotL l (matVecL l M u) (matVecL l M u) ≤ frobSqL l M * dotL l u u := by
  have h1 : dotL l (matVecL l M u) (matVecL l M u) ≤
      sumList (fun i => (sumList (fun j => M i j * M i j) l) * dotL l u u) l := by
    apply sumList_le; intro i _
    exact cauchy_schwarz_list l (fun j => M i j) u
  rw [sumList_mul_right] at h1
  exact h1

theorem symm_pow_frob_le {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (B : α → α → Nat) (hsym : ∀ x ∈ l, ∀ y ∈ l, B x y = B y x) :
    ∀ k : Nat, k ≥ 1 → frobSqL l (matPowL l B k) ≤ (traceL l (matMulL l B B)) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- k + 1 = 1
      have h1 : frobSqL l (matPowL l B 1) = frobSqL l B := by
        apply sumList_congr; intro i hi
        apply sumList_congr; intro j hj
        have hb : matPowL l B 1 i j = B i j := matMulL_id_right hnd B i hj
        rw [hb]
      rw [h1, Nat.pow_one, traceL_mul_symm l B hsym]
      exact Nat.le_refl _
    | succ k' =>
      have ih' := ih (by omega)
      have hsub : frobSqL l (matPowL l B (k' + 2)) ≤
          frobSqL l B * frobSqL l (matPowL l B (k' + 1)) :=
        frob_submul_list l B (matPowL l B (k' + 1))
      rw [← traceL_mul_symm l B hsym] at hsub
      calc frobSqL l (matPowL l B (k' + 2))
          ≤ traceL l (matMulL l B B) * frobSqL l (matPowL l B (k' + 1)) := hsub
        _ ≤ traceL l (matMulL l B B) * (traceL l (matMulL l B B)) ^ (k' + 1) :=
            Nat.mul_le_mul_left _ ih'
        _ = (traceL l (matMulL l B B)) ^ (k' + 2) := by
            rw [Nat.mul_comm, ← Nat.pow_succ]

theorem quadOnes_pow_even_eq_norm {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (A : α → α → Nat) (hsym : ∀ x ∈ l, ∀ y ∈ l, A x y = A y x) (k : Nat) :
    quadOnesL l (matPowL l A (2 * k)) =
    dotL l (matVecL l (matPowL l A k) (fun _ => 1)) (matVecL l (matPowL l A k) (fun _ => 1)) := by
  have h2k : 2 * k = k + k := by omega
  rw [h2k]
  have hpow : quadOnesL l (matPowL l A (k + k)) =
      sumList (fun i => sumList (fun j => sumList (fun r => matPowL l A k i r * matPowL l A k r j) l) l) l := by
    apply sumList_congr; intro i hi
    apply sumList_congr; intro j _
    exact matPowL_add hnd A k k hi
  rw [hpow]
  -- Swap sums to put r outside: ∑_r (∑_i (A^k)_{r,i}) * (∑_j (A^k)_{r,j})
  calc sumList (fun i => sumList (fun j => sumList (fun r => matPowL l A k i r * matPowL l A k r j) l) l) l
      = sumList (fun i => sumList (fun r => sumList (fun j => matPowL l A k i r * matPowL l A k r j) l) l) l := by
          apply sumList_congr; intro i _; exact sumList_comm _ l l
    _ = sumList (fun r => sumList (fun i => sumList (fun j => matPowL l A k i r * matPowL l A k r j) l) l) l :=
          sumList_comm _ l l
    _ = sumList (fun r =>
          (sumList (fun i => matPowL l A k r i * 1) l) *
          (sumList (fun j => matPowL l A k r j * 1) l)) l := by
          apply sumList_congr; intro r hr
          calc sumList (fun i => sumList (fun j => matPowL l A k i r * matPowL l A k r j) l) l
              = sumList (fun i => matPowL l A k i r * sumList (fun j => matPowL l A k r j) l) l := by
                  apply sumList_congr; intro i _; rw [sumList_mul_left]
            _ = (sumList (fun i => matPowL l A k i r) l) * (sumList (fun j => matPowL l A k r j) l) := by
                  rw [sumList_mul_right]
            _ = (sumList (fun i => matPowL l A k r i * 1) l) * (sumList (fun j => matPowL l A k r j * 1) l) := by
                  congr 1
                  · apply sumList_congr; intro i hi
                    rw [matPowL_symm hnd A hsym k hi hr, Nat.mul_one]
                  · apply sumList_congr; intro j _
                    rw [Nat.mul_one]

theorem matPowL_mul {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (A : α → α → Nat) (p k : Nat) {i j : α} (hi : i ∈ l) :
    matPowL l (matPowL l A p) k i j = matPowL l A (p * k) i j := by
  induction k generalizing i with
  | zero => simp [matPowL]
  | succ k ih =>
    have hmul : p * (k + 1) = p + p * k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hmul, matPowL_add hnd A p (p * k) hi, matPowL]
    apply sumList_congr; intro r hr
    rw [ih hr]

/-! ### 5. Abstract Log-Convexity Sequence Lemma in Pure `Nat` (Zero Truncated Subtraction!) -/

theorem log_convex_ratio {a : Nat → Nat}
    (hpos : ∀ k, a k ≥ 1)
    (hconv : ∀ j, j ≥ 1 → a j * a j ≤ a (j - 1) * a (j + 1))
    (r : Nat) :
    ∀ j : Nat, a (r + 1) * a (r + j) ≤ a r * a (r + j + 1) := by
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero]
    rw [Nat.mul_comm]
    exact Nat.le_refl _
  | succ j ih =>
    have hstep : a (r + j + 1) * a (r + j + 1) ≤ a (r + j) * a (r + j + 2) := by
      have h := hconv (r + j + 1) (by omega)
      have hsub : r + j + 1 - 1 = r + j := by omega
      have hadd : r + j + 1 + 1 = r + j + 2 := by omega
      rw [hsub, hadd] at h
      exact h
    have hmul : a (r + 1) * a (r + j) * a (r + j + 1) ≤ a r * a (r + j) * a (r + j + 2) := by
      calc a (r + 1) * a (r + j) * a (r + j + 1)
          ≤ (a r * a (r + j + 1)) * a (r + j + 1) := Nat.mul_le_mul_right _ ih
        _ = a r * (a (r + j + 1) * a (r + j + 1)) := Nat.mul_assoc _ _ _
        _ ≤ a r * (a (r + j) * a (r + j + 2)) := Nat.mul_le_mul_left _ hstep
        _ = a r * a (r + j) * a (r + j + 2) := (Nat.mul_assoc _ _ _).symm
    have hpos_rj : 0 < a (r + j) := hpos (r + j)
    have hrearr : a (r + j) * (a (r + 1) * a (r + j + 1)) ≤ a (r + j) * (a r * a (r + j + 2)) := by
      have hL : a (r + 1) * a (r + j) * a (r + j + 1) = a (r + j) * (a (r + 1) * a (r + j + 1)) := by
        rw [Nat.mul_comm (a (r + 1)) (a (r + j)), Nat.mul_assoc]
      have hR : a r * a (r + j) * a (r + j + 2) = a (r + j) * (a r * a (r + j + 2)) := by
        rw [Nat.mul_comm (a r) (a (r + j)), Nat.mul_assoc]
      rw [← hL, ← hR]
      exact hmul
    exact Nat.le_of_mul_le_mul_left hrearr hpos_rj

theorem log_convex_seq {a : Nat → Nat}
    (hpos : ∀ k, a k ≥ 1)
    (hconv : ∀ j, j ≥ 1 → a j * a j ≤ a (j - 1) * a (j + 1))
    (r q : Nat) :
    a r * a (r + 1) ^ q ≤ a r ^ q * a (r + q) := by
  induction q with
  | zero =>
    simp [Nat.pow_zero]
  | succ q ih =>
    have hratio := log_convex_ratio hpos hconv r q
    have hpos_rq : 0 < a (r + q) := hpos (r + q)
    have hmul : a (r + q) * (a r * a (r + 1) ^ (q + 1)) ≤
                a (r + q) * (a r ^ (q + 1) * a (r + q + 1)) := by
      calc a (r + q) * (a r * a (r + 1) ^ (q + 1))
          = (a r * a (r + 1) ^ q) * (a (r + 1) * a (r + q)) := by
              rw [Nat.pow_succ]
              calc a (r + q) * (a r * (a (r + 1) ^ q * a (r + 1)))
                  = a (r + q) * ((a r * a (r + 1) ^ q) * a (r + 1)) := by
                      rw [Nat.mul_assoc (a r)]
                _ = (a r * a (r + 1) ^ q) * (a (r + q) * a (r + 1)) := by
                      rw [← Nat.mul_assoc (a (r + q)), Nat.mul_comm (a (r + q)) (a r * a (r + 1) ^ q), Nat.mul_assoc]
                _ = (a r * a (r + 1) ^ q) * (a (r + 1) * a (r + q)) := by
                      rw [Nat.mul_comm (a (r + q))]
        _ ≤ (a r ^ q * a (r + q)) * (a r * a (r + q + 1)) :=
              Nat.mul_le_mul ih hratio
        _ = a (r + q) * (a r ^ (q + 1) * a (r + q + 1)) := by
              rw [Nat.pow_succ]
              calc (a r ^ q * a (r + q)) * (a r * a (r + q + 1))
                  = (a (r + q) * a r ^ q) * (a r * a (r + q + 1)) := by rw [Nat.mul_comm (a r ^ q)]
                _ = a (r + q) * (a r ^ q * (a r * a (r + q + 1))) := by rw [Nat.mul_assoc]
                _ = a (r + q) * ((a r ^ q * a r) * a (r + q + 1)) := by rw [Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul hpos_rq

theorem log_convex_seq_simple {a : Nat → Nat}
    (hpos : ∀ k, a k ≥ 1)
    (hconv : ∀ j, j ≥ 1 → a j * a j ≤ a (j - 1) * a (j + 1))
    (r q : Nat) :
    a (r + 1) ^ q ≤ a r ^ q * a (r + q) := by
  have h1 : 1 * a (r + 1) ^ q ≤ a r * a (r + 1) ^ q := Nat.mul_le_mul_right _ (hpos r)
  rw [Nat.one_mul] at h1
  exact Nat.le_trans h1 (log_convex_seq hpos hconv r q)

/-! ### 6. Pure-`Nat` Bernoulli Inequality -/

theorem bernoulli_nat_aux (L δ : Nat) :
    ∀ t : Nat, t ≥ 1 → L ^ t + t * δ * L ^ (t - 1) ≤ (L + δ) ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp [Nat.pow_zero, Nat.pow_one]
    | succ t' =>
      have ih' := ih (by omega)
      have hsub1 : t' + 1 - 1 = t' := by omega
      have hsub2 : t' + 2 - 1 = t' + 1 := by omega
      rw [hsub1] at ih'
      rw [hsub2, Nat.pow_succ (L + δ), Nat.mul_comm _ (L + δ)]
      have hstep : (L + δ) * (L ^ (t' + 1) + (t' + 1) * δ * L ^ t') ≤ (L + δ) * (L + δ) ^ (t' + 1) :=
        Nat.mul_le_mul_left _ ih'
      have hexp : L ^ (t' + 2) + (t' + 2) * δ * L ^ (t' + 1) ≤
                  (L + δ) * (L ^ (t' + 1) + (t' + 1) * δ * L ^ t') := by
        have hLpow : L * L ^ (t' + 1) = L ^ (t' + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        have hLpow2 : L * ((t' + 1) * δ * L ^ t') = (t' + 1) * δ * L ^ (t' + 1) := by
          calc L * ((t' + 1) * δ * L ^ t')
              = ((t' + 1) * δ) * (L * L ^ t') := by
                  rw [Nat.mul_comm L, Nat.mul_assoc, Nat.mul_comm (L ^ t') L]
            _ = (t' + 1) * δ * L ^ (t' + 1) := by rw [Nat.pow_succ, Nat.mul_comm L]
        have hLHS : (L + δ) * (L ^ (t' + 1) + (t' + 1) * δ * L ^ t') =
            L ^ (t' + 2) + (t' + 1) * δ * L ^ (t' + 1) + δ * L ^ (t' + 1) +
            δ * ((t' + 1) * δ * L ^ t') := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hLpow, hLpow2]
          omega
        have hcomb : (t' + 2) * δ * L ^ (t' + 1) =
            (t' + 1) * δ * L ^ (t' + 1) + δ * L ^ (t' + 1) := by
          have : (t' + 2) * δ = (t' + 1) * δ + δ := by
            rw [show t' + 2 = (t' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
          rw [this, Nat.add_mul]
        rw [hLHS, hcomb]
        omega
      exact Nat.le_trans hexp hstep

theorem bernoulli_nat {U L K t : Nat} (hUL : L < U) (hL : L ≥ 1) (hK : K ≥ 1)
    (ht : t ≥ K * L) : K * L ^ t ≤ U ^ t := by
  obtain ⟨δ, hδ_eq⟩ := Nat.exists_eq_add_of_lt hUL
  have hU : U = L + (δ + 1) := by omega
  have ht1 : t ≥ 1 := by
    have : 1 * 1 ≤ K * L := Nat.mul_le_mul hK hL
    omega
  have hbern := bernoulli_nat_aux L (δ + 1) t ht1
  rw [← hU] at hbern
  have h1 : t * L ^ (t - 1) ≤ t * (δ + 1) * L ^ (t - 1) := by
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right t (by omega)
  have h2 : K * L ^ t ≤ t * L ^ (t - 1) := by
    have hpow : L ^ t = L * L ^ (t - 1) := by
      cases t with
      | zero => omega
      | succ t' =>
        simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  omega

/-! ### 7. Collatz-Wielandt Iteration & Orbit-Quotient Lifting (`L8`) -/

theorem matVecL_pow_step {α : Type} [DecidableEq α] {l : List α}
    (T : α → α → Nat) (v : α → Nat) (t : Nat) (i : α) :
    matVecL l (matPowL l T (t + 1)) v i = matVecL l T (matVecL l (matPowL l T t) v) i := by
  simp only [matVecL, matPowL, matMulL]
  calc sumList (fun j => sumList (fun k => T i k * matPowL l T t k j) l * v j) l
      = sumList (fun j => sumList (fun k => (T i k * matPowL l T t k j) * v j) l) l := by
          apply sumList_congr; intro j _; rw [← sumList_mul_right]
    _ = sumList (fun k => sumList (fun j => T i k * (matPowL l T t k j * v j)) l) l := by
          rw [sumList_comm]
          apply sumList_congr; intro k _; apply sumList_congr; intro j _
          exact Nat.mul_assoc _ _ _
    _ = sumList (fun k => T i k * sumList (fun j => matPowL l T t k j * v j) l) l := by
          apply sumList_congr; intro k _; rw [sumList_mul_left]

theorem cw_upper_vec_iter {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (T : α → α → Nat) (v : α → Nat) (P Q : Nat)
    (hstep : ∀ i ∈ l, Q * matVecL l T v i ≤ P * v i) :
    ∀ t : Nat, ∀ i ∈ l, Q ^ t * matVecL l (matPowL l T t) v i ≤ P ^ t * v i := by
  intro t
  induction t with
  | zero =>
    intro i hi
    simp only [Nat.pow_zero, Nat.one_mul, matPowL]
    have hid : matVecL l matId v i = v i := by
      simp only [matVecL, matId]
      rw [sumList_erase_add _ hi]
      simp only [↓reduceIte, Nat.one_mul]
      have hz : sumList (fun j => (if i = j then 1 else 0) * v j) (l.erase i) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro j hj
          have hne : i ≠ j := fun h => hnd.not_mem_erase (h ▸ hj)
          simp [hne]
      omega
    rw [hid]
    exact Nat.le_refl _
  | succ t ih =>
    intro i hi
    rw [matVecL_pow_step T v t i, Nat.pow_succ, Nat.pow_succ]
    calc Q ^ t * Q * matVecL l T (matVecL l (matPowL l T t) v) i
        = Q * (Q ^ t * sumList (fun j => T i j * matVecL l (matPowL l T t) v j) l) := by
            rw [Nat.mul_comm (Q ^ t) Q, Nat.mul_assoc]; rfl
      _ = Q * sumList (fun j => T i j * (Q ^ t * matVecL l (matPowL l T t) v j)) l := by
            congr 1
            rw [← sumList_mul_left]
            apply sumList_congr; intro j _
            rw [← Nat.mul_assoc, Nat.mul_comm (Q ^ t) (T i j), Nat.mul_assoc]
      _ ≤ Q * sumList (fun j => T i j * (P ^ t * v j)) l := by
            apply Nat.mul_le_mul_left
            apply sumList_le; intro j hj
            exact Nat.mul_le_mul_left _ (ih j hj)
      _ = P ^ t * (Q * matVecL l T v i) := by
            have hpull : sumList (fun j => T i j * (P ^ t * v j)) l = P ^ t * matVecL l T v i := by
              change sumList (fun j => T i j * (P ^ t * v j)) l = P ^ t * sumList (fun j => T i j * v j) l
              rw [← sumList_mul_left]
              apply sumList_congr; intro j _
              rw [← Nat.mul_assoc, Nat.mul_comm (T i j) (P ^ t), Nat.mul_assoc]
            rw [hpull, ← Nat.mul_assoc, Nat.mul_comm Q (P ^ t), Nat.mul_assoc]
      _ ≤ P ^ t * (P * v i) := Nat.mul_le_mul_left _ (hstep i hi)
      _ = P ^ t * P * v i := (Nat.mul_assoc _ _ _).symm

theorem cw_lower_vec_iter {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (T : α → α → Nat) (w : α → Nat) (P Q : Nat)
    (hstep : ∀ i ∈ l, P * w i ≤ Q * matVecL l T w i) :
    ∀ t : Nat, ∀ i ∈ l, P ^ t * w i ≤ Q ^ t * matVecL l (matPowL l T t) w i := by
  intro t
  induction t with
  | zero =>
    intro i hi
    simp only [Nat.pow_zero, Nat.one_mul, matPowL]
    have hid : matVecL l matId w i = w i := by
      simp only [matVecL, matId]
      rw [sumList_erase_add _ hi]
      simp only [↓reduceIte, Nat.one_mul]
      have hz : sumList (fun j => (if i = j then 1 else 0) * w j) (l.erase i) = 0 := by
        rw [sumList_congr (g := fun _ => 0)]
        · exact sumList_zero _
        · intro j hj
          have hne : i ≠ j := fun h => hnd.not_mem_erase (h ▸ hj)
          simp [hne]
      omega
    rw [hid]
    exact Nat.le_refl _
  | succ t ih =>
    intro i hi
    rw [matVecL_pow_step T w t i, Nat.pow_succ, Nat.pow_succ]
    calc P ^ t * P * w i
        = P ^ t * (P * w i) := Nat.mul_assoc _ _ _
      _ ≤ P ^ t * (Q * matVecL l T w i) := Nat.mul_le_mul_left _ (hstep i hi)
      _ = Q * sumList (fun j => T i j * (P ^ t * w j)) l := by
            have hpull : sumList (fun j => T i j * (P ^ t * w j)) l = P ^ t * matVecL l T w i := by
              change sumList (fun j => T i j * (P ^ t * w j)) l = P ^ t * sumList (fun j => T i j * w j) l
              rw [← sumList_mul_left]
              apply sumList_congr; intro j _
              rw [← Nat.mul_assoc, Nat.mul_comm (T i j) (P ^ t), Nat.mul_assoc]
            rw [hpull, ← Nat.mul_assoc, Nat.mul_comm (P ^ t) Q, Nat.mul_assoc]
      _ ≤ Q * sumList (fun j => T i j * (Q ^ t * matVecL l (matPowL l T t) w j)) l := by
            apply Nat.mul_le_mul_left
            apply sumList_le; intro j hj
            exact Nat.mul_le_mul_left _ (ih j hj)
      _ = Q ^ t * Q * matVecL l T (matVecL l (matPowL l T t) w) i := by
            have hpull : sumList (fun j => T i j * (Q ^ t * matVecL l (matPowL l T t) w j)) l =
                Q ^ t * matVecL l T (matVecL l (matPowL l T t) w) i := by
              change sumList (fun j => T i j * (Q ^ t * matVecL l (matPowL l T t) w j)) l =
                  Q ^ t * sumList (fun j => T i j * matVecL l (matPowL l T t) w j) l
              rw [← sumList_mul_left]
              apply sumList_congr; intro j _
              rw [← Nat.mul_assoc, Nat.mul_comm (T i j) (Q ^ t), Nat.mul_assoc]
            rw [hpull, ← Nat.mul_assoc, Nat.mul_comm Q (Q ^ t)]

theorem cw_upper_quad {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (T : α → α → Nat) (v : α → Nat) (P Q vMin S_v : Nat)
    (hvMin : ∀ i ∈ l, vMin ≤ v i)
    (hSv : sumList v l ≤ S_v)
    (hstep : ∀ i ∈ l, Q * matVecL l T v i ≤ P * v i)
    (t : Nat) :
    vMin * Q ^ t * quadOnesL l (matPowL l T t) ≤ S_v * P ^ t := by
  have h1 : vMin * quadOnesL l (matPowL l T t) ≤ sumList (fun i => matVecL l (matPowL l T t) v i) l := by
    simp only [quadOnesL, matVecL]
    rw [← sumList_mul_left]
    apply sumList_le; intro i _
    rw [← sumList_mul_left]
    apply sumList_le; intro j hj
    rw [Nat.mul_comm vMin]
    exact Nat.mul_le_mul_left _ (hvMin j hj)
  have h2 : Q ^ t * sumList (fun i => matVecL l (matPowL l T t) v i) l ≤ P ^ t * sumList v l := by
    rw [← sumList_mul_left, ← sumList_mul_left]
    apply sumList_le; intro i hi
    exact cw_upper_vec_iter hnd T v P Q hstep t i hi
  calc vMin * Q ^ t * quadOnesL l (matPowL l T t)
      = Q ^ t * (vMin * quadOnesL l (matPowL l T t)) := by
          rw [Nat.mul_comm vMin (Q ^ t), Nat.mul_assoc]
    _ ≤ Q ^ t * sumList (fun i => matVecL l (matPowL l T t) v i) l :=
          Nat.mul_le_mul_left _ h1
    _ ≤ P ^ t * sumList v l := h2
    _ ≤ P ^ t * S_v := Nat.mul_le_mul_left _ hSv
    _ = S_v * P ^ t := Nat.mul_comm _ _

theorem cw_lower_quad {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (T : α → α → Nat) (w : α → Nat) (P Q wMax S_w : Nat)
    (hwMax : ∀ i ∈ l, w i ≤ wMax)
    (hSw : S_w ≤ sumList w l)
    (hstep : ∀ i ∈ l, P * w i ≤ Q * matVecL l T w i)
    (t : Nat) :
    S_w * P ^ t ≤ wMax * Q ^ t * quadOnesL l (matPowL l T t) := by
  have h1 : sumList (fun i => matVecL l (matPowL l T t) w i) l ≤ wMax * quadOnesL l (matPowL l T t) := by
    simp only [quadOnesL, matVecL]
    rw [← sumList_mul_left]
    apply sumList_le; intro i _
    rw [← sumList_mul_left]
    apply sumList_le; intro j hj
    rw [Nat.mul_comm wMax]
    exact Nat.mul_le_mul_left _ (hwMax j hj)
  have h2 : P ^ t * sumList w l ≤ Q ^ t * sumList (fun i => matVecL l (matPowL l T t) w i) l := by
    rw [← sumList_mul_left, ← sumList_mul_left]
    apply sumList_le; intro i hi
    exact cw_lower_vec_iter hnd T w P Q hstep t i hi
  calc S_w * P ^ t
      = P ^ t * S_w := Nat.mul_comm _ _
    _ ≤ P ^ t * sumList w l := Nat.mul_le_mul_left _ hSw
    _ ≤ Q ^ t * sumList (fun i => matVecL l (matPowL l T t) w i) l := h2
    _ ≤ Q ^ t * (wMax * quadOnesL l (matPowL l T t)) := Nat.mul_le_mul_left _ h1
    _ = wMax * Q ^ t * quadOnesL l (matPowL l T t) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (Q ^ t) wMax]

/-! ### 8. General Orbit-Quotient Lifting Theorem (`L8`) -/

theorem sumList_sumFin_comm {α : Type} (l : List α) :
    ∀ {r : Nat} (f : α → Fin r → Nat),
    sumList (fun y => sumFin (fun b => f y b)) l =
    sumFin (fun b => sumList (fun y => f y b) l)
  | 0, _ => by simp [sumFin, sumList_zero]
  | r + 1, f => by
    simp only [sumFin]
    rw [sumList_add, sumList_sumFin_comm l (fun y i => f y i.castSucc)]

/--
  General Collatz-Wielandt orbit-quotient lifting theorem (`L8`, repaired per Round 7):
  If a list of states `l` is partitioned by `orb : α → Fin r`, and the row-quotient matrix
  `Tq a b = sumList (fun y => if orb y = b then T x y else 0) l` is well-defined on orbits
  (independent of representative `x` with `orb x = a`), then any positive quotient certificate
  `Q * (Tq v_orb)_a ≤ P * v_orb_a` lifts to the full matrix `T` on all states in `l`.
-/
theorem cw_quotient_upper_lift {α : Type} [DecidableEq α] {r : Nat}
    {l : List α} (hnd : l.Nodup)
    (T : α → α → Nat) (orb : α → Fin r) (Tq : Fin r → Fin r → Nat)
    (hquot : ∀ x ∈ l, ∀ b : Fin r,
      sumList (fun y => if orb y = b then T x y else 0) l = Tq (orb x) b)
    (vOrb : Fin r → Nat) (P Q vMin S_v : Nat)
    (hvMin : ∀ a : Fin r, vMin ≤ vOrb a)
    (hSv : sumList (fun x => vOrb (orb x)) l ≤ S_v)
    (hcert : ∀ a : Fin r, Q * sumFin (fun b => Tq a b * vOrb b) ≤ P * vOrb a)
    (t : Nat) :
    vMin * Q ^ t * quadOnesL l (matPowL l T t) ≤ S_v * P ^ t := by
  have hlift : ∀ x ∈ l, Q * matVecL l T (fun y => vOrb (orb y)) x ≤ P * vOrb (orb x) := by
    intro x hx
    have hmat : matVecL l T (fun y => vOrb (orb y)) x =
        sumFin (fun b => Tq (orb x) b * vOrb b) := by
      have hpart : ∀ y : α, T x y * vOrb (orb y) =
          sumFin (fun b : Fin r => (if orb y = b then T x y else 0) * vOrb b) := by
        intro y
        have hkr : ∀ (n : Nat) (k : Fin n) (c : Fin n → Nat),
            sumFin (fun b : Fin n => if k = b then c b else 0) = c k := by
          intro n k c
          induction n with
          | zero => exact Fin.elim0 k
          | succ n ih =>
            simp only [sumFin]
            by_cases hk : k.1 < n
            · have hk' : k = (⟨k.1, hk⟩ : Fin n).castSucc := by cases k; rfl
              rw [hk']
              have hlast : (⟨k.1, hk⟩ : Fin n).castSucc ≠ Fin.last n := by
                intro heq
                have := congrArg Fin.val heq
                simp at this
                omega
              simp only [hlast, ↓reduceIte, Nat.add_zero]
              have hcast : ∀ i : Fin n,
                  ((⟨k.1, hk⟩ : Fin n).castSucc = i.castSucc) ↔ ((⟨k.1, hk⟩ : Fin n) = i) := by
                intro i
                constructor
                · intro h
                  have hv : ((⟨k.1, hk⟩ : Fin n).castSucc).val = (i.castSucc).val := congrArg Fin.val h
                  exact Fin.ext hv
                · intro h; rw [h]
              rw [sumFin_congr (g := fun i : Fin n => if (⟨k.1, hk⟩ : Fin n) = i then c i.castSucc else 0)]
              · exact ih ⟨k.1, hk⟩ (fun i => c i.castSucc)
              · intro i
                by_cases h : (⟨k.1, hk⟩ : Fin n) = i
                · rw [if_pos h, if_pos ((hcast i).mpr h)]
                · rw [if_neg h, if_neg (fun h' => h ((hcast i).mp h'))]
            · have hk' : k = Fin.last n := by
                cases k with | mk v hv =>
                  have hge : ¬ v < n := hk
                  have hvn : v = n := by omega
                  subst hvn; rfl
              rw [hk']
              simp only [↓reduceIte]
              have hzero : sumFin (fun i : Fin n => if Fin.last n = i.castSucc then c i.castSucc else 0) = 0 := by
                rw [sumFin_congr (g := fun _ => 0)]
                · exact sumFin_zero n
                · intro i
                  have hne : Fin.last n ≠ i.castSucc := by
                    intro heq; have := congrArg Fin.val heq; simp at this; omega
                  simp [hne]
              rw [hzero, Nat.zero_add]
        have hstep := hkr r (orb y) (fun b => T x y * vOrb b)
        rw [← hstep]
        apply sumFin_congr; intro b
        by_cases h : orb y = b
        · simp [h]
        · simp [h]
      calc matVecL l T (fun y => vOrb (orb y)) x
          = sumList (fun y => sumFin (fun b => (if orb y = b then T x y else 0) * vOrb b)) l := by
              apply sumList_congr; intro y _; exact hpart y
        _ = sumFin (fun b => sumList (fun y => (if orb y = b then T x y else 0) * vOrb b) l) :=
              sumList_sumFin_comm l (fun y b => (if orb y = b then T x y else 0) * vOrb b)
        _ = sumFin (fun b => Tq (orb x) b * vOrb b) := by
              apply sumFin_congr; intro b
              rw [sumList_mul_right, hquot x hx b]
    rw [hmat]
    exact hcert (orb x)
  exact cw_upper_quad hnd T (fun y => vOrb (orb y)) P Q vMin S_v
    (fun i _ => hvMin (orb i)) hSv hlift t

end HardSquare

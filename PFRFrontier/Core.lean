/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Core Pure-Zero-Mathlib Foundations (`PFRFrontier/Core.lean`)

Zero-Mathlib exact rational arithmetic (`QRat`), finite sums & products (`sumRange`, `sumRangeNat`,
`prodRangeNat`, `countRange`), bijection reindexing, exact scaled integer logarithm
`log2Scaled M k := Nat.log2 (k ^ M)`, pure-`Nat` unweighted & weighted AM-GM,
and `F2^n` XOR / Walsh character primitives.
-/

namespace PFRFrontier

/-! ## 1. Finite Sums, Products & Counting over `[0, n)` -/

def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRangeNat f n + f n

def prodRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodRangeNat f n * f n

def countRange (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange p n + (if p n then 1 else 0)

theorem sumRange_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRangeNat_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumRangeNat f n = sumRangeNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumRangeNat]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodRangeNat_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : prodRangeNat f n = prodRangeNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [prodRangeNat]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem countRange_congr {p q : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → p i = q i) : countRange p n = countRange q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [countRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (f g : Nat → Int) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange, ih]; omega

theorem sumRange_sub (f g : Nat → Int) (n : Nat) :
    sumRange (fun i => f i - g i) n = sumRange f n - sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange, ih]; omega

theorem sumRange_const (c : Int) (n : Nat) :
    sumRange (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_add k 1
      rw [hsucc, Int.add_mul, Int.one_mul]

theorem sumRange_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; rw [Int.mul_add]

theorem sumRange_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumRange (fun i => f i * c) n = sumRange f n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; rw [Int.add_mul]

theorem sumRange_le {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      simp only [sumRange]
      have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h k (Nat.lt_succ_self k)
      omega

theorem sumRange_nonneg {f : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRange f n := by
  have := sumRange_le (f := fun _ => (0 : Int)) (g := f) h
  simpa [sumRange_const] using this

theorem sumRangeNat_add (f g : Nat → Nat) (n : Nat) :
    sumRangeNat (fun i => f i + g i) n = sumRangeNat f n + sumRangeNat g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRangeNat, ih]; omega

theorem sumRangeNat_const (c n : Nat) :
    sumRangeNat (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => simp [sumRangeNat, ih, Nat.succ_mul]

theorem sumRangeNat_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRangeNat (fun i => c * f i) n = c * sumRangeNat f n := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => simp [sumRangeNat, ih, Nat.mul_add]

theorem sumRangeNat_mul_right (f : Nat → Nat) (c n : Nat) :
    sumRangeNat (fun i => f i * c) n = sumRangeNat f n * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => simp [sumRangeNat, ih, Nat.add_mul]

theorem sumRangeNat_le {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumRangeNat f n ≤ sumRangeNat g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumRangeNat]
      exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRangeNat_le_of_mem {f : Nat → Nat} {n i : Nat} (hi : i < n) :
    f i ≤ sumRangeNat f n := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [sumRangeNat]
      by_cases h : i = k
      · subst h; omega
      · have := ih (by omega); omega

theorem sumRangeNat_zero (n : Nat) : sumRangeNat (fun _ => 0) n = 0 := by
  rw [sumRangeNat_const, Nat.mul_zero]

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  rw [sumRange_const, Int.mul_zero]

theorem sumRangeNat_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRangeNat (fun i => sumRangeNat (fun j => f i j) n) m =
    sumRangeNat (fun j => sumRangeNat (fun i => f i j) m) n := by
  induction m with
  | zero =>
      simp only [sumRangeNat]
      rw [sumRangeNat_zero]
  | succ k ih =>
      simp only [sumRangeNat]
      rw [ih, ← sumRangeNat_add]

theorem sumRange_swap (f : Nat → Nat → Int) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
    sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
      simp only [sumRange]
      rw [sumRange_zero]
  | succ k ih =>
      simp only [sumRange]
      rw [ih, ← sumRange_add]

theorem sumRange_ofNat (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => (f i : Int)) n = (sumRangeNat f n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, sumRangeNat, ih]

theorem countRange_eq_sumRangeNat (p : Nat → Bool) (n : Nat) :
    countRange p n = sumRangeNat (fun i => if p i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [countRange, sumRangeNat, ih]

theorem countRange_le (p : Nat → Bool) (n : Nat) : countRange p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [countRange]
      cases p k <;> simp <;> omega

theorem countRange_mono {p q : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → p i = true → q i = true) :
    countRange p n ≤ countRange q n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [countRange]
      have h1 := ih (fun i hi hp => h i (Nat.lt_succ_of_lt hi) hp)
      cases hp : p k
      · cases q k <;> simp <;> omega
      · have hq := h k (Nat.lt_succ_self k) hp
        rw [hq]; simp; omega

theorem countRange_pos_iff {p : Nat → Bool} {n : Nat} :
    0 < countRange p n ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [countRange]
  | succ k ih =>
      simp only [countRange]
      cases hp : p k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        constructor
        · intro h
          obtain ⟨i, hi, hpi⟩ := ih.mp h
          exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
        · rintro ⟨i, hi, hpi⟩
          have hik : i ≠ k := by intro heq; subst heq; rw [hp] at hpi; contradiction
          exact ih.mpr ⟨i, by omega, hpi⟩
      · simp only [↓reduceIte]
        constructor
        · intro _; exact ⟨k, Nat.lt_succ_self k, hp⟩
        · intro _; omega

theorem exists_ge_avg_int {f : Nat → Int} {n : Nat} (hn : 0 < n) (T : Int)
    (hsum : (n : Int) * T ≤ sumRange f n) :
    ∃ i, i < n ∧ T ≤ f i := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ i, i < n → f i ≤ T - 1 := by
    intro i hi
    have hnot : ¬(T ≤ f i) := fun hge => h ⟨i, hi, hge⟩
    omega
  have hle := sumRange_le hall
  rw [sumRange_const] at hle
  have : (n : Int) * (T - 1) = (n : Int) * T - (n : Int) := by
    rw [Int.mul_sub, Int.mul_one]
  omega

theorem exists_le_avg_int {f : Nat → Int} {n : Nat} (hn : 0 < n) (T : Int)
    (hsum : sumRange f n ≤ (n : Int) * T) :
    ∃ i, i < n ∧ f i ≤ T := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ i, i < n → T + 1 ≤ f i := by
    intro i hi
    have hnot : ¬(f i ≤ T) := fun hle => h ⟨i, hi, hle⟩
    omega
  have hge := sumRange_le hall
  rw [sumRange_const] at hge
  have : (n : Int) * (T + 1) = (n : Int) * T + (n : Int) := by
    rw [Int.mul_add, Int.mul_one]
  omega

theorem exists_ge_avg_weighted_int {w f : Nat → Int} {n : Nat}
    (hw : ∀ i, i < n → 0 ≤ w i) (hW : 0 < sumRange w n) (T : Int)
    (hsum : sumRange w n * T ≤ sumRange (fun i => w i * f i) n) :
    ∃ i, i < n ∧ 0 < w i ∧ T ≤ f i := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ i, i < n → w i * f i ≤ w i * (T - 1) := by
    intro i hi
    have hwi := hw i hi
    by_cases hpos : 0 < w i
    · have hlt : f i ≤ T - 1 := by
        have : ¬(T ≤ f i) := fun hge => h ⟨i, hi, hpos, hge⟩
        omega
      exact Int.mul_le_mul_of_nonneg_left hlt hwi
    · have hz : w i = 0 := by omega
      simp [hz]
  have hle := sumRange_le hall
  rw [sumRange_mul_right] at hle
  have : sumRange w n * (T - 1) = sumRange w n * T - sumRange w n := by
    rw [Int.mul_sub, Int.mul_one]
  omega

theorem exists_le_avg_weighted_int {w f : Nat → Int} {n : Nat}
    (hw : ∀ i, i < n → 0 ≤ w i) (hW : 0 < sumRange w n) (T : Int)
    (hsum : sumRange (fun i => w i * f i) n ≤ sumRange w n * T) :
    ∃ i, i < n ∧ 0 < w i ∧ f i ≤ T := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ i, i < n → w i * (T + 1) ≤ w i * f i := by
    intro i hi
    have hwi := hw i hi
    by_cases hpos : 0 < w i
    · have hgt : T + 1 ≤ f i := by
        have : ¬(f i ≤ T) := fun hle => h ⟨i, hi, hpos, hle⟩
        omega
      exact Int.mul_le_mul_of_nonneg_left hgt hwi
    · have hz : w i = 0 := by omega
      simp [hz]
  have hge := sumRange_le hall
  rw [sumRange_mul_right] at hge
  have : sumRange w n * (T + 1) = sumRange w n * T + sumRange w n := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-! ### Bijection Reindexing and Product Sums -/

theorem sumRangeNat_eq_of_bij {n : Nat} (f g : Nat → Nat) (σ σinv : Nat → Nat)
    (hσ : ∀ i, i < n → σ i < n)
    (hσinv : ∀ j, j < n → σinv j < n)
    (hLR : ∀ i, i < n → σinv (σ i) = i)
    (hRL : ∀ j, j < n → σ (σinv j) = j)
    (hfg : ∀ i, i < n → f i = g (σ i)) :
    sumRangeNat f n = sumRangeNat g n := by
  have h1 : sumRangeNat f n =
      sumRangeNat (fun i => sumRangeNat (fun j => if σ i = j then g j else 0) n) n := by
    apply sumRangeNat_congr
    intro i hi
    rw [hfg i hi]
    have hδ : ∀ m, (σ i < m → sumRangeNat (fun j => if σ i = j then g j else 0) m = g (σ i)) ∧
                   (m ≤ σ i → sumRangeNat (fun j => if σ i = j then g j else 0) m = 0) := by
      intro m
      induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : σ i = k
            · have h0 := ih.2 (by omega)
              rw [h0, Nat.zero_add]; simp only [heq, ↓reduceIte]
            · simp only [heq, ↓reduceIte, Nat.add_zero]; exact ih.1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hne : σ i ≠ k := by omega
            simp only [hne, ↓reduceIte, Nat.add_zero]
            exact ih.2 (by omega)
    exact ((hδ n).1 (hσ i hi)).symm
  rw [h1, sumRangeNat_swap]
  apply sumRangeNat_congr
  intro j hj
  have hδ3 : ∀ m, m ≤ n →
      (σinv j < m → sumRangeNat (fun i => if σ i = j then g j else 0) m = g j) ∧
      (m ≤ σinv j → sumRangeNat (fun i => if σ i = j then g j else 0) m = 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
        have hkn : k < n := by omega
        have hk_iff : σ k = j ↔ k = σinv j :=
          ⟨fun heq => by rw [← heq, hLR k hkn], fun heq => by rw [heq, hRL j hj]⟩
        constructor
        · intro hlt
          simp only [sumRangeNat]
          by_cases heq : k = σinv j
          · have hpos : σ k = j := hk_iff.mpr heq
            simp only [hpos, ↓reduceIte]
            rw [(ih (by omega)).2 (by omega), Nat.zero_add]
          · have hneg : σ k ≠ j := fun h => heq (hk_iff.mp h)
            simp only [hneg, ↓reduceIte, Nat.add_zero]
            exact (ih (by omega)).1 (by omega)
        · intro hle
          simp only [sumRangeNat]
          have hneg : σ k ≠ j := fun h => by have := hk_iff.mp h; omega
          simp only [hneg, ↓reduceIte, Nat.add_zero]
          exact (ih (by omega)).2 (by omega)
  exact (hδ3 n (Nat.le_refl n)).1 (hσinv j hj)

theorem sumRange_eq_of_bij {n : Nat} (f g : Nat → Int) (σ σinv : Nat → Nat)
    (hσ : ∀ i, i < n → σ i < n)
    (hσinv : ∀ j, j < n → σinv j < n)
    (hLR : ∀ i, i < n → σinv (σ i) = i)
    (hRL : ∀ j, j < n → σ (σinv j) = j)
    (hfg : ∀ i, i < n → f i = g (σ i)) :
    sumRange f n = sumRange g n := by
  have h1 : sumRange f n =
      sumRange (fun i => sumRange (fun j => if σ i = j then g j else 0) n) n := by
    apply sumRange_congr
    intro i hi
    rw [hfg i hi]
    have hδ : ∀ m, (σ i < m → sumRange (fun j => if σ i = j then g j else 0) m = g (σ i)) ∧
                   (m ≤ σ i → sumRange (fun j => if σ i = j then g j else 0) m = 0) := by
      intro m
      induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
          constructor
          · intro hlt
            simp only [sumRange]
            by_cases heq : σ i = k
            · have h0 := ih.2 (by omega)
              rw [h0, Int.zero_add]; simp only [heq, ↓reduceIte]
            · simp only [heq, ↓reduceIte, Int.add_zero]; exact ih.1 (by omega)
          · intro hle
            simp only [sumRange]
            have hne : σ i ≠ k := by omega
            simp only [hne, ↓reduceIte, Int.add_zero]
            exact ih.2 (by omega)
    exact ((hδ n).1 (hσ i hi)).symm
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro j hj
  have hδ3 : ∀ m, m ≤ n →
      (σinv j < m → sumRange (fun i => if σ i = j then g j else 0) m = g j) ∧
      (m ≤ σinv j → sumRange (fun i => if σ i = j then g j else 0) m = 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
        have hkn : k < n := by omega
        have hk_iff : σ k = j ↔ k = σinv j :=
          ⟨fun heq => by rw [← heq, hLR k hkn], fun heq => by rw [heq, hRL j hj]⟩
        constructor
        · intro hlt
          simp only [sumRange]
          by_cases heq : k = σinv j
          · have hpos : σ k = j := hk_iff.mpr heq
            simp only [hpos, ↓reduceIte]
            rw [(ih (by omega)).2 (by omega), Int.zero_add]
          · have hneg : σ k ≠ j := fun h => heq (hk_iff.mp h)
            simp only [hneg, ↓reduceIte, Int.add_zero]
            exact (ih (by omega)).1 (by omega)
        · intro hle
          simp only [sumRange]
          have hneg : σ k ≠ j := fun h => by have := hk_iff.mp h; omega
          simp only [hneg, ↓reduceIte, Int.add_zero]
          exact (ih (by omega)).2 (by omega)
  exact (hδ3 n (Nat.le_refl n)).1 (hσinv j hj)

theorem sumRangeNat_prod (f : Nat → Nat → Nat) (a b : Nat) :
    sumRangeNat (fun p => f (p / b) (p % b)) (a * b) =
    sumRangeNat (fun i => sumRangeNat (fun j => f i j) b) a := by
  by_cases hb : b = 0
  · subst hb; simp [sumRangeNat, sumRangeNat_zero]
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    induction a with
    | zero => simp [sumRangeNat]
    | succ k ih =>
        rw [Nat.succ_mul]
        have hsplit : ∀ m, m ≤ b →
            sumRangeNat (fun p => f (p / b) (p % b)) (k * b + m) =
            sumRangeNat (fun p => f (p / b) (p % b)) (k * b) +
            sumRangeNat (fun j => f k j) m := by
          intro m hm
          induction m with
          | zero => simp [sumRangeNat]
          | succ r ihr =>
              rw [Nat.add_succ]
              simp only [sumRangeNat]
              rw [ihr (by omega)]
              have hr : r < b := by omega
              have hdiv : (k * b + r) / b = k := by
                rw [Nat.mul_comm k b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
              have hmod : (k * b + r) % b = r := by
                rw [Nat.mul_comm k b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
              rw [hdiv, hmod, Nat.add_assoc]
        rw [hsplit b (Nat.le_refl b), ih]
        rfl

theorem sumRange_prod (f : Nat → Nat → Int) (a b : Nat) :
    sumRange (fun p => f (p / b) (p % b)) (a * b) =
    sumRange (fun i => sumRange (fun j => f i j) b) a := by
  by_cases hb : b = 0
  · subst hb; simp [sumRange, sumRange_zero]
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    induction a with
    | zero => simp [sumRange]
    | succ k ih =>
        rw [Nat.succ_mul]
        have hsplit : ∀ m, m ≤ b →
            sumRange (fun p => f (p / b) (p % b)) (k * b + m) =
            sumRange (fun p => f (p / b) (p % b)) (k * b) +
            sumRange (fun j => f k j) m := by
          intro m hm
          induction m with
          | zero => simp [sumRange]
          | succ r ihr =>
              rw [Nat.add_succ]
              simp only [sumRange]
              rw [ihr (by omega)]
              have hr : r < b := by omega
              have hdiv : (k * b + r) / b = k := by
                rw [Nat.mul_comm k b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
              have hmod : (k * b + r) % b = r := by
                rw [Nat.mul_comm k b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
              rw [hdiv, hmod, Int.add_assoc]
        rw [hsplit b (Nat.le_refl b), ih]
        rfl

/-! ## 2. Exact `QRat` (Unreduced Positive-Denominator Rationals) -/

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩

def mk' (num : Int) (den : Nat) (h : 0 < den) : QRat := ⟨num, den, h⟩

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈q " => eqv
infix:50 " ≤q " => le
infix:50 " <q " => lt
infixl:65 " +q " => add
infixl:65 " -q " => sub
infixl:70 " *q " => mul

theorem le_refl (a : QRat) : a ≤q a := Int.le_refl _

theorem le_trans {a b c : QRat} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    omega
  exact Int.le_of_mul_le_mul_right h3 hb

theorem eqv_refl (a : QRat) : a ≈q a := rfl
theorem eqv_symm {a b : QRat} (h : a ≈q b) : b ≈q a := h.symm
theorem eqv_le {a b : QRat} (h : a ≈q b) : a ≤q b := by unfold eqv le at *; omega

theorem add_le_add {a b c d : QRat} (hab : a ≤q b) (hcd : c ≤q d) :
    (a +q c) ≤q (b +q d) := by
  unfold le add at *
  simp only []
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg _
  have hb : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg _
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg _
  have hd : (0 : Int) ≤ (d.den : Int) := Int.natCast_nonneg _
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc hd)
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg ha hb)
  have hbd : ((b.den * d.den : Nat) : Int) = (b.den : Int) * (d.den : Int) := Int.natCast_mul _ _
  have hac : ((a.den * c.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := Int.natCast_mul _ _
  rw [hbd, hac]
  have eL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1 <;> (simp only [Int.mul_assoc]; ac_rfl)
  have eR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    congr 1 <;> (simp only [Int.mul_assoc]; ac_rfl)
  rw [eL, eR]
  omega

end QRat

/-! ## 3. Exact Scaled Integer Logarithm `log2Scaled` & Pure-`Nat` Weighted AM-GM -/

/-- `log2Scaled M k := Nat.log2 (k ^ M)`, obeying `2^(log2Scaled M k) ≤ k^M < 2^(log2Scaled M k + 1)`
    for every `k ≥ 1` and `M ≥ 1`. Zero `Real`, zero floats! -/
def log2Scaled (M k : Nat) : Nat := Nat.log2 (k ^ M)

theorem pow_two_log2_le {n : Nat} (hn : 0 < n) : 2 ^ Nat.log2 n ≤ n :=
  (Nat.le_log2 (Nat.ne_of_gt hn)).mp (Nat.le_refl _)

theorem lt_pow_two_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases h : n = 0
  · subst h; decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem pow_two_log2Scaled_le {M k : Nat} (hk : 0 < k) :
    2 ^ log2Scaled M k ≤ k ^ M :=
  pow_two_log2_le (Nat.pow_pos hk)

theorem lt_pow_two_log2Scaled_succ (M k : Nat) :
    k ^ M < 2 ^ (log2Scaled M k + 1) :=
  lt_pow_two_log2_succ (k ^ M)

theorem log2Scaled_one (M : Nat) : log2Scaled M 1 = 0 := by
  simp [log2Scaled, Nat.one_pow]

private theorem le_of_pow_two_lt_succ {a b : Nat} (h : 2 ^ a < 2 ^ (b + 1)) : a ≤ b := by
  exact Nat.le_of_not_lt fun hgt =>
    have hge : b + 1 ≤ a := hgt
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hge
    Nat.not_le_of_gt h hpow

theorem log2Scaled_mono {M a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    log2Scaled M a ≤ log2Scaled M b :=
  le_of_pow_two_lt_succ
    (Nat.lt_of_le_of_lt (Nat.le_trans (pow_two_log2Scaled_le ha) (Nat.pow_le_pow_left hab M))
      (lt_pow_two_log2Scaled_succ M b))

theorem log2Scaled_mul_lower {M a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    log2Scaled M a + log2Scaled M b ≤ log2Scaled M (a * b) := by
  apply le_of_pow_two_lt_succ
  rw [Nat.pow_add]
  have h1 : 2 ^ log2Scaled M a * 2 ^ log2Scaled M b ≤ a ^ M * b ^ M :=
    Nat.mul_le_mul (pow_two_log2Scaled_le ha) (pow_two_log2Scaled_le hb)
  rw [← Nat.mul_pow] at h1
  exact Nat.lt_of_le_of_lt h1 (lt_pow_two_log2Scaled_succ M (a * b))

theorem log2Scaled_mul_upper {M a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    log2Scaled M (a * b) ≤ log2Scaled M a + log2Scaled M b + 1 := by
  apply le_of_pow_two_lt_succ
  have h1 : 2 ^ log2Scaled M (a * b) ≤ a ^ M * b ^ M := by
    rw [← Nat.mul_pow]; exact pow_two_log2Scaled_le (Nat.mul_pos ha hb)
  have h2 : a ^ M * b ^ M < 2 ^ (log2Scaled M a + 1) * 2 ^ (log2Scaled M b + 1) :=
    Nat.mul_lt_mul_of_lt_of_lt (lt_pow_two_log2Scaled_succ M a) (lt_pow_two_log2Scaled_succ M b)
  have h3 : 2 ^ (log2Scaled M a + 1) * 2 ^ (log2Scaled M b + 1) =
            2 ^ (log2Scaled M a + log2Scaled M b + 1 + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [← h3]
  exact Nat.lt_of_le_of_lt h1 h2

theorem log2Scaled_pow_two (M e : Nat) : log2Scaled M (2 ^ e) = M * e := by
  unfold log2Scaled
  rw [← Nat.pow_mul, Nat.mul_comm e M]
  have hlo : 2 ^ Nat.log2 (2 ^ (M * e)) ≤ 2 ^ (M * e) := pow_two_log2_le (Nat.pow_pos (by omega))
  have hhi : 2 ^ (M * e) < 2 ^ (Nat.log2 (2 ^ (M * e)) + 1) := lt_pow_two_log2_succ _
  have hlt1 : 2 ^ Nat.log2 (2 ^ (M * e)) < 2 ^ (M * e + 1) := by
    have : 2 ^ (M * e) < 2 ^ (M * e + 1) := by
      rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := M * e) (by omega); omega
    exact Nat.lt_of_le_of_lt hlo this
  have hle1 : Nat.log2 (2 ^ (M * e)) ≤ M * e := le_of_pow_two_lt_succ hlt1
  have hle2 : M * e ≤ Nat.log2 (2 ^ (M * e)) := le_of_pow_two_lt_succ hhi
  omega

/-! ### Pure-`Nat` Unweighted & Weighted AM-GM (Zero `Real`!) -/

private theorem am_gm_scaled_aux (n : Nat) :
    ∀ (k : Nat) (b : Nat → Nat) (S : Nat),
      sumRangeNat b n = n * S →
      countRange (fun i => decide (b i ≠ S)) n ≤ k →
      prodRangeNat b n ≤ S ^ n := by
  intro k
  induction k with
  | zero =>
      intro b S _ hcnt
      have hall : ∀ i, i < n → b i = S := by
        intro i hi
        exact Classical.byContradiction fun hne => by
          have hpos : 0 < countRange (fun j => decide (b j ≠ S)) n :=
            countRange_pos_iff.mpr ⟨i, hi, by simp [hne]⟩
          omega
      have hprod : prodRangeNat b n = prodRangeNat (fun _ => S) n := prodRangeNat_congr hall
      rw [hprod]
      have hconst : ∀ m, prodRangeNat (fun _ => S) m = S ^ m := by
        intro m
        induction m with
        | zero => rfl
        | succ r ihr => simp only [prodRangeNat, Nat.pow_succ, ihr]
      rw [hconst n]
      exact Nat.le_refl _
  | succ k ih =>
      intro b S hsum hcnt
      by_cases hall : ∀ i, i < n → b i = S
      · exact ih b S hsum (by
          have hz : countRange (fun j => decide (b j ≠ S)) n = 0 :=
            Classical.byContradiction fun hne => by
              obtain ⟨i, hi, hpi⟩ := countRange_pos_iff.mp (Nat.pos_of_ne_zero hne)
              simp [hall i hi] at hpi
          omega)
      · have hex_lt : ∃ i, i < n ∧ b i < S :=
          Classical.byContradiction fun hno => by
            have hge : ∀ i, i < n → S ≤ b i := fun i hi =>
              Nat.le_of_not_lt fun hlt => hno ⟨i, hi, hlt⟩
            have hex_ne : ∃ i, i < n ∧ b i ≠ S :=
              Classical.byContradiction fun hno2 =>
                hall (fun i hi => Classical.byContradiction fun h => hno2 ⟨i, hi, h⟩)
            obtain ⟨i0, hi0, hne0⟩ := hex_ne
            have hgt0 : S + 1 ≤ b i0 := by have := hge i0 hi0; omega
            have hcmp : ∀ m, m ≤ n →
                (i0 < m → m * S + 1 ≤ sumRangeNat b m) ∧
                (m ≤ i0 → m * S ≤ sumRangeNat b m) := by
              intro m hm
              induction m with
              | zero => exact ⟨fun h => by omega, fun _ => by simp [sumRangeNat]⟩
              | succ r ihr =>
                  have hrn : r < n := by omega
                  constructor
                  · intro hlt
                    simp only [sumRangeNat, Nat.succ_mul]
                    by_cases heq : i0 = r
                    · subst heq; have := (ihr (by omega)).2 (Nat.le_refl _); omega
                    · have := (ihr (by omega)).1 (by omega); have := hge r hrn; omega
                  · intro hle
                    simp only [sumRangeNat, Nat.succ_mul]
                    have := (ihr (by omega)).2 (by omega); have := hge r hrn; omega
            have hsum_gt := (hcmp n (Nat.le_refl n)).1 hi0
            omega
        have hex_gt : ∃ j, j < n ∧ S < b j :=
          Classical.byContradiction fun hno => by
            have hle : ∀ j, j < n → b j ≤ S := fun j hj =>
              Nat.le_of_not_lt fun hgt => hno ⟨j, hj, hgt⟩
            obtain ⟨i0, hi0, hlt0⟩ := hex_lt
            have hcmp : ∀ m, m ≤ n →
                (i0 < m → sumRangeNat b m + 1 ≤ m * S) ∧
                (m ≤ i0 → sumRangeNat b m ≤ m * S) := by
              intro m hm
              induction m with
              | zero => exact ⟨fun h => by omega, fun _ => by simp [sumRangeNat]⟩
              | succ r ihr =>
                  have hrn : r < n := by omega
                  constructor
                  · intro hlt
                    simp only [sumRangeNat, Nat.succ_mul]
                    by_cases heq : i0 = r
                    · subst heq; have := (ihr (by omega)).2 (Nat.le_refl _); omega
                    · have := (ihr (by omega)).1 (by omega); have := hle r hrn; omega
                  · intro hle'
                    simp only [sumRangeNat, Nat.succ_mul]
                    have := (ihr (by omega)).2 (by omega); have := hle r hrn; omega
            have hsum_lt := (hcmp n (Nat.le_refl n)).1 hi0
            omega
        obtain ⟨i, hi, hbi⟩ := hex_lt
        obtain ⟨j, hj, hbj⟩ := hex_gt
        have hij : i ≠ j := by intro heq; subst heq; omega
        let b' : Nat → Nat := fun r =>
          if r = i then S else if r = j then b i + b j - S else b r
        have hsum' : sumRangeNat b' n = sumRangeNat b n := by
          have hsub : ∀ m, m ≤ n →
              sumRangeNat b' m + (if i < m then b i else 0) + (if j < m then b j else 0) =
              sumRangeNat b m + (if i < m then S else 0) + (if j < m then b i + b j - S else 0) := by
            intro m hm
            induction m with
            | zero => simp [sumRangeNat]
            | succ r ihr =>
                have hr := ihr (by omega)
                simp only [sumRangeNat]
                by_cases hri : r = i
                · subst hri
                  have hbr : b' r = S := by simp [b']
                  rw [hbr]
                  by_cases hjr : j < r
                  · simp [Nat.lt_irrefl r, Nat.lt_succ_self r, hjr, show j < r + 1 by omega] at hr ⊢; omega
                  · simp [Nat.lt_irrefl r, Nat.lt_succ_self r, hjr, show ¬(j < r + 1) by omega] at hr ⊢; omega
                · by_cases hrj : r = j
                  · subst hrj
                    have hbr : b' r = b i + b r - S := by simp [b', Ne.symm hij]
                    rw [hbr]
                    by_cases hir : i < r
                    · simp [hir, show i < r + 1 by omega, Nat.lt_irrefl r, Nat.lt_succ_self r] at hr ⊢; omega
                    · simp [hir, show ¬(i < r + 1) by omega, Nat.lt_irrefl r, Nat.lt_succ_self r] at hr ⊢; omega
                  · have hbr : b' r = b r := by simp [b', hri, hrj]
                    rw [hbr]
                    have hiiff : (i < r + 1) ↔ (i < r) := by omega
                    have hjiff : (j < r + 1) ↔ (j < r) := by omega
                    by_cases hir : i < r <;> by_cases hjr : j < r <;>
                      simp [hir, hjr, hiiff, hjiff] at hr ⊢ <;> omega
          have htot := hsub n (Nat.le_refl n)
          simp [hi, hj] at htot
          omega
        have hprod_le : prodRangeNat b n ≤ prodRangeNat b' n := by
          have hpair : b i * b j ≤ S * (b i + b j - S) := by
            have hbi_le : b i ≤ S := by omega
            have hS_le : S ≤ b j := by omega
            have hleS : S ≤ b i + b j := by omega
            have hint : ((S * (b i + b j - S) : Nat) : Int) =
                        ((b i * b j + (S - b i) * (b j - S) : Nat) : Int) := by
              rw [Int.natCast_mul, Int.natCast_sub hleS, Int.natCast_add,
                  Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
                  Int.natCast_sub hbi_le, Int.natCast_sub hS_le]
              have e1 : (S : Int) * ((b i : Int) + (b j : Int) - (S : Int)) =
                  (S : Int) * (b i : Int) + (S : Int) * (b j : Int) - (S : Int) * (S : Int) := by
                rw [Int.mul_sub, Int.mul_add]
              have e2 : ((S : Int) - (b i : Int)) * ((b j : Int) - (S : Int)) =
                  (S : Int) * (b j : Int) - (S : Int) * (S : Int) -
                  ((b i : Int) * (b j : Int) - (b i : Int) * (S : Int)) := by
                rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have e3 : (b i : Int) * (S : Int) = (S : Int) * (b i : Int) := Int.mul_comm _ _
              omega
            have hnat : S * (b i + b j - S) = b i * b j + (S - b i) * (b j - S) :=
              Int.ofNat.inj hint
            omega
          have hfac : ∀ (g : Nat → Nat) (m : Nat), m ≤ n →
              prodRangeNat g m =
              (if i < m then g i else 1) * (if j < m then g j else 1) *
              prodRangeNat (fun r => if r = i ∨ r = j then 1 else g r) m := by
            intro g m hm
            induction m with
            | zero => simp [prodRangeNat]
            | succ r ihr =>
                have hr := ihr (by omega)
                simp only [prodRangeNat]
                by_cases hri : r = i
                · subst hri
                  have hjiff : (j < r + 1) ↔ (j < r) := by omega
                  simp only [Nat.lt_irrefl r, Nat.lt_succ_self r, ↓reduceIte, true_or, Nat.mul_one, Nat.one_mul] at hr ⊢
                  rw [hr]
                  by_cases hjr : j < r
                  · simp [hjr, hjiff.mpr hjr]; ac_rfl
                  · simp [hjr, show ¬(j < r + 1) by omega]; ac_rfl
                · by_cases hrj : r = j
                  · subst hrj
                    have hiiff : (i < r + 1) ↔ (i < r) := by omega
                    simp only [Nat.lt_irrefl r, Nat.lt_succ_self r, ↓reduceIte, or_true, Nat.mul_one] at hr ⊢
                    rw [hr]
                    by_cases hir : i < r
                    · simp [hir, hiiff.mpr hir]; ac_rfl
                    · simp [hir, show ¬(i < r + 1) by omega]; ac_rfl
                  · have hneither : ¬(r = i ∨ r = j) := fun h => h.elim hri hrj
                    have hiiff : (i < r + 1) ↔ (i < r) := by omega
                    have hjiff : (j < r + 1) ↔ (j < r) := by omega
                    simp only [hneither, ↓reduceIte]
                    rw [hr]
                    by_cases hir : i < r <;> by_cases hjr : j < r <;>
                      simp [hir, hjr, hiiff, hjiff] <;> ac_rfl
          have h1 := hfac b n (Nat.le_refl n)
          have h2 := hfac b' n (Nat.le_refl n)
          simp only [hi, hj, ↓reduceIte] at h1 h2
          have hrest : prodRangeNat (fun r => if r = i ∨ r = j then 1 else b r) n =
                       prodRangeNat (fun r => if r = i ∨ r = j then 1 else b' r) n := by
            apply prodRangeNat_congr
            intro r _
            by_cases h : r = i ∨ r = j
            · simp [h]
            · have hri : r ≠ i := fun heq => h (Or.inl heq)
              have hrj : r ≠ j := fun heq => h (Or.inr heq)
              simp [b', hri, hrj]
          have hbi' : b' i = S := by simp [b']
          have hbj' : b' j = b i + b j - S := by simp [b', Ne.symm hij]
          rw [h1, h2, hbi', hbj', ← hrest]
          exact Nat.mul_le_mul_right _ hpair
        have hcnt' : countRange (fun r => decide (b' r ≠ S)) n ≤ k := by
          have hdrop : ∀ m, m ≤ n →
              countRange (fun r => decide (b' r ≠ S)) m + (if i < m then 1 else 0) ≤
              countRange (fun r => decide (b r ≠ S)) m := by
            intro m hm
            induction m with
            | zero => simp [countRange]
            | succ r ihr =>
                have hr := ihr (by omega)
                simp only [countRange]
                by_cases hri : r = i
                · subst hri
                  have hbr' : b' r = S := by simp [b']
                  have hbr : b r ≠ S := by omega
                  simp [hbr', hbr, Nat.lt_irrefl r, Nat.lt_succ_self r] at hr ⊢
                  omega
                · by_cases hrj : r = j
                  · subst hrj
                    have hbr : b r ≠ S := by omega
                    have hiiff : (i < r + 1) ↔ (i < r) := by omega
                    have hbr1 : (if decide (b r ≠ S) = true then 1 else 0) = 1 := by simp [hbr]
                    have hbr2 : (if decide (b' r ≠ S) = true then 1 else 0) ≤ 1 := by
                      by_cases hc : b' r = S <;> simp [hc]
                    by_cases hir : i < r
                    · simp only [hir, hiiff.mpr hir, ↓reduceIte] at hr ⊢; omega
                    · simp only [hir, show ¬(i < r + 1) by omega, ↓reduceIte] at hr ⊢; omega
                  · have hbr' : b' r = b r := by simp [b', hri, hrj]
                    have hiiff : (i < r + 1) ↔ (i < r) := by omega
                    have heq_ite : (if decide (b' r ≠ S) = true then 1 else 0) =
                                   (if decide (b r ≠ S) = true then 1 else 0) := by simp [hbr']
                    by_cases hir : i < r
                    · simp only [hir, hiiff.mpr hir, ↓reduceIte, heq_ite] at hr ⊢; omega
                    · simp only [hir, show ¬(i < r + 1) by omega, ↓reduceIte, heq_ite] at hr ⊢; omega
          have hd := hdrop n (Nat.le_refl n)
          simp only [hi, ↓reduceIte] at hd
          omega
        exact Nat.le_trans hprod_le (ih b' S (hsum'.trans hsum) hcnt')

theorem prodRangeNat_mul_left (c : Nat) (a : Nat → Nat) (n : Nat) :
    prodRangeNat (fun i => c * a i) n = c ^ n * prodRangeNat a n := by
  induction n with
  | zero => simp [prodRangeNat]
  | succ m ih =>
      simp only [prodRangeNat, ih, Nat.pow_succ]
      ac_rfl

/-- Pure-`Nat` Unweighted AM-GM: `n ^ n * ∏_{i < n} a i ≤ (∑_{i < n} a i) ^ n`. -/
theorem nat_am_gm (a : Nat → Nat) (n : Nat) :
    n ^ n * prodRangeNat a n ≤ (sumRangeNat a n) ^ n := by
  let S := sumRangeNat a n
  let b : Nat → Nat := fun i => n * a i
  have hsum : sumRangeNat b n = n * S := by
    simp only [b, S, sumRangeNat_mul_left]
  have hprod : prodRangeNat b n = n ^ n * prodRangeNat a n :=
    prodRangeNat_mul_left n a n
  rw [← hprod]
  exact am_gm_scaled_aux n n b S hsum (countRange_le _ n)

def expandWeighted (w a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => expandWeighted w a m ++ List.replicate (w m) (a m)

private theorem length_expandWeighted (w a : Nat → Nat) (m : Nat) :
    (expandWeighted w a m).length = sumRangeNat w m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [expandWeighted, sumRangeNat, ih]

private theorem sum_list_eq_sumRangeNat (L : List Nat) :
    L.foldl (· + ·) 0 = sumRangeNat (fun i => L.getD i 0) L.length := by
  have hgen : ∀ (acc : Nat) (xs : List Nat),
      xs.foldl (· + ·) acc = acc + sumRangeNat (fun i => xs.getD i 0) xs.length := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [sumRangeNat]
    | cons x tl ih =>
        simp only [List.foldl_cons, List.length_cons]
        rw [ih (acc + x)]
        have haux : ∀ k, sumRangeNat (fun i => (x :: tl).getD i 0) (k + 1) =
                         x + sumRangeNat (fun i => tl.getD i 0) k := by
          intro k
          induction k with
          | zero => simp [sumRangeNat]
          | succ r ihr =>
              change sumRangeNat (fun i => (x :: tl).getD i 0) (r + 1) + (x :: tl).getD (r + 1) 0 =
                     x + (sumRangeNat (fun i => tl.getD i 0) r + tl.getD r 0)
              rw [ihr]
              have hget : (x :: tl).getD (r + 1) 0 = tl.getD r 0 := rfl
              rw [hget]; omega
        rw [haux tl.length]; omega
  simpa using hgen 0 L

private theorem prod_list_eq_prodRangeNat (L : List Nat) :
    L.foldl (· * ·) 1 = prodRangeNat (fun i => L.getD i 0) L.length := by
  have hgen : ∀ (acc : Nat) (xs : List Nat),
      xs.foldl (· * ·) acc = acc * prodRangeNat (fun i => xs.getD i 0) xs.length := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [prodRangeNat]
    | cons x tl ih =>
        simp only [List.foldl_cons, List.length_cons]
        rw [ih (acc * x)]
        have haux : ∀ k, prodRangeNat (fun i => (x :: tl).getD i 0) (k + 1) =
                         x * prodRangeNat (fun i => tl.getD i 0) k := by
          intro k
          induction k with
          | zero => simp [prodRangeNat]
          | succ r ihr =>
              change prodRangeNat (fun i => (x :: tl).getD i 0) (r + 1) * (x :: tl).getD (r + 1) 0 =
                     x * (prodRangeNat (fun i => tl.getD i 0) r * tl.getD r 0)
              rw [ihr]
              have hget : (x :: tl).getD (r + 1) 0 = tl.getD r 0 := rfl
              rw [hget]; ac_rfl
        rw [haux tl.length]; ac_rfl
  simpa using hgen 1 L

private theorem foldl_add_replicate (c v acc : Nat) :
    (List.replicate c v).foldl (· + ·) acc = acc + c * v := by
  induction c generalizing acc with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.foldl_cons]
      rw [ih (acc + v), Nat.succ_mul]
      omega

private theorem foldl_mul_replicate (c v acc : Nat) :
    (List.replicate c v).foldl (· * ·) acc = acc * v ^ c := by
  induction c generalizing acc with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.foldl_cons]
      rw [ih (acc * v), Nat.pow_succ]
      ac_rfl

private theorem sum_expandWeighted (w a : Nat → Nat) (m : Nat) :
    (expandWeighted w a m).foldl (· + ·) 0 = sumRangeNat (fun i => w i * a i) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [expandWeighted, sumRangeNat, List.foldl_append, ih, foldl_add_replicate]

private theorem prod_expandWeighted (w a : Nat → Nat) (m : Nat) :
    (expandWeighted w a m).foldl (· * ·) 1 = prodRangeNat (fun i => a i ^ w i) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [expandWeighted, prodRangeNat, List.foldl_append, ih, foldl_mul_replicate]

/-- **Pure-`Nat` Weighted AM-GM Theorem (Zero Mathlib, Zero `Real`):**
    `D ^ D * ∏_{i < m} (a i) ^ (w i) ≤ (∑_{i < m} w i * a i) ^ D` where `D = ∑_{i < m} w i`. -/
theorem nat_weighted_am_gm (w a : Nat → Nat) (m : Nat) :
    (sumRangeNat w m) ^ (sumRangeNat w m) * prodRangeNat (fun i => a i ^ w i) m ≤
    (sumRangeNat (fun i => w i * a i) m) ^ (sumRangeNat w m) := by
  let L := expandWeighted w a m
  have hlen : L.length = sumRangeNat w m := length_expandWeighted w a m
  have hsum : sumRangeNat (fun i => L.getD i 0) L.length = sumRangeNat (fun i => w i * a i) m := by
    rw [← sum_list_eq_sumRangeNat, sum_expandWeighted]
  have hprod : prodRangeNat (fun i => L.getD i 0) L.length = prodRangeNat (fun i => a i ^ w i) m := by
    rw [← prod_list_eq_prodRangeNat, prod_expandWeighted]
  have ham := nat_am_gm (fun i => L.getD i 0) L.length
  rw [hsum, hprod, hlen] at ham
  exact ham

private theorem prod_split_ratio (w a b q : Nat → Nat) (Q m : Nat)
    (hbq : ∀ i, i < m → b i * q i = Q) :
    prodRangeNat (fun i => (a i * q i) ^ w i) m *
    prodRangeNat (fun i => b i ^ w i) m =
    prodRangeNat (fun i => a i ^ w i) m * Q ^ (sumRangeNat w m) := by
  induction m with
  | zero => simp [prodRangeNat, sumRangeNat]
  | succ k ih =>
      have ih' := ih (fun i hi => hbq i (Nat.lt_succ_of_lt hi))
      simp only [prodRangeNat, sumRangeNat, Nat.pow_add]
      have hk := hbq k (Nat.lt_succ_self k)
      have hpow : (a k * q k) ^ w k * b k ^ w k = a k ^ w k * Q ^ w k := by
        rw [Nat.mul_pow, ← hk, Nat.mul_pow]; ac_rfl
      calc
        prodRangeNat (fun i => (a i * q i) ^ w i) k * (a k * q k) ^ w k *
            (prodRangeNat (fun i => b i ^ w i) k * b k ^ w k)
          = (prodRangeNat (fun i => (a i * q i) ^ w i) k * prodRangeNat (fun i => b i ^ w i) k) *
            ((a k * q k) ^ w k * b k ^ w k) := by ac_rfl
        _ = (prodRangeNat (fun i => a i ^ w i) k * Q ^ sumRangeNat w k) *
            (a k ^ w k * Q ^ w k) := by rw [ih', hpow]
        _ = prodRangeNat (fun i => a i ^ w i) k * a k ^ w k *
            (Q ^ sumRangeNat w k * Q ^ w k) := by ac_rfl

/-- **Weighted Ratio AM-GM (Cleared Denominators, Zero `Real`):**
    If `b i * q i = Q` for all `i < m`, then
    `(D * Q)^D * ∏ a_i^{w_i} ≤ (∑ w_i * a_i * q_i)^D * ∏ b_i^{w_i}`. -/
theorem nat_weighted_ratio_am_gm (w a b q : Nat → Nat) (Q m : Nat)
    (hbq : ∀ i, i < m → b i * q i = Q) :
    (sumRangeNat w m) ^ (sumRangeNat w m) * Q ^ (sumRangeNat w m) *
      prodRangeNat (fun i => a i ^ w i) m ≤
    (sumRangeNat (fun i => w i * (a i * q i)) m) ^ (sumRangeNat w m) *
      prodRangeNat (fun i => b i ^ w i) m := by
  have ham := nat_weighted_am_gm w (fun i => a i * q i) m
  have hsplit := prod_split_ratio w a b q Q m hbq
  have hmul := Nat.mul_le_mul_right (prodRangeNat (fun i => b i ^ w i) m) ham
  calc
    (sumRangeNat w m) ^ (sumRangeNat w m) * Q ^ (sumRangeNat w m) *
        prodRangeNat (fun i => a i ^ w i) m
      = (sumRangeNat w m) ^ (sumRangeNat w m) *
        (prodRangeNat (fun i => a i ^ w i) m * Q ^ (sumRangeNat w m)) := by ac_rfl
    _ = (sumRangeNat w m) ^ (sumRangeNat w m) *
        (prodRangeNat (fun i => (a i * q i) ^ w i) m * prodRangeNat (fun i => b i ^ w i) m) := by
        rw [← hsplit]
    _ = (sumRangeNat w m) ^ (sumRangeNat w m) * prodRangeNat (fun i => (a i * q i) ^ w i) m *
        prodRangeNat (fun i => b i ^ w i) m := by ac_rfl
    _ ≤ (sumRangeNat (fun i => w i * (a i * q i)) m) ^ (sumRangeNat w m) *
        prodRangeNat (fun i => b i ^ w i) m := hmul

/-! ## 4. Pure-`Nat` $\mathbb{F}_2^n$ XOR Group Helpers -/

theorem xor_lt_pow_two {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    x ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow hx hy

theorem xor_self_zero (x : Nat) : x ^^^ x = 0 := Nat.xor_self x
theorem xor_comm' (x y : Nat) : x ^^^ y = y ^^^ x := Nat.xor_comm x y
theorem xor_assoc' (x y z : Nat) : (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := Nat.xor_assoc x y z
theorem xor_zero_right' (x : Nat) : x ^^^ 0 = x := Nat.xor_zero x
theorem xor_zero_left' (x : Nat) : 0 ^^^ x = x := Nat.zero_xor x
theorem xor_cancel_left (x y : Nat) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem xor_cancel_right (x y : Nat) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Exact sum reindexing by XOR shift `x ↦ x ^^^ a` on `[0, 2^n)`. -/
theorem sumRangeNat_xor_shift {n a : Nat} (ha : a < 2 ^ n) (f : Nat → Nat) :
    sumRangeNat (fun x => f (x ^^^ a)) (2 ^ n) = sumRangeNat f (2 ^ n) :=
  sumRangeNat_eq_of_bij (fun x => f (x ^^^ a)) f (fun x => x ^^^ a) (fun y => y ^^^ a)
    (fun _ hx => xor_lt_pow_two hx ha)
    (fun _ hy => xor_lt_pow_two hy ha)
    (fun x _ => xor_cancel_right x a)
    (fun y _ => xor_cancel_right y a)
    (fun _ _ => rfl)

theorem sumRange_xor_shift {n a : Nat} (ha : a < 2 ^ n) (f : Nat → Int) :
    sumRange (fun x => f (x ^^^ a)) (2 ^ n) = sumRange f (2 ^ n) :=
  sumRange_eq_of_bij (fun x => f (x ^^^ a)) f (fun x => x ^^^ a) (fun y => y ^^^ a)
    (fun _ hx => xor_lt_pow_two hx ha)
    (fun _ hy => xor_lt_pow_two hy ha)
    (fun x _ => xor_cancel_right x a)
    (fun y _ => xor_cancel_right y a)
    (fun _ _ => rfl)

/-- Parity of popcount of `a &&& b`, yielding the Walsh character `χ_a(b) ∈ {-1, 1}`. -/
def dotParity : Nat → Nat → Bool
  | 0, _ => false
  | a + 1, b =>
      let bit := ((a + 1) &&& 1 == 1) && (b &&& 1 == 1)
      xor bit (dotParity ((a + 1) / 2) (b / 2))
termination_by a => a

def walshChi (a b : Nat) : Int :=
  if dotParity a b then -1 else 1

end PFRFrontier

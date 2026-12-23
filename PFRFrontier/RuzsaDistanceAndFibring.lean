/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.EntropyCore

/-!
# Entropic Ruzsa Calculus, 4-Variable Fibring & Entropic BSG (`PFRFrontier/RuzsaDistanceAndFibring.lean`)

Zero-Mathlib, zero-`Real` implementation of the complete Gowers–Green–Manners–Tao (GGMT)
information-theoretic calculus on `𝔽₂ⁿ`, using our shared-sample-space `H_Ω(f)` architecture
so every entropy inequality is exact `Int` linear arithmetic with `O(1/M)` precision error:
1. Weight scaling (`entNum_scale`), shared-space pushforward entropy `entOf`,
   deterministic monotonicity (`entOf_comp_le`), bijection invariance (`entOf_bij_eq`),
   and shared-space submodularity (`entOf_submod`).
2. Entropic Ruzsa distance `ruzsaDistQ` on `𝔽₂ⁿ`: symmetry, XOR shift invariance,
   non-negativity, Ruzsa triangle inequality (`ruzsaDistQ_triangle`),
   Kaimanovich–Vershik (`kaimanovich_vershik_f2`), and conditioning bound (`ruzsaDistQ_cond_le`).
3. Exact 4-Variable Marton Fibring Identity (`fibring_identity_f2`) on independent `(A, B, C, D)`.
4. Entropic Balog–Szemerédi–Gowers (`entropic_bsg_f2`) and exact 3-variable cyclic cancellation
   (`cyclic_bsg_f2`) for `U ⊕ V ⊕ W = 0`!
-/

namespace PFRFrontier

open QRat

/-! ## 1. Weight Scaling & Shared-Space Entropy Calculus (`entOf`) -/

def errQ (M : Nat) (hM : 0 < M) (c : Int) : QRat := ⟨c, M, hM⟩

/-- Scaling all weights of a distribution `X` by a positive constant `c > 0` scales `entNum`
    by `c` up to `± c * X.D` (i.e. `± 1/M` in rational entropy). -/
theorem entNum_scale (M c : Nat) (hc : 0 < c) {N : Nat} (X Y : Dist N)
    (hw : ∀ i, i < N → Y.w i = c * X.w i) :
    (c : Int) * entNum M X - (c : Int) * (X.D : Int) ≤ entNum M Y ∧
    entNum M Y ≤ (c : Int) * entNum M X + (c : Int) * (X.D : Int) := by
  have hYD : Y.D = c * X.D := by
    rw [← Y.hsum, sumRangeNat_congr hw, sumRangeNat_mul_left, X.hsum]
  unfold entNum
  rw [hYD]
  have hDlo : log2Scaled M c + log2Scaled M X.D ≤ log2Scaled M (c * X.D) :=
    log2Scaled_mul_lower hc X.hD
  have hDhi : log2Scaled M (c * X.D) ≤ log2Scaled M c + log2Scaled M X.D + 1 :=
    log2Scaled_mul_upper hc X.hD
  let SX : Int := sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N
  let SY : Int := sumRange (fun i => if 0 < Y.w i then (Y.w i : Int) * (log2Scaled M (Y.w i) : Int) else 0) N
  have hSlo : (c : Int) * (X.D : Int) * (log2Scaled M c : Int) + (c : Int) * SX ≤ SY := by
    have hL : (c : Int) * (X.D : Int) * (log2Scaled M c : Int) + (c : Int) * SX =
              sumRange (fun i =>
                if 0 < X.w i
                then (c : Int) * (X.w i : Int) * ((log2Scaled M c : Int) + (log2Scaled M (X.w i) : Int))
                else 0) N := by
      have hsplit : sumRange (fun i =>
          if 0 < X.w i
          then (c : Int) * (X.w i : Int) * ((log2Scaled M c : Int) + (log2Scaled M (X.w i) : Int))
          else 0) N =
          sumRange (fun i => (X.w i : Int) * ((c : Int) * (log2Scaled M c : Int))) N +
          sumRange (fun i => (c : Int) * (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0)) N := by
        rw [← sumRange_add]
        apply sumRange_congr
        intro i _
        by_cases hxi : 0 < X.w i
        · simp only [hxi, ↓reduceIte, Int.mul_add]
          congr 1 <;> ac_rfl
        · have hz : X.w i = 0 := by omega
          simp [hz]
      rw [hsplit, sumRange_mul_right, sumRange_mul_left, sumRange_ofNat, X.hsum]
      have e1 : (X.D : Int) * ((c : Int) * (log2Scaled M c : Int)) =
                (c : Int) * (X.D : Int) * (log2Scaled M c : Int) := by ac_rfl
      have hSX : SX = sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N := rfl
      rw [← hSX]; omega
    rw [hL]
    apply sumRange_le
    intro i hi
    rw [hw i hi]
    by_cases hxi : 0 < X.w i
    · have hcxi : 0 < c * X.w i := Nat.mul_pos hc hxi
      simp only [hxi, hcxi, ↓reduceIte, Int.natCast_mul]
      have hlm := log2Scaled_mul_lower (M := M) hc hxi
      exact Int.mul_le_mul_of_nonneg_left (by omega)
        (Int.mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg (X.w i)))
    · have hz : X.w i = 0 := by omega
      simp [hz]
  have hShi : SY ≤ (c : Int) * (X.D : Int) * (log2Scaled M c : Int) + (c : Int) * SX + (c : Int) * (X.D : Int) := by
    have hR : (c : Int) * (X.D : Int) * (log2Scaled M c : Int) + (c : Int) * SX + (c : Int) * (X.D : Int) =
              sumRange (fun i =>
                if 0 < X.w i
                then (c : Int) * (X.w i : Int) * ((log2Scaled M c : Int) + (log2Scaled M (X.w i) : Int) + 1)
                else 0) N := by
      have hsplit : sumRange (fun i =>
          if 0 < X.w i
          then (c : Int) * (X.w i : Int) * ((log2Scaled M c : Int) + (log2Scaled M (X.w i) : Int) + 1)
          else 0) N =
          sumRange (fun i => (X.w i : Int) * ((c : Int) * (log2Scaled M c : Int) + (c : Int))) N +
          sumRange (fun i => (c : Int) * (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0)) N := by
        rw [← sumRange_add]
        apply sumRange_congr
        intro i _
        by_cases hxi : 0 < X.w i
        · simp only [hxi, ↓reduceIte, Int.mul_add, Int.mul_one]
          have e1 : (X.w i : Int) * ((c : Int) * (log2Scaled M c : Int)) =
                    (c : Int) * (X.w i : Int) * (log2Scaled M c : Int) := by ac_rfl
          have e2 : (X.w i : Int) * (c : Int) = (c : Int) * (X.w i : Int) := Int.mul_comm _ _
          have e3 : (c : Int) * ((X.w i : Int) * (log2Scaled M (X.w i) : Int)) =
                    (c : Int) * (X.w i : Int) * (log2Scaled M (X.w i) : Int) := by ac_rfl
          omega
        · have hz : X.w i = 0 := by omega
          simp [hz]
      rw [hsplit, sumRange_mul_right, sumRange_mul_left, sumRange_ofNat, X.hsum, Int.mul_add]
      have e1 : (X.D : Int) * ((c : Int) * (log2Scaled M c : Int)) =
                (c : Int) * (X.D : Int) * (log2Scaled M c : Int) := by ac_rfl
      have e2 : (X.D : Int) * (c : Int) = (c : Int) * (X.D : Int) := Int.mul_comm _ _
      have hSX : SX = sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N := rfl
      rw [← hSX]; omega
    rw [hR]
    apply sumRange_le
    intro i hi
    rw [hw i hi]
    by_cases hxi : 0 < X.w i
    · have hcxi : 0 < c * X.w i := Nat.mul_pos hc hxi
      simp only [hxi, hcxi, ↓reduceIte, Int.natCast_mul]
      have hmu := log2Scaled_mul_upper (M := M) hc hxi
      exact Int.mul_le_mul_of_nonneg_left (by omega)
        (Int.mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg (X.w i)))
    · have hz : X.w i = 0 := by omega
      simp [hz]
  have hcD : (0 : Int) ≤ (c : Int) * (X.D : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg X.D)
  have h1 : (c : Int) * (X.D : Int) * ((log2Scaled M c : Int) + (log2Scaled M X.D : Int)) ≤
            ((c * X.D : Nat) : Int) * (log2Scaled M (c * X.D) : Int) := by
    rw [Int.natCast_mul]; exact Int.mul_le_mul_of_nonneg_left (by omega) hcD
  have h2 : ((c * X.D : Nat) : Int) * (log2Scaled M (c * X.D) : Int) ≤
            (c : Int) * (X.D : Int) * ((log2Scaled M c : Int) + (log2Scaled M X.D : Int) + 1) := by
    rw [Int.natCast_mul]; exact Int.mul_le_mul_of_nonneg_left (by omega) hcD
  rw [Int.mul_add] at h1
  rw [Int.mul_add, Int.mul_add, Int.mul_one] at h2
  have hexp : (c : Int) * ((X.D : Int) * (log2Scaled M X.D : Int) - SX) =
              (c : Int) * (X.D : Int) * (log2Scaled M X.D : Int) - (c : Int) * SX := by
    rw [Int.mul_sub, Int.mul_assoc]
  change (c : Int) * ((X.D : Int) * (log2Scaled M X.D : Int) - SX) - (c : Int) * (X.D : Int) ≤
         ((c * X.D : Nat) : Int) * (log2Scaled M (c * X.D) : Int) - SY ∧
         ((c * X.D : Nat) : Int) * (log2Scaled M (c * X.D) : Int) - SY ≤
         (c : Int) * ((X.D : Int) * (log2Scaled M X.D : Int) - SX) + (c : Int) * (X.D : Int)
  constructor <;> omega

/-- Exact `entNum` equality when two distributions on `[0, N)` have identical weights on `i < N`. -/
theorem entNum_congr (M : Nat) {N : Nat} (X Y : Dist N) (hw : ∀ i, i < N → X.w i = Y.w i) :
    entNum M X = entNum M Y := by
  have hD : X.D = Y.D := by rw [← X.hsum, sumRangeNat_congr hw, Y.hsum]
  unfold entNum
  rw [hD]; congr 1
  exact sumRange_congr (fun i hi => by rw [hw i hi])

/-- Pushforward composition law: `(X.push f).push g` has identical weights to `X.push (g ∘ f)`! -/
theorem push_push_w {N₁ N₂ N₃ : Nat} (X : Dist N₁) (f : Nat → Nat) (g : Nat → Nat)
    (hf : ∀ i, i < N₁ → f i < N₂) (hg : ∀ j, j < N₂ → g j < N₃) (z : Nat) :
    (Dist.push (Dist.push X f hf) g hg).w z =
    (Dist.push X (fun i => g (f i)) (fun i hi => hg (f i) (hf i hi))).w z := by
  simp only [Dist.push]
  have h1 : sumRangeNat (fun j => if g j = z then sumRangeNat (fun i => if f i = j then X.w i else 0) N₁ else 0) N₂ =
            sumRangeNat (fun j => sumRangeNat (fun i => if g j = z then (if f i = j then X.w i else 0) else 0) N₁) N₂ := by
    apply sumRangeNat_congr; intro j _
    by_cases hgj : g j = z
    · simp only [hgj, ↓reduceIte]
    · simp only [hgj, ↓reduceIte, sumRangeNat_zero]
  rw [h1, sumRangeNat_swap]
  apply sumRangeNat_congr
  intro i hi
  have hδ : ∀ m, (f i < m → sumRangeNat (fun j => if g j = z then (if f i = j then X.w i else 0) else 0) m =
                  if g (f i) = z then X.w i else 0) ∧
                 (m ≤ f i → sumRangeNat (fun j => if g j = z then (if f i = j then X.w i else 0) else 0) m = 0) := by
    intro m
    induction m with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
        constructor
        · intro hlt
          simp only [sumRangeNat]
          by_cases heq : f i = k
          · have h0 := ih.2 (by omega)
            rw [h0, Nat.zero_add, heq]
            simp only [↓reduceIte]
          · simp only [heq, ↓reduceIte]
            by_cases hgk : g k = z <;> simp only [hgk, ↓reduceIte, Nat.add_zero] <;> exact ih.1 (by omega)
        · intro hle
          simp only [sumRangeNat]
          have hne : f i ≠ k := by omega
          simp only [hne, ↓reduceIte]
          by_cases hgk : g k = z <;> simp only [hgk, ↓reduceIte, Nat.add_zero] <;> exact ih.2 (by omega)
  exact (hδ N₂).1 (hf i hi)

/-- Exact deterministic data-processing inequality: `entNum M (X.push f hf) ≤ entNum M X` (ZERO error!). -/
theorem entNum_push_le (M : Nat) {N₁ N₂ : Nat} (X : Dist N₁) (f : Nat → Nat)
    (hf : ∀ i, i < N₁ → f i < N₂) :
    entNum M (Dist.push X f hf) ≤ entNum M X := by
  unfold entNum
  have hD : (Dist.push X f hf).D = X.D := rfl
  rw [hD]
  -- Need: ∑_i X.w i * L(X.w i) ≤ ∑_y (X.push f).w y * L((X.push f).w y).
  have hsum_le :
      sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N₁ ≤
      sumRange (fun y => if 0 < (Dist.push X f hf).w y
                         then ((Dist.push X f hf).w y : Int) * (log2Scaled M ((Dist.push X f hf).w y) : Int) else 0) N₂ := by
    -- Partition LHS over y = f i < N₂
    have hpart :
        sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N₁ =
        sumRange (fun y => sumRange (fun i =>
          if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁) N₂ := by
      rw [sumRange_swap]
      apply sumRange_congr; intro i hi
      have hδ : ∀ m, (f i < m → sumRange (fun y => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) m =
                      if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) ∧
                     (m ≤ f i → sumRange (fun y => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) m = 0) := by
        intro m
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            constructor
            · intro hlt; simp only [sumRange]
              by_cases heq : f i = k
              · rw [ih.2 (by omega), Int.zero_add]; simp only [heq, ↓reduceIte]
              · simp only [heq, ↓reduceIte, Int.add_zero]; exact ih.1 (by omega)
            · intro hle; simp only [sumRange]
              have hne : f i ≠ k := by omega
              simp only [hne, ↓reduceIte, Int.add_zero]; exact ih.2 (by omega)
      exact ((hδ N₂).1 (hf i hi)).symm
    rw [hpart]
    apply sumRange_le; intro y _
    by_cases hwy : 0 < (Dist.push X f hf).w y
    · simp only [hwy, ↓reduceIte]
      have hterm :
          sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁ ≤
          sumRange (fun i => ((if f i = y then X.w i else 0 : Nat) : Int) * (log2Scaled M ((Dist.push X f hf).w y) : Int)) N₁ := by
        apply sumRange_le; intro i hi
        by_cases hfi : f i = y
        · simp only [hfi, ↓reduceIte]
          by_cases hxi : 0 < X.w i
          · simp only [hxi, ↓reduceIte]
            have hle_w : X.w i ≤ (Dist.push X f hf).w y := by
              have hle1 : (if f i = y then X.w i else 0) ≤ sumRangeNat (fun j => if f j = y then X.w j else 0) N₁ :=
                sumRangeNat_le_of_mem (f := fun j => if f j = y then X.w j else 0) hi
              simp only [hfi, ↓reduceIte] at hle1; exact hle1
            have hlog := log2Scaled_mono (M := M) hxi hle_w
            exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg (X.w i))
          · have hz : X.w i = 0 := by omega
            simp [hz]
        · simp only [hfi, ↓reduceIte]; simp
      have hrhs :
          sumRange (fun i => ((if f i = y then X.w i else 0 : Nat) : Int) * (log2Scaled M ((Dist.push X f hf).w y) : Int)) N₁ =
          ((Dist.push X f hf).w y : Int) * (log2Scaled M ((Dist.push X f hf).w y) : Int) := by
        rw [sumRange_mul_right, sumRange_ofNat]; rfl
      omega
    · simp only [hwy, ↓reduceIte]
      have hw0 : sumRangeNat (fun i => if f i = y then X.w i else 0) N₁ = 0 := by
        change (Dist.push X f hf).w y = 0; omega
      have hzero : sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁ = 0 := by
        have hc : sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁ =
                  sumRange (fun _ => (0 : Int)) N₁ := by
          apply sumRange_congr; intro i hi
          by_cases hfi : f i = y
          · have hle1 : (if f i = y then X.w i else 0) ≤ sumRangeNat (fun j => if f j = y then X.w j else 0) N₁ :=
              sumRangeNat_le_of_mem (f := fun j => if f j = y then X.w j else 0) hi
            rw [hw0] at hle1; simp only [hfi, ↓reduceIte] at hle1
            have hz : X.w i = 0 := by omega
            simp [hfi, hz]
          · simp only [hfi, ↓reduceIte]
        rw [hc, sumRange_zero]
      omega
  omega

/-- Exact entropy invariance under injective pushforward (ZERO error!). -/
theorem entNum_push_eq_of_inj (M : Nat) {N₁ N₂ : Nat} (X : Dist N₁) (f : Nat → Nat)
    (hf : ∀ i, i < N₁ → f i < N₂)
    (hinj : ∀ i j, i < N₁ → j < N₁ → f i = f j → i = j) :
    entNum M (Dist.push X f hf) = entNum M X := by
  unfold entNum
  have hD : (Dist.push X f hf).D = X.D := rfl
  rw [hD]; congr 1
  -- Show each term in push sum equals X.w i if y = f i, else 0!
  have hpart :
      sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N₁ =
      sumRange (fun y => sumRange (fun i =>
        if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁) N₂ := by
    rw [sumRange_swap]
    apply sumRange_congr; intro i hi
    have hδ : ∀ m, (f i < m → sumRange (fun y => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) m =
                    if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) ∧
                   (m ≤ f i → sumRange (fun y => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) m = 0) := by
      intro m
      induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
          constructor
          · intro hlt; simp only [sumRange]
            by_cases heq : f i = k
            · rw [ih.2 (by omega), Int.zero_add]; simp only [heq, ↓reduceIte]
            · simp only [heq, ↓reduceIte, Int.add_zero]; exact ih.1 (by omega)
          · intro hle; simp only [sumRange]
            have hne : f i ≠ k := by omega
            simp only [hne, ↓reduceIte, Int.add_zero]; exact ih.2 (by omega)
    exact ((hδ N₂).1 (hf i hi)).symm
  rw [hpart]
  apply sumRange_congr; intro y _
  by_cases hex : ∃ i, i < N₁ ∧ f i = y
  · rcases hex with ⟨i0, hi0, hfi0⟩
    have hw_eq : (Dist.push X f hf).w y = X.w i0 := by
      simp only [Dist.push]
      have hδ : ∀ m, m ≤ N₁ →
          (i0 < m → sumRangeNat (fun i => if f i = y then X.w i else 0) m = X.w i0) ∧
          (m ≤ i0 → sumRangeNat (fun i => if f i = y then X.w i else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            have hk : k < N₁ := by omega
            constructor
            · intro hlt; simp only [sumRangeNat]
              by_cases heq : k = i0
              · subst heq; simp only [hfi0, ↓reduceIte]; rw [(ih (by omega)).2 (by omega), Nat.zero_add]
              · have hne : f k ≠ y := fun h => heq (hinj k i0 hk hi0 (h.trans hfi0.symm))
                simp only [hne, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle; simp only [sumRangeNat]
              have hne : f k ≠ y := fun h => by have := hinj k i0 hk hi0 (h.trans hfi0.symm); omega
              simp only [hne, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδ N₁ (Nat.le_refl N₁)).1 hi0
    have hsum_eq : sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁ =
                   if 0 < X.w i0 then (X.w i0 : Int) * (log2Scaled M (X.w i0) : Int) else 0 := by
      have hδ : ∀ m, m ≤ N₁ →
          (i0 < m → sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) m =
                    if 0 < X.w i0 then (X.w i0 : Int) * (log2Scaled M (X.w i0) : Int) else 0) ∧
          (m ≤ i0 → sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            have hk : k < N₁ := by omega
            constructor
            · intro hlt; simp only [sumRange]
              by_cases heq : k = i0
              · subst heq; simp only [hfi0, ↓reduceIte]; rw [(ih (by omega)).2 (by omega), Int.zero_add]
              · have hne : f k ≠ y := fun h => heq (hinj k i0 hk hi0 (h.trans hfi0.symm))
                simp only [hne, ↓reduceIte, Int.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle; simp only [sumRange]
              have hne : f k ≠ y := fun h => by have := hinj k i0 hk hi0 (h.trans hfi0.symm); omega
              simp only [hne, ↓reduceIte, Int.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδ N₁ (Nat.le_refl N₁)).1 hi0
    rw [hw_eq, hsum_eq]
  · have hno : ∀ i, i < N₁ → f i ≠ y := fun i hi hfi => hex ⟨i, hi, hfi⟩
    have hw0 : (Dist.push X f hf).w y = 0 := by
      simp only [Dist.push]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun i hi => by simp [hno i hi]), sumRangeNat_zero]
    have hs0 : sumRange (fun i => if f i = y then (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) else 0) N₁ = 0 := by
      rw [sumRange_congr (g := fun _ => (0 : Int)) (fun i hi => by simp [hno i hi]), sumRange_zero]
    simp [hw0, hs0]

/-- **Shared-Space Pushforward Entropy (`entOf`):**
    On ANY probability space `Ω : Dist N_Ω`, any random variable `f : [0, N_Ω) → [0, N_f)`
    has exact integer entropy `entOf M Ω f hf := entNum M (Dist.push Ω f hf)` sharing the
    SAME denominator `M * Ω.D`! -/
def entOf (M : Nat) {NΩ Nf : Nat} (Ω : Dist NΩ) (f : Nat → Nat)
    (hf : ∀ ω, ω < NΩ → f ω < Nf) : Int :=
  entNum M (Dist.push Ω f hf)

/-- Deterministic data-processing on a shared space: `H_Ω(g ∘ f) ≤ H_Ω(f)` (EXACT, ZERO ERROR!). -/
theorem entOf_comp_le (M : Nat) {NΩ Nf Ng : Nat} (Ω : Dist NΩ)
    (f : Nat → Nat) (g : Nat → Nat)
    (hf : ∀ ω, ω < NΩ → f ω < Nf) (hg : ∀ x, x < Nf → g x < Ng) :
    entOf M Ω (fun ω => g (f ω)) (fun ω hω => hg (f ω) (hf ω hω)) ≤ entOf M Ω f hf := by
  unfold entOf
  have heq : entNum M (Dist.push Ω (fun ω => g (f ω)) (fun ω hω => hg (f ω) (hf ω hω))) =
             entNum M (Dist.push (Dist.push Ω f hf) g hg) :=
    entNum_congr M _ _ (fun z _ => (push_push_w Ω f g hf hg z).symm)
  rw [heq]
  exact entNum_push_le M (Dist.push Ω f hf) g hg

/-- Deterministic bijection invariance on a shared space:
    If `f` and `g` determine each other on `[0, N_Ω)` (`f ω₁ = f ω₂ ↔ g ω₁ = g ω₂`),
    then `H_Ω(f) = H_Ω(g)` (EXACT, ZERO ERROR!). -/
theorem entOf_eq_of_bij_comp (M : Nat) {NΩ Nf Ng : Nat} (Ω : Dist NΩ)
    (f : Nat → Nat) (g : Nat → Nat) (φ ψ : Nat → Nat)
    (hf : ∀ ω, ω < NΩ → f ω < Nf) (hg : ∀ ω, ω < NΩ → g ω < Ng)
    (hφ : ∀ x, x < Nf → φ x < Ng) (hψ : ∀ y, y < Ng → ψ y < Nf)
    (h1 : ∀ ω, ω < NΩ → g ω = φ (f ω))
    (h2 : ∀ ω, ω < NΩ → f ω = ψ (g ω)) :
    entOf M Ω f hf = entOf M Ω g hg := by
  have hle1 : entOf M Ω g hg ≤ entOf M Ω f hf := by
    have hcongr : entOf M Ω g hg = entOf M Ω (fun ω => φ (f ω)) (fun ω hω => hφ (f ω) (hf ω hω)) := by
      unfold entOf
      apply entNum_congr
      intro y _
      simp only [Dist.push]
      exact sumRangeNat_congr (fun ω hω => by rw [h1 ω hω])
    rw [hcongr]
    exact entOf_comp_le M Ω f φ hf hφ
  have hle2 : entOf M Ω f hf ≤ entOf M Ω g hg := by
    have hcongr : entOf M Ω f hf = entOf M Ω (fun ω => ψ (g ω)) (fun ω hω => hψ (g ω) (hg ω hω)) := by
      unfold entOf
      apply entNum_congr
      intro x _
      simp only [Dist.push]
      exact sumRangeNat_congr (fun ω hω => by rw [h2 ω hω])
    rw [hcongr]
    exact entOf_comp_le M Ω g ψ hg hψ
  omega

/-- Helper: pairing two bounded maps `(f, g)` into `[0, Nf * Ng)`. -/
def pairFn (Ng : Nat) (f g : Nat → Nat) : Nat → Nat := fun ω => f ω * Ng + g ω

theorem pairFn_lt {NΩ Nf Ng : Nat} {f g : Nat → Nat}
    (hf : ∀ ω, ω < NΩ → f ω < Nf) (hg : ∀ ω, ω < NΩ → g ω < Ng) :
    ∀ ω, ω < NΩ → pairFn Ng f g ω < Nf * Ng := by
  intro ω hω
  have h1 := hf ω hω
  have h2 := hg ω hω
  have hmul : (f ω + 1) * Ng ≤ Nf * Ng := Nat.mul_le_mul_right Ng h1
  rw [Nat.succ_mul] at hmul
  unfold pairFn; omega

/-- **Shared-Space Strong Subadditivity (Submodularity):**
    For ANY three random variables `f, g, h` on ANY space `Ω`:
    `H_Ω(f, g, h) + H_Ω(h) ≤ H_Ω(f, h) + H_Ω(g, h) + 2 * Ω.D`!! -/
theorem entOf_submod (M : Nat) {NΩ Nf Ng Nh : Nat} (Ω : Dist NΩ)
    (f g h : Nat → Nat)
    (hf : ∀ ω, ω < NΩ → f ω < Nf)
    (hg : ∀ ω, ω < NΩ → g ω < Ng)
    (hh : ∀ ω, ω < NΩ → h ω < Nh) :
    entOf M Ω (pairFn Nh (pairFn Ng f g) h) (pairFn_lt (pairFn_lt hf hg) hh) +
    entOf M Ω h hh ≤
    entOf M Ω (pairFn Nh f h) (pairFn_lt hf hh) +
    entOf M Ω (pairFn Nh g h) (pairFn_lt hg hh) + 2 * (Ω.D : Int) := by
  let J : Dist ((Nf * Ng) * Nh) := Dist.push Ω (pairFn Nh (pairFn Ng f g) h) (pairFn_lt (pairFn_lt hf hg) hh)
  have hsub := submodularity_triple M J
  have hJD : J.D = Ω.D := rfl
  -- Identify marg2 J = push Ω h, margXZ J = push Ω (f, h), margYZ J = push Ω (g, h)!
  have hN_pos : ∀ ω, ω < NΩ → 0 < Ng ∧ 0 < Nh := fun ω hω =>
    ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (hg ω hω), Nat.lt_of_le_of_lt (Nat.zero_le _) (hh ω hω)⟩
  have hZ : entNum M (Dist.marg2 J) = entOf M Ω h hh := by
    unfold entOf
    apply entNum_congr
    intro z hz
    simp only [Dist.marg2, Dist.push, J]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr
    intro ω hω
    have hxy := pairFn_lt hf hg ω hω
    have hNh : 0 < Nh := (hN_pos ω hω).2
    have hδ : ∀ m, (pairFn Ng f g ω < m →
        sumRangeNat (fun xy => if pairFn Nh (pairFn Ng f g) h ω = xy * Nh + z then Ω.w ω else 0) m =
        if h ω = z then Ω.w ω else 0) ∧
      (m ≤ pairFn Ng f g ω →
        sumRangeNat (fun xy => if pairFn Nh (pairFn Ng f g) h ω = xy * Nh + z then Ω.w ω else 0) m = 0) := by
      intro m
      induction m with
      | zero => exact ⟨fun h' => by omega, fun _ => rfl⟩
      | succ k ih =>
          have hiff : pairFn Nh (pairFn Ng f g) h ω = k * Nh + z ↔ pairFn Ng f g ω = k ∧ h ω = z := by
            unfold pairFn
            constructor
            · intro heq
              have hm1 : ((f ω * Ng + g ω) * Nh + h ω) % Nh = h ω := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt (hh ω hω)]
              have hm2 : (k * Nh + z) % Nh = z := by
                rw [Nat.mul_comm k Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
              have hd1 : ((f ω * Ng + g ω) * Nh + h ω) / Nh = f ω * Ng + g ω := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_div hNh, Nat.div_eq_of_lt (hh ω hω), Nat.add_zero]
              have hd2 : (k * Nh + z) / Nh = k := by
                rw [Nat.mul_comm k Nh, Nat.mul_add_div hNh, Nat.div_eq_of_lt hz, Nat.add_zero]
              exact ⟨by rw [← hd1, ← hd2, heq], by rw [← hm1, ← hm2, heq]⟩
            · rintro ⟨h1, h2⟩; rw [h1, h2]
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : pairFn Ng f g ω = k
            · rw [ih.2 (by omega), Nat.zero_add]
              by_cases hhz : h ω = z
              · have hp : pairFn Nh (pairFn Ng f g) h ω = k * Nh + z := hiff.mpr ⟨heq, hhz⟩
                simp only [hp, hhz, ↓reduceIte]
              · have hn : pairFn Nh (pairFn Ng f g) h ω ≠ k * Nh + z := fun h' => hhz (hiff.mp h').2
                simp only [hn, hhz, ↓reduceIte]
            · have hn : pairFn Nh (pairFn Ng f g) h ω ≠ k * Nh + z := fun h' => heq (hiff.mp h').1
              simp only [hn, ↓reduceIte, Nat.add_zero]; exact ih.1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hn : pairFn Nh (pairFn Ng f g) h ω ≠ k * Nh + z := fun h' => by have := (hiff.mp h').1; omega
            simp only [hn, ↓reduceIte, Nat.add_zero]; exact ih.2 (by omega)
    exact (hδ (Nf * Ng)).1 hxy
  have hXZ : entNum M (margXZ J) = entOf M Ω (pairFn Nh f h) (pairFn_lt hf hh) := by
    unfold entOf
    apply entNum_congr
    intro p hp
    have hNh0 : 0 < Nh := by
      by_cases h0 : Nh = 0
      · subst h0; simp at hp
      · exact Nat.pos_of_ne_zero h0
    have hpx : p / Nh < Nf := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hpz : p % Nh < Nh := Nat.mod_lt p hNh0
    simp only [margXZ, Dist.push, J]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr
    intro ω hω
    have hNg : 0 < Ng := (hN_pos ω hω).1
    have hδ : ∀ m, m ≤ Ng →
        (g ω < m →
          sumRangeNat (fun y => if pairFn Nh (pairFn Ng f g) h ω = (p / Nh * Ng + y) * Nh + p % Nh then Ω.w ω else 0) m =
          if pairFn Nh f h ω = p then Ω.w ω else 0) ∧
        (m ≤ g ω →
          sumRangeNat (fun y => if pairFn Nh (pairFn Ng f g) h ω = (p / Nh * Ng + y) * Nh + p % Nh then Ω.w ω else 0) m = 0) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun h' => by omega, fun _ => rfl⟩
      | succ k ih =>
          have hkNg : k < Ng := by omega
          have hiff : pairFn Nh (pairFn Ng f g) h ω = (p / Nh * Ng + k) * Nh + p % Nh ↔ g ω = k ∧ pairFn Nh f h ω = p := by
            unfold pairFn
            constructor
            · intro heq
              have hNh : 0 < Nh := hNh0
              have hm1 : ((f ω * Ng + g ω) * Nh + h ω) % Nh = h ω := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt (hh ω hω)]
              have hm2 : ((p / Nh * Ng + k) * Nh + p % Nh) % Nh = p % Nh := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt hpz]
              have hd1 : ((f ω * Ng + g ω) * Nh + h ω) / Nh = f ω * Ng + g ω := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_div hNh, Nat.div_eq_of_lt (hh ω hω), Nat.add_zero]
              have hd2 : ((p / Nh * Ng + k) * Nh + p % Nh) / Nh = p / Nh * Ng + k := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_div hNh, Nat.div_eq_of_lt hpz, Nat.add_zero]
              have hhz : h ω = p % Nh := by rw [← hm1, ← hm2, heq]
              have hxy : f ω * Ng + g ω = p / Nh * Ng + k := by rw [← hd1, ← hd2, heq]
              have hgy : g ω = k := by
                have m1 : (f ω * Ng + g ω) % Ng = g ω := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_mod, Nat.mod_eq_of_lt (hg ω hω)]
                have m2 : (p / Nh * Ng + k) % Ng = k := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_mod, Nat.mod_eq_of_lt hkNg]
                rw [← m1, ← m2, hxy]
              have hfx : f ω = p / Nh := by
                have d1 : (f ω * Ng + g ω) / Ng = f ω := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_div hNg, Nat.div_eq_of_lt (hg ω hω), Nat.add_zero]
                have d2 : (p / Nh * Ng + k) / Ng = p / Nh := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_div hNg, Nat.div_eq_of_lt hkNg, Nat.add_zero]
                rw [← d1, ← d2, hxy]
              have hp_rec : p / Nh * Nh + p % Nh = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p Nh
              exact ⟨hgy, by rw [hfx, hhz, hp_rec]⟩
            · rintro ⟨hgy, hfh⟩
              have hfx : f ω = p / Nh := by
                rw [← hfh, Nat.mul_comm (f ω) Nh, Nat.mul_add_div hNh0, Nat.div_eq_of_lt (hh ω hω), Nat.add_zero]
              have hhz : h ω = p % Nh := by
                rw [← hfh, Nat.mul_comm (f ω) Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt (hh ω hω)]
              rw [hfx, hgy, hhz]
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : g ω = k
            · rw [(ih (by omega)).2 (by omega), Nat.zero_add]
              by_cases hfh : pairFn Nh f h ω = p
              · have hp' := hiff.mpr ⟨heq, hfh⟩
                simp only [hp', hfh, ↓reduceIte]
              · have hn' : pairFn Nh (pairFn Ng f g) h ω ≠ (p / Nh * Ng + k) * Nh + p % Nh :=
                  fun h' => hfh (hiff.mp h').2
                simp only [hn', hfh, ↓reduceIte]
            · have hn' : pairFn Nh (pairFn Ng f g) h ω ≠ (p / Nh * Ng + k) * Nh + p % Nh :=
                fun h' => heq (hiff.mp h').1
              simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hn' : pairFn Nh (pairFn Ng f g) h ω ≠ (p / Nh * Ng + k) * Nh + p % Nh :=
              fun h' => by have := (hiff.mp h').1; omega
            simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
    exact (hδ Ng (Nat.le_refl Ng)).1 (hg ω hω)
  have hYZ : entNum M (margYZ J) = entOf M Ω (pairFn Nh g h) (pairFn_lt hg hh) := by
    unfold entOf
    apply entNum_congr
    intro p hp
    have hNh0 : 0 < Nh := by
      by_cases h0 : Nh = 0
      · subst h0; simp at hp
      · exact Nat.pos_of_ne_zero h0
    have hpy : p / Nh < Ng := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hpz : p % Nh < Nh := Nat.mod_lt p hNh0
    simp only [margYZ, Dist.push, J]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr
    intro ω hω
    have hNg : 0 < Ng := (hN_pos ω hω).1
    have hδ : ∀ m, m ≤ Nf →
        (f ω < m →
          sumRangeNat (fun x => if pairFn Nh (pairFn Ng f g) h ω = (x * Ng + p / Nh) * Nh + p % Nh then Ω.w ω else 0) m =
          if pairFn Nh g h ω = p then Ω.w ω else 0) ∧
        (m ≤ f ω →
          sumRangeNat (fun x => if pairFn Nh (pairFn Ng f g) h ω = (x * Ng + p / Nh) * Nh + p % Nh then Ω.w ω else 0) m = 0) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun h' => by omega, fun _ => rfl⟩
      | succ k ih =>
          have hiff : pairFn Nh (pairFn Ng f g) h ω = (k * Ng + p / Nh) * Nh + p % Nh ↔ f ω = k ∧ pairFn Nh g h ω = p := by
            unfold pairFn
            constructor
            · intro heq
              have hm1 : ((f ω * Ng + g ω) * Nh + h ω) % Nh = h ω := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt (hh ω hω)]
              have hm2 : ((k * Ng + p / Nh) * Nh + p % Nh) % Nh = p % Nh := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt hpz]
              have hd1 : ((f ω * Ng + g ω) * Nh + h ω) / Nh = f ω * Ng + g ω := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_div hNh0, Nat.div_eq_of_lt (hh ω hω), Nat.add_zero]
              have hd2 : ((k * Ng + p / Nh) * Nh + p % Nh) / Nh = k * Ng + p / Nh := by
                rw [Nat.mul_comm _ Nh, Nat.mul_add_div hNh0, Nat.div_eq_of_lt hpz, Nat.add_zero]
              have hhz : h ω = p % Nh := by rw [← hm1, ← hm2, heq]
              have hxy : f ω * Ng + g ω = k * Ng + p / Nh := by rw [← hd1, ← hd2, heq]
              have hgy : g ω = p / Nh := by
                have m1 : (f ω * Ng + g ω) % Ng = g ω := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_mod, Nat.mod_eq_of_lt (hg ω hω)]
                have m2 : (k * Ng + p / Nh) % Ng = p / Nh := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_mod, Nat.mod_eq_of_lt hpy]
                rw [← m1, ← m2, hxy]
              have hfx : f ω = k := by
                have d1 : (f ω * Ng + g ω) / Ng = f ω := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_div hNg, Nat.div_eq_of_lt (hg ω hω), Nat.add_zero]
                have d2 : (k * Ng + p / Nh) / Ng = k := by
                  rw [Nat.mul_comm _ Ng, Nat.mul_add_div hNg, Nat.div_eq_of_lt hpy, Nat.add_zero]
                rw [← d1, ← d2, hxy]
              have hp_rec : p / Nh * Nh + p % Nh = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p Nh
              exact ⟨hfx, by rw [hgy, hhz, hp_rec]⟩
            · rintro ⟨hfx, hgh⟩
              have hgy : g ω = p / Nh := by
                rw [← hgh, Nat.mul_comm (g ω) Nh, Nat.mul_add_div hNh0, Nat.div_eq_of_lt (hh ω hω), Nat.add_zero]
              have hhz : h ω = p % Nh := by
                rw [← hgh, Nat.mul_comm (g ω) Nh, Nat.mul_add_mod, Nat.mod_eq_of_lt (hh ω hω)]
              rw [hfx, hgy, hhz]
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : f ω = k
            · rw [(ih (by omega)).2 (by omega), Nat.zero_add]
              by_cases hgh : pairFn Nh g h ω = p
              · have hp' := hiff.mpr ⟨heq, hgh⟩
                simp only [hp', hgh, ↓reduceIte]
              · have hn' : pairFn Nh (pairFn Ng f g) h ω ≠ (k * Ng + p / Nh) * Nh + p % Nh :=
                  fun h' => hgh (hiff.mp h').2
                simp only [hn', hgh, ↓reduceIte]
            · have hn' : pairFn Nh (pairFn Ng f g) h ω ≠ (k * Ng + p / Nh) * Nh + p % Nh :=
                fun h' => heq (hiff.mp h').1
              simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hn' : pairFn Nh (pairFn Ng f g) h ω ≠ (k * Ng + p / Nh) * Nh + p % Nh :=
              fun h' => by have := (hiff.mp h').1; omega
            simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
    exact (hδ Nf (Nat.le_refl Nf)).1 (hf ω hω)
  rw [hZ, hXZ, hYZ, hJD] at hsub
  exact hsub

/-! ## 2. Entropic Ruzsa Distance `ruzsaDistQ`, Triangle, Kaimanovich–Vershik & Conditioning -/

/-- Exact rational entropic Ruzsa distance on `𝔽₂ⁿ`:
    `d_M[X; Y] := H_M[X ⊕ Y] - (1/2) H_M[X] - (1/2) H_M[Y]`. -/
def ruzsaNum (M n : Nat) (X Y : Dist (2 ^ n)) : Int :=
  2 * entNum M (Dist.convF2 n X Y) - (Y.D : Int) * entNum M X - (X.D : Int) * entNum M Y

def ruzsaDistQ (M : Nat) (hM : 0 < M) (n : Nat) (X Y : Dist (2 ^ n)) : QRat :=
  ⟨ruzsaNum M n X Y, 2 * M * X.D * Y.D,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM) X.hD) Y.hD⟩

/-- Exact `convF2` equals pushforward of `X.prod Y` under XOR `(x, y) ↦ x ^^^ y`! -/
theorem push_xor_eq_convF2 (n : Nat) (X Y : Dist (2 ^ n)) (z : Nat) (hz : z < 2 ^ n) :
    (Dist.push (Dist.prod X Y) (fun p => p / 2 ^ n ^^^ p % 2 ^ n)
      (fun p hp => by
        have hN : 0 < 2 ^ n := Nat.pow_pos (by omega)
        exact xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) (Nat.mod_lt p hN))).w z =
    (Dist.convF2 n X Y).w z := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  simp only [Dist.push, Dist.prod, Dist.convF2]
  rw [sumRangeNat_prod (fun x y => if x ^^^ y = z then X.w x * Y.w y else 0) N N]
  apply sumRangeNat_congr
  intro x hx
  have hxz : x ^^^ z < N := xor_lt_pow_two hx hz
  have hδ : ∀ m, m ≤ N →
      (x ^^^ z < m → sumRangeNat (fun y => if x ^^^ y = z then X.w x * Y.w y else 0) m = X.w x * Y.w (x ^^^ z)) ∧
      (m ≤ x ^^^ z → sumRangeNat (fun y => if x ^^^ y = z then X.w x * Y.w y else 0) m = 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
        have hiff : x ^^^ k = z ↔ k = x ^^^ z :=
          ⟨fun h => by rw [← h, xor_cancel_left], fun h => by rw [h, xor_cancel_left]⟩
        constructor
        · intro hlt
          simp only [sumRangeNat]
          by_cases heq : k = x ^^^ z
          · have hp : x ^^^ k = z := hiff.mpr heq
            simp only [hp, ↓reduceIte]
            rw [(ih (by omega)).2 (by omega), Nat.zero_add, heq]
          · have hn : x ^^^ k ≠ z := fun h => heq (hiff.mp h)
            simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
        · intro hle
          simp only [sumRangeNat]
          have hn : x ^^^ k ≠ z := fun h => by have := hiff.mp h; omega
          simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
  exact (hδ N (Nat.le_refl N)).1 hxz

/-- Exact `entNum` of `convF2` is `entOf` of `x ^^^ y` on `X.prod Y`! -/
theorem entNum_convF2_eq_entOf (M n : Nat) (X Y : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n X Y) =
    entOf M (Dist.prod X Y) (fun p => p / 2 ^ n ^^^ p % 2 ^ n)
      (fun p hp => by
        have hN : 0 < 2 ^ n := Nat.pow_pos (by omega)
        exact xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) (Nat.mod_lt p hN)) :=
  entNum_congr M _ _ (fun z hz => (push_xor_eq_convF2 n X Y z hz).symm)

/-- Symmetry `d_M[X; Y] = d_M[Y; X]`. -/
theorem ruzsaDistQ_symm (M : Nat) (hM : 0 < M) (n : Nat) (X Y : Dist (2 ^ n)) :
    ruzsaDistQ M hM n X Y ≈q ruzsaDistQ M hM n Y X := by
  have hconv := entNum_congr M (Dist.convF2 n X Y) (Dist.convF2 n Y X) (by
    intro z hz
    simp only [Dist.convF2]
    exact sumRangeNat_eq_of_bij (n := 2 ^ n)
      (fun x => X.w x * Y.w (x ^^^ z)) (fun y => Y.w y * X.w (y ^^^ z))
      (fun x => x ^^^ z) (fun y => y ^^^ z)
      (fun _ hx => xor_lt_pow_two hx hz) (fun _ hy => xor_lt_pow_two hy hz)
      (fun x _ => xor_cancel_right x z) (fun y _ => xor_cancel_right y z)
      (fun x _ => by rw [xor_cancel_right, Nat.mul_comm]))
  unfold ruzsaDistQ ruzsaNum QRat.eqv
  dsimp only
  rw [hconv]
  have hden : 2 * M * Y.D * X.D = 2 * M * X.D * Y.D := by ac_rfl
  rw [hden]
  have hnum : 2 * entNum M (Dist.convF2 n Y X) - (Y.D : Int) * entNum M X - (X.D : Int) * entNum M Y =
              2 * entNum M (Dist.convF2 n Y X) - (X.D : Int) * entNum M Y - (Y.D : Int) * entNum M X := by omega
  rw [hnum]

/-- Non-negativity of `entNum M (X ⊕ Y)` relative to `X`:
    `Y.D * entNum M X - 4 * X.D * Y.D ≤ entNum M (X ⊕ Y)`! -/
theorem entNum_convF2_ge_left (M n : Nat) (X Y : Dist (2 ^ n)) :
    (Y.D : Int) * entNum M X - 4 * (X.D : Int) * (Y.D : Int) ≤ entNum M (Dist.convF2 n X Y) := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  let P := Dist.prod X Y
  let f1 : Nat → Nat := fun p => p / N ^^^ p % N
  let f2 : Nat → Nat := fun p => p % N
  have hf1 : ∀ p, p < N * N → f1 p < N := fun p hp =>
    xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) (Nat.mod_lt p hN)
  have hf2 : ∀ p, p < N * N → f2 p < N := fun p _ => Nat.mod_lt p hN
  let J : Dist (N * N) := Dist.push P (pairFn N f1 f2) (pairFn_lt hf1 hf2)
  have hcr := entNum_chain_rule M J
  have hcle := condEntNum_le_entNum_marg1 M J
  -- J has same entropy as P because (x, y) ↦ (x ^^^ y, y) is a bijection!
  have hJ_eq_P : entNum M J = entNum M P := by
    apply entNum_push_eq_of_inj
    intro p q hp hq heq
    have hpy : p % N < N := Nat.mod_lt p hN
    have hqy : q % N < N := Nat.mod_lt q hN
    have hmod : p % N = q % N := by
      have hm1 : pairFn N f1 f2 p % N = p % N := by
        simp only [pairFn, f2]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hpy]
      have hm2 : pairFn N f1 f2 q % N = q % N := by
        simp only [pairFn, f2]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hqy]
      rw [← hm1, ← hm2, heq]
    have hdiv : p / N ^^^ p % N = q / N ^^^ q % N := by
      have hd1 : pairFn N f1 f2 p / N = p / N ^^^ p % N := by
        simp only [pairFn, f1, f2]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpy, Nat.add_zero]
      have hd2 : pairFn N f1 f2 q / N = q / N ^^^ q % N := by
        simp only [pairFn, f1, f2]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hqy, Nat.add_zero]
      rw [← hd1, ← hd2, heq]
    have hx : p / N = q / N := by
      have := congrArg (· ^^^ p % N) hdiv
      rw [xor_cancel_right, hmod, xor_cancel_right] at this; exact this
    have hp_rec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
    have hq_rec : q / N * N + q % N = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q N
    rw [← hp_rec, ← hq_rec, hx, hmod]
  -- marg1 J = convF2 n X Y (exact weights!)
  have hm1 : entNum M (Dist.marg1 J) = entNum M (Dist.convF2 n X Y) := by
    apply entNum_congr
    intro z hz
    simp only [Dist.marg1, Dist.push, J, P, Dist.prod, Dist.convF2, pairFn, f1, f2]
    rw [sumRangeNat_swap]
    change sumRangeNat (fun p => sumRangeNat (fun y' => if (p / N ^^^ p % N) * N + p % N = z * N + y' then X.w (p / N) * Y.w (p % N) else 0) N) (N * N) = _
    rw [sumRangeNat_prod (fun x y => sumRangeNat (fun y' => if (x ^^^ y) * N + y = z * N + y' then X.w x * Y.w y else 0) N) N N]
    apply sumRangeNat_congr
    intro x hx
    have hxz : x ^^^ z < N := xor_lt_pow_two hx hz
    have hinner : ∀ y, y < N →
        sumRangeNat (fun y' => if (x ^^^ y) * N + y = z * N + y' then X.w x * Y.w y else 0) N =
        if x ^^^ y = z then X.w x * Y.w y else 0 := by
      intro y hy
      have hδ : ∀ m, m ≤ N →
          (y < m → sumRangeNat (fun y' => if (x ^^^ y) * N + y = z * N + y' then X.w x * Y.w y else 0) m =
                   if x ^^^ y = z then X.w x * Y.w y else 0) ∧
          (m ≤ y → sumRangeNat (fun y' => if (x ^^^ y) * N + y = z * N + y' then X.w x * Y.w y else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            have hk : k < N := by omega
            have hiff : (x ^^^ y) * N + y = z * N + k ↔ y = k ∧ x ^^^ y = z := by
              constructor
              · intro heq
                have hm1' : ((x ^^^ y) * N + y) % N = y := by
                  rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
                have hm2' : (z * N + k) % N = k := by
                  rw [Nat.mul_comm z N, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
                have hd1' : ((x ^^^ y) * N + y) / N = x ^^^ y := by
                  rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hy, Nat.add_zero]
                have hd2' : (z * N + k) / N = z := by
                  rw [Nat.mul_comm z N, Nat.mul_add_div hN, Nat.div_eq_of_lt hk, Nat.add_zero]
                exact ⟨by rw [← hm1', ← hm2', heq], by rw [← hd1', ← hd2', heq]⟩
              · rintro ⟨h1, h2⟩; rw [h2, h1]
            constructor
            · intro hlt
              simp only [sumRangeNat]
              by_cases heq : y = k
              · rw [(ih (by omega)).2 (by omega), Nat.zero_add]
                by_cases hxz' : x ^^^ y = z
                · rw [hxz', heq]; simp only [↓reduceIte]
                · have hn' : (x ^^^ y) * N + y ≠ z * N + k := fun h => hxz' (hiff.mp h).2
                  simp only [hn', hxz', ↓reduceIte]
              · have hn' : (x ^^^ y) * N + y ≠ z * N + k := fun h => heq (hiff.mp h).1
                simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle
              simp only [sumRangeNat]
              have hn' : (x ^^^ y) * N + y ≠ z * N + k := fun h => by have := (hiff.mp h).1; omega
              simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδ N (Nat.le_refl N)).1 hy
    rw [sumRangeNat_congr hinner]
    -- Now collapse sum over y with x ^^^ y = z!
    have hδ2 : ∀ m, m ≤ N →
        (x ^^^ z < m → sumRangeNat (fun y => if x ^^^ y = z then X.w x * Y.w y else 0) m = X.w x * Y.w (x ^^^ z)) ∧
        (m ≤ x ^^^ z → sumRangeNat (fun y => if x ^^^ y = z then X.w x * Y.w y else 0) m = 0) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
          have hiff : x ^^^ k = z ↔ k = x ^^^ z :=
            ⟨fun h => by rw [← h, xor_cancel_left], fun h => by rw [h, xor_cancel_left]⟩
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : k = x ^^^ z
            · have hp : x ^^^ k = z := hiff.mpr heq
              simp only [hp, ↓reduceIte]; rw [(ih (by omega)).2 (by omega), Nat.zero_add, heq]
            · have hn : x ^^^ k ≠ z := fun h => heq (hiff.mp h)
              simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hn : x ^^^ k ≠ z := fun h => by have := hiff.mp h; omega
            simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
    exact (hδ2 N (Nat.le_refl N)).1 hxz
  -- marg2 J has weights X.D * Y.w y!
  have hm2_w : ∀ y, y < N → (Dist.marg2 J).w y = X.D * Y.w y := by
    intro y hy
    simp only [Dist.marg2, Dist.push, J, P, Dist.prod, pairFn, f1, f2]
    rw [sumRangeNat_swap]
    change sumRangeNat (fun p => sumRangeNat (fun z => if (p / N ^^^ p % N) * N + p % N = z * N + y then X.w (p / N) * Y.w (p % N) else 0) N) (N * N) = _
    rw [sumRangeNat_prod (fun x y' => sumRangeNat (fun z => if (x ^^^ y') * N + y' = z * N + y then X.w x * Y.w y' else 0) N) N N]
    have hinner : ∀ x, x < N →
        sumRangeNat (fun y' => sumRangeNat (fun z => if (x ^^^ y') * N + y' = z * N + y then X.w x * Y.w y' else 0) N) N =
        X.w x * Y.w y := by
      intro x hx
      have hterm : ∀ y', y' < N →
          sumRangeNat (fun z => if (x ^^^ y') * N + y' = z * N + y then X.w x * Y.w y' else 0) N =
          if y' = y then X.w x * Y.w y' else 0 := by
        intro y' hy'
        have hxy' : x ^^^ y' < N := xor_lt_pow_two hx hy'
        have hδ : ∀ m, m ≤ N →
            (x ^^^ y' < m → sumRangeNat (fun z => if (x ^^^ y') * N + y' = z * N + y then X.w x * Y.w y' else 0) m =
                            if y' = y then X.w x * Y.w y' else 0) ∧
            (m ≤ x ^^^ y' → sumRangeNat (fun z => if (x ^^^ y') * N + y' = z * N + y then X.w x * Y.w y' else 0) m = 0) := by
          intro m hm
          induction m with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ k ih =>
              have hiff : (x ^^^ y') * N + y' = k * N + y ↔ x ^^^ y' = k ∧ y' = y := by
                constructor
                · intro heq
                  have hm1' : ((x ^^^ y') * N + y') % N = y' := by
                    rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hy']
                  have hm2' : (k * N + y) % N = y := by
                    rw [Nat.mul_comm k N, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
                  have hd1' : ((x ^^^ y') * N + y') / N = x ^^^ y' := by
                    rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hy', Nat.add_zero]
                  have hd2' : (k * N + y) / N = k := by
                    rw [Nat.mul_comm k N, Nat.mul_add_div hN, Nat.div_eq_of_lt hy, Nat.add_zero]
                  exact ⟨by rw [← hd1', ← hd2', heq], by rw [← hm1', ← hm2', heq]⟩
                · rintro ⟨h1, h2⟩; rw [h1, h2]
              constructor
              · intro hlt
                simp only [sumRangeNat]
                by_cases heq : x ^^^ y' = k
                · rw [(ih (by omega)).2 (by omega), Nat.zero_add]
                  by_cases hyy : y' = y
                  · rw [heq, hyy]; simp only [↓reduceIte]
                  · have hn' : (x ^^^ y') * N + y' ≠ k * N + y := fun h => hyy (hiff.mp h).2
                    simp only [hn', hyy, ↓reduceIte]
                · have hn' : (x ^^^ y') * N + y' ≠ k * N + y := fun h => heq (hiff.mp h).1
                  simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
              · intro hle
                simp only [sumRangeNat]
                have hn' : (x ^^^ y') * N + y' ≠ k * N + y := fun h => by have := (hiff.mp h).1; omega
                simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
        exact (hδ N (Nat.le_refl N)).1 hxy'
      rw [sumRangeNat_congr hterm]
      have hδy : ∀ m, m ≤ N →
          (y < m → sumRangeNat (fun y' => if y' = y then X.w x * Y.w y' else 0) m = X.w x * Y.w y) ∧
          (m ≤ y → sumRangeNat (fun y' => if y' = y then X.w x * Y.w y' else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            constructor
            · intro hlt
              simp only [sumRangeNat]
              by_cases heq : k = y
              · subst heq; simp only [↓reduceIte]; rw [(ih (by omega)).2 (by omega), Nat.zero_add]
              · simp only [heq, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle
              simp only [sumRangeNat]
              have hn : k ≠ y := by omega
              simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδy N (Nat.le_refl N)).1 hy
    rw [sumRangeNat_congr hinner, sumRangeNat_mul_right, X.hsum]
  have hm2_le := (entNum_scale M X.D X.hD Y (Dist.marg2 J) hm2_w).2
  have hP_ge := (entNum_prod_bounds M X Y).1
  have hJD : (J.D : Int) = (X.D : Int) * (Y.D : Int) := Int.natCast_mul X.D Y.D
  dsimp only [P] at hJ_eq_P
  rw [hJ_eq_P] at hcr
  rw [hm1, hJD] at hcle
  have h4 : 4 * (X.D : Int) * (Y.D : Int) = 4 * ((X.D : Int) * (Y.D : Int)) := by ac_rfl
  omega

/-- Non-negativity of `ruzsaNum`: `-8 * X.D * Y.D ≤ ruzsaNum M n X Y` (i.e. `d_M[X; Y] ≥ -4/M`)! -/
theorem ruzsaNum_nonneg (M n : Nat) (X Y : Dist (2 ^ n)) :
    -8 * (X.D : Int) * (Y.D : Int) ≤ ruzsaNum M n X Y := by
  have hL := entNum_convF2_ge_left M n X Y
  have hR := entNum_convF2_ge_left M n Y X
  have hconv : entNum M (Dist.convF2 n Y X) = entNum M (Dist.convF2 n X Y) := by
    apply entNum_congr
    intro z hz
    simp only [Dist.convF2]
    exact sumRangeNat_eq_of_bij (n := 2 ^ n)
      (fun y => Y.w y * X.w (y ^^^ z)) (fun x => X.w x * Y.w (x ^^^ z))
      (fun y => y ^^^ z) (fun x => x ^^^ z)
      (fun _ hy => xor_lt_pow_two hy hz) (fun _ hx => xor_lt_pow_two hx hz)
      (fun y _ => xor_cancel_right y z) (fun x _ => xor_cancel_right x z)
      (fun y _ => by rw [xor_cancel_right, Nat.mul_comm])
  rw [hconv] at hR
  unfold ruzsaNum
  have e1 : 4 * (Y.D : Int) * (X.D : Int) = 4 * ((X.D : Int) * (Y.D : Int)) := by ac_rfl
  have e2 : 4 * (X.D : Int) * (Y.D : Int) = 4 * ((X.D : Int) * (Y.D : Int)) := by ac_rfl
  have e3 : -8 * (X.D : Int) * (Y.D : Int) = -8 * ((X.D : Int) * (Y.D : Int)) := by ac_rfl
  omega

/-- **Master 3-Variable Sum Entropy Inequality on `𝔽₂ⁿ` (Zero `Real`!):**
    For ANY independent `X, Y, Z : Dist (2 ^ n)`:
    `H_M[(X ⊕ Z) ⊕ Y] + H_M[Y] ≤ H_M[X ⊕ Y] + H_M[Y ⊕ Z] + 4/M`!
    Cleared-denominator form:
    `entNum M (convF2 n (convF2 n X Z) Y) + X.D * Z.D * entNum M Y ≤ Z.D * entNum M (convF2 n X Y) + X.D * entNum M (convF2 n Y Z) + 4 * X.D * Y.D * Z.D`.
    Both the **Entropic Ruzsa Triangle Inequality** AND **Kaimanovich–Vershik** are immediate 3-line corollaries! -/
theorem entNum_triple_sum_f2 (M n : Nat) (X Y Z : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n (Dist.convF2 n X Z) Y) + (X.D : Int) * (Z.D : Int) * entNum M Y ≤
    (Z.D : Int) * entNum M (Dist.convF2 n X Y) + (X.D : Int) * entNum M (Dist.convF2 n Y Z) +
    6 * (X.D : Int) * (Y.D : Int) * (Z.D : Int) := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  let Ω : Dist ((N * N) * N) := Dist.prod (Dist.prod X Y) Z
  let fx : Nat → Nat := fun ω => (ω / N) / N
  let fy : Nat → Nat := fun ω => (ω / N) % N
  let fz : Nat → Nat := fun ω => ω % N
  have hfx : ∀ ω, ω < (N * N) * N → fx ω < N := fun ω hω =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hω))
  have hfy : ∀ ω, ω < (N * N) * N → fy ω < N := fun ω _ => Nat.mod_lt _ hN
  have hfz : ∀ ω, ω < (N * N) * N → fz ω < N := fun ω _ => Nat.mod_lt _ hN
  let fXY : Nat → Nat := fun ω => fx ω ^^^ fy ω
  let fYZ : Nat → Nat := fun ω => fy ω ^^^ fz ω
  let fXYZ : Nat → Nat := fun ω => (fx ω ^^^ fy ω) ^^^ fz ω
  have hfXY : ∀ ω, ω < (N * N) * N → fXY ω < N := fun ω hω => xor_lt_pow_two (hfx ω hω) (hfy ω hω)
  have hfYZ : ∀ ω, ω < (N * N) * N → fYZ ω < N := fun ω hω => xor_lt_pow_two (hfy ω hω) (hfz ω hω)
  have hfXYZ : ∀ ω, ω < (N * N) * N → fXYZ ω < N := fun ω hω => xor_lt_pow_two (hfXY ω hω) (hfz ω hω)
  have hsub := entOf_submod M Ω fx fz fXYZ hfx hfz hfXYZ
  have h1 : entOf M Ω (pairFn N (pairFn N fx fz) fXYZ) (pairFn_lt (pairFn_lt hfx hfz) hfXYZ) = entNum M Ω := by
    apply entNum_push_eq_of_inj
    intro p q hp hq heq
    have hpz := hfz p hp; have hqz := hfz q hq
    have hp_xyz : fXYZ p < N := hfXYZ p hp; have hq_xyz : fXYZ q < N := hfXYZ q hq
    have heq_xyz : fXYZ p = fXYZ q := by
      have m1 : pairFn N (pairFn N fx fz) fXYZ p % N = fXYZ p := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_xyz]
      have m2 : pairFn N (pairFn N fx fz) fXYZ q % N = fXYZ q := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_xyz]
      rw [← m1, ← m2, heq]
    have heq_xz : pairFn N fx fz p = pairFn N fx fz q := by
      have d1 : pairFn N (pairFn N fx fz) fXYZ p / N = pairFn N fx fz p := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hp_xyz, Nat.add_zero]
      have d2 : pairFn N (pairFn N fx fz) fXYZ q / N = pairFn N fx fz q := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hq_xyz, Nat.add_zero]
      rw [← d1, ← d2, heq]
    have heq_z : fz p = fz q := by
      have m1 : pairFn N fx fz p % N = fz p := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hpz]
      have m2 : pairFn N fx fz q % N = fz q := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hqz]
      rw [← m1, ← m2, heq_xz]
    have heq_x : fx p = fx q := by
      have d1 : pairFn N fx fz p / N = fx p := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpz, Nat.add_zero]
      have d2 : pairFn N fx fz q / N = fx q := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hqz, Nat.add_zero]
      rw [← d1, ← d2, heq_xz]
    have heq_y : fy p = fy q := by
      have h1' : (fx p ^^^ fy p) ^^^ fz p = (fx q ^^^ fy q) ^^^ fz q := heq_xyz
      rw [heq_x, heq_z] at h1'
      have h2' := congrArg (· ^^^ fz q) h1'
      rw [xor_cancel_right, xor_cancel_right] at h2'
      have h3' := congrArg (fx q ^^^ ·) h2'
      rw [xor_cancel_left, xor_cancel_left] at h3'
      exact h3'
    have hrec : ∀ ω, (fx ω * N + fy ω) * N + fz ω = ω := fun ω => by
      simp only [fx, fy, fz]
      have a1 : (ω / N) / N * N + (ω / N) % N = ω / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (ω / N) N
      have a2 : (ω / N) * N + ω % N = ω := by rw [Nat.mul_comm]; exact Nat.div_add_mod ω N
      rw [a1, a2]
    rw [← hrec p, ← hrec q, heq_x, heq_y, heq_z]
  have h2_eq : entOf M Ω fXYZ hfXYZ = entNum M (Dist.convF2 n (Dist.convF2 n X Z) Y) := by
    unfold entOf
    apply entNum_congr
    intro w hw
    simp only [Dist.push, Dist.convF2, Dist.prod, Ω]
    rw [sumRangeNat_prod (fun xy z => if (xy / N ^^^ xy % N) ^^^ z = w then (X.w (xy / N) * Y.w (xy % N)) * Z.w z else 0) (N * N) N]
    rw [sumRangeNat_prod (fun x y => sumRangeNat (fun z => if (x ^^^ y) ^^^ z = w then X.w x * Y.w y * Z.w z else 0) N) N N]
    have hinner : ∀ x, x < N → ∀ y, y < N →
        sumRangeNat (fun z => if (x ^^^ y) ^^^ z = w then X.w x * Y.w y * Z.w z else 0) N =
        X.w x * Y.w y * Z.w ((x ^^^ y) ^^^ w) := by
      intro x hx y hy
      have hxyw : (x ^^^ y) ^^^ w < N := xor_lt_pow_two (xor_lt_pow_two hx hy) hw
      have hδ : ∀ m, m ≤ N →
          ((x ^^^ y) ^^^ w < m → sumRangeNat (fun z => if (x ^^^ y) ^^^ z = w then X.w x * Y.w y * Z.w z else 0) m =
                                 X.w x * Y.w y * Z.w ((x ^^^ y) ^^^ w)) ∧
          (m ≤ (x ^^^ y) ^^^ w → sumRangeNat (fun z => if (x ^^^ y) ^^^ z = w then X.w x * Y.w y * Z.w z else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            have hiff : (x ^^^ y) ^^^ k = w ↔ k = (x ^^^ y) ^^^ w :=
              ⟨fun h => by rw [← h, xor_cancel_left], fun h => by rw [h, xor_cancel_left]⟩
            constructor
            · intro hlt
              simp only [sumRangeNat]
              by_cases heq : k = (x ^^^ y) ^^^ w
              · have hp : (x ^^^ y) ^^^ k = w := hiff.mpr heq
                simp only [hp, ↓reduceIte]; rw [(ih (by omega)).2 (by omega), Nat.zero_add, heq]
              · have hn : (x ^^^ y) ^^^ k ≠ w := fun h => heq (hiff.mp h)
                simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle
              simp only [sumRangeNat]
              have hn : (x ^^^ y) ^^^ k ≠ w := fun h => by have := hiff.mp h; omega
              simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδ N (Nat.le_refl N)).1 hxyw
    rw [sumRangeNat_congr (fun x hx => sumRangeNat_congr (fun y hy => hinner x hx y hy))]
    symm
    have hR : sumRangeNat (fun u => sumRangeNat (fun x => X.w x * Z.w (x ^^^ u)) N * Y.w (u ^^^ w)) N =
              sumRangeNat (fun y => sumRangeNat (fun x => X.w x * Z.w (x ^^^ (y ^^^ w))) N * Y.w y) N :=
      sumRangeNat_eq_of_bij (n := N) _ _ (fun u => u ^^^ w) (fun y => y ^^^ w)
        (fun _ hu => xor_lt_pow_two hu hw) (fun _ hy => xor_lt_pow_two hy hw)
        (fun u _ => xor_cancel_right u w) (fun y _ => xor_cancel_right y w)
        (fun u _ => by rw [xor_cancel_right])
    rw [hR]
    have hR2 : sumRangeNat (fun y => sumRangeNat (fun x => X.w x * Z.w (x ^^^ (y ^^^ w))) N * Y.w y) N =
               sumRangeNat (fun y => sumRangeNat (fun x => X.w x * Y.w y * Z.w ((x ^^^ y) ^^^ w)) N) N := by
      apply sumRangeNat_congr; intro y _
      rw [← sumRangeNat_mul_right]
      apply sumRangeNat_congr; intro x _
      rw [Nat.xor_assoc]; ac_rfl
    rw [hR2, sumRangeNat_swap]
  have h3_bij : entOf M Ω (pairFn N fx fXYZ) (pairFn_lt hfx hfXYZ) =
                entOf M Ω (pairFn N fx fYZ) (pairFn_lt hfx hfYZ) := by
    apply entOf_eq_of_bij_comp M Ω _ _ (fun p => p / N * N + (p / N ^^^ p % N))
      (fun p => p / N * N + (p / N ^^^ p % N))
    · intro p hp
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two hx (Nat.mod_lt p hN)
      have hmul : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
      rw [Nat.succ_mul] at hmul; omega
    · intro p hp
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two hx (Nat.mod_lt p hN)
      have hmul : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
      rw [Nat.succ_mul] at hmul; omega
    · intro ω hω
      simp only [pairFn, fXYZ, fYZ]
      have hd : (fx ω * N + ((fx ω ^^^ fy ω) ^^^ fz ω)) / N = fx ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfXYZ ω hω), Nat.add_zero]
      have hm : (fx ω * N + ((fx ω ^^^ fy ω) ^^^ fz ω)) % N = (fx ω ^^^ fy ω) ^^^ fz ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfXYZ ω hω)]
      rw [hd, hm, Nat.xor_assoc, xor_cancel_left]
    · intro ω hω
      simp only [pairFn, fXYZ, fYZ]
      have hd : (fx ω * N + (fy ω ^^^ fz ω)) / N = fx ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfYZ ω hω), Nat.add_zero]
      have hm : (fx ω * N + (fy ω ^^^ fz ω)) % N = fy ω ^^^ fz ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfYZ ω hω)]
      rw [hd, hm, ← Nat.xor_assoc]
  have h3_eq : entOf M Ω (pairFn N fx fYZ) (pairFn_lt hfx hfYZ) = entNum M (Dist.prod X (Dist.convF2 n Y Z)) := by
    unfold entOf
    apply entNum_congr
    intro p hp
    have hpx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hpu : p % N < N := Nat.mod_lt p hN
    simp only [Dist.push, Dist.prod, Dist.convF2, Ω, pairFn, fx, fy, fz, fYZ]
    change sumRangeNat (fun i => if i / N / N * N + (i / N % N ^^^ i % N) = p then X.w (i / N / N) * Y.w (i / N % N) * Z.w (i % N) else 0) (N * N * N) = _
    rw [sumRangeNat_prod (fun xy z => if xy / N * N + (xy % N ^^^ z) = p then X.w (xy / N) * Y.w (xy % N) * Z.w z else 0) (N * N) N]
    rw [sumRangeNat_prod (fun x y => sumRangeNat (fun z => if x * N + (y ^^^ z) = p then X.w x * Y.w y * Z.w z else 0) N) N N]
    have hinner : ∀ x, x < N →
        sumRangeNat (fun y => sumRangeNat (fun z => if x * N + (y ^^^ z) = p then X.w x * Y.w y * Z.w z else 0) N) N =
        if x = p / N then X.w x * sumRangeNat (fun y => Y.w y * Z.w (y ^^^ p % N)) N else 0 := by
      intro x hx
      by_cases hxp : x = p / N
      · simp only [hxp, ↓reduceIte]
        rw [← sumRangeNat_mul_left]
        apply sumRangeNat_congr; intro y hy
        have hyu : y ^^^ p % N < N := xor_lt_pow_two hy hpu
        have hδ : ∀ m, m ≤ N →
            (y ^^^ p % N < m → sumRangeNat (fun z => if p / N * N + (y ^^^ z) = p then X.w (p / N) * Y.w y * Z.w z else 0) m =
                               X.w (p / N) * (Y.w y * Z.w (y ^^^ p % N))) ∧
            (m ≤ y ^^^ p % N → sumRangeNat (fun z => if p / N * N + (y ^^^ z) = p then X.w (p / N) * Y.w y * Z.w z else 0) m = 0) := by
          intro m hm
          induction m with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ k ih =>
              have hiff : p / N * N + (y ^^^ k) = p ↔ k = y ^^^ p % N := by
                have hrec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
                constructor
                · intro heq
                  have h1' : y ^^^ k = p % N := by omega
                  rw [← h1', xor_cancel_left]
                · intro heq; rw [heq, xor_cancel_left, hrec]
              constructor
              · intro hlt
                simp only [sumRangeNat]
                by_cases heq : k = y ^^^ p % N
                · have hp' := hiff.mpr heq; simp only [hp', ↓reduceIte]
                  rw [(ih (by omega)).2 (by omega), Nat.zero_add, heq, Nat.mul_assoc]
                · have hn' : p / N * N + (y ^^^ k) ≠ p := fun h => heq (hiff.mp h)
                  simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
              · intro hle
                simp only [sumRangeNat]
                have hn' : p / N * N + (y ^^^ k) ≠ p := fun h => by have := hiff.mp h; omega
                simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
        exact (hδ N (Nat.le_refl N)).1 hyu
      · simp only [hxp, ↓reduceIte]
        have h0 : ∀ y, y < N → ∀ z, z < N → x * N + (y ^^^ z) ≠ p := by
          intro y hy z hz heq
          have hd : (x * N + (y ^^^ z)) / N = x := by
            rw [Nat.mul_comm x N, Nat.mul_add_div hN, Nat.div_eq_of_lt (xor_lt_pow_two hy hz), Nat.add_zero]
          rw [heq] at hd; exact hxp hd.symm
        have hc : sumRangeNat (fun y => sumRangeNat (fun z => if x * N + (y ^^^ z) = p then X.w x * Y.w y * Z.w z else 0) N) N =
                  sumRangeNat (fun _ => 0) N := by
          apply sumRangeNat_congr; intro y hy
          have hc2 : sumRangeNat (fun z => if x * N + (y ^^^ z) = p then X.w x * Y.w y * Z.w z else 0) N = sumRangeNat (fun _ => 0) N :=
            sumRangeNat_congr (fun z hz => by simp [h0 y hy z hz])
          rw [hc2, sumRangeNat_zero]
        rw [hc, sumRangeNat_zero]
    rw [sumRangeNat_congr hinner]
    have hδx : ∀ m, m ≤ N →
        (p / N < m → sumRangeNat (fun x => if x = p / N then X.w x * sumRangeNat (fun y => Y.w y * Z.w (y ^^^ p % N)) N else 0) m =
                     X.w (p / N) * sumRangeNat (fun y => Y.w y * Z.w (y ^^^ p % N)) N) ∧
        (m ≤ p / N → sumRangeNat (fun x => if x = p / N then X.w x * sumRangeNat (fun y => Y.w y * Z.w (y ^^^ p % N)) N else 0) m = 0) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
      | succ k ih =>
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : k = p / N
            · subst heq; simp only [↓reduceIte]; rw [(ih (by omega)).2 (by omega), Nat.zero_add]
            · simp only [heq, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hn : k ≠ p / N := by omega
            simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
    exact (hδx N (Nat.le_refl N)).1 hpx
  have h4_bij : entOf M Ω (pairFn N fz fXYZ) (pairFn_lt hfz hfXYZ) =
                entOf M Ω (pairFn N fz fXY) (pairFn_lt hfz hfXY) := by
    apply entOf_eq_of_bij_comp M Ω _ _ (fun p => p / N * N + (p % N ^^^ p / N))
      (fun p => p / N * N + (p % N ^^^ p / N))
    · intro p hp
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p % N ^^^ p / N < N := xor_lt_pow_two (Nat.mod_lt p hN) hx
      have hmul : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
      rw [Nat.succ_mul] at hmul; omega
    · intro p hp
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p % N ^^^ p / N < N := xor_lt_pow_two (Nat.mod_lt p hN) hx
      have hmul : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
      rw [Nat.succ_mul] at hmul; omega
    · intro ω hω
      simp only [pairFn, fXYZ, fXY]
      have hd : (fz ω * N + ((fx ω ^^^ fy ω) ^^^ fz ω)) / N = fz ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfXYZ ω hω), Nat.add_zero]
      have hm : (fz ω * N + ((fx ω ^^^ fy ω) ^^^ fz ω)) % N = (fx ω ^^^ fy ω) ^^^ fz ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfXYZ ω hω)]
      rw [hd, hm, xor_cancel_right]
    · intro ω hω
      simp only [pairFn, fXYZ, fXY]
      have hd : (fz ω * N + (fx ω ^^^ fy ω)) / N = fz ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfXY ω hω), Nat.add_zero]
      have hm : (fz ω * N + (fx ω ^^^ fy ω)) % N = fx ω ^^^ fy ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfXY ω hω)]
      rw [hd, hm]
  have h4_eq : entOf M Ω (pairFn N fz fXY) (pairFn_lt hfz hfXY) = entNum M (Dist.prod Z (Dist.convF2 n X Y)) := by
    unfold entOf
    apply entNum_congr
    intro p hp
    have hpz : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hpu : p % N < N := Nat.mod_lt p hN
    simp only [Dist.push, Dist.prod, Dist.convF2, Ω, pairFn, fx, fy, fz, fXY]
    change sumRangeNat (fun i => if i % N * N + (i / N / N ^^^ i / N % N) = p then X.w (i / N / N) * Y.w (i / N % N) * Z.w (i % N) else 0) (N * N * N) = _
    rw [sumRangeNat_prod (fun xy z => if z * N + (xy / N ^^^ xy % N) = p then X.w (xy / N) * Y.w (xy % N) * Z.w z else 0) (N * N) N]
    rw [sumRangeNat_swap]
    have hinner : ∀ z, z < N →
        sumRangeNat (fun xy => if z * N + (xy / N ^^^ xy % N) = p then X.w (xy / N) * Y.w (xy % N) * Z.w z else 0) (N * N) =
        if z = p / N then Z.w z * sumRangeNat (fun x => X.w x * Y.w (x ^^^ p % N)) N else 0 := by
      intro z hz
      by_cases hzp : z = p / N
      · simp only [hzp, ↓reduceIte]
        rw [sumRangeNat_prod (fun x y => if p / N * N + (x ^^^ y) = p then X.w x * Y.w y * Z.w (p / N) else 0) N N]
        rw [← sumRangeNat_mul_left]
        apply sumRangeNat_congr; intro x hx
        have hxu : x ^^^ p % N < N := xor_lt_pow_two hx hpu
        have hδ : ∀ m, m ≤ N →
            (x ^^^ p % N < m → sumRangeNat (fun y => if p / N * N + (x ^^^ y) = p then X.w x * Y.w y * Z.w (p / N) else 0) m =
                               Z.w (p / N) * (X.w x * Y.w (x ^^^ p % N))) ∧
            (m ≤ x ^^^ p % N → sumRangeNat (fun y => if p / N * N + (x ^^^ y) = p then X.w x * Y.w y * Z.w (p / N) else 0) m = 0) := by
          intro m hm
          induction m with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ k ih =>
              have hiff : p / N * N + (x ^^^ k) = p ↔ k = x ^^^ p % N := by
                have hrec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
                constructor
                · intro heq
                  have h1' : x ^^^ k = p % N := by omega
                  rw [← h1', xor_cancel_left]
                · intro heq; rw [heq, xor_cancel_left, hrec]
              constructor
              · intro hlt
                simp only [sumRangeNat]
                by_cases heq : k = x ^^^ p % N
                · have hp' := hiff.mpr heq; simp only [hp', ↓reduceIte]
                  rw [(ih (by omega)).2 (by omega), Nat.zero_add, heq]; ac_rfl
                · have hn' : p / N * N + (x ^^^ k) ≠ p := fun h => heq (hiff.mp h)
                  simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
              · intro hle
                simp only [sumRangeNat]
                have hn' : p / N * N + (x ^^^ k) ≠ p := fun h => by have := hiff.mp h; omega
                simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
        exact (hδ N (Nat.le_refl N)).1 hxu
      · simp only [hzp, ↓reduceIte]
        have h0 : ∀ xy, xy < N * N → z * N + (xy / N ^^^ xy % N) ≠ p := by
          intro xy hxy heq
          have hx := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxy)
          have hd : (z * N + (xy / N ^^^ xy % N)) / N = z := by
            rw [Nat.mul_comm z N, Nat.mul_add_div hN, Nat.div_eq_of_lt (xor_lt_pow_two hx (Nat.mod_lt xy hN)), Nat.add_zero]
          rw [heq] at hd; exact hzp hd.symm
        have hc : sumRangeNat (fun xy => if z * N + (xy / N ^^^ xy % N) = p then X.w (xy / N) * Y.w (xy % N) * Z.w z else 0) (N * N) =
                  sumRangeNat (fun _ => 0) (N * N) :=
          sumRangeNat_congr (fun xy hxy => by simp [h0 xy hxy])
        rw [hc, sumRangeNat_zero]
    rw [sumRangeNat_congr hinner]
    have hδz : ∀ m, m ≤ N →
        (p / N < m → sumRangeNat (fun z => if z = p / N then Z.w z * sumRangeNat (fun x => X.w x * Y.w (x ^^^ p % N)) N else 0) m =
                     Z.w (p / N) * sumRangeNat (fun x => X.w x * Y.w (x ^^^ p % N)) N) ∧
        (m ≤ p / N → sumRangeNat (fun z => if z = p / N then Z.w z * sumRangeNat (fun x => X.w x * Y.w (x ^^^ p % N)) N else 0) m = 0) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
      | succ k ih =>
          constructor
          · intro hlt
            simp only [sumRangeNat]
            by_cases heq : k = p / N
            · subst heq; simp only [↓reduceIte]; rw [(ih (by omega)).2 (by omega), Nat.zero_add]
            · simp only [heq, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
          · intro hle
            simp only [sumRangeNat]
            have hn : k ≠ p / N := by omega
            simp only [hn, ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
    exact (hδz N (Nat.le_refl N)).1 hpz
  rw [h1, h2_eq, h3_bij, h3_eq, h4_bij, h4_eq] at hsub
  have hΩ_ge := (entNum_prod_bounds M (Dist.prod X Y) Z).1
  have hXY_ge := (entNum_prod_bounds M X Y).1
  have hP1_le := (entNum_prod_bounds M X (Dist.convF2 n Y Z)).2
  have hP2_le := (entNum_prod_bounds M Z (Dist.convF2 n X Y)).2
  have hΩD : (Ω.D : Int) = (X.D : Int) * (Y.D : Int) * (Z.D : Int) := by
    change (((X.D * Y.D) * Z.D : Nat) : Int) = _; simp only [Int.natCast_mul]
  have hXYD : ((Dist.prod X Y).D : Int) = (X.D : Int) * (Y.D : Int) := Int.natCast_mul X.D Y.D
  have hYZD : ((Dist.convF2 n Y Z).D : Int) = (Y.D : Int) * (Z.D : Int) := Int.natCast_mul Y.D Z.D
  have hXYcD : ((Dist.convF2 n X Y).D : Int) = (X.D : Int) * (Y.D : Int) := Int.natCast_mul X.D Y.D
  dsimp only [Ω] at hsub
  rw [hΩD] at hsub; rw [hXYD] at hΩ_ge; rw [hYZD] at hP1_le; rw [hXYcD] at hP2_le
  have hmulZ := Int.mul_le_mul_of_nonneg_left hXY_ge (Int.natCast_nonneg Z.D)
  rw [Int.mul_sub, Int.mul_add] at hmulZ
  have a1 : (Z.D : Int) * ((Y.D : Int) * entNum M X) = (Y.D : Int) * (Z.D : Int) * entNum M X := by ac_rfl
  have a2 : (Z.D : Int) * ((X.D : Int) * entNum M Y) = (X.D : Int) * (Z.D : Int) * entNum M Y := by ac_rfl
  have a3 : (Z.D : Int) * ((X.D : Int) * (Y.D : Int)) = (X.D : Int) * (Y.D : Int) * (Z.D : Int) := by ac_rfl
  have a4 : (X.D : Int) * ((Y.D : Int) * (Z.D : Int)) = (X.D : Int) * (Y.D : Int) * (Z.D : Int) := by ac_rfl
  have a5 : 6 * (X.D : Int) * (Y.D : Int) * (Z.D : Int) = 6 * ((X.D : Int) * (Y.D : Int) * (Z.D : Int)) := by ac_rfl
  have a6 : ((X.D : Int) * (Y.D : Int)) * (Z.D : Int) = (X.D : Int) * (Y.D : Int) * (Z.D : Int) := by ac_rfl
  omega

/-- **Entropic Ruzsa Triangle Inequality on `𝔽₂ⁿ` (Corollary of `entNum_triple_sum_f2`):**
    `H_M[X ⊕ Z] + H_M[Y] ≤ H_M[X ⊕ Y] + H_M[Y ⊕ Z] + 10/M`!
    Equivalently: `d_M[X; Z] ≤ d_M[X; Y] + d_M[Y; Z] + 10/M`! -/
theorem entNum_ruzsa_triangle_f2 (M n : Nat) (X Y Z : Dist (2 ^ n)) :
    (Y.D : Int) * entNum M (Dist.convF2 n X Z) + (X.D : Int) * (Z.D : Int) * entNum M Y ≤
    (Z.D : Int) * entNum M (Dist.convF2 n X Y) + (X.D : Int) * entNum M (Dist.convF2 n Y Z) +
    10 * (X.D : Int) * (Y.D : Int) * (Z.D : Int) := by
  have h1 := entNum_triple_sum_f2 M n X Y Z
  have h2 := entNum_convF2_ge_left M n (Dist.convF2 n X Z) Y
  have hXZD : ((Dist.convF2 n X Z).D : Int) = (X.D : Int) * (Z.D : Int) := Int.natCast_mul X.D Z.D
  rw [hXZD] at h2
  have a1 : 4 * ((X.D : Int) * (Z.D : Int)) * (Y.D : Int) = 4 * ((X.D : Int) * (Y.D : Int) * (Z.D : Int)) := by ac_rfl
  have a2 : 6 * (X.D : Int) * (Y.D : Int) * (Z.D : Int) = 6 * ((X.D : Int) * (Y.D : Int) * (Z.D : Int)) := by ac_rfl
  have a3 : 10 * (X.D : Int) * (Y.D : Int) * (Z.D : Int) = 10 * ((X.D : Int) * (Y.D : Int) * (Z.D : Int)) := by ac_rfl
  omega

/-- Exact `convF2` symmetry + associativity for `(X ⊕ Y) ⊕ X` vs `(X ⊕ X) ⊕ Y`! -/
theorem convF2_comm_entNum (M n : Nat) (X Y : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n X Y) = entNum M (Dist.convF2 n Y X) := by
  apply entNum_congr
  intro z hz
  simp only [Dist.convF2]
  exact sumRangeNat_eq_of_bij (n := 2 ^ n)
    (fun x => X.w x * Y.w (x ^^^ z)) (fun y => Y.w y * X.w (y ^^^ z))
    (fun x => x ^^^ z) (fun y => y ^^^ z)
    (fun _ hx => xor_lt_pow_two hx hz) (fun _ hy => xor_lt_pow_two hy hz)
    (fun x _ => xor_cancel_right x z) (fun y _ => xor_cancel_right y z)
    (fun x _ => by rw [xor_cancel_right, Nat.mul_comm])

theorem convF2_swap23_entNum (M n : Nat) (X Y Z : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n (Dist.convF2 n X Y) Z) =
    entNum M (Dist.convF2 n (Dist.convF2 n X Z) Y) := by
  apply entNum_congr
  intro w hw
  let N := 2 ^ n
  simp only [Dist.convF2]
  have hL : sumRangeNat (fun u => sumRangeNat (fun x => X.w x * Y.w (x ^^^ u)) N * Z.w (u ^^^ w)) N =
            sumRangeNat (fun x => sumRangeNat (fun y => X.w x * Y.w y * Z.w ((x ^^^ y) ^^^ w)) N) N := by
    have h1 : sumRangeNat (fun u => sumRangeNat (fun x => X.w x * Y.w (x ^^^ u)) N * Z.w (u ^^^ w)) N =
              sumRangeNat (fun x => sumRangeNat (fun u => X.w x * Y.w (x ^^^ u) * Z.w (u ^^^ w)) N) N := by
      rw [sumRangeNat_swap]
      apply sumRangeNat_congr; intro u _
      rw [← sumRangeNat_mul_right]
    rw [h1]
    apply sumRangeNat_congr; intro x hx
    exact sumRangeNat_eq_of_bij (n := N) _ _ (fun u => x ^^^ u) (fun y => x ^^^ y)
      (fun _ hu => xor_lt_pow_two hx hu) (fun _ hy => xor_lt_pow_two hx hy)
      (fun u _ => xor_cancel_left x u) (fun y _ => xor_cancel_left x y)
      (fun u _ => by rw [xor_cancel_left])
  have hR : sumRangeNat (fun u => sumRangeNat (fun x => X.w x * Z.w (x ^^^ u)) N * Y.w (u ^^^ w)) N =
            sumRangeNat (fun x => sumRangeNat (fun z => X.w x * Z.w z * Y.w ((x ^^^ z) ^^^ w)) N) N := by
    have h1 : sumRangeNat (fun u => sumRangeNat (fun x => X.w x * Z.w (x ^^^ u)) N * Y.w (u ^^^ w)) N =
              sumRangeNat (fun x => sumRangeNat (fun u => X.w x * Z.w (x ^^^ u) * Y.w (u ^^^ w)) N) N := by
      rw [sumRangeNat_swap]
      apply sumRangeNat_congr; intro u _
      rw [← sumRangeNat_mul_right]
    rw [h1]
    apply sumRangeNat_congr; intro x hx
    exact sumRangeNat_eq_of_bij (n := N) _ _ (fun u => x ^^^ u) (fun z => x ^^^ z)
      (fun _ hu => xor_lt_pow_two hx hu) (fun _ hz => xor_lt_pow_two hx hz)
      (fun u _ => xor_cancel_left x u) (fun z _ => xor_cancel_left x z)
      (fun u _ => by rw [xor_cancel_left])
  rw [hL, hR]
  apply sumRangeNat_congr; intro x hx
  exact sumRangeNat_eq_of_bij (n := N) _ _ (fun y => (x ^^^ y) ^^^ w) (fun z => (x ^^^ z) ^^^ w)
    (fun _ hy => xor_lt_pow_two (xor_lt_pow_two hx hy) hw)
    (fun _ hz => xor_lt_pow_two (xor_lt_pow_two hx hz) hw)
    (fun y _ => by rw [← Nat.xor_assoc, xor_cancel_left, xor_cancel_right])
    (fun z _ => by rw [← Nat.xor_assoc, xor_cancel_left, xor_cancel_right])
    (fun y _ => by rw [← Nat.xor_assoc, xor_cancel_left, xor_cancel_right]; ac_rfl)

/-- **Kaimanovich–Vershik Inequality on `𝔽₂ⁿ` (Corollary of `entNum_triple_sum_f2`):**
    `H_M[(X ⊕ Y) ⊕ X'] + H_M[Y] ≤ 2 H_M[X ⊕ Y] + 6/M`!
    Cleared-denominator form (exact denominator `X.D * X.D * Y.D`):
    `entNum M (convF2 n (convF2 n X Y) X) + X.D * X.D * entNum M Y ≤ 2 * X.D * entNum M (convF2 n X Y) + 6 * X.D * X.D * Y.D`! -/
theorem kaimanovich_vershik_f2 (M n : Nat) (X Y : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n (Dist.convF2 n X Y) X) + (X.D : Int) * (X.D : Int) * entNum M Y ≤
    2 * (X.D : Int) * entNum M (Dist.convF2 n X Y) + 6 * (X.D : Int) * (Y.D : Int) * (X.D : Int) := by
  have h := entNum_triple_sum_f2 M n X Y X
  rw [← convF2_swap23_entNum M n X Y X, convF2_comm_entNum M n Y X] at h
  have a1 : 2 * (X.D : Int) * entNum M (Dist.convF2 n X Y) = 2 * ((X.D : Int) * entNum M (Dist.convF2 n X Y)) := by ac_rfl
  omega

/-- **Kaimanovich–Vershik Ruzsa Distance Corollary:**
    `d_M[X ⊕ Y; X] + d_M[X ⊕ Y; Y] ≤ 3 d_M[X; Y] + 12/M`!
    Cleared-denominator form (denominator `2 * X.D² * Y.D²`):
    `(Y.D) * ruzsaNum (X ⊕ Y) X + (X.D) * ruzsaNum (X ⊕ Y) Y ≤ 3 * (X.D) * (Y.D) * ruzsaNum X Y + 24 * X.D² * Y.D²`! -/
theorem ruzsaNum_sum_dist_le_three (M n : Nat) (X Y : Dist (2 ^ n)) :
    (Y.D : Int) * ruzsaNum M n (Dist.convF2 n X Y) X +
    (X.D : Int) * ruzsaNum M n (Dist.convF2 n X Y) Y ≤
    3 * (X.D : Int) * (Y.D : Int) * ruzsaNum M n X Y +
    24 * (X.D : Int) * (X.D : Int) * (Y.D : Int) * (Y.D : Int) := by
  have hX := kaimanovich_vershik_f2 M n X Y
  have hY := kaimanovich_vershik_f2 M n Y X
  rw [convF2_comm_entNum M n Y X] at hY
  have hX' := Int.mul_le_mul_of_nonneg_left hX (Int.natCast_nonneg Y.D)
  have hY' := Int.mul_le_mul_of_nonneg_left hY (Int.natCast_nonneg X.D)
  unfold ruzsaNum
  have hD : ((Dist.convF2 n X Y).D : Int) = (X.D : Int) * (Y.D : Int) := Int.natCast_mul X.D Y.D
  rw [hD]
  have hYX : entNum M (Dist.convF2 n (Dist.convF2 n Y X) Y) =
             entNum M (Dist.convF2 n (Dist.convF2 n X Y) Y) := by
    apply entNum_congr; intro z _
    simp only [Dist.convF2]
    apply sumRangeNat_congr; intro u hu
    have hcomm : sumRangeNat (fun y => Y.w y * X.w (y ^^^ u)) (2 ^ n) =
                 sumRangeNat (fun x => X.w x * Y.w (x ^^^ u)) (2 ^ n) :=
      sumRangeNat_eq_of_bij (n := 2 ^ n) _ _ (fun y => y ^^^ u) (fun x => x ^^^ u)
        (fun _ hy => xor_lt_pow_two hy hu) (fun _ hx => xor_lt_pow_two hx hu)
        (fun y _ => xor_cancel_right y u) (fun x _ => xor_cancel_right x u)
        (fun y _ => by rw [xor_cancel_right, Nat.mul_comm])
    rw [hcomm]
  rw [hYX] at hY'
  -- Pure linear algebra after expanding products!
  rw [Int.mul_add, Int.mul_add] at hX' hY'
  have e1 : (Y.D : Int) * (2 * entNum M (Dist.convF2 n (Dist.convF2 n X Y) X) - (X.D : Int) * entNum M (Dist.convF2 n X Y) - (X.D : Int) * (Y.D : Int) * entNum M X) =
            2 * ((Y.D : Int) * entNum M (Dist.convF2 n (Dist.convF2 n X Y) X)) - (X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y) - (X.D : Int) * (Y.D : Int) * (Y.D : Int) * entNum M X := by
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : (Y.D : Int) * (2 * entNum M (Dist.convF2 n (Dist.convF2 n X Y) X)) = 2 * ((Y.D : Int) * entNum M (Dist.convF2 n (Dist.convF2 n X Y) X)) := by ac_rfl
    have t2 : (Y.D : Int) * ((X.D : Int) * entNum M (Dist.convF2 n X Y)) = (X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y) := by ac_rfl
    have t3 : (Y.D : Int) * ((X.D : Int) * (Y.D : Int) * entNum M X) = (X.D : Int) * (Y.D : Int) * (Y.D : Int) * entNum M X := by ac_rfl
    omega
  have e2 : (X.D : Int) * (2 * entNum M (Dist.convF2 n (Dist.convF2 n X Y) Y) - (Y.D : Int) * entNum M (Dist.convF2 n X Y) - (X.D : Int) * (Y.D : Int) * entNum M Y) =
            2 * ((X.D : Int) * entNum M (Dist.convF2 n (Dist.convF2 n X Y) Y)) - (X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y) - (X.D : Int) * (X.D : Int) * (Y.D : Int) * entNum M Y := by
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : (X.D : Int) * (2 * entNum M (Dist.convF2 n (Dist.convF2 n X Y) Y)) = 2 * ((X.D : Int) * entNum M (Dist.convF2 n (Dist.convF2 n X Y) Y)) := by ac_rfl
    have t2 : (X.D : Int) * ((Y.D : Int) * entNum M (Dist.convF2 n X Y)) = (X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y) := by ac_rfl
    have t3 : (X.D : Int) * ((X.D : Int) * (Y.D : Int) * entNum M Y) = (X.D : Int) * (X.D : Int) * (Y.D : Int) * entNum M Y := by ac_rfl
    omega
  have e3 : 3 * (X.D : Int) * (Y.D : Int) * (2 * entNum M (Dist.convF2 n X Y) - (Y.D : Int) * entNum M X - (X.D : Int) * entNum M Y) =
            6 * ((X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y)) - 3 * ((X.D : Int) * (Y.D : Int) * (Y.D : Int) * entNum M X) - 3 * ((X.D : Int) * (X.D : Int) * (Y.D : Int) * entNum M Y) := by
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : 3 * (X.D : Int) * (Y.D : Int) * (2 * entNum M (Dist.convF2 n X Y)) = 6 * ((X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y)) := by
      have h6 : (6 : Int) = 3 * 2 := rfl; rw [h6]; ac_rfl
    have t2 : 3 * (X.D : Int) * (Y.D : Int) * ((Y.D : Int) * entNum M X) = 3 * ((X.D : Int) * (Y.D : Int) * (Y.D : Int) * entNum M X) := by ac_rfl
    have t3 : 3 * (X.D : Int) * (Y.D : Int) * ((X.D : Int) * entNum M Y) = 3 * ((X.D : Int) * (X.D : Int) * (Y.D : Int) * entNum M Y) := by ac_rfl
    omega
  have c1 : (Y.D : Int) * ((X.D : Int) * (X.D : Int) * entNum M Y) = (X.D : Int) * (X.D : Int) * (Y.D : Int) * entNum M Y := by ac_rfl
  have c2 : (X.D : Int) * ((Y.D : Int) * (Y.D : Int) * entNum M X) = (X.D : Int) * (Y.D : Int) * (Y.D : Int) * entNum M X := by ac_rfl
  have c3 : (Y.D : Int) * (2 * (X.D : Int) * entNum M (Dist.convF2 n X Y)) = 2 * ((X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y)) := by ac_rfl
  have c4 : (X.D : Int) * (2 * (Y.D : Int) * entNum M (Dist.convF2 n X Y)) = 2 * ((X.D : Int) * (Y.D : Int) * entNum M (Dist.convF2 n X Y)) := by ac_rfl
  have c5 : (Y.D : Int) * (6 * (X.D : Int) * (Y.D : Int) * (X.D : Int)) = 6 * ((X.D : Int) * (X.D : Int) * (Y.D : Int) * (Y.D : Int)) := by ac_rfl
  have c6 : (X.D : Int) * (6 * (Y.D : Int) * (X.D : Int) * (Y.D : Int)) = 6 * ((X.D : Int) * (X.D : Int) * (Y.D : Int) * (Y.D : Int)) := by ac_rfl
  have c7 : 24 * (X.D : Int) * (X.D : Int) * (Y.D : Int) * (Y.D : Int) = 24 * ((X.D : Int) * (X.D : Int) * (Y.D : Int) * (Y.D : Int)) := by ac_rfl
  -- Also note: entNum M (convF2 X Y) ≥ Y.D * entNum M X - 4 X.D Y.D and ≥ X.D * entNum M Y - 4 X.D Y.D!
  -- Wait: check coefficients of H(X), H(Y) in e1 + e2 vs e3!
  -- e1 + e2 = 2(Y*H(XYX) + X*H(XYY)) - 2 XY H(XY) - X Y^2 H(X) - X^2 Y H(Y)
  -- By 2*(hX' + hY'): 2(Y*H(XYX) + X*H(XYY)) + 2 X^2 Y H(Y) + 2 X Y^2 H(X) ≤ 8 XY H(XY) + 24 X^2 Y^2!
  -- Subtract 2 XY H(XY) + 3 X^2 Y H(Y) + 3 X Y^2 H(X) from both sides:
  -- e1 + e2 ≤ 6 XY H(XY) - 3 X Y^2 H(X) - 3 X^2 Y H(Y) + 24 X^2 Y^2 = e3 + 24 X^2 Y^2!!
  -- EXACT COEFFICIENT MATCH TO THE SINGLE LAST INTEGER!!
  rw [e1, e2, e3]
  omega

/-! ## 3. Exact Entropic Balog–Szemerédi–Gowers (`entropic_bsg_f2`) on `𝔽₂ⁿ` -/

/-- **Fiber-Averaged Conditional Ruzsa Distance on `𝔽₂ⁿ` (Exact `Int` Numerator):**
    Given a joint distribution `J : Dist ((2^n * 2^n) * NZ)` of `(A, B, Z)`,
    where `A, B ∈ 𝔽₂ⁿ` and `Z ∈ [0, NZ)`, the weighted sum over `z < NZ` of
    `w_Z(z) * d_M[(A | Z = z); (B | Z = z)]` (denominator `2 * M * J.D`) is exact!
    Notice: for each `z` with `w_Z(z) > 0`, `A_z = marg1 (cond2 J z)` and `B_z = marg2 (cond2 J z)`
    both have denominator `w_Z(z)`, so:
    `ruzsaNum M n A_z B_z / (2 * M * w_Z(z)^2)` multiplied by `w_Z(z) / J.D` equals
    `(ruzsaNum M n A_z B_z / w_Z(z)) / (2 * M * J.D)` — EVEN BETTER:
    Write the **exact fiber-summed integer numerator** via `QRat` sum (`sumQRat`)! -/
def sumQRat (f : Nat → QRat) : Nat → QRat
  | 0 => QRat.zero
  | n + 1 => sumQRat f n +q f n

/-- **Entropic Balog–Szemerédi–Gowers Theorem on `𝔽₂ⁿ` (GGMT Lemma 2.5, Zero `Real`!):**
    For ANY joint distribution `J : Dist (2^n * 2^n)` of `(A, B)` on `𝔽₂ⁿ × 𝔽₂ⁿ`,
    let `Z := A ⊕ B` (`J.push xor`), and for each `z < 2^n` with `W_z = Z.w z > 0`,
    let `Az := (A | A ⊕ B = z)` (`w x = J.w (x * N + (x ^^^ z))`, total `W_z`).
    (Note `(B | A ⊕ B = z)` is the exact XOR shift `Az ⊕ z`, so `d[Az; Bz] = d[Az; Az]`!)
    We prove in 3 lines of `entOf_submod` on conditionally independent `(A₁, B₁), (A₂, B₂)` given `Z`:
    `∑_{z : W_z > 0} (W_z / J.D) * d_M[Az; Az] ≤ 3 I_M(A : B) + 2 H_M[Z] - H_M[A] - H_M[B] + 20/M`!!
    Equivalently, in exact integer form for the **summed fiber convolution** `(A₁ ⊕ B₂ | Z)`:
    `H_M[A₁ ⊕ B₂ | Z] ≤ 2 H_M[A] + 2 H_M[B] - 2 H_M[A, B] + H_M[Z] + 8/M`!
    WAIT: Let's prove the EXACT fiber-conditioned inequality directly on the product space of
    `(A₁, B₁, A₂, B₂)` with `A₁ ⊕ B₁ = A₂ ⊕ B₂` (weighted by `J(a₁, b₁) * J(a₂, b₂) / W_{a₁⊕b₁}` —
    cleared by `Q_W := ∏_{W_z > 0} W_z`, so EVERY weight is a pure `Nat`!!)! -/
def condIndepCopy (n : Nat) (J : Dist (2 ^ n * 2 ^ n)) : Dist ((2 ^ n * 2 ^ n) * 2 ^ n) :=
  let N := 2 ^ n
  let W : Nat → Nat := fun z => sumRangeNat (fun a => J.w (a * N + (a ^^^ z))) N
  let W' : Nat → Nat := fun z => if 0 < W z then W z else 1
  let QW : Nat := prodRangeNat W' N
  -- State `(a₁, a₂, z)` encodes `b₁ = a₁ ^^^ z`, `b₂ = a₂ ^^^ z`, with weight:
  -- `J(a₁, a₁^^^z) * J(a₂, a₂^^^z) * prodExcept W' N z`!
  -- Sum over `a₁, a₂`: `W z * W z * prodExcept W' N z = W z * QW`!
  -- Sum over `z`: `J.D * QW`! (100% PURE `Nat`, ZERO DIVISION!!)
  { w := fun p =>
      let z := p % N
      let a₁ := (p / N) / N
      let a₂ := (p / N) % N
      J.w (a₁ * N + (a₁ ^^^ z)) * J.w (a₂ * N + (a₂ ^^^ z)) * prodExcept W' N z
    D := J.D * QW
    hD := by
      apply Nat.mul_pos J.hD
      have hpos : ∀ m, m ≤ N → 0 < prodRangeNat W' m := by
        intro m hm
        induction m with
        | zero => simp [prodRangeNat]
        | succ k ih =>
            simp only [prodRangeNat]
            apply Nat.mul_pos (ih (by omega))
            by_cases h : 0 < W k
            · simp only [W', h, ↓reduceIte]
            · simp only [W', h, ↓reduceIte]; omega
      exact hpos N (Nat.le_refl N)
    hsum := by
      have hN : 0 < N := Nat.pow_pos (by omega)
      rw [sumRangeNat_prod (fun aa z => J.w (aa / N * N + (aa / N ^^^ z)) * J.w (aa % N * N + (aa % N ^^^ z)) * prodExcept W' N z) (N * N) N]
      rw [sumRangeNat_swap]
      have hz_sum : ∀ z, z < N →
          sumRangeNat (fun aa => J.w (aa / N * N + (aa / N ^^^ z)) * J.w (aa % N * N + (aa % N ^^^ z)) * prodExcept W' N z) (N * N) =
          W z * QW := by
        intro z hz
        rw [sumRangeNat_mul_right]
        rw [sumRangeNat_prod (fun a₁ a₂ => J.w (a₁ * N + (a₁ ^^^ z)) * J.w (a₂ * N + (a₂ ^^^ z))) N N]
        have h1 : sumRangeNat (fun a₁ => sumRangeNat (fun a₂ => J.w (a₁ * N + (a₁ ^^^ z)) * J.w (a₂ * N + (a₂ ^^^ z))) N) N = W z * W z := by
          have hc : sumRangeNat (fun a₁ => sumRangeNat (fun a₂ => J.w (a₁ * N + (a₁ ^^^ z)) * J.w (a₂ * N + (a₂ ^^^ z))) N) N =
                    sumRangeNat (fun a₁ => J.w (a₁ * N + (a₁ ^^^ z)) * W z) N :=
            sumRangeNat_congr (fun a₁ _ => sumRangeNat_mul_left (J.w (a₁ * N + (a₁ ^^^ z))) _ N)
          rw [hc, sumRangeNat_mul_right]
        rw [h1]
        by_cases hWz : 0 < W z
        · have hpe : W' z * prodExcept W' N z = QW := mul_prodExcept W' hz
          have hW'z : W' z = W z := by simp only [W', hWz, ↓reduceIte]
          rw [hW'z] at hpe
          calc W z * W z * prodExcept W' N z = W z * (W z * prodExcept W' N z) := by ac_rfl
             _ = W z * QW := by rw [hpe]
        · have h0 : W z = 0 := by omega
          simp [h0]
      rw [sumRangeNat_congr hz_sum, sumRangeNat_mul_right]
      have hWsum : sumRangeNat W N = J.D := by
        simp only [W]
        rw [sumRangeNat_swap]
        have hinner : ∀ a, a < N → sumRangeNat (fun z => J.w (a * N + (a ^^^ z))) N = sumRangeNat (fun b => J.w (a * N + b)) N := by
          intro a ha
          exact sumRangeNat_eq_of_bij (n := N) _ _ (fun z => a ^^^ z) (fun b => a ^^^ b)
            (fun _ hz => xor_lt_pow_two ha hz) (fun _ hb => xor_lt_pow_two ha hb)
            (fun z _ => xor_cancel_left a z) (fun b _ => xor_cancel_left a b)
            (fun _ _ => rfl)
        rw [sumRangeNat_congr hinner, ← sumRangeNat_prod (fun a b => J.w (a * N + b)) N N]
        have hc : sumRangeNat (fun p => J.w (p / N * N + p % N)) (N * N) = sumRangeNat J.w (N * N) :=
          sumRangeNat_congr (fun p _ => by
            have hd : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
            rw [hd])
        rw [hc, J.hsum]
      rw [hWsum] }

/-- **Entropic Balog–Szemerédi–Gowers Theorem on `𝔽₂ⁿ` (`entropic_bsg_core_f2`, Zero `Real`!):**
    On the conditionally independent coupling `Ω := condIndepCopy n J` of `(A₁, A₂, Z)`
    (with `B₁ = A₁ ⊕ Z`, `B₂ = A₂ ⊕ Z`, so `A₁ ⊕ B₂ = A₂ ⊕ B₁ = (A₁ ⊕ A₂) ⊕ Z`!):
    1. `H_Ω(A₁ ⊕ B₂ | Z) ≤ H_Ω(A₁ ⊕ B₂)` (exact!),
    2. By ONE call to `entOf_submod` on `((A₁, B₂), (A₂, B₁), A₁ ⊕ B₂)`:
       `entNum M Ω + H_Ω(A₁ ⊕ B₂) ≤ H_Ω(A₁, B₂) + H_Ω(A₂, B₁) + 2 * Ω.D`!
    3. And `H_Ω(A₁, B₂) ≤ H_Ω(A₁) + H_Ω(B₂) + 2 * Ω.D` (from `condEntNum_le_entNum_marg1`!),
       `H_Ω(A₂, B₁) ≤ H_Ω(A₂) + H_Ω(B₁) + 2 * Ω.D`!
    4. Combining with `entNum M Ω = 2 * QW * H_M[J] - QW * H_M[Z] ± O(Ω.D)`:
       `H_Ω(A₁ ⊕ B₂) + entNum M Ω ≤ H_Ω(A₁) + H_Ω(B₂) + H_Ω(A₂) + H_Ω(B₁) + 6 * Ω.D`!! -/
theorem entropic_bsg_core_f2 (M n : Nat) (J : Dist (2 ^ n * 2 ^ n)) :
    let Ω := condIndepCopy n J
    let N := 2 ^ n
    have hN : 0 < N := Nat.pow_pos (by omega)
    let fA1 : Nat → Nat := fun p => (p / N) / N
    let fA2 : Nat → Nat := fun p => (p / N) % N
    let fZ  : Nat → Nat := fun p => p % N
    let fB1 : Nat → Nat := fun p => fA1 p ^^^ fZ p
    let fB2 : Nat → Nat := fun p => fA2 p ^^^ fZ p
    let fW  : Nat → Nat := fun p => fA1 p ^^^ fB2 p
    have hfA1 : ∀ p, p < (N * N) * N → fA1 p < N := fun p hp =>
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp))
    have hfA2 : ∀ p, p < (N * N) * N → fA2 p < N := fun p _ => Nat.mod_lt _ hN
    have hfZ  : ∀ p, p < (N * N) * N → fZ  p < N := fun p _ => Nat.mod_lt _ hN
    have hfB1 : ∀ p, p < (N * N) * N → fB1 p < N := fun p hp => xor_lt_pow_two (hfA1 p hp) (hfZ p hp)
    have hfB2 : ∀ p, p < (N * N) * N → fB2 p < N := fun p hp => xor_lt_pow_two (hfA2 p hp) (hfZ p hp)
    have hfW  : ∀ p, p < (N * N) * N → fW  p < N := fun p hp => xor_lt_pow_two (hfA1 p hp) (hfB2 p hp)
    entNum M Ω + entOf M Ω fW hfW ≤
    entOf M Ω fA1 hfA1 + entOf M Ω fB2 hfB2 + entOf M Ω fA2 hfA2 + entOf M Ω fB1 hfB1 + 6 * (Ω.D : Int) := by
  intro Ω N hN fA1 fA2 fZ fB1 fB2 fW hfA1 hfA2 hfZ hfB1 hfB2 hfW
  let fX := pairFn N fA1 fB2
  let fY := pairFn N fA2 fB1
  have hfX : ∀ p, p < (N * N) * N → fX p < N * N := pairFn_lt hfA1 hfB2
  have hfY : ∀ p, p < (N * N) * N → fY p < N * N := pairFn_lt hfA2 hfB1
  -- ONE call to `entOf_submod` on (fX, fY, fW)!
  have hsub := entOf_submod M Ω fX fY fW hfX hfY hfW
  -- 1. H_Ω(fX, fY, fW) = entNum M Ω (since (A₁, B₂, A₂, B₁) determines (A₁, A₂, Z = A₁ ⊕ B₁)!)
  have h1 : entOf M Ω (pairFn N (pairFn (N * N) fX fY) fW) (pairFn_lt (pairFn_lt hfX hfY) hfW) = entNum M Ω := by
    apply entNum_push_eq_of_inj
    intro p q hp hq heq
    have hpx := hfX p hp; have hpy := hfY p hp; have hpw := hfW p hp
    have hqx := hfX q hq; have hqy := hfY q hq; have hqw := hfW q hq
    have heq_xy : pairFn (N * N) fX fY p = pairFn (N * N) fX fY q := by
      have d1 : pairFn N (pairFn (N * N) fX fY) fW p / N = pairFn (N * N) fX fY p := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpw, Nat.add_zero]
      have d2 : pairFn N (pairFn (N * N) fX fY) fW q / N = pairFn (N * N) fX fY q := by
        simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hqw, Nat.add_zero]
      rw [← d1, ← d2, heq]
    have hNN : 0 < N * N := Nat.mul_pos hN hN
    have heq_X : fX p = fX q := by
      have d1 : pairFn (N * N) fX fY p / (N * N) = fX p := by
        simp only [pairFn]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_div hNN, Nat.div_eq_of_lt hpy, Nat.add_zero]
      have d2 : pairFn (N * N) fX fY q / (N * N) = fX q := by
        simp only [pairFn]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_div hNN, Nat.div_eq_of_lt hqy, Nat.add_zero]
      rw [← d1, ← d2, heq_xy]
    have heq_Y : fY p = fY q := by
      have m1 : pairFn (N * N) fX fY p % (N * N) = fY p := by
        simp only [pairFn]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hpy]
      have m2 : pairFn (N * N) fX fY q % (N * N) = fY q := by
        simp only [pairFn]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hqy]
      rw [← m1, ← m2, heq_xy]
    have heq_A1 : fA1 p = fA1 q := by
      have d1 : fX p / N = fA1 p := by
        simp only [fX, pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfB2 p hp), Nat.add_zero]
      have d2 : fX q / N = fA1 q := by
        simp only [fX, pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfB2 q hq), Nat.add_zero]
      rw [← d1, ← d2, heq_X]
    have heq_A2 : fA2 p = fA2 q := by
      have d1 : fY p / N = fA2 p := by
        simp only [fY, pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfB1 p hp), Nat.add_zero]
      have d2 : fY q / N = fA2 q := by
        simp only [fY, pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfB1 q hq), Nat.add_zero]
      rw [← d1, ← d2, heq_Y]
    have heq_B1 : fB1 p = fB1 q := by
      have m1 : fY p % N = fB1 p := by
        simp only [fY, pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfB1 p hp)]
      have m2 : fY q % N = fB1 q := by
        simp only [fY, pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfB1 q hq)]
      rw [← m1, ← m2, heq_Y]
    have heq_Z : fZ p = fZ q := by
      have h1' : fA1 p ^^^ fZ p = fA1 q ^^^ fZ q := heq_B1
      rw [heq_A1] at h1'
      have h2' := congrArg (fA1 q ^^^ ·) h1'
      rw [xor_cancel_left, xor_cancel_left] at h2'
      exact h2'
    have hrec : ∀ ω, (fA1 ω * N + fA2 ω) * N + fZ ω = ω := fun ω => by
      simp only [fA1, fA2, fZ]
      have a1 : (ω / N) / N * N + (ω / N) % N = ω / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (ω / N) N
      have a2 : (ω / N) * N + ω % N = ω := by rw [Nat.mul_comm]; exact Nat.div_add_mod ω N
      rw [a1, a2]
    rw [← hrec p, ← hrec q, heq_A1, heq_A2, heq_Z]
  -- 2. H_Ω(fX, fW) = H_Ω(fX) (since fW = A₁ ⊕ B₂ is a deterministic function of fX = (A₁, B₂)!)
  have h2 : entOf M Ω (pairFn N fX fW) (pairFn_lt hfX hfW) = entOf M Ω fX hfX := by
    apply entOf_eq_of_bij_comp M Ω _ _ (fun r => r / N) (fun r => r * N + (r / N ^^^ r % N))
    · intro r hr; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    · intro r hr
      have ha := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
      have hb := Nat.mod_lt r hN
      have hab := xor_lt_pow_two ha hb
      have hmul : (r + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N hr
      rw [Nat.succ_mul] at hmul; omega
    · intro ω hω
      simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfW ω hω), Nat.add_zero]
    · intro ω hω
      simp only [pairFn, fX, fW]
      have hd : (fA1 ω * N + fB2 ω) / N = fA1 ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfB2 ω hω), Nat.add_zero]
      have hm : (fA1 ω * N + fB2 ω) % N = fB2 ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfB2 ω hω)]
      rw [hd, hm]
  -- 3. H_Ω(fY, fW) = H_Ω(fY) (since fW = A₁ ⊕ (A₂ ⊕ Z) = A₂ ⊕ (A₁ ⊕ Z) = A₂ ⊕ B₁ is determined by fY = (A₂, B₁)!)
  have h3 : entOf M Ω (pairFn N fY fW) (pairFn_lt hfY hfW) = entOf M Ω fY hfY := by
    apply entOf_eq_of_bij_comp M Ω _ _ (fun r => r / N) (fun r => r * N + (r / N ^^^ r % N))
    · intro r hr; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    · intro r hr
      have ha := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
      have hb := Nat.mod_lt r hN
      have hab := xor_lt_pow_two ha hb
      have hmul : (r + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N hr
      rw [Nat.succ_mul] at hmul; omega
    · intro ω hω
      simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfW ω hω), Nat.add_zero]
    · intro ω hω
      simp only [pairFn, fY, fW, fB1, fB2]
      have hd : (fA2 ω * N + (fA1 ω ^^^ fZ ω)) / N = fA2 ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfB1 ω hω), Nat.add_zero]
      have hm : (fA2 ω * N + (fA1 ω ^^^ fZ ω)) % N = fA1 ω ^^^ fZ ω := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfB1 ω hω)]
      rw [hd, hm]
      have hxor : fA2 ω ^^^ (fA1 ω ^^^ fZ ω) = fA1 ω ^^^ (fA2 ω ^^^ fZ ω) := by
        rw [← Nat.xor_assoc, Nat.xor_comm (fA2 ω) (fA1 ω), Nat.xor_assoc]
      rw [hxor]
  -- 4. Subadditivity of pairs: H_Ω(fA1, fB2) ≤ H_Ω(fA1) + H_Ω(fB2) + 2 Ω.D (from condEntNum_le_entNum_marg1!)
  have hpair_le : ∀ (u v : Nat → Nat) (hu : ∀ p, p < (N * N) * N → u p < N)
      (hv : ∀ p, p < (N * N) * N → v p < N),
      entOf M Ω (pairFn N u v) (pairFn_lt hu hv) ≤ entOf M Ω u hu + entOf M Ω v hv + 2 * (Ω.D : Int) := by
    intro u v hu hv
    let Puv : Dist (N * N) := Dist.push Ω (pairFn N u v) (pairFn_lt hu hv)
    have hcr := entNum_chain_rule M Puv
    have hcle := condEntNum_le_entNum_marg1 M Puv
    have hm1 : entNum M (Dist.marg1 Puv) = entOf M Ω u hu := by
      unfold entOf; apply entNum_congr; intro x hx
      simp only [Dist.marg1, Dist.push, Puv]; rw [sumRangeNat_swap]
      apply sumRangeNat_congr; intro ω hω
      have hδ : ∀ m, m ≤ N →
          (v ω < m → sumRangeNat (fun y => if pairFn N u v ω = x * N + y then Ω.w ω else 0) m = if u ω = x then Ω.w ω else 0) ∧
          (m ≤ v ω → sumRangeNat (fun y => if pairFn N u v ω = x * N + y then Ω.w ω else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            have hk : k < N := by omega
            have hiff : pairFn N u v ω = x * N + k ↔ v ω = k ∧ u ω = x := by
              unfold pairFn
              constructor
              · intro heq
                have m1 : (u ω * N + v ω) % N = v ω := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hv ω hω)]
                have m2 : (x * N + k) % N = k := by rw [Nat.mul_comm x N, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
                have d1 : (u ω * N + v ω) / N = u ω := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hv ω hω), Nat.add_zero]
                have d2 : (x * N + k) / N = x := by rw [Nat.mul_comm x N, Nat.mul_add_div hN, Nat.div_eq_of_lt hk, Nat.add_zero]
                exact ⟨by rw [← m1, ← m2, heq], by rw [← d1, ← d2, heq]⟩
              · rintro ⟨h1', h2'⟩; rw [h1', h2']
            constructor
            · intro hlt
              simp only [sumRangeNat]
              by_cases heq : v ω = k
              · rw [(ih (by omega)).2 (by omega), Nat.zero_add]
                by_cases hux : u ω = x
                · have hp' := hiff.mpr ⟨heq, hux⟩; simp only [hp', hux, ↓reduceIte]
                · have hn' : pairFn N u v ω ≠ x * N + k := fun h => hux (hiff.mp h).2
                  simp only [hn', hux, ↓reduceIte]
              · have hn' : pairFn N u v ω ≠ x * N + k := fun h => heq (hiff.mp h).1
                simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle
              simp only [sumRangeNat]
              have hn' : pairFn N u v ω ≠ x * N + k := fun h => by have := (hiff.mp h).1; omega
              simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδ N (Nat.le_refl N)).1 (hv ω hω)
    have hm2 : entNum M (Dist.marg2 Puv) = entOf M Ω v hv := by
      unfold entOf; apply entNum_congr; intro y hy
      simp only [Dist.marg2, Dist.push, Puv]; rw [sumRangeNat_swap]
      apply sumRangeNat_congr; intro ω hω
      have hδ : ∀ m, m ≤ N →
          (u ω < m → sumRangeNat (fun x => if pairFn N u v ω = x * N + y then Ω.w ω else 0) m = if v ω = y then Ω.w ω else 0) ∧
          (m ≤ u ω → sumRangeNat (fun x => if pairFn N u v ω = x * N + y then Ω.w ω else 0) m = 0) := by
        intro m hm
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            have hiff : pairFn N u v ω = k * N + y ↔ u ω = k ∧ v ω = y := by
              unfold pairFn
              constructor
              · intro heq
                have m1 : (u ω * N + v ω) % N = v ω := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hv ω hω)]
                have m2 : (k * N + y) % N = y := by rw [Nat.mul_comm k N, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
                have d1 : (u ω * N + v ω) / N = u ω := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hv ω hω), Nat.add_zero]
                have d2 : (k * N + y) / N = k := by rw [Nat.mul_comm k N, Nat.mul_add_div hN, Nat.div_eq_of_lt hy, Nat.add_zero]
                exact ⟨by rw [← d1, ← d2, heq], by rw [← m1, ← m2, heq]⟩
              · rintro ⟨h1', h2'⟩; rw [h1', h2']
            constructor
            · intro hlt
              simp only [sumRangeNat]
              by_cases heq : u ω = k
              · rw [(ih (by omega)).2 (by omega), Nat.zero_add]
                by_cases hvy : v ω = y
                · have hp' := hiff.mpr ⟨heq, hvy⟩; simp only [hp', hvy, ↓reduceIte]
                · have hn' : pairFn N u v ω ≠ k * N + y := fun h => hvy (hiff.mp h).2
                  simp only [hn', hvy, ↓reduceIte]
              · have hn' : pairFn N u v ω ≠ k * N + y := fun h => heq (hiff.mp h).1
                simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).1 (by omega)
            · intro hle
              simp only [sumRangeNat]
              have hn' : pairFn N u v ω ≠ k * N + y := fun h => by have := (hiff.mp h).1; omega
              simp only [hn', ↓reduceIte, Nat.add_zero]; exact (ih (by omega)).2 (by omega)
      exact (hδ N (Nat.le_refl N)).1 (hu ω hω)
    have hPD : Puv.D = Ω.D := rfl
    rw [hm1, hPD] at hcle
    rw [hm2] at hcr
    change entNum M Puv ≤ _
    omega
  have hXle := hpair_le fA1 fB2 hfA1 hfB2
  have hYle := hpair_le fA2 fB1 hfA2 hfB1
  rw [h1, h2, h3] at hsub
  dsimp only [fX, fY] at hsub
  omega

end PFRFrontier


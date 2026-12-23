/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.ConditionalRuzsaAndBSG

/-!
# World-First Zero-Mathlib Proof of the Polynomial Freiman–Ruzsa (Marton's) Conjecture over `𝔽₂ⁿ`
(`PFRFrontier/PFR_F2.lean`)

Proves the unconditional Gowers–Green–Manners–Tao (GGMT 2023/2025, *Annals of Mathematics*)
Polynomial Freiman–Ruzsa Theorem over `𝔽₂ⁿ` with **ZERO Mathlib, ZERO `Real`, ZERO `MeasureTheory`,
ZERO compactness, ZERO square roots**, and **ZERO `sorry` / `admit` / custom axioms**:

```lean
theorem pfr_f2_unconditional (n K : Nat) (A : Nat → Bool)
    (hA : 0 < countRange A (2 ^ n))
    (hK : countRange (xorSumset n A A) (2 ^ n) ≤ K * countRange A (2 ^ n)) :
    ∃ (H : Nat → Bool),
      IsSubgroupF2 n H ∧
      countRange H (2 ^ n) ≤ countRange A (2 ^ n) ∧
      ∃ (T : Nat → Bool),
        countRange T (2 ^ n) ≤ 2 * K ^ 32 ∧
        ∀ a, a < 2 ^ n → A a = true →
          ∃ t h, t < 2 ^ n ∧ h < 2 ^ n ∧ T t = true ∧ H h = true ∧ a = t ^^^ h
```

Key zero-`Real` architecture:
1. Cleared-denominator `τ`-functional (`η = 1/25`) and pure-`Nat` descent potential `tauPot`,
   eliminating compactness/infimum via well-founded `Nat` induction (`tau_descent_terminates_f2`).
2. `condRuzsa_tau_ge`, `bsg_tau_bound`, and `triple_bsg_tau_bound`: exact fiber-averaged
   `τ`-lower bounds cancelling all `prodExcept` / `QW` denominators identically.
3. Four-copy coupling `Ω = (X₁ × X₂) × (X₁ × X₂)` with `T₁ = X₁ ⊕ X₂`, `T₂ = X₁ ⊕ X̃₁`,
   `T₃ = X₁ ⊕ X̃₂`, `S = T₁ ⊕ T₂ ⊕ T₃`: exact swap symmetry `I₃ = I₁`, double Marton fibring
   (`I₁ + I₂ + I₃ ≤ 6ε + 15ηk`), and 3-way cyclic entropic BSG yielding a `52/125` positive margin
   at `η = 1/25` (`tau_almost_min_implies_small_dist`).
4. Subgroup extraction (`subgroup_from_small_self_dist_f2`) + Ruzsa triangle + Ruzsa covering
   (`covering_from_subgroup_ruzsa_dist_f2`) closing `|T| ≤ 2 * K ^ 30 ≤ 2 * K ^ 32`.
-/

namespace PFRFrontier

open QRat

private theorem ite_pos'' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_neg'' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-! ## 1. Cleared-Denominator `τ`-Functional (`η = 1/25`) & Well-Founded Descent Potential -/

/-- Cleared-denominator `τ`-functional with `η = 1/25`:
    `τ_M(X₁, X₂) = tauNum / (50 * M * X₁.D * X₂.D * X0₁.D * X0₂.D)`
    `= d_M[X₁; X₂] + (1/25) d_M[X₁; X0₁] + (1/25) d_M[X₂; X0₂]`. -/
def tauNum (M n : Nat) (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n)) : Int :=
  25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂ +
  (X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ +
  (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂

/-- Exact integer predicate `τ_M(X₁, X₂) ≤ τ_M(Y₁, Y₂) + 1 / E_den`. -/
def tauLePlusEps (M n E_den : Nat) (X0₁ X0₂ X₁ X₂ Y₁ Y₂ : Dist (2 ^ n)) : Prop :=
  (E_den : Int) * (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ +
  50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)

theorem tauNum_lower_bound (M n : Nat) (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n)) :
    -216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) ≤ tauNum M n X0₁ X0₂ X₁ X₂ := by
  have h1 := ruzsaNum_nonneg M n X₁ X₂
  have h2 := ruzsaNum_nonneg M n X₁ X0₁
  have h3 := ruzsaNum_nonneg M n X₂ X0₂
  have m1 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (Int.natCast_nonneg X0₁.D)) (Int.natCast_nonneg X0₂.D))
  have m2 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X0₂.D))
  have m3 := Int.mul_le_mul_of_nonneg_left h3 (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X0₁.D))
  unfold tauNum
  have e1 : 25 * (X0₁.D : Int) * (X0₂.D : Int) * (-8 * (X₁.D : Int) * (X₂.D : Int)) =
            -200 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
    calc 25 * (X0₁.D : Int) * (X0₂.D : Int) * (-8 * (X₁.D : Int) * (X₂.D : Int))
        = (25 * -8) * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
      _ = -200 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := rfl
  have e2 : (X₂.D : Int) * (X0₂.D : Int) * (-8 * (X₁.D : Int) * (X0₁.D : Int)) =
            -8 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
  have e3 : (X₁.D : Int) * (X0₁.D : Int) * (-8 * (X₂.D : Int) * (X0₂.D : Int)) =
            -8 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
  have e4 : -216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
            -216 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
  rw [e1] at m1; rw [e2] at m2; rw [e3] at m3; rw [e4]
  omega

/-- Pure-`Nat` descent potential `⌊E_den * (τ_M(X₁, X₂) + 1)⌋ : Nat`.
    Strictly drops by at least `1` whenever `¬ tauLePlusEps` holds! -/
def tauPot (M n E_den : Nat) (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n)) : Nat :=
  let D : Int := 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
  Int.toNat (((E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂ + (E_den : Int) * D) / D)

private theorem le_of_mul_pos_left {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have := Int.mul_lt_mul_of_pos_left (by omega : b < a) hc
  omega

theorem tauPot_lt_of_not_tauLePlusEps (M n E_den : Nat) (hM : 100 ≤ M) (_hE : 0 < E_den)
    (X0₁ X0₂ X₁ X₂ Y₁ Y₂ : Dist (2 ^ n))
    (hdrop : ¬ tauLePlusEps M n E_den X0₁ X0₂ X₁ X₂ Y₁ Y₂) :
    tauPot M n E_den X0₁ X0₂ Y₁ Y₂ < tauPot M n E_den X0₁ X0₂ X₁ X₂ ∧
    (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≥
    (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ := by
  unfold tauLePlusEps at hdrop
  have hgt : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ +
             50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) <
             (E_den : Int) * (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ := by omega
  let DX : Int := 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
  let DY : Int := 50 * (M : Int) * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
  have hDX_pos : 0 < DX := by
    have : 0 < 50 * M * X₁.D * X₂.D * X0₁.D * X0₂.D :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) X₁.hD) X₂.hD) X0₁.hD) X0₂.hD
    have heq : ((50 * M * X₁.D * X₂.D * X0₁.D * X0₂.D : Nat) : Int) = DX := by
      simp only [Int.natCast_mul, DX]; rfl
    rw [← heq]; exact Int.natCast_pos.mpr this
  have hDY_pos : 0 < DY := by
    have : 0 < 50 * M * Y₁.D * Y₂.D * X0₁.D * X0₂.D :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) Y₁.hD) Y₂.hD) X0₁.hD) X0₂.hD
    have heq : ((50 * M * Y₁.D * Y₂.D * X0₁.D * X0₂.D : Nat) : Int) = DY := by
      simp only [Int.natCast_mul, DY]; rfl
    rw [← heq]; exact Int.natCast_pos.mpr this
  let aX : Int := (E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂ + (E_den : Int) * DX
  let aY : Int := (E_den : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ + (E_den : Int) * DY
  have haX_nn : 0 ≤ aX := by
    have hlb := tauNum_lower_bound M n X0₁ X0₂ X₁ X₂
    have hD_ge : 216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) ≤ DX := by
      have h50 : (216 : Int) ≤ 50 * (M : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h50
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₁.D)) (Int.natCast_nonneg X0₂.D))
      have e1 : 216 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) =
                216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by ac_rfl
      have e2 : 50 * (M : Int) * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) = DX := by
        simp only [DX]; ac_rfl
      rw [e1, e2] at hmul; exact hmul
    have hnegX : -216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
                 -(216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
      calc -216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
          = (-216 : Int) * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
        _ = -(216 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int))) := Int.neg_mul 216 _
        _ = -(216 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by congr 1; ac_rfl
    rw [hnegX] at hlb
    have hsum_nn : 0 ≤ tauNum M n X0₁ X0₂ X₁ X₂ + DX := by omega
    have := Int.mul_nonneg (Int.natCast_nonneg E_den) hsum_nn
    rw [Int.mul_add] at this; exact this
  have haY_nn : 0 ≤ aY := by
    have hlb := tauNum_lower_bound M n X0₁ X0₂ Y₁ Y₂
    have hD_ge : 216 * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) ≤ DY := by
      have h50 : (216 : Int) ≤ 50 * (M : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h50
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg Y₁.D) (Int.natCast_nonneg Y₂.D)) (Int.natCast_nonneg X0₁.D)) (Int.natCast_nonneg X0₂.D))
      have e1 : 216 * ((Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) =
                216 * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by ac_rfl
      have e2 : 50 * (M : Int) * ((Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) = DY := by
        simp only [DY]; ac_rfl
      rw [e1, e2] at hmul; exact hmul
    have hnegY : -216 * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
                 -(216 * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
      calc -216 * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
          = (-216 : Int) * ((Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
        _ = -(216 * ((Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int))) := Int.neg_mul 216 _
        _ = -(216 * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by congr 1; ac_rfl
    rw [hnegY] at hlb
    have hsum_nn : 0 ≤ tauNum M n X0₁ X0₂ Y₁ Y₂ + DY := by omega
    have := Int.mul_nonneg (Int.natCast_nonneg E_den) hsum_nn
    rw [Int.mul_add] at this; exact this
  -- Cross-multiply `hgt` by `50 * M * X0₁.D * X0₂.D > 0`!
  let C0 : Int := 50 * (M : Int) * (X0₁.D : Int) * (X0₂.D : Int)
  have hC0_pos : 0 < C0 := by
    have : 0 < 50 * M * X0₁.D * X0₂.D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) X0₁.hD) X0₂.hD
    have heq : ((50 * M * X0₁.D * X0₂.D : Nat) : Int) = C0 := by simp only [Int.natCast_mul, C0]; rfl
    rw [← heq]; exact Int.natCast_pos.mpr this
  have hcross : aY * DX + DX * DY < aX * DY := by
    have hm := Int.mul_lt_mul_of_pos_left hgt hC0_pos
    have eL : C0 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ +
                    50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) =
              (E_den : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ * DX + DX * DY := by
      rw [Int.mul_add]; congr 1 <;> (simp only [C0, DX, DY]; ac_rfl)
    have eR : C0 * ((E_den : Int) * (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂) =
              (E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂ * DY := by
      simp only [C0, DY]; ac_rfl
    rw [eL, eR] at hm
    have haX_eq : aX * DY = (E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂ * DY + (E_den : Int) * (DX * DY) := by
      simp only [aX]; rw [Int.add_mul]; congr 1; ac_rfl
    have haY_eq : aY * DX = (E_den : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ * DX + (E_den : Int) * (DX * DY) := by
      simp only [aY]; rw [Int.add_mul]; congr 1; ac_rfl
    omega
  constructor
  · -- Prove `aY / DY < aX / DX`!
    have hqX_nn : 0 ≤ aX / DX := Int.ediv_nonneg haX_nn (by omega)
    have hqY_nn : 0 ≤ aY / DY := Int.ediv_nonneg haY_nn (by omega)
    have hdivX : aX = DX * (aX / DX) + aX % DX := (Int.mul_ediv_add_emod aX DX).symm
    have hremX : aX % DX < DX := Int.emod_lt_of_pos aX hDX_pos
    have hdivY : aY = DY * (aY / DY) + aY % DY := (Int.mul_ediv_add_emod aY DY).symm
    have hremY : 0 ≤ aY % DY := Int.emod_nonneg aY (by omega)
    have h1 : aX * DY < (aX / DX + 1) * (DX * DY) := by
      have hlt : aX < (aX / DX + 1) * DX := by rw [Int.add_mul, Int.one_mul, Int.mul_comm (aX / DX) DX]; omega
      have := Int.mul_lt_mul_of_pos_right hlt hDY_pos
      rwa [Int.mul_assoc] at this
    have h2 : (aY / DY + 1) * (DX * DY) ≤ aY * DX + DX * DY := by
      have hle : (aY / DY) * DY ≤ aY := by rw [Int.mul_comm]; omega
      have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ DX)
      rw [Int.add_mul, Int.one_mul]
      have ea : (aY / DY) * (DX * DY) = (aY / DY) * DY * DX := by ac_rfl
      omega
    have hprod_lt : (aY / DY + 1) * (DX * DY) < (aX / DX + 1) * (DX * DY) := by omega
    have hq_lt : aY / DY < aX / DX := by
      apply Classical.byContradiction; intro hge
      have hge' : aX / DX + 1 ≤ aY / DY + 1 := by omega
      have := Int.mul_le_mul_of_nonneg_right hge' (by exact Int.mul_nonneg (by omega) (by omega) : 0 ≤ DX * DY)
      omega
    unfold tauPot
    change Int.toNat (aY / DY) < Int.toNat (aX / DX)
    omega
  · -- Prove monotone non-increasing `τ(Y₁, Y₂) ≤ τ(X₁, X₂)`!
    have hterm_pos : 0 < 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
      have e : 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Y₁.D : Int) * (Y₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
               DX * ((Y₁.D : Int) * (Y₂.D : Int)) := by simp only [DX]; ac_rfl
      rw [e]; exact Int.mul_pos hDX_pos (Int.mul_pos (Int.natCast_pos.mpr Y₁.hD) (Int.natCast_pos.mpr Y₂.hD))
    have hmul_lt : (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂) <
                   (E_den : Int) * ((Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂) := by
      have e1 : (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂) =
                (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ := by ac_rfl
      have e2 : (E_den : Int) * ((Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂) =
                (E_den : Int) * (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ := by ac_rfl
      omega
    apply Classical.byContradiction; intro hlt
    have hge : (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
               (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ := by omega
    have := Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg E_den)
    omega

/-! ## 2. Exact Ruzsa Distance Contraction & 4-Fold Sum Bounds (from `entNum_triple_sum_f2`) -/

/-- **Ruzsa Distance Contraction for Independent Sums (`ruzsaNum_conv_left_le`):**
    `d_M[A ⊕ B; C] ≤ d_M[A; C] + (1/2) (H_M[A ⊕ B] - H_M[A]) + 6/M`! -/
theorem ruzsaNum_conv_left_le (M n : Nat) (A B C : Dist (2 ^ n)) :
    ruzsaNum M n (Dist.convF2 n A B) C ≤
    (B.D : Int) * ruzsaNum M n A C +
    (C.D : Int) * (entNum M (Dist.convF2 n A B) - (B.D : Int) * entNum M A) +
    12 * (A.D : Int) * (B.D : Int) * (C.D : Int) := by
  have h := entNum_triple_sum_f2 M n B A C
  rw [← convF2_swap23_entNum M n B A C] at h
  have hBA : entNum M (Dist.convF2 n B A) = entNum M (Dist.convF2 n A B) := convF2_comm_entNum M n B A
  have hBAC : entNum M (Dist.convF2 n (Dist.convF2 n B A) C) =
              entNum M (Dist.convF2 n (Dist.convF2 n A B) C) := by
    apply entNum_congr; intro z hz
    simp only [Dist.convF2]
    apply sumRangeNat_congr; intro x hx
    congr 1
    exact sumRangeNat_eq_of_bij (n := 2 ^ n)
      (fun b => B.w b * A.w (b ^^^ x)) (fun a => A.w a * B.w (a ^^^ x))
      (fun b => b ^^^ x) (fun a => a ^^^ x)
      (fun _ hb => xor_lt_pow_two hb hx) (fun _ ha => xor_lt_pow_two ha hx)
      (fun b _ => xor_cancel_right b x) (fun a _ => xor_cancel_right a x)
      (fun b _ => by rw [xor_cancel_right, Nat.mul_comm])
  rw [hBA, hBAC] at h
  unfold ruzsaNum
  have hABD : ((Dist.convF2 n A B).D : Int) = (A.D : Int) * (B.D : Int) := Int.natCast_mul A.D B.D
  rw [hABD, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have e1 : (B.D : Int) * (2 * entNum M (Dist.convF2 n A C)) = 2 * ((B.D : Int) * entNum M (Dist.convF2 n A C)) := by ac_rfl
  have e2 : (B.D : Int) * ((C.D : Int) * entNum M A) = (B.D : Int) * (C.D : Int) * entNum M A := by ac_rfl
  have e3 : (C.D : Int) * ((B.D : Int) * entNum M A) = (B.D : Int) * (C.D : Int) * entNum M A := by ac_rfl
  have e4 : (B.D : Int) * ((A.D : Int) * entNum M C) = (A.D : Int) * (B.D : Int) * entNum M C := by ac_rfl
  have e5 : 6 * (B.D : Int) * (A.D : Int) * (C.D : Int) = 6 * ((A.D : Int) * (B.D : Int) * (C.D : Int)) := by ac_rfl
  have e6 : 12 * (A.D : Int) * (B.D : Int) * (C.D : Int) = 12 * ((A.D : Int) * (B.D : Int) * (C.D : Int)) := by ac_rfl
  rw [e1, e2, e3, e4, e6]; rw [e5] at h
  omega

/-- Self-distance bounded by `2 * d_M[X; Y]`:
    `Y.D * (H(X ⊕ X) - X.D * H(X)) ≤ X.D * ruzsaNum(X, Y) + 10 * X.D^2 * Y.D`! -/
theorem entNum_self_conv_sub_le (M n : Nat) (X Y : Dist (2 ^ n)) :
    (Y.D : Int) * (entNum M (Dist.convF2 n X X) - (X.D : Int) * entNum M X) ≤
    (X.D : Int) * ruzsaNum M n X Y + 10 * (X.D : Int) * (X.D : Int) * (Y.D : Int) := by
  have h := entNum_ruzsa_triangle_f2 M n X Y X
  rw [convF2_comm_entNum M n Y X] at h
  unfold ruzsaNum
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have e1 : (X.D : Int) * (2 * entNum M (Dist.convF2 n X Y)) = 2 * ((X.D : Int) * entNum M (Dist.convF2 n X Y)) := by ac_rfl
  have e2 : (X.D : Int) * ((Y.D : Int) * entNum M X) = (Y.D : Int) * ((X.D : Int) * entNum M X) := by ac_rfl
  have e3 : (X.D : Int) * ((X.D : Int) * entNum M Y) = (X.D : Int) * (X.D : Int) * entNum M Y := by ac_rfl
  have e4 : 10 * (X.D : Int) * (Y.D : Int) * (X.D : Int) = 10 * (X.D : Int) * (X.D : Int) * (Y.D : Int) := by ac_rfl
  rw [e1, e2, e3]; rw [e4] at h
  omega

/-- Self-Ruzsa distance bound: `Y.D * ruzsaNum(X, X) ≤ 2 * X.D * ruzsaNum(X, Y) + 20 * X.D^2 * Y.D`! -/
theorem ruzsaNum_self_le_two (M n : Nat) (X Y : Dist (2 ^ n)) :
    (Y.D : Int) * ruzsaNum M n X X ≤
    2 * (X.D : Int) * ruzsaNum M n X Y + 20 * (X.D : Int) * (X.D : Int) * (Y.D : Int) := by
  have h := entNum_self_conv_sub_le M n X Y
  unfold ruzsaNum at h ⊢
  have e1 : 2 * entNum M (Dist.convF2 n X X) - (X.D : Int) * entNum M X - (X.D : Int) * entNum M X =
            2 * (entNum M (Dist.convF2 n X X) - (X.D : Int) * entNum M X) := by omega
  rw [e1]
  have e2 : (Y.D : Int) * (2 * (entNum M (Dist.convF2 n X X) - (X.D : Int) * entNum M X)) =
            2 * ((Y.D : Int) * (entNum M (Dist.convF2 n X X) - (X.D : Int) * entNum M X)) := by ac_rfl
  have e3 : 2 * (X.D : Int) * (2 * entNum M (Dist.convF2 n X Y) - (Y.D : Int) * entNum M X - (X.D : Int) * entNum M Y) =
            2 * ((X.D : Int) * (2 * entNum M (Dist.convF2 n X Y) - (Y.D : Int) * entNum M X - (X.D : Int) * entNum M Y)) := by ac_rfl
  have e4 : 20 * (X.D : Int) * (X.D : Int) * (Y.D : Int) = 2 * (10 * (X.D : Int) * (X.D : Int) * (Y.D : Int)) := by ac_rfl
  rw [e2, e3, e4]; omega

/-- `H(X ⊕ Y) - Y.D * H(X) ≤ ruzsaNum(X, Y) + 4 * X.D * Y.D`! -/
theorem entNum_convF2_sub_left_le (M n : Nat) (X Y : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n X Y) - (Y.D : Int) * entNum M X ≤
    ruzsaNum M n X Y + 4 * (X.D : Int) * (Y.D : Int) := by
  have h := entNum_convF2_ge_left M n Y X
  rw [convF2_comm_entNum M n Y X] at h
  unfold ruzsaNum
  have e : 4 * (Y.D : Int) * (X.D : Int) = 4 * (X.D : Int) * (Y.D : Int) := by ac_rfl
  rw [e] at h; omega

/-- Four-fold sum entropy bound (`H[X₁ ⊕ X₂ ⊕ X̃₁ ⊕ X̃₂] - H[X₁ ⊕ X₂] ≤ 4 d[X₁; X₂] + 26/M`)! -/
theorem entNum_four_sum_le (M n : Nat) (X₁ X₂ : Dist (2 ^ n)) :
    entNum M (Dist.convF2 n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₁ X₂)) -
    (X₁.D : Int) * (X₂.D : Int) * entNum M (Dist.convF2 n X₁ X₂) ≤
    2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
    26 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) := by
  have h1 := entNum_triple_sum_f2 M n (Dist.convF2 n X₁ X₂) X₁ X₂
  rw [← convF2_swap23_entNum M n (Dist.convF2 n X₁ X₂) X₁ X₂] at h1
  have h2 := entNum_triple_sum_f2 M n X₂ X₁ X₁
  rw [← convF2_swap23_entNum M n X₂ X₁ X₁] at h2
  have hS_eq : entNum M (Dist.convF2 n (Dist.convF2 n (Dist.convF2 n X₁ X₂) X₁) X₂) =
               entNum M (Dist.convF2 n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₁ X₂)) := by
    apply entNum_congr; intro w hw
    have hN : 0 < 2 ^ n := Nat.pow_pos (by omega)
    let N := 2 ^ n
    simp only [Dist.convF2]
    have hL : sumRangeNat (fun a => sumRangeNat (fun u => sumRangeNat (fun x1 => X₁.w x1 * X₂.w (x1 ^^^ u)) N * X₁.w (u ^^^ a)) N * X₂.w (a ^^^ w)) N =
              sumRangeNat (fun u => sumRangeNat (fun x1 => X₁.w x1 * X₂.w (x1 ^^^ u)) N *
                sumRangeNat (fun y1 => X₁.w y1 * X₂.w (y1 ^^^ (u ^^^ w))) N) N := by
      have hstep1 : sumRangeNat (fun a => sumRangeNat (fun u => sumRangeNat (fun x1 => X₁.w x1 * X₂.w (x1 ^^^ u)) N * X₁.w (u ^^^ a)) N * X₂.w (a ^^^ w)) N =
                    sumRangeNat (fun a => sumRangeNat (fun u => sumRangeNat (fun x1 => X₁.w x1 * X₂.w (x1 ^^^ u)) N * (X₁.w (u ^^^ a) * X₂.w (a ^^^ w))) N) N :=
        sumRangeNat_congr (fun a _ => by
          rw [← sumRangeNat_mul_right]
          exact sumRangeNat_congr (fun u _ => by rw [Nat.mul_assoc]))
      rw [hstep1, sumRangeNat_swap]
      apply sumRangeNat_congr; intro u hu
      rw [sumRangeNat_mul_left]; congr 1
      exact sumRangeNat_eq_of_bij (n := N) _ _ (fun a => u ^^^ a) (fun y1 => u ^^^ y1)
        (fun _ ha => xor_lt_pow_two hu ha) (fun _ hy1 => xor_lt_pow_two hu hy1)
        (fun a _ => xor_cancel_left u a) (fun y1 _ => xor_cancel_left u y1)
        (fun a _ => by
          congr 1; congr 1
          calc a ^^^ w = a ^^^ (u ^^^ (u ^^^ w)) := by rw [xor_cancel_left]
            _ = (a ^^^ u) ^^^ (u ^^^ w) := by rw [← Nat.xor_assoc]
            _ = (u ^^^ a) ^^^ (u ^^^ w) := by rw [Nat.xor_comm a u])
    exact hL
  have hT_eq : entNum M (Dist.convF2 n (Dist.convF2 n X₂ X₁) X₁) =
               entNum M (Dist.convF2 n (Dist.convF2 n X₁ X₂) X₁) := by
    apply entNum_congr; intro z hz
    simp only [Dist.convF2]
    apply sumRangeNat_congr; intro u hu
    congr 1
    exact sumRangeNat_eq_of_bij (n := 2 ^ n)
      (fun x2 => X₂.w x2 * X₁.w (x2 ^^^ u)) (fun x1 => X₁.w x1 * X₂.w (x1 ^^^ u))
      (fun x2 => x2 ^^^ u) (fun x1 => x1 ^^^ u)
      (fun _ hx2 => xor_lt_pow_two hx2 hu) (fun _ hx1 => xor_lt_pow_two hx1 hu)
      (fun x2 _ => xor_cancel_right x2 u) (fun x1 _ => xor_cancel_right x1 u)
      (fun x2 _ => by rw [xor_cancel_right, Nat.mul_comm])
  rw [hS_eq] at h1
  rw [hT_eq, convF2_comm_entNum M n X₂ X₁] at h2
  have h12D : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
  rw [h12D] at h1
  have hm2 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg X₂.D)
  rw [Int.mul_add, Int.mul_add, Int.mul_add] at hm2
  have hsub := entNum_convF2_sub_left_le M n X₁ X₂
  have hm_sub := Int.mul_le_mul_of_nonneg_left hsub (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D))
  rw [Int.mul_sub, Int.mul_add] at hm_sub
  have hself := entNum_self_conv_sub_le M n X₁ X₂
  have hm_self := Int.mul_le_mul_of_nonneg_left hself (Int.natCast_nonneg X₂.D)
  rw [Int.mul_sub, Int.mul_add] at hm_self
  -- Canonicalize every product!
  have e1 : (X₂.D : Int) * ((X₂.D : Int) * (X₁.D : Int) * entNum M X₁) = ((X₁.D : Int) * (X₂.D : Int)) * (X₂.D : Int) * entNum M X₁ := by ac_rfl
  have e2 : (X₂.D : Int) * ((X₁.D : Int) * entNum M (Dist.convF2 n X₁ X₂)) = ((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂) := by ac_rfl
  have e3 : (X₂.D : Int) * (6 * (X₂.D : Int) * (X₁.D : Int) * (X₁.D : Int)) = 6 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int)) := by ac_rfl
  have e4 : 6 * ((X₁.D : Int) * (X₂.D : Int)) * (X₁.D : Int) * (X₂.D : Int) = 6 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int)) := by ac_rfl
  have e5 : (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * entNum M X₁) = ((X₁.D : Int) * (X₂.D : Int)) * (X₂.D : Int) * entNum M X₁ := by ac_rfl
  have e6 : (X₁.D : Int) * (X₂.D : Int) * (4 * (X₁.D : Int) * (X₂.D : Int)) = 4 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int)) := by ac_rfl
  have e7 : (X₂.D : Int) * ((X₂.D : Int) * entNum M (Dist.convF2 n X₁ X₁)) = (X₂.D : Int) * ((X₂.D : Int) * entNum M (Dist.convF2 n X₁ X₁)) := rfl
  have e8 : (X₂.D : Int) * ((X₂.D : Int) * ((X₁.D : Int) * entNum M X₁)) = ((X₁.D : Int) * (X₂.D : Int)) * (X₂.D : Int) * entNum M X₁ := by ac_rfl
  have e9 : (X₂.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X₂) = (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
  have e10 : (X₂.D : Int) * (10 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) = 10 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int)) := by ac_rfl
  have e11 : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
  have e12 : 26 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) = 26 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int)) := by ac_rfl
  rw [e4] at h1
  rw [e1, e2, e3] at hm2
  rw [e5, e6] at hm_sub
  rw [Int.mul_sub] at hm_self
  rw [e8, e9, e10] at hm_self
  rw [e11, e12]
  omega

/-! ## 3. Fiber-Averaged `τ`-Lower Bounds (`condRuzsa_tau_ge`, `bsg_tau_bound`, `triple_bsg_tau_bound`) -/

/-- Exact fiber-averaged `τ`-lower bound for two independent conditioned pairs `(J, K)`! -/
theorem condRuzsa_tau_ge (M n E_den : Nat) {NZ NW : Nat}
    (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n))
    (hmin : ∀ Y₁ Y₂ : Dist (2 ^ n), tauLePlusEps M n E_den X0₁ X0₂ X₁ X₂ Y₁ Y₂)
    (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW)) :
    (E_den : Int) * (J.D : Int) * (K.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
    (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
      25 * (X0₁.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J K +
      (K.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J (Dist.lift1 X0₁) +
      (J.D : Int) * (X0₁.D : Int) * condRuzsaNum M n K (Dist.lift1 X0₂)
    ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (K.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
  -- Sum `hmin (J.cond2 z) (K.cond2 w)` over all `(z, w) ∈ [0, NZ) × [0, NW)`!
  have hsum :
      sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            (E_den : Int) * ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * tauNum M n X0₁ X0₂ X₁ X₂
          else 0
        else 0) NW) NZ ≤
      sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ (Dist.cond2 J z hz) (Dist.cond2 K w hw) +
            50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * (X0₁.D : Int) * (X0₂.D : Int)
          else 0
        else 0) NW) NZ := by
    apply sumRange_le; intro z _
    apply sumRange_le; intro w _
    by_cases hz : 0 < (Dist.marg2 J).w z
    · by_cases hw : 0 < (Dist.marg2 K).w w
      · simp only [hz, hw, ↓reduceDIte]
        exact hmin (Dist.cond2 J z hz) (Dist.cond2 K w hw)
      · simp only [hz, hw, ↓reduceDIte]; omega
    · simp only [hz, ↓reduceDIte]; omega
  -- Evaluate LHS sum = `E_den * J.D * K.D * tauNum(X₁, X₂)`!
  have hwt_sum : ∀ (c : Int),
      sumRange (fun z => sumRange (fun w =>
        if _ : 0 < (Dist.marg2 J).w z then
          if _ : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * c
          else 0
        else 0) NW) NZ = (J.D : Int) * (K.D : Int) * c := by
    intro c
    have hclean : sumRange (fun z => sumRange (fun w =>
        if _ : 0 < (Dist.marg2 J).w z then
          if _ : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * c
          else 0
        else 0) NW) NZ =
        sumRange (fun z => sumRange (fun w => ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * c) NW) NZ := by
      apply sumRange_congr; intro z _
      apply sumRange_congr; intro w _
      by_cases hz : 0 < (Dist.marg2 J).w z
      · by_cases hw : 0 < (Dist.marg2 K).w w
        · simp only [hz, hw, ↓reduceDIte]
        · have hw0 : (Dist.marg2 K).w w = 0 := by omega
          simp [hz, hw0]
      · have hz0 : (Dist.marg2 J).w z = 0 := by omega
        simp [hz0]
    rw [hclean]
    have hinner : ∀ z, z < NZ →
        sumRange (fun w => ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * c) NW =
        ((Dist.marg2 J).w z : Int) * ((K.D : Int) * c) := by
      intro z _
      have h1 : sumRange (fun w => ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * c) NW =
                sumRange (fun w => ((Dist.marg2 K).w w : Int) * (((Dist.marg2 J).w z : Int) * c)) NW :=
        sumRange_congr (fun w _ => by ac_rfl)
      rw [h1, sumRange_mul_right, sumRange_ofNat, (Dist.marg2 K).hsum]
      change (K.D : Int) * (((Dist.marg2 J).w z : Int) * c) = _; ac_rfl
    rw [sumRange_congr hinner, sumRange_mul_right, sumRange_ofNat, (Dist.marg2 J).hsum]
    change (J.D : Int) * ((K.D : Int) * c) = _; ac_rfl
  have hLHS :
      sumRange (fun z => sumRange (fun w =>
        if _ : 0 < (Dist.marg2 J).w z then
          if _ : 0 < (Dist.marg2 K).w w then
            (E_den : Int) * ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * tauNum M n X0₁ X0₂ X₁ X₂
          else 0
        else 0) NW) NZ =
      (E_den : Int) * (J.D : Int) * (K.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ := by
    have hc : sumRange (fun z => sumRange (fun w =>
        if _ : 0 < (Dist.marg2 J).w z then
          if _ : 0 < (Dist.marg2 K).w w then
            (E_den : Int) * ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * tauNum M n X0₁ X0₂ X₁ X₂
          else 0
        else 0) NW) NZ =
        sumRange (fun z => sumRange (fun w =>
        if _ : 0 < (Dist.marg2 J).w z then
          if _ : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * ((E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂)
          else 0
        else 0) NW) NZ := by
      apply sumRange_congr; intro z _; apply sumRange_congr; intro w _
      by_cases hz : 0 < (Dist.marg2 J).w z
      · by_cases hw : 0 < (Dist.marg2 K).w w
        · simp only [hz, hw, ↓reduceDIte]; ac_rfl
        · simp only [hz, hw, ↓reduceDIte]
      · simp only [hz, ↓reduceDIte]
    rw [hc, hwt_sum]; ac_rfl
  -- Evaluate RHS sum via `condRuzsaNum_eq_sum_fibers` and `condRuzsaNum_lift1_eq_sum_fibers`!
  have hRHS :
      sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ (Dist.cond2 J z hz) (Dist.cond2 K w hw) +
            50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * (X0₁.D : Int) * (X0₂.D : Int)
          else 0
        else 0) NW) NZ =
      (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
        25 * (X0₁.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J K +
        (K.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J (Dist.lift1 X0₁) +
        (J.D : Int) * (X0₁.D : Int) * condRuzsaNum M n K (Dist.lift1 X0₂)
      ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (K.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
    -- Split into the 4 sums cleanly!
    have hsplit : sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ (Dist.cond2 J z hz) (Dist.cond2 K w hw) +
            50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) * (X0₁.D : Int) * (X0₂.D : Int)
          else 0
        else 0) NW) NZ =
        (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) *
          sumRange (fun z => sumRange (fun w =>
            if hz : 0 < (Dist.marg2 J).w z then
              if hw : 0 < (Dist.marg2 K).w w then
                tauNum M n X0₁ X0₂ (Dist.cond2 J z hz) (Dist.cond2 K w hw)
              else 0
            else 0) NW) NZ +
        sumRange (fun z => sumRange (fun w =>
          if _ : 0 < (Dist.marg2 J).w z then
            if _ : 0 < (Dist.marg2 K).w w then
              ((Dist.marg2 J).w z : Int) * ((Dist.marg2 K).w w : Int) *
              (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int))
            else 0
          else 0) NW) NZ := by
      rw [← sumRange_mul_left, ← sumRange_add]
      apply sumRange_congr; intro z _
      rw [← sumRange_mul_left, ← sumRange_add]
      apply sumRange_congr; intro w _
      by_cases hz : 0 < (Dist.marg2 J).w z
      · by_cases hw : 0 < (Dist.marg2 K).w w
        · simp only [hz, hw, ↓reduceDIte]; congr 1; ac_rfl
        · simp only [hz, hw, ↓reduceDIte]; omega
      · simp only [hz, ↓reduceDIte]; omega
    rw [hsplit, hwt_sum]
    have hε : (J.D : Int) * (K.D : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) =
              50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (K.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by ac_rfl
    rw [hε]; congr 1; congr 1
    -- Split `sumRange tauNum` into its 3 pieces!
    have hT1 : sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 J z hz) (Dist.cond2 K w hw)
          else 0
        else 0) NW) NZ =
        25 * (X0₁.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J K := by
      rw [condRuzsaNum_eq_sum_fibers, ← sumRange_mul_left]
      apply sumRange_congr; intro z _; rw [← sumRange_mul_left]
      apply sumRange_congr; intro w _
      by_cases hz : 0 < (Dist.marg2 J).w z
      · by_cases hw : 0 < (Dist.marg2 K).w w
        · simp only [hz, hw, ↓reduceDIte]
        · simp only [hz, hw, ↓reduceDIte]; omega
      · simp only [hz, ↓reduceDIte]; omega
    have hT2 : sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if _ : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 K).w w : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 J z hz) X0₁
          else 0
        else 0) NW) NZ =
        (K.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J (Dist.lift1 X0₁) := by
      rw [condRuzsaNum_lift1_eq_sum_fibers, ← sumRange_mul_left]
      apply sumRange_congr; intro z _
      by_cases hz : 0 < (Dist.marg2 J).w z
      · simp only [hz, ↓reduceDIte]
        have hc : sumRange (fun w => if _ : 0 < (Dist.marg2 K).w w then ((Dist.marg2 K).w w : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 J z hz) X0₁ else 0) NW =
                  sumRange (fun w => ((Dist.marg2 K).w w : Int) * ((X0₂.D : Int) * ruzsaNum M n (Dist.cond2 J z hz) X0₁)) NW :=
          sumRange_congr (fun w _ => by
            by_cases hw : 0 < (Dist.marg2 K).w w
            · simp only [hw, ↓reduceDIte]; ac_rfl
            · have hw0 : (Dist.marg2 K).w w = 0 := by omega
              simp [hw0])
        rw [hc, sumRange_mul_right, sumRange_ofNat, (Dist.marg2 K).hsum]
        change (K.D : Int) * ((X0₂.D : Int) * ruzsaNum M n (Dist.cond2 J z hz) X0₁) = _; ac_rfl
      · simp only [hz, ↓reduceDIte, Int.mul_zero, sumRange_zero]
    have hT3 : sumRange (fun z => sumRange (fun w =>
        if _ : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 J).w z : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 K w hw) X0₂
          else 0
        else 0) NW) NZ =
        (J.D : Int) * (X0₁.D : Int) * condRuzsaNum M n K (Dist.lift1 X0₂) := by
      rw [sumRange_swap, condRuzsaNum_lift1_eq_sum_fibers, ← sumRange_mul_left]
      apply sumRange_congr; intro w _
      by_cases hw : 0 < (Dist.marg2 K).w w
      · simp only [hw, ↓reduceDIte]
        have hc : sumRange (fun z => if _ : 0 < (Dist.marg2 J).w z then ((Dist.marg2 J).w z : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 K w hw) X0₂ else 0) NZ =
                  sumRange (fun z => ((Dist.marg2 J).w z : Int) * ((X0₁.D : Int) * ruzsaNum M n (Dist.cond2 K w hw) X0₂)) NZ :=
          sumRange_congr (fun z _ => by
            by_cases hz : 0 < (Dist.marg2 J).w z
            · simp only [hz, ↓reduceDIte]; ac_rfl
            · have hz0 : (Dist.marg2 J).w z = 0 := by omega
              simp [hz0])
        rw [hc, sumRange_mul_right, sumRange_ofNat, (Dist.marg2 J).hsum]
        change (J.D : Int) * ((X0₁.D : Int) * ruzsaNum M n (Dist.cond2 K w hw) X0₂) = _; ac_rfl
      · simp only [hw, ↓reduceDIte, Int.mul_zero]
        rw [sumRange_congr (g := fun _ => (0 : Int)) (fun _ _ => by split <;> rfl), sumRange_zero]
    rw [← hT1, ← hT2, ← hT3, ← sumRange_add, ← sumRange_add]
    apply sumRange_congr; intro z _
    rw [← sumRange_add, ← sumRange_add]
    apply sumRange_congr; intro w _
    by_cases hz : 0 < (Dist.marg2 J).w z
    · by_cases hw : 0 < (Dist.marg2 K).w w
      · simp only [hz, hw, ↓reduceDIte]; rfl
      · simp only [hz, hw, ↓reduceDIte]; omega
    · simp only [hz, ↓reduceDIte]; omega
  rw [hLHS, hRHS] at hsum; exact hsum

/-- **BSG Fiber-Averaged `τ`-Lower Bound (`bsg_tau_bound`, Zero `QW` Residue!):**
    For ANY joint distribution `J : Dist (2^n * 2^n)` of `(U, V)` with sum `Z = U ⊕ V`,
    summing `hmin (JL.cond2 z) (JR.cond2 z)` with weight `prodExcept W' N z` and cancelling `QW > 0`
    gives an exact, `QW`-free linear lower bound on `J.D * tauNum(X₁, X₂)`! -/
theorem bsg_tau_bound (M n E_den : Nat) (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n))
    (hmin : ∀ Y₁ Y₂ : Dist (2 ^ n), tauLePlusEps M n E_den X0₁ X0₂ X₁ X₂ Y₁ Y₂)
    (J : Dist (2 ^ n * 2 ^ n)) :
    let JL := pairToSumLeft n J
    let Z := Dist.marg2 JL
    (E_den : Int) * (J.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
    (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
      25 * (X0₁.D : Int) * (X0₂.D : Int) *
        (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) -
         6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) +
      (X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ +
        (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) +
        4 * (J.D : Int) * (X0₁.D : Int)) +
      (X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ +
        (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) +
        4 * (J.D : Int) * (X0₂.D : Int))
    ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
  intro JL Z
  let N := 2 ^ n
  let JR := pairToSumRight n J
  let W' : Nat → Nat := fun z => if 0 < Z.w z then Z.w z else 1
  let QW : Nat := prodRangeNat W' N
  have hQW_pos : 0 < QW := by
    have hpos : ∀ m, m ≤ N → 0 < prodRangeNat W' m := by
      intro m hm; induction m with
      | zero => simp [prodRangeNat]
      | succ k ih =>
          simp only [prodRangeNat]
          apply Nat.mul_pos (ih (by omega))
          by_cases h : 0 < Z.w k <;> simp only [W', h, ↓reduceIte] <;> omega
    exact hpos N (Nat.le_refl N)
  have hpe_mul : ∀ z, z < N → 0 < Z.w z → prodExcept W' N z * Z.w z = QW := by
    intro z hz hpos
    have hpe := mul_prodExcept W' hz
    have hW'z : W' z = Z.w z := by simp only [W', hpos, ↓reduceIte]
    rw [hW'z, Nat.mul_comm] at hpe; exact hpe
  -- Step 1: Multiply `hmin (JL.cond2 z) (JR.cond2 z)` by `prodExcept W' N z` and sum over `z < N`!
  have hsum :
      sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ((E_den : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * tauNum M n X0₁ X0₂ X₁ X₂)
          else 0
        else 0) N ≤
      sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * (
              (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ (Dist.cond2 JL z hL) (Dist.cond2 JR z hR) +
              50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * (X0₁.D : Int) * (X0₂.D : Int))
          else 0
        else 0) N := by
    apply sumRange_le; intro z _
    by_cases hL : 0 < (Dist.marg2 JL).w z
    · by_cases hR : 0 < (Dist.marg2 JR).w z
      · simp only [hL, hR, ↓reduceDIte]
        exact Int.mul_le_mul_of_nonneg_left (hmin (Dist.cond2 JL z hL) (Dist.cond2 JR z hR)) (Int.natCast_nonneg _)
      · simp only [hL, hR, ↓reduceDIte]; omega
    · simp only [hL, ↓reduceDIte]; omega
  -- Step 2: Evaluate LHS = `QW * (E_den * J.D * tauNum(X₁, X₂))`!
  have hwt_z : ∀ (c : Int),
      sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * c
          else 0
        else 0) N = (QW : Int) * (J.D : Int) * c := by
    intro c
    have hc : sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * c
          else 0
        else 0) N =
        sumRange (fun z => (Z.w z : Int) * ((QW : Int) * c)) N := by
      apply sumRange_congr; intro z hz
      have hmR : (Dist.marg2 JR).w z = Z.w z := pairToSumRight_marg2_w n J hz
      by_cases hL : 0 < Z.w z
      · have hL' : 0 < (Dist.marg2 JL).w z := hL
        have hR' : 0 < (Dist.marg2 JR).w z := by rw [hmR]; exact hL
        simp only [hL', hR', ↓reduceDIte]
        have hDL : (Dist.cond2 JL z hL').D = Z.w z := rfl
        have hDR : (Dist.cond2 JR z hR').D = Z.w z := hmR
        have hpe_int : (prodExcept W' N z : Int) * (Z.w z : Int) = (QW : Int) := by
          exact_mod_cast hpe_mul z hz hL
        rw [hDL, hDR, hpe_int]; ac_rfl
      · have hL' : ¬ 0 < (Dist.marg2 JL).w z := hL
        have hZ0 : Z.w z = 0 := by omega
        simp [hL', hZ0]
    rw [hc, sumRange_mul_right, sumRange_ofNat, Z.hsum]
    change (J.D : Int) * ((QW : Int) * c) = _; ac_rfl
  have hLHS : sumRange (fun z =>
      if hL : 0 < (Dist.marg2 JL).w z then
        if hR : 0 < (Dist.marg2 JR).w z then
          (prodExcept W' N z : Int) * ((E_den : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * tauNum M n X0₁ X0₂ X₁ X₂)
        else 0
      else 0) N = (QW : Int) * ((E_den : Int) * (J.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂) := by
    have hc : sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ((E_den : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * tauNum M n X0₁ X0₂ X₁ X₂)
          else 0
        else 0) N =
        sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * ((E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂)
          else 0
        else 0) N := by
      apply sumRange_congr; intro z _
      by_cases hL : 0 < (Dist.marg2 JL).w z
      · by_cases hR : 0 < (Dist.marg2 JR).w z
        · simp only [hL, hR, ↓reduceDIte]; ac_rfl
        · simp only [hL, hR, ↓reduceDIte]
      · simp only [hL, ↓reduceDIte]
    rw [hc, hwt_z]; ac_rfl
  -- Step 3: Bound RHS using `entropic_bsg_f2` and `condRuzsaNum_lift1_le` on `JL`, `JR`!
  have hbsg := entropic_bsg_f2 M n J
  dsimp only [] at hbsg
  have hJL_m1 : ∀ a, a < N → (Dist.marg1 JL).w a = (Dist.marg1 J).w a := by
    intro a ha
    have hN : 0 < N := Nat.pow_pos (by omega)
    simp only [Dist.marg1, JL, pairToSumLeft]
    have hc : sumRangeNat (fun z => J.w ((a * N + z) / N * N + ((a * N + z) / N ^^^ (a * N + z) % N))) N =
              sumRangeNat (fun z => J.w (a * N + (a ^^^ z))) N :=
      sumRangeNat_congr (fun z hz => by
        have d1 : (a * N + z) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
        have m1 : (a * N + z) % N = z := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        rw [d1, m1])
    rw [hc]
    have hsh := sumRangeNat_xor_shift ha (fun b => J.w (a * N + b))
    have hcm : sumRangeNat (fun z => J.w (a * N + (a ^^^ z))) N = sumRangeNat (fun z => J.w (a * N + (z ^^^ a))) N :=
      sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
    rw [hcm, hsh]
  have hJR_m1 : ∀ b, b < N → (Dist.marg1 JR).w b = (Dist.marg2 J).w b := by
    intro b hb
    have hN : 0 < N := Nat.pow_pos (by omega)
    simp only [Dist.marg1, Dist.marg2, JR, pairToSumRight]
    have hc : sumRangeNat (fun z => J.w (((b * N + z) / N ^^^ (b * N + z) % N) * N + (b * N + z) / N)) N =
              sumRangeNat (fun z => J.w ((b ^^^ z) * N + b)) N :=
      sumRangeNat_congr (fun z hz => by
        have d1 : (b * N + z) / N = b := by rw [Nat.mul_comm b N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
        have m1 : (b * N + z) % N = z := by rw [Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        rw [d1, m1])
    rw [hc]
    have hsh := sumRangeNat_xor_shift hb (fun a => J.w (a * N + b))
    have hcm : sumRangeNat (fun z => J.w ((b ^^^ z) * N + b)) N = sumRangeNat (fun z => J.w ((z ^^^ b) * N + b)) N :=
      sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
    rw [hcm, hsh]
  have hJL_cond : condRuzsaNum M n JL (Dist.lift1 X0₁) ≤
      ruzsaNum M n (Dist.marg1 J) X0₁ +
      (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) +
      4 * (J.D : Int) * (X0₁.D : Int) := by
    have h := condRuzsaNum_lift1_le M n JL X0₁
    have hent1 : entNum M (Dist.marg1 JL) = entNum M (Dist.marg1 J) := entNum_congr M _ _ hJL_m1
    have hruz1 : ruzsaNum M n (Dist.marg1 JL) X0₁ = ruzsaNum M n (Dist.marg1 J) X0₁ := by
      unfold ruzsaNum
      have hD : (Dist.marg1 JL).D = (Dist.marg1 J).D := rfl
      have hconv : entNum M (Dist.convF2 n (Dist.marg1 JL) X0₁) = entNum M (Dist.convF2 n (Dist.marg1 J) X0₁) :=
        entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun a ha => by rw [hJL_m1 a ha]))
      rw [hD, hent1, hconv]
    have hcr := entNum_chain_rule M JL
    rw [pairToSumLeft_entNum] at hcr
    change entNum M J = entNum M Z + condEntNum M JL at hcr
    have hJLD : JL.D = J.D := rfl
    rw [hruz1, hent1, hJLD] at h
    have hsub : entNum M (Dist.marg1 J) - condEntNum M JL = entNum M (Dist.marg1 J) - entNum M J + entNum M Z := by omega
    rw [hsub] at h; exact h
  have hJR_cond : condRuzsaNum M n JR (Dist.lift1 X0₂) ≤
      ruzsaNum M n (Dist.marg2 J) X0₂ +
      (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) +
      4 * (J.D : Int) * (X0₂.D : Int) := by
    have h := condRuzsaNum_lift1_le M n JR X0₂
    have hent1 : entNum M (Dist.marg1 JR) = entNum M (Dist.marg2 J) := entNum_congr M _ _ hJR_m1
    have hruz1 : ruzsaNum M n (Dist.marg1 JR) X0₂ = ruzsaNum M n (Dist.marg2 J) X0₂ := by
      unfold ruzsaNum
      have hD : (Dist.marg1 JR).D = (Dist.marg2 J).D := rfl
      have hconv : entNum M (Dist.convF2 n (Dist.marg1 JR) X0₂) = entNum M (Dist.convF2 n (Dist.marg2 J) X0₂) :=
        entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun b hb => by rw [hJR_m1 b hb]))
      rw [hD, hent1, hconv]
    have hcr := entNum_chain_rule M JR
    have hm2 : entNum M (Dist.marg2 JR) = entNum M Z := entNum_congr M _ _ (fun z hz => pairToSumRight_marg2_w n J hz)
    rw [pairToSumRight_entNum, hm2] at hcr
    have hJRD : JR.D = J.D := rfl
    rw [hruz1, hent1, hJRD] at h
    have hsub : entNum M (Dist.marg2 J) - condEntNum M JR = entNum M (Dist.marg2 J) - entNum M J + entNum M Z := by omega
    rw [hsub] at h; exact h
  -- Rewrite RHS sum of `hsum` into the 4 pieces!
  have hRHS_eq : sumRange (fun z =>
      if hL : 0 < (Dist.marg2 JL).w z then
        if hR : 0 < (Dist.marg2 JR).w z then
          (prodExcept W' N z : Int) * (
            (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ (Dist.cond2 JL z hL) (Dist.cond2 JR z hR) +
            50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * (X0₁.D : Int) * (X0₂.D : Int))
        else 0
      else 0) N =
      (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
        25 * (X0₁.D : Int) * (X0₂.D : Int) *
          sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR) else 0 else 0) N +
        (QW : Int) * (X0₂.D : Int) * condRuzsaNum M n JL (Dist.lift1 X0₁) +
        (QW : Int) * (X0₁.D : Int) * condRuzsaNum M n JR (Dist.lift1 X0₂)
      ) + (QW : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
    have hT2 : sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
        (prodExcept W' N z : Int) * (((Dist.cond2 JR z hR).D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL) X0₁) else 0 else 0) N =
        (QW : Int) * (X0₂.D : Int) * condRuzsaNum M n JL (Dist.lift1 X0₁) := by
      rw [condRuzsaNum_lift1_eq_sum_fibers, ← sumRange_mul_left]
      apply sumRange_congr; intro z hz
      have hmR : (Dist.marg2 JR).w z = Z.w z := pairToSumRight_marg2_w n J hz
      by_cases hL : 0 < Z.w z
      · have hL' : 0 < (Dist.marg2 JL).w z := hL
        have hR' : 0 < (Dist.marg2 JR).w z := by rw [hmR]; exact hL
        simp only [hL', hR', ↓reduceDIte]
        have hDR : (Dist.cond2 JR z hR').D = Z.w z := hmR
        have hpe_int : (prodExcept W' N z : Int) * (Z.w z : Int) = (QW : Int) := by exact_mod_cast hpe_mul z hz hL
        rw [hDR]
        calc (prodExcept W' N z : Int) * ((Z.w z : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL') X0₁)
            = ((prodExcept W' N z : Int) * (Z.w z : Int)) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL') X0₁ := by ac_rfl
          _ = (QW : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL') X0₁ := by rw [hpe_int]
      · have hL' : ¬ 0 < (Dist.marg2 JL).w z := hL
        simp only [hL', ↓reduceDIte, Int.mul_zero]
    have hT3 : sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
        (prodExcept W' N z : Int) * (((Dist.cond2 JL z hL).D : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 JR z hR) X0₂) else 0 else 0) N =
        (QW : Int) * (X0₁.D : Int) * condRuzsaNum M n JR (Dist.lift1 X0₂) := by
      rw [condRuzsaNum_lift1_eq_sum_fibers, ← sumRange_mul_left]
      apply sumRange_congr; intro z hz
      have hmR : (Dist.marg2 JR).w z = Z.w z := pairToSumRight_marg2_w n J hz
      by_cases hL : 0 < Z.w z
      · have hL' : 0 < (Dist.marg2 JL).w z := hL
        have hR' : 0 < (Dist.marg2 JR).w z := by rw [hmR]; exact hL
        simp only [hL', hR', ↓reduceDIte]
        have hDL : (Dist.cond2 JL z hL').D = Z.w z := rfl
        have hpe_int : (prodExcept W' N z : Int) * (Z.w z : Int) = (QW : Int) := by exact_mod_cast hpe_mul z hz hL
        rw [hDL]
        calc (prodExcept W' N z : Int) * ((Z.w z : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 JR z hR') X0₂)
            = ((prodExcept W' N z : Int) * (Z.w z : Int)) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 JR z hR') X0₂ := by ac_rfl
          _ = (QW : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 JR z hR') X0₂ := by rw [hpe_int]
      · have hL' : ¬ 0 < (Dist.marg2 JL).w z := hL
        have hR' : ¬ 0 < (Dist.marg2 JR).w z := by rw [hmR]; exact hL
        simp only [hL', hR', ↓reduceDIte, Int.mul_zero]
    have hT4 : sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
        (prodExcept W' N z : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) else 0 else 0) N =
        (QW : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
      have hc : sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
          (prodExcept W' N z : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) else 0 else 0) N =
          sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
          (prodExcept W' N z : Int) * ((Dist.cond2 JL z hL).D : Int) * ((Dist.cond2 JR z hR).D : Int) *
          (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) else 0 else 0) N := by
        apply sumRange_congr; intro z _
        by_cases hL : 0 < (Dist.marg2 JL).w z
        · by_cases hR : 0 < (Dist.marg2 JR).w z
          · simp only [hL, hR, ↓reduceDIte]; ac_rfl
          · simp only [hL, hR, ↓reduceDIte]
        · simp only [hL, ↓reduceDIte]
      rw [hc, hwt_z]; ac_rfl
    rw [← hT2, ← hT3, ← hT4, ← sumRange_mul_left, ← sumRange_add, ← sumRange_add, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr; intro z _
    by_cases hL : 0 < (Dist.marg2 JL).w z
    · by_cases hR : 0 < (Dist.marg2 JR).w z
      · simp only [hL, hR, ↓reduceDIte]
        unfold tauNum
        simp only [Int.mul_add]
        have a1 : (prodExcept W' N z : Int) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR))) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ((prodExcept W' N z : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR))) := by ac_rfl
        have a2 : (prodExcept W' N z : Int) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((Dist.cond2 JR z hR).D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL) X0₁)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((prodExcept W' N z : Int) * (((Dist.cond2 JR z hR).D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.cond2 JL z hL) X0₁)) := by ac_rfl
        have a3 : (prodExcept W' N z : Int) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((Dist.cond2 JL z hL).D : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 JR z hR) X0₂)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((prodExcept W' N z : Int) * (((Dist.cond2 JL z hL).D : Int) * (X0₁.D : Int) * ruzsaNum M n (Dist.cond2 JR z hR) X0₂)) := by ac_rfl
        rw [a1, a2, a3]
      · simp only [hL, hR, ↓reduceDIte]; omega
    · simp only [hL, ↓reduceDIte]; omega
  rw [hLHS, hRHS_eq] at hsum
  -- Combine `hbsg`, `hJL_cond`, `hJR_cond` and cancel `QW > 0`!
  change sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
      (prodExcept W' N z : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR) else 0 else 0) N ≤
      (QW : Int) * (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) - 6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) at hbsg
  have hEX_nn : (0 : Int) ≤ (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)
  have hm_bsg := Int.mul_le_mul_of_nonneg_left hbsg
    (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (Int.natCast_nonneg X0₁.D)) (Int.natCast_nonneg X0₂.D))
  have hm_JL := Int.mul_le_mul_of_nonneg_left hJL_cond (Int.mul_nonneg (Int.natCast_nonneg QW) (Int.natCast_nonneg X0₂.D))
  have hm_JR := Int.mul_le_mul_of_nonneg_left hJR_cond (Int.mul_nonneg (Int.natCast_nonneg QW) (Int.natCast_nonneg X0₁.D))
  have hmid :
      25 * (X0₁.D : Int) * (X0₂.D : Int) *
        sumRange (fun z => if hL : 0 < (Dist.marg2 JL).w z then if hR : 0 < (Dist.marg2 JR).w z then
          (prodExcept W' N z : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR) else 0 else 0) N +
      (QW : Int) * (X0₂.D : Int) * condRuzsaNum M n JL (Dist.lift1 X0₁) +
      (QW : Int) * (X0₁.D : Int) * condRuzsaNum M n JR (Dist.lift1 X0₂) ≤
      (QW : Int) * (
        25 * (X0₁.D : Int) * (X0₂.D : Int) *
          (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) -
           6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) +
        (X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ +
          (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) +
          4 * (J.D : Int) * (X0₁.D : Int)) +
        (X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ +
          (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) +
          4 * (J.D : Int) * (X0₂.D : Int))) := by
    rw [Int.mul_add, Int.mul_add]
    have e1 : 25 * (X0₁.D : Int) * (X0₂.D : Int) * ((QW : Int) * (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) - 6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int))) =
              (QW : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) - 6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int))) := by ac_rfl
    have e2 : (QW : Int) * (X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ + (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) + 4 * (J.D : Int) * (X0₁.D : Int)) =
              (QW : Int) * ((X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ + (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) + 4 * (J.D : Int) * (X0₁.D : Int))) := by ac_rfl
    have e3 : (QW : Int) * (X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ + (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) + 4 * (J.D : Int) * (X0₂.D : Int)) =
              (QW : Int) * ((X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ + (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) + 4 * (J.D : Int) * (X0₂.D : Int))) := by ac_rfl
    rw [e1] at hm_bsg; rw [e2] at hm_JL; rw [e3] at hm_JR
    omega
  have hm_mid := Int.mul_le_mul_of_nonneg_left hmid hEX_nn
  have hQW_le : (QW : Int) * ((E_den : Int) * (J.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂) ≤
      (QW : Int) * (
        (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
          25 * (X0₁.D : Int) * (X0₂.D : Int) *
            (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) -
             6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) +
          (X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ +
            (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) +
            4 * (J.D : Int) * (X0₁.D : Int)) +
          (X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ +
            (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) +
            4 * (J.D : Int) * (X0₂.D : Int))
        ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (J.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
    rw [Int.mul_add]
    have ea : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((QW : Int) *
        (25 * (X0₁.D : Int) * (X0₂.D : Int) *
          (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) -
           6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) +
        (X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ +
          (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) +
          4 * (J.D : Int) * (X0₁.D : Int)) +
        (X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ +
          (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) +
          4 * (J.D : Int) * (X0₂.D : Int)))) =
        (QW : Int) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) *
        (25 * (X0₁.D : Int) * (X0₂.D : Int) *
          (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) -
           6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) +
        (X0₂.D : Int) * (ruzsaNum M n (Dist.marg1 J) X0₁ +
          (X0₁.D : Int) * (entNum M (Dist.marg1 J) - entNum M J + entNum M Z) +
          4 * (J.D : Int) * (X0₁.D : Int)) +
        (X0₁.D : Int) * (ruzsaNum M n (Dist.marg2 J) X0₂ +
          (X0₂.D : Int) * (entNum M (Dist.marg2 J) - entNum M J + entNum M Z) +
          4 * (J.D : Int) * (X0₂.D : Int)))) := by ac_rfl
    rw [ea] at hm_mid; omega
  -- Cancel `(QW : Int) > 0`!
  exact le_of_mul_pos_left (Int.natCast_pos.mpr hQW_pos) hQW_le

/-- **One-Shot Triple BSG `τ`-Bound over `S`-Fibers (`triple_bsg_tau_bound`):**
    For ANY coupling `Ω : Dist NΩ` and 4 `𝔽₂ⁿ`-valued observables `(fA, fB, fC, fS)` satisfying
    `fA p ^^^ fB p = fC p ^^^ fS p`, sums `bsg_tau_bound` over every `S = s` fiber of
    `(fA, fB) | (fS = s)` in one reusable theorem! -/
theorem triple_bsg_tau_bound (M n E_den : Nat) {NΩ : Nat}
    (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n))
    (hmin : ∀ Y₁ Y₂ : Dist (2 ^ n), tauLePlusEps M n E_den X0₁ X0₂ X₁ X₂ Y₁ Y₂)
    (Ω : Dist NΩ) (fA fB fC fS : Nat → Nat)
    (hfA : ∀ p, p < NΩ → fA p < 2 ^ n) (hfB : ∀ p, p < NΩ → fB p < 2 ^ n)
    (hfC : ∀ p, p < NΩ → fC p < 2 ^ n) (hfS : ∀ p, p < NΩ → fS p < 2 ^ n)
    (hsum_xor : ∀ p, p < NΩ → fA p ^^^ fB p = fC p ^^^ fS p) :
    let N := 2 ^ n
    let A := Dist.push Ω fA hfA
    let B := Dist.push Ω fB hfB
    let HA := entOf M Ω fA hfA
    let HB := entOf M Ω fB hfB
    let HS := entOf M Ω fS hfS
    let HAS := entOf M Ω (pairFn N fA fS) (pairFn_lt hfA hfS)
    let HBS := entOf M Ω (pairFn N fB fS) (pairFn_lt hfB hfS)
    let HCS := entOf M Ω (pairFn N fC fS) (pairFn_lt hfC hfS)
    let HABS := entOf M Ω (pairFn N (pairFn N fA fB) fS) (pairFn_lt (pairFn_lt hfA hfB) hfS)
    let I_AB_S : Int := HAS + HBS - HS - HABS
    (E_den : Int) * (Ω.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
    (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
      25 * (X0₁.D : Int) * (X0₂.D : Int) *
        (6 * I_AB_S + 4 * (HCS - HS) - 2 * (HAS - HS) - 2 * (HBS - HS) + 40 * (Ω.D : Int)) +
      (X0₂.D : Int) * (ruzsaNum M n A X0₁ +
        (X0₁.D : Int) * (HA - HAS + HS + I_AB_S + HCS - HBS) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
      (X0₁.D : Int) * (ruzsaNum M n B X0₂ +
        (X0₂.D : Int) * (HB - HBS + HS + I_AB_S + HCS - HAS) + 8 * (Ω.D : Int) * (X0₂.D : Int))
    ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
  intro N A B HA HB HS HAS HBS HCS HABS I_AB_S
  have hN : 0 < N := Nat.pow_pos (by omega)
  let J_ABS : Dist ((N * N) * N) := Dist.push Ω (pairFn N (pairFn N fA fB) fS) (pairFn_lt (pairFn_lt hfA hfB) hfS)
  let J_AS  : Dist (N * N) := Dist.push Ω (pairFn N fA fS) (pairFn_lt hfA hfS)
  let J_BS  : Dist (N * N) := Dist.push Ω (pairFn N fB fS) (pairFn_lt hfB hfS)
  let J_CS  : Dist (N * N) := Dist.push Ω (pairFn N fC fS) (pairFn_lt hfC hfS)
  let S_dist : Dist N := Dist.push Ω fS hfS
  -- Helper: marginal of `push Ω (pairFn N g fS)` onto 2nd coord is ALWAYS `S_dist`!
  have hmarg2_pair : ∀ (M1 : Nat) (g : Nat → Nat) (hg : ∀ p, p < NΩ → g p < M1) (s : Nat), s < N →
      (Dist.marg2 (Dist.push Ω (pairFn N g fS) (pairFn_lt hg hfS))).w s = S_dist.w s := by
    intro M1 g hg s hs
    simp only [Dist.marg2, Dist.push, S_dist, pairFn]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro p hp
    have hgp := hg p hp; have hsp := hfS p hp
    have hiff : ∀ x, x < M1 → (g p * N + fS p = x * N + s ↔ x = g p ∧ fS p = s) := by
      intro x _
      constructor
      · intro heq
        have d1 : (g p * N + fS p) / N = g p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have d2 : (x * N + s) / N = x := by rw [Nat.mul_comm x N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have m1 : (g p * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have m2 : (x * N + s) % N = s := by rw [Nat.mul_comm x N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        exact ⟨by rw [← d1, ← d2, heq], by rw [← m1, ← m2, heq]⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    change sumRangeNat (fun x => if g p * N + fS p = x * N + s then Ω.w p else 0) M1 = if fS p = s then Ω.w p else 0
    by_cases hfeq : fS p = s
    · rw [ite_pos'' hfeq]
      have hc : sumRangeNat (fun x => if g p * N + fS p = x * N + s then Ω.w p else 0) M1 =
                sumRangeNat (fun x => if x = g p then Ω.w p else 0) M1 :=
        sumRangeNat_congr (fun x hx => by
          by_cases hx_eq : x = g p
          · have h1 := (hiff x hx).mpr ⟨hx_eq, hfeq⟩; rw [ite_pos'' h1, ite_pos'' hx_eq]
          · have h1 : g p * N + fS p ≠ x * N + s := fun he => hx_eq ((hiff x hx).mp he).1
            rw [ite_neg'' h1, ite_neg'' hx_eq])
      rw [hc, sumRangeNat_delta hgp]
    · rw [ite_neg'' hfeq]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun x hx => by
        have h1 : g p * N + fS p ≠ x * N + s := fun he => hfeq ((hiff x hx).mp he).2
        rw [ite_neg'' h1]), sumRangeNat_zero]
  have hmarg1_pair : ∀ (g : Nat → Nat) (hg : ∀ p, p < NΩ → g p < N) (a : Nat), a < N →
      (Dist.marg1 (Dist.push Ω (pairFn N g fS) (pairFn_lt hg hfS))).w a = (Dist.push Ω g hg).w a := by
    intro g hg a ha
    simp only [Dist.marg1, Dist.push, pairFn]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro p hp
    have hgp := hg p hp; have hsp := hfS p hp
    have hiff : ∀ s, s < N → (g p * N + fS p = a * N + s ↔ s = fS p ∧ g p = a) := by
      intro s hs
      constructor
      · intro heq
        have d1 : (g p * N + fS p) / N = g p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have d2 : (a * N + s) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have m1 : (g p * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have m2 : (a * N + s) % N = s := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        exact ⟨by rw [← m1, ← m2, heq], by rw [← d1, ← d2, heq]⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    change sumRangeNat (fun s => if g p * N + fS p = a * N + s then Ω.w p else 0) N = if g p = a then Ω.w p else 0
    by_cases hgeq : g p = a
    · rw [ite_pos'' hgeq]
      have hc : sumRangeNat (fun s => if g p * N + fS p = a * N + s then Ω.w p else 0) N =
                sumRangeNat (fun s => if s = fS p then Ω.w p else 0) N :=
        sumRangeNat_congr (fun s hs => by
          by_cases hs_eq : s = fS p
          · have h1 := (hiff s hs).mpr ⟨hs_eq, hgeq⟩; rw [ite_pos'' h1, ite_pos'' hs_eq]
          · have h1 : g p * N + fS p ≠ a * N + s := fun he => hs_eq ((hiff s hs).mp he).1
            rw [ite_neg'' h1, ite_neg'' hs_eq])
      rw [hc, sumRangeNat_delta hsp]
    · rw [ite_neg'' hgeq]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun s hs => by
        have h1 : g p * N + fS p ≠ a * N + s := fun he => hgeq ((hiff s hs).mp he).2
        rw [ite_neg'' h1]), sumRangeNat_zero]
  -- Fiberwise identifications for every active `s < N` with `S_dist.w s > 0`!
  have hfib_m1 : ∀ (s : Nat) (hs : s < N) (hpos : 0 < (Dist.marg2 J_ABS).w s) (hposA : 0 < (Dist.marg2 J_AS).w s),
      ∀ a, a < N → (Dist.marg1 (Dist.cond2 J_ABS s hpos)).w a = (Dist.cond2 J_AS s hposA).w a := by
    intro s hs _ _ a ha
    simp only [Dist.marg1, Dist.cond2, J_ABS, J_AS, Dist.push, pairFn]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro p hp
    have hap := hfA p hp; have hbp := hfB p hp; have hsp := hfS p hp
    have hiff : ∀ b, b < N → ((fA p * N + fB p) * N + fS p = (a * N + b) * N + s ↔ b = fB p ∧ fA p * N + fS p = a * N + s) := by
      intro b hb
      constructor
      · intro heq
        have d1 : ((fA p * N + fB p) * N + fS p) / N = fA p * N + fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have d2 : ((a * N + b) * N + s) / N = a * N + b := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have m1 : ((fA p * N + fB p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have m2 : ((a * N + b) * N + s) % N = s := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        have hab : fA p * N + fB p = a * N + b := by rw [← d1, ← d2, heq]
        have hs_eq : fS p = s := by rw [← m1, ← m2, heq]
        have da : (fA p * N + fB p) / N = fA p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hbp, Nat.add_zero]
        have da2 : (a * N + b) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
        have mb : (fA p * N + fB p) % N = fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hbp]
        have mb2 : (a * N + b) % N = b := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        have ha_eq : fA p = a := by rw [← da, ← da2, hab]
        have hb_eq : b = fB p := by rw [← mb, ← mb2, hab]
        exact ⟨hb_eq, by rw [ha_eq, hs_eq]⟩
      · rintro ⟨hb_eq, has_eq⟩
        have da : (fA p * N + fS p) / N = fA p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have da2 : (a * N + s) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have ms : (fA p * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have ms2 : (a * N + s) % N = s := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        have ha_eq : fA p = a := by rw [← da, ← da2, has_eq]
        have hs_eq : fS p = s := by rw [← ms, ← ms2, has_eq]
        rw [ha_eq, hb_eq, hs_eq]
    change sumRangeNat (fun b => if (fA p * N + fB p) * N + fS p = (a * N + b) * N + s then Ω.w p else 0) N =
           if fA p * N + fS p = a * N + s then Ω.w p else 0
    by_cases hcond : fA p * N + fS p = a * N + s
    · rw [ite_pos'' hcond]
      have hc : sumRangeNat (fun b => if (fA p * N + fB p) * N + fS p = (a * N + b) * N + s then Ω.w p else 0) N =
                sumRangeNat (fun b => if b = fB p then Ω.w p else 0) N :=
        sumRangeNat_congr (fun b hb => by
          by_cases hbe : b = fB p
          · have h1 := (hiff b hb).mpr ⟨hbe, hcond⟩; rw [ite_pos'' h1, ite_pos'' hbe]
          · have h1 : (fA p * N + fB p) * N + fS p ≠ (a * N + b) * N + s := fun he => hbe ((hiff b hb).mp he).1
            rw [ite_neg'' h1, ite_neg'' hbe])
      rw [hc, sumRangeNat_delta hbp]
    · rw [ite_neg'' hcond]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun b hb => by
        have h1 : (fA p * N + fB p) * N + fS p ≠ (a * N + b) * N + s := fun he => hcond ((hiff b hb).mp he).2
        rw [ite_neg'' h1]), sumRangeNat_zero]
  have hfib_m2 : ∀ (s : Nat) (hs : s < N) (hpos : 0 < (Dist.marg2 J_ABS).w s) (hposB : 0 < (Dist.marg2 J_BS).w s),
      ∀ b, b < N → (Dist.marg2 (Dist.cond2 J_ABS s hpos)).w b = (Dist.cond2 J_BS s hposB).w b := by
    intro s hs _ _ b hb
    simp only [Dist.marg2, Dist.cond2, J_ABS, J_BS, Dist.push, pairFn]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro p hp
    have hap := hfA p hp; have hbp := hfB p hp; have hsp := hfS p hp
    have hiff : ∀ a, a < N → ((fA p * N + fB p) * N + fS p = (a * N + b) * N + s ↔ a = fA p ∧ fB p * N + fS p = b * N + s) := by
      intro a ha
      constructor
      · intro heq
        have d1 : ((fA p * N + fB p) * N + fS p) / N = fA p * N + fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have d2 : ((a * N + b) * N + s) / N = a * N + b := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have m1 : ((fA p * N + fB p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have m2 : ((a * N + b) * N + s) % N = s := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        have hab : fA p * N + fB p = a * N + b := by rw [← d1, ← d2, heq]
        have hs_eq : fS p = s := by rw [← m1, ← m2, heq]
        have da : (fA p * N + fB p) / N = fA p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hbp, Nat.add_zero]
        have da2 : (a * N + b) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
        have mb : (fA p * N + fB p) % N = fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hbp]
        have mb2 : (a * N + b) % N = b := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        have ha_eq : a = fA p := by rw [← da, ← da2, hab]
        have hb_eq : fB p = b := by rw [← mb, ← mb2, hab]
        exact ⟨ha_eq, by rw [hb_eq, hs_eq]⟩
      · rintro ⟨ha_eq, hbs_eq⟩
        have db : (fB p * N + fS p) / N = fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have db2 : (b * N + s) / N = b := by rw [Nat.mul_comm b N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have ms : (fB p * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have ms2 : (b * N + s) % N = s := by rw [Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        have hb_eq : fB p = b := by rw [← db, ← db2, hbs_eq]
        have hs_eq : fS p = s := by rw [← ms, ← ms2, hbs_eq]
        rw [ha_eq, hb_eq, hs_eq]
    change sumRangeNat (fun a => if (fA p * N + fB p) * N + fS p = (a * N + b) * N + s then Ω.w p else 0) N =
           if fB p * N + fS p = b * N + s then Ω.w p else 0
    by_cases hcond : fB p * N + fS p = b * N + s
    · rw [ite_pos'' hcond]
      have hc : sumRangeNat (fun a => if (fA p * N + fB p) * N + fS p = (a * N + b) * N + s then Ω.w p else 0) N =
                sumRangeNat (fun a => if a = fA p then Ω.w p else 0) N :=
        sumRangeNat_congr (fun a ha => by
          by_cases hae : a = fA p
          · have h1 := (hiff a ha).mpr ⟨hae, hcond⟩; rw [ite_pos'' h1, ite_pos'' hae]
          · have h1 : (fA p * N + fB p) * N + fS p ≠ (a * N + b) * N + s := fun he => hae ((hiff a ha).mp he).1
            rw [ite_neg'' h1, ite_neg'' hae])
      rw [hc, sumRangeNat_delta hap]
    · rw [ite_neg'' hcond]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun a ha => by
        have h1 : (fA p * N + fB p) * N + fS p ≠ (a * N + b) * N + s := fun he => hcond ((hiff a ha).mp he).2
        rw [ite_neg'' h1]), sumRangeNat_zero]
  have hfib_Z : ∀ (s : Nat) (hs : s < N) (hpos : 0 < (Dist.marg2 J_ABS).w s) (hposC : 0 < (Dist.marg2 J_CS).w s),
      entNum M (Dist.marg2 (pairToSumLeft n (Dist.cond2 J_ABS s hpos))) = entNum M (Dist.cond2 J_CS s hposC) := by
    intro s hs hpos hposC
    rw [← entNum_shiftF2 M n (Dist.cond2 J_CS s hposC) s hs]
    apply entNum_congr; intro z hz
    rw [pairToSumLeft_marg2_w n (Dist.cond2 J_ABS s hpos) hz]
    simp only [Dist.shiftF2, Dist.cond2, J_ABS, J_CS, Dist.push, pairFn]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro p hp
    have hap := hfA p hp; have hbp := hfB p hp; have hcp := hfC p hp; have hsp := hfS p hp
    have hiff : ∀ a, a < N → ((fA p * N + fB p) * N + fS p = (a * N + (a ^^^ z)) * N + s ↔ a = fA p ∧ fC p * N + fS p = (z ^^^ s) * N + s) := by
      intro a ha
      have haz : a ^^^ z < N := xor_lt_pow_two ha hz
      have hzs : z ^^^ s < N := xor_lt_pow_two hz hs
      constructor
      · intro heq
        have d1 : ((fA p * N + fB p) * N + fS p) / N = fA p * N + fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have d2 : ((a * N + (a ^^^ z)) * N + s) / N = a * N + (a ^^^ z) := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have m1 : ((fA p * N + fB p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have m2 : ((a * N + (a ^^^ z)) * N + s) % N = s := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        have hab : fA p * N + fB p = a * N + (a ^^^ z) := by rw [← d1, ← d2, heq]
        have hs_eq : fS p = s := by rw [← m1, ← m2, heq]
        have da : (fA p * N + fB p) / N = fA p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hbp, Nat.add_zero]
        have da2 : (a * N + (a ^^^ z)) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt haz, Nat.add_zero]
        have mb : (fA p * N + fB p) % N = fB p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hbp]
        have mb2 : (a * N + (a ^^^ z)) % N = a ^^^ z := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt haz]
        have ha_eq : a = fA p := by rw [← da, ← da2, hab]
        have hb_eq : fB p = a ^^^ z := by rw [← mb, ← mb2, hab]
        have hc_eq : fC p = z ^^^ s := by
          have hxor := hsum_xor p hp
          rw [hb_eq, ← ha_eq, xor_cancel_left, hs_eq] at hxor
          have := congrArg (· ^^^ s) hxor; rw [xor_cancel_right] at this; exact this.symm
        exact ⟨ha_eq, by rw [hc_eq, hs_eq]⟩
      · rintro ⟨ha_eq, hcs_eq⟩
        have dc : (fC p * N + fS p) / N = fC p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsp, Nat.add_zero]
        have dc2 : ((z ^^^ s) * N + s) / N = z ^^^ s := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hs, Nat.add_zero]
        have ms : (fC p * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hsp]
        have ms2 : ((z ^^^ s) * N + s) % N = s := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
        have hc_eq : fC p = z ^^^ s := by rw [← dc, ← dc2, hcs_eq]
        have hs_eq : fS p = s := by rw [← ms, ← ms2, hcs_eq]
        have hb_eq : fB p = a ^^^ z := by
          have hxor := hsum_xor p hp
          rw [hc_eq, hs_eq, xor_cancel_right] at hxor
          have := congrArg (fA p ^^^ ·) hxor; rw [xor_cancel_left, ← ha_eq] at this; exact this
        rw [← ha_eq, hb_eq, hs_eq]
    change sumRangeNat (fun a => if (fA p * N + fB p) * N + fS p = (a * N + (a ^^^ z)) * N + s then Ω.w p else 0) N =
           if fC p * N + fS p = (z ^^^ s) * N + s then Ω.w p else 0
    by_cases hcond : fC p * N + fS p = (z ^^^ s) * N + s
    · rw [ite_pos'' hcond]
      have hc : sumRangeNat (fun a => if (fA p * N + fB p) * N + fS p = (a * N + (a ^^^ z)) * N + s then Ω.w p else 0) N =
                sumRangeNat (fun a => if a = fA p then Ω.w p else 0) N :=
        sumRangeNat_congr (fun a ha => by
          by_cases hae : a = fA p
          · have h1 := (hiff a ha).mpr ⟨hae, hcond⟩; rw [ite_pos'' h1, ite_pos'' hae]
          · have h1 : (fA p * N + fB p) * N + fS p ≠ (a * N + (a ^^^ z)) * N + s := fun he => hae ((hiff a ha).mp he).1
            rw [ite_neg'' h1, ite_neg'' hae])
      rw [hc, sumRangeNat_delta hap]
    · rw [ite_neg'' hcond]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun a ha => by
        have h1 : (fA p * N + fB p) * N + fS p ≠ (a * N + (a ^^^ z)) * N + s := fun he => hcond ((hiff a ha).mp he).2
        rw [ite_neg'' h1]), sumRangeNat_zero]
  -- Sum `bsg_tau_bound` over all `s < N` with `0 < S_dist.w s`!
  have hsum_s :
      sumRange (fun s => if hs : 0 < S_dist.w s then (E_den : Int) * (S_dist.w s : Int) * tauNum M n X0₁ X0₂ X₁ X₂ else 0) N ≤
      sumRange (fun s =>
        if hs : 0 < S_dist.w s then
          if hsABS : 0 < (Dist.marg2 J_ABS).w s then
            if hsAS : 0 < (Dist.marg2 J_AS).w s then
              if hsBS : 0 < (Dist.marg2 J_BS).w s then
                if hsCS : 0 < (Dist.marg2 J_CS).w s then
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
                    25 * (X0₁.D : Int) * (X0₂.D : Int) *
                      (4 * entNum M (Dist.cond2 J_AS s hsAS) + 4 * entNum M (Dist.cond2 J_BS s hsBS) -
                       6 * entNum M (Dist.cond2 J_ABS s hsABS) + 4 * entNum M (Dist.cond2 J_CS s hsCS) + 40 * (S_dist.w s : Int)) +
                    (X0₂.D : Int) * (ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ +
                      (X0₁.D : Int) * (entNum M (Dist.cond2 J_AS s hsAS) - entNum M (Dist.cond2 J_ABS s hsABS) + entNum M (Dist.cond2 J_CS s hsCS)) +
                      4 * (S_dist.w s : Int) * (X0₁.D : Int)) +
                    (X0₁.D : Int) * (ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ +
                      (X0₂.D : Int) * (entNum M (Dist.cond2 J_BS s hsBS) - entNum M (Dist.cond2 J_ABS s hsABS) + entNum M (Dist.cond2 J_CS s hsCS)) +
                      4 * (S_dist.w s : Int) * (X0₂.D : Int))
                  ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (S_dist.w s : Int) * (X0₁.D : Int) * (X0₂.D : Int)
                else 0
              else 0
            else 0
          else 0
        else 0) N := by
    apply sumRange_le; intro s hs_lt
    have hmABS : (Dist.marg2 J_ABS).w s = S_dist.w s := hmarg2_pair (N * N) (pairFn N fA fB) (pairFn_lt hfA hfB) s hs_lt
    have hmAS  : (Dist.marg2 J_AS).w s  = S_dist.w s := hmarg2_pair N fA hfA s hs_lt
    have hmBS  : (Dist.marg2 J_BS).w s  = S_dist.w s := hmarg2_pair N fB hfB s hs_lt
    have hmCS  : (Dist.marg2 J_CS).w s  = S_dist.w s := hmarg2_pair N fC hfC s hs_lt
    by_cases hs : 0 < S_dist.w s
    · have hsABS : 0 < (Dist.marg2 J_ABS).w s := by rw [hmABS]; exact hs
      have hsAS  : 0 < (Dist.marg2 J_AS).w s  := by rw [hmAS]; exact hs
      have hsBS  : 0 < (Dist.marg2 J_BS).w s  := by rw [hmBS]; exact hs
      have hsCS  : 0 < (Dist.marg2 J_CS).w s  := by rw [hmCS]; exact hs
      simp only [hs, hsABS, hsAS, hsBS, hsCS, ↓reduceDIte]
      have hb := bsg_tau_bound M n E_den X0₁ X0₂ X₁ X₂ hmin (Dist.cond2 J_ABS s hsABS)
      dsimp only [] at hb
      have hD : (Dist.cond2 J_ABS s hsABS).D = S_dist.w s := hmABS
      have hem1 : entNum M (Dist.marg1 (Dist.cond2 J_ABS s hsABS)) = entNum M (Dist.cond2 J_AS s hsAS) :=
        entNum_congr M _ _ (hfib_m1 s hs_lt hsABS hsAS)
      have hem2 : entNum M (Dist.marg2 (Dist.cond2 J_ABS s hsABS)) = entNum M (Dist.cond2 J_BS s hsBS) :=
        entNum_congr M _ _ (hfib_m2 s hs_lt hsABS hsBS)
      have heZ := hfib_Z s hs_lt hsABS hsCS
      have hrm1 : ruzsaNum M n (Dist.marg1 (Dist.cond2 J_ABS s hsABS)) X0₁ = ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ := by
        unfold ruzsaNum
        have hDm : (Dist.marg1 (Dist.cond2 J_ABS s hsABS)).D = (Dist.cond2 J_AS s hsAS).D := by
          change (Dist.marg2 J_ABS).w s = (Dist.marg2 J_AS).w s; rw [hmABS, hmAS]
        have hconv : entNum M (Dist.convF2 n (Dist.marg1 (Dist.cond2 J_ABS s hsABS)) X0₁) =
                     entNum M (Dist.convF2 n (Dist.cond2 J_AS s hsAS) X0₁) :=
          entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun a ha => by rw [hfib_m1 s hs_lt hsABS hsAS a ha]))
        rw [hDm, hem1, hconv]
      have hrm2 : ruzsaNum M n (Dist.marg2 (Dist.cond2 J_ABS s hsABS)) X0₂ = ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ := by
        unfold ruzsaNum
        have hDm : (Dist.marg2 (Dist.cond2 J_ABS s hsABS)).D = (Dist.cond2 J_BS s hsBS).D := by
          change (Dist.marg2 J_ABS).w s = (Dist.marg2 J_BS).w s; rw [hmABS, hmBS]
        have hconv : entNum M (Dist.convF2 n (Dist.marg2 (Dist.cond2 J_ABS s hsABS)) X0₂) =
                     entNum M (Dist.convF2 n (Dist.cond2 J_BS s hsBS) X0₂) :=
          entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun b hb => by rw [hfib_m2 s hs_lt hsABS hsBS b hb]))
        rw [hDm, hem2, hconv]
      rw [hD, hem1, hem2, heZ, hrm1, hrm2] at hb; exact hb
    · simp only [hs, ↓reduceDIte]; omega
  -- Evaluate LHS and RHS of `hsum_s` using `condEntNum_eq_sum_fibers`, `entNum_chain_rule`, `condRuzsaNum_lift1_le`!
  have hsum_Sw : ∀ (c : Int),
      sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * c else 0) N = (Ω.D : Int) * c := by
    intro c
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * c else 0) N =
              sumRange (fun s => (S_dist.w s : Int) * c) N :=
      sumRange_congr (fun s _ => by
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h0 : S_dist.w s = 0 := by omega
          simp [h0])
    rw [hc, sumRange_mul_right, sumRange_ofNat, S_dist.hsum]; rfl
  have hLHS_s : sumRange (fun s => if _ : 0 < S_dist.w s then (E_den : Int) * (S_dist.w s : Int) * tauNum M n X0₁ X0₂ X₁ X₂ else 0) N =
                (E_den : Int) * (Ω.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ := by
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then (E_den : Int) * (S_dist.w s : Int) * tauNum M n X0₁ X0₂ X₁ X₂ else 0) N =
              sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * ((E_den : Int) * tauNum M n X0₁ X0₂ X₁ X₂) else 0) N :=
      sumRange_congr (fun s _ => by by_cases h : 0 < S_dist.w s <;> simp only [h, ↓reduceDIte] <;> try ac_rfl)
    rw [hc, hsum_Sw]; ac_rfl
  -- Exact fiber sums of `condEntNum` and `condRuzsaNum_lift1`!
  have hAS_fib : sumRange (fun s => if _ : 0 < S_dist.w s then if hsAS : 0 < (Dist.marg2 J_AS).w s then entNum M (Dist.cond2 J_AS s hsAS) else 0 else 0) N = HAS - HS := by
    have hcr := entNum_chain_rule M J_AS
    have hm2 : entNum M (Dist.marg2 J_AS) = HS := entNum_congr M _ _ (hmarg2_pair N fA hfA)
    rw [hm2] at hcr
    have hfib := condEntNum_eq_sum_fibers M J_AS
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then if hsAS : 0 < (Dist.marg2 J_AS).w s then entNum M (Dist.cond2 J_AS s hsAS) else 0 else 0) N =
              sumRange (fun s => if hsAS : 0 < (Dist.marg2 J_AS).w s then entNum M (Dist.cond2 J_AS s hsAS) else 0) N :=
      sumRange_congr (fun s hs_lt => by
        have hm := hmarg2_pair N fA hfA s hs_lt
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h' : ¬ 0 < (Dist.marg2 J_AS).w s := by rw [hm]; exact h
          simp only [h, h', ↓reduceDIte])
    rw [hc, ← hfib]; change condEntNum M J_AS = entNum M J_AS - HS; omega
  have hBS_fib : sumRange (fun s => if _ : 0 < S_dist.w s then if hsBS : 0 < (Dist.marg2 J_BS).w s then entNum M (Dist.cond2 J_BS s hsBS) else 0 else 0) N = HBS - HS := by
    have hcr := entNum_chain_rule M J_BS
    have hm2 : entNum M (Dist.marg2 J_BS) = HS := entNum_congr M _ _ (hmarg2_pair N fB hfB)
    rw [hm2] at hcr
    have hfib := condEntNum_eq_sum_fibers M J_BS
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then if hsBS : 0 < (Dist.marg2 J_BS).w s then entNum M (Dist.cond2 J_BS s hsBS) else 0 else 0) N =
              sumRange (fun s => if hsBS : 0 < (Dist.marg2 J_BS).w s then entNum M (Dist.cond2 J_BS s hsBS) else 0) N :=
      sumRange_congr (fun s hs_lt => by
        have hm := hmarg2_pair N fB hfB s hs_lt
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h' : ¬ 0 < (Dist.marg2 J_BS).w s := by rw [hm]; exact h
          simp only [h, h', ↓reduceDIte])
    rw [hc, ← hfib]; change condEntNum M J_BS = entNum M J_BS - HS; omega
  have hCS_fib : sumRange (fun s => if _ : 0 < S_dist.w s then if hsCS : 0 < (Dist.marg2 J_CS).w s then entNum M (Dist.cond2 J_CS s hsCS) else 0 else 0) N = HCS - HS := by
    have hcr := entNum_chain_rule M J_CS
    have hm2 : entNum M (Dist.marg2 J_CS) = HS := entNum_congr M _ _ (hmarg2_pair N fC hfC)
    rw [hm2] at hcr
    have hfib := condEntNum_eq_sum_fibers M J_CS
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then if hsCS : 0 < (Dist.marg2 J_CS).w s then entNum M (Dist.cond2 J_CS s hsCS) else 0 else 0) N =
              sumRange (fun s => if hsCS : 0 < (Dist.marg2 J_CS).w s then entNum M (Dist.cond2 J_CS s hsCS) else 0) N :=
      sumRange_congr (fun s hs_lt => by
        have hm := hmarg2_pair N fC hfC s hs_lt
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h' : ¬ 0 < (Dist.marg2 J_CS).w s := by rw [hm]; exact h
          simp only [h, h', ↓reduceDIte])
    rw [hc, ← hfib]; change condEntNum M J_CS = entNum M J_CS - HS; omega
  have hABS_fib : sumRange (fun s => if _ : 0 < S_dist.w s then if hsABS : 0 < (Dist.marg2 J_ABS).w s then entNum M (Dist.cond2 J_ABS s hsABS) else 0 else 0) N = HABS - HS := by
    have hcr := entNum_chain_rule M J_ABS
    have hm2 : entNum M (Dist.marg2 J_ABS) = HS := entNum_congr M _ _ (hmarg2_pair (N * N) (pairFn N fA fB) (pairFn_lt hfA hfB))
    rw [hm2] at hcr
    have hfib := condEntNum_eq_sum_fibers M J_ABS
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then if hsABS : 0 < (Dist.marg2 J_ABS).w s then entNum M (Dist.cond2 J_ABS s hsABS) else 0 else 0) N =
              sumRange (fun s => if hsABS : 0 < (Dist.marg2 J_ABS).w s then entNum M (Dist.cond2 J_ABS s hsABS) else 0) N :=
      sumRange_congr (fun s hs_lt => by
        have hm := hmarg2_pair (N * N) (pairFn N fA fB) (pairFn_lt hfA hfB) s hs_lt
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h' : ¬ 0 < (Dist.marg2 J_ABS).w s := by rw [hm]; exact h
          simp only [h, h', ↓reduceDIte])
    rw [hc, ← hfib]; change condEntNum M J_ABS = entNum M J_ABS - HS; omega
  have hAS_ruz : sumRange (fun s => if _ : 0 < S_dist.w s then if hsAS : 0 < (Dist.marg2 J_AS).w s then ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ else 0 else 0) N ≤
      ruzsaNum M n A X0₁ + (X0₁.D : Int) * (HA - HAS + HS) + 4 * (Ω.D : Int) * (X0₁.D : Int) := by
    have h := condRuzsaNum_lift1_le M n J_AS X0₁
    rw [condRuzsaNum_lift1_eq_sum_fibers] at h
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then if hsAS : 0 < (Dist.marg2 J_AS).w s then ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ else 0 else 0) N =
              sumRange (fun s => if hsAS : 0 < (Dist.marg2 J_AS).w s then ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ else 0) N :=
      sumRange_congr (fun s hs_lt => by
        have hm := hmarg2_pair N fA hfA s hs_lt
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h' : ¬ 0 < (Dist.marg2 J_AS).w s := by rw [hm]; exact h
          simp only [h, h', ↓reduceDIte])
    have hem1 : entNum M (Dist.marg1 J_AS) = HA := entNum_congr M _ _ (hmarg1_pair fA hfA)
    have hrm1 : ruzsaNum M n (Dist.marg1 J_AS) X0₁ = ruzsaNum M n A X0₁ := by
      unfold ruzsaNum
      have hDm : (Dist.marg1 J_AS).D = A.D := rfl
      have hconv : entNum M (Dist.convF2 n (Dist.marg1 J_AS) X0₁) = entNum M (Dist.convF2 n A X0₁) :=
        entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun a ha => by rw [hmarg1_pair fA hfA a ha]))
      rw [hDm, hem1, hconv]; rfl
    have hcr := entNum_chain_rule M J_AS
    have hm2 : entNum M (Dist.marg2 J_AS) = HS := entNum_congr M _ _ (hmarg2_pair N fA hfA)
    rw [hm2] at hcr
    change HAS = HS + condEntNum M J_AS at hcr
    have hJD : J_AS.D = Ω.D := rfl
    rw [hc]; rw [hrm1, hem1, hJD] at h
    have hsub : HA - condEntNum M J_AS = HA - HAS + HS := by omega
    rw [hsub] at h; exact h
  have hBS_ruz : sumRange (fun s => if _ : 0 < S_dist.w s then if hsBS : 0 < (Dist.marg2 J_BS).w s then ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ else 0 else 0) N ≤
      ruzsaNum M n B X0₂ + (X0₂.D : Int) * (HB - HBS + HS) + 4 * (Ω.D : Int) * (X0₂.D : Int) := by
    have h := condRuzsaNum_lift1_le M n J_BS X0₂
    rw [condRuzsaNum_lift1_eq_sum_fibers] at h
    have hc : sumRange (fun s => if _ : 0 < S_dist.w s then if hsBS : 0 < (Dist.marg2 J_BS).w s then ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ else 0 else 0) N =
              sumRange (fun s => if hsBS : 0 < (Dist.marg2 J_BS).w s then ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ else 0) N :=
      sumRange_congr (fun s hs_lt => by
        have hm := hmarg2_pair N fB hfB s hs_lt
        by_cases h : 0 < S_dist.w s
        · simp only [h, ↓reduceDIte]
        · have h' : ¬ 0 < (Dist.marg2 J_BS).w s := by rw [hm]; exact h
          simp only [h, h', ↓reduceDIte])
    have hem1 : entNum M (Dist.marg1 J_BS) = HB := entNum_congr M _ _ (hmarg1_pair fB hfB)
    have hrm1 : ruzsaNum M n (Dist.marg1 J_BS) X0₂ = ruzsaNum M n B X0₂ := by
      unfold ruzsaNum
      have hDm : (Dist.marg1 J_BS).D = B.D := rfl
      have hconv : entNum M (Dist.convF2 n (Dist.marg1 J_BS) X0₂) = entNum M (Dist.convF2 n B X0₂) :=
        entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun b hb => by rw [hmarg1_pair fB hfB b hb]))
      rw [hDm, hem1, hconv]; rfl
    have hcr := entNum_chain_rule M J_BS
    have hm2 : entNum M (Dist.marg2 J_BS) = HS := entNum_congr M _ _ (hmarg2_pair N fB hfB)
    rw [hm2] at hcr
    change HBS = HS + condEntNum M J_BS at hcr
    have hJD : J_BS.D = Ω.D := rfl
    rw [hc]; rw [hrm1, hem1, hJD] at h
    have hsub : HB - condEntNum M J_BS = HB - HBS + HS := by omega
    rw [hsub] at h; exact h
  -- Evaluate the RHS sum of `hsum_s` linearly!
  let sA := sumRange (fun s => if _ : 0 < S_dist.w s then if hsAS : 0 < (Dist.marg2 J_AS).w s then entNum M (Dist.cond2 J_AS s hsAS) else 0 else 0) N
  let sB := sumRange (fun s => if _ : 0 < S_dist.w s then if hsBS : 0 < (Dist.marg2 J_BS).w s then entNum M (Dist.cond2 J_BS s hsBS) else 0 else 0) N
  let sC := sumRange (fun s => if _ : 0 < S_dist.w s then if hsCS : 0 < (Dist.marg2 J_CS).w s then entNum M (Dist.cond2 J_CS s hsCS) else 0 else 0) N
  let sAB := sumRange (fun s => if _ : 0 < S_dist.w s then if hsABS : 0 < (Dist.marg2 J_ABS).w s then entNum M (Dist.cond2 J_ABS s hsABS) else 0 else 0) N
  let rA := sumRange (fun s => if _ : 0 < S_dist.w s then if hsAS : 0 < (Dist.marg2 J_AS).w s then ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ else 0 else 0) N
  let rB := sumRange (fun s => if _ : 0 < S_dist.w s then if hsBS : 0 < (Dist.marg2 J_BS).w s then ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ else 0 else 0) N
  have hRHS_s :
      sumRange (fun s =>
        if hs : 0 < S_dist.w s then
          if hsABS : 0 < (Dist.marg2 J_ABS).w s then
            if hsAS : 0 < (Dist.marg2 J_AS).w s then
              if hsBS : 0 < (Dist.marg2 J_BS).w s then
                if hsCS : 0 < (Dist.marg2 J_CS).w s then
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
                    25 * (X0₁.D : Int) * (X0₂.D : Int) *
                      (4 * entNum M (Dist.cond2 J_AS s hsAS) + 4 * entNum M (Dist.cond2 J_BS s hsBS) -
                       6 * entNum M (Dist.cond2 J_ABS s hsABS) + 4 * entNum M (Dist.cond2 J_CS s hsCS) + 40 * (S_dist.w s : Int)) +
                    (X0₂.D : Int) * (ruzsaNum M n (Dist.cond2 J_AS s hsAS) X0₁ +
                      (X0₁.D : Int) * (entNum M (Dist.cond2 J_AS s hsAS) - entNum M (Dist.cond2 J_ABS s hsABS) + entNum M (Dist.cond2 J_CS s hsCS)) +
                      4 * (S_dist.w s : Int) * (X0₁.D : Int)) +
                    (X0₁.D : Int) * (ruzsaNum M n (Dist.cond2 J_BS s hsBS) X0₂ +
                      (X0₂.D : Int) * (entNum M (Dist.cond2 J_BS s hsBS) - entNum M (Dist.cond2 J_ABS s hsABS) + entNum M (Dist.cond2 J_CS s hsCS)) +
                      4 * (S_dist.w s : Int) * (X0₂.D : Int))
                  ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (S_dist.w s : Int) * (X0₁.D : Int) * (X0₂.D : Int)
                else 0
              else 0
            else 0
          else 0
        else 0) N =
      (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
        25 * (X0₁.D : Int) * (X0₂.D : Int) * (4 * sA + 4 * sB - 6 * sAB + 4 * sC + 40 * (Ω.D : Int)) +
        (X0₂.D : Int) * (rA + (X0₁.D : Int) * (sA - sAB + sC) + 4 * (Ω.D : Int) * (X0₁.D : Int)) +
        (X0₁.D : Int) * (rB + (X0₂.D : Int) * (sB - sAB + sC) + 4 * (Ω.D : Int) * (X0₂.D : Int))
      ) + 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
    have hw40 : 40 * (Ω.D : Int) = sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * 40 else 0) N := by rw [hsum_Sw]; ac_rfl
    have hw41 : 4 * (Ω.D : Int) * (X0₁.D : Int) = sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * (4 * (X0₁.D : Int)) else 0) N := by rw [hsum_Sw]; ac_rfl
    have hw42 : 4 * (Ω.D : Int) * (X0₂.D : Int) = sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * (4 * (X0₂.D : Int)) else 0) N := by rw [hsum_Sw]; ac_rfl
    have hw50 : 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
                sumRange (fun s => if _ : 0 < S_dist.w s then (S_dist.w s : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) else 0) N := by
      rw [hsum_Sw]; ac_rfl
    rw [hw40, hw41, hw42, hw50]
    simp only [sA, sB, sC, sAB, rA, rB, ← sumRange_mul_left, ← sumRange_add, ← sumRange_sub]
    apply sumRange_congr; intro s hs_lt
    have hmABS : (Dist.marg2 J_ABS).w s = S_dist.w s := hmarg2_pair (N * N) (pairFn N fA fB) (pairFn_lt hfA hfB) s hs_lt
    have hmAS  : (Dist.marg2 J_AS).w s  = S_dist.w s := hmarg2_pair N fA hfA s hs_lt
    have hmBS  : (Dist.marg2 J_BS).w s  = S_dist.w s := hmarg2_pair N fB hfB s hs_lt
    have hmCS  : (Dist.marg2 J_CS).w s  = S_dist.w s := hmarg2_pair N fC hfC s hs_lt
    by_cases hs : 0 < S_dist.w s
    · have hsABS : 0 < (Dist.marg2 J_ABS).w s := by rw [hmABS]; exact hs
      have hsAS  : 0 < (Dist.marg2 J_AS).w s  := by rw [hmAS]; exact hs
      have hsBS  : 0 < (Dist.marg2 J_BS).w s  := by rw [hmBS]; exact hs
      have hsCS  : 0 < (Dist.marg2 J_CS).w s  := by rw [hmCS]; exact hs
      simp only [hs, hsABS, hsAS, hsBS, hsCS, ↓reduceDIte]
      have t1 : (S_dist.w s : Int) * 40 = 40 * (S_dist.w s : Int) := by ac_rfl
      have t2 : (S_dist.w s : Int) * (4 * (X0₁.D : Int)) = 4 * (S_dist.w s : Int) * (X0₁.D : Int) := by ac_rfl
      have t3 : (S_dist.w s : Int) * (4 * (X0₂.D : Int)) = 4 * (S_dist.w s : Int) * (X0₂.D : Int) := by ac_rfl
      have t4 : (S_dist.w s : Int) * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) =
                50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (S_dist.w s : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by ac_rfl
      rw [t1, t2, t3, t4]
    · simp only [hs, ↓reduceDIte]; omega
  rw [hLHS_s, hRHS_s] at hsum_s
  have hsA_eq : sA = HAS - HS := hAS_fib
  have hsB_eq : sB = HBS - HS := hBS_fib
  have hsC_eq : sC = HCS - HS := hCS_fib
  have hsAB_eq : sAB = HABS - HS := hABS_fib
  rw [hsA_eq, hsB_eq, hsC_eq, hsAB_eq] at hsum_s
  have h1_id : 4 * (HAS - HS) + 4 * (HBS - HS) - 6 * (HABS - HS) + 4 * (HCS - HS) =
               6 * I_AB_S + 4 * (HCS - HS) - 2 * (HAS - HS) - 2 * (HBS - HS) := by simp only [I_AB_S]; omega
  have h2_id : (HAS - HS) - (HABS - HS) + (HCS - HS) = I_AB_S + HCS - HBS := by simp only [I_AB_S]; omega
  have h3_id : (HBS - HS) - (HABS - HS) + (HCS - HS) = I_AB_S + HCS - HAS := by simp only [I_AB_S]; omega
  rw [h1_id, h2_id, h3_id] at hsum_s
  have hEX_nn : (0 : Int) ≤ (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)
  have hm_rA := Int.mul_le_mul_of_nonneg_left hAS_ruz (Int.natCast_nonneg X0₂.D)
  have hm_rB := Int.mul_le_mul_of_nonneg_left hBS_ruz (Int.natCast_nonneg X0₁.D)
  have hbr_le :
      (X0₂.D : Int) * (rA + (X0₁.D : Int) * (I_AB_S + HCS - HBS) + 4 * (Ω.D : Int) * (X0₁.D : Int)) +
      (X0₁.D : Int) * (rB + (X0₂.D : Int) * (I_AB_S + HCS - HAS) + 4 * (Ω.D : Int) * (X0₂.D : Int)) ≤
      (X0₂.D : Int) * (ruzsaNum M n A X0₁ + (X0₁.D : Int) * (HA - HAS + HS + I_AB_S + HCS - HBS) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
      (X0₁.D : Int) * (ruzsaNum M n B X0₂ + (X0₂.D : Int) * (HB - HBS + HS + I_AB_S + HCS - HAS) + 8 * (Ω.D : Int) * (X0₂.D : Int)) := by
    have eA : (X0₂.D : Int) * (ruzsaNum M n A X0₁ + (X0₁.D : Int) * (HA - HAS + HS + I_AB_S + HCS - HBS) + 8 * (Ω.D : Int) * (X0₁.D : Int)) =
              (X0₂.D : Int) * (ruzsaNum M n A X0₁ + (X0₁.D : Int) * (HA - HAS + HS) + 4 * (Ω.D : Int) * (X0₁.D : Int)) +
              (X0₂.D : Int) * ((X0₁.D : Int) * (I_AB_S + HCS - HBS) + 4 * (Ω.D : Int) * (X0₁.D : Int)) := by
      rw [← Int.mul_add]; congr 1
      have h4 : 4 * (Ω.D : Int) * (X0₁.D : Int) = 4 * ((Ω.D : Int) * (X0₁.D : Int)) := by ac_rfl
      have h8 : 8 * (Ω.D : Int) * (X0₁.D : Int) = 8 * ((Ω.D : Int) * (X0₁.D : Int)) := by ac_rfl
      have hi : (X0₁.D : Int) * (HA - HAS + HS + I_AB_S + HCS - HBS) =
                (X0₁.D : Int) * (HA - HAS + HS) + (X0₁.D : Int) * (I_AB_S + HCS - HBS) := by
        rw [← Int.mul_add]; congr 1; omega
      rw [hi, h4, h8]; omega
    have eB : (X0₁.D : Int) * (ruzsaNum M n B X0₂ + (X0₂.D : Int) * (HB - HBS + HS + I_AB_S + HCS - HAS) + 8 * (Ω.D : Int) * (X0₂.D : Int)) =
              (X0₁.D : Int) * (ruzsaNum M n B X0₂ + (X0₂.D : Int) * (HB - HBS + HS) + 4 * (Ω.D : Int) * (X0₂.D : Int)) +
              (X0₁.D : Int) * ((X0₂.D : Int) * (I_AB_S + HCS - HAS) + 4 * (Ω.D : Int) * (X0₂.D : Int)) := by
      rw [← Int.mul_add]; congr 1
      have h4 : 4 * (Ω.D : Int) * (X0₂.D : Int) = 4 * ((Ω.D : Int) * (X0₂.D : Int)) := by ac_rfl
      have h8 : 8 * (Ω.D : Int) * (X0₂.D : Int) = 8 * ((Ω.D : Int) * (X0₂.D : Int)) := by ac_rfl
      have hi : (X0₂.D : Int) * (HB - HBS + HS + I_AB_S + HCS - HAS) =
                (X0₂.D : Int) * (HB - HBS + HS) + (X0₂.D : Int) * (I_AB_S + HCS - HAS) := by
        rw [← Int.mul_add]; congr 1; omega
      rw [hi, h4, h8]; omega
    have eAL : (X0₂.D : Int) * (rA + (X0₁.D : Int) * (I_AB_S + HCS - HBS) + 4 * (Ω.D : Int) * (X0₁.D : Int)) =
               (X0₂.D : Int) * rA + (X0₂.D : Int) * ((X0₁.D : Int) * (I_AB_S + HCS - HBS) + 4 * (Ω.D : Int) * (X0₁.D : Int)) := by
      rw [← Int.mul_add]; congr 1; omega
    have eBL : (X0₁.D : Int) * (rB + (X0₂.D : Int) * (I_AB_S + HCS - HAS) + 4 * (Ω.D : Int) * (X0₂.D : Int)) =
               (X0₁.D : Int) * rB + (X0₁.D : Int) * ((X0₂.D : Int) * (I_AB_S + HCS - HAS) + 4 * (Ω.D : Int) * (X0₂.D : Int)) := by
      rw [← Int.mul_add]; congr 1; omega
    change (X0₂.D : Int) * rA ≤ _ at hm_rA
    change (X0₁.D : Int) * rB ≤ _ at hm_rB
    rw [eA, eB, eAL, eBL]; omega
  have hbr_le' :
      25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I_AB_S + 4 * (HCS - HS) - 2 * (HAS - HS) - 2 * (HBS - HS) + 40 * (Ω.D : Int)) +
      (X0₂.D : Int) * (rA + (X0₁.D : Int) * (I_AB_S + HCS - HBS) + 4 * (Ω.D : Int) * (X0₁.D : Int)) +
      (X0₁.D : Int) * (rB + (X0₂.D : Int) * (I_AB_S + HCS - HAS) + 4 * (Ω.D : Int) * (X0₂.D : Int)) ≤
      25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I_AB_S + 4 * (HCS - HS) - 2 * (HAS - HS) - 2 * (HBS - HS) + 40 * (Ω.D : Int)) +
      (X0₂.D : Int) * (ruzsaNum M n A X0₁ + (X0₁.D : Int) * (HA - HAS + HS + I_AB_S + HCS - HBS) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
      (X0₁.D : Int) * (ruzsaNum M n B X0₂ + (X0₂.D : Int) * (HB - HBS + HS + I_AB_S + HCS - HAS) + 8 * (Ω.D : Int) * (X0₂.D : Int)) := by
    omega
  have hfinal_mul := Int.mul_le_mul_of_nonneg_left hbr_le' hEX_nn
  omega

/-! ## 4. Main GGMT Descent Inequality (`tau_almost_min_implies_small_dist`) -/

/-- **GGMT Almost-Minimality Forces Small Ruzsa Distance (`tau_almost_min_implies_small_dist`):**
    If `(X₁, X₂)` is `(1/E_den)`-almost minimal for `τ_M` (`η = 1/25`), then:
    `260 * E_den * ruzsaNum M n X₁ X₂ ≤ 26550 * M * X₁.D * X₂.D + 2000000 * E_den * X₁.D * X₂.D`!
    Equivalently: `d_M[X₁; X₂] ≤ (13275 / 260) / E_den + (1000000 / 260) / M`! -/
theorem tau_almost_min_implies_small_dist (M n E_den : Nat) (_hE : 0 < E_den)
    (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n))
    (hmin : ∀ Y₁ Y₂ : Dist (2 ^ n), tauLePlusEps M n E_den X0₁ X0₂ X₁ X₂ Y₁ Y₂) :
    1230 * (E_den : Int) * ruzsaNum M n X₁ X₂ ≤
    53100 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) +
    500000 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  -- 4-copy coupling `Ω := (X₁ × X₂) × (X₁ × X₂)` (`Ω.D = X₁.D * X₂.D * X₁.D * X₂.D`)
  let Ω : Dist ((N * N) * (N * N)) := Dist.prod (Dist.prod X₁ X₂) (Dist.prod X₁ X₂)
  let fX1 : Nat → Nat := fun p => (p / (N * N)) / N
  let fX2 : Nat → Nat := fun p => (p / (N * N)) % N
  let fY1 : Nat → Nat := fun p => (p % (N * N)) / N
  let fY2 : Nat → Nat := fun p => (p % (N * N)) % N
  let fT1 : Nat → Nat := fun p => fX1 p ^^^ fX2 p
  let fT2 : Nat → Nat := fun p => fX1 p ^^^ fY1 p
  let fT3 : Nat → Nat := fun p => fX1 p ^^^ fY2 p
  let fS  : Nat → Nat := fun p => (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p)
  have hfX1 : ∀ p, p < (N * N) * (N * N) → fX1 p < N := fun p hp =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp))
  have hfX2 : ∀ p, p < (N * N) * (N * N) → fX2 p < N := fun p _ => Nat.mod_lt _ hN
  have hfY1 : ∀ p, p < (N * N) * (N * N) → fY1 p < N := fun p _ =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hNN)
  have hfY2 : ∀ p, p < (N * N) * (N * N) → fY2 p < N := fun p _ => Nat.mod_lt _ hN
  have hfT1 : ∀ p, p < (N * N) * (N * N) → fT1 p < N := fun p hp => xor_lt_pow_two (hfX1 p hp) (hfX2 p hp)
  have hfT2 : ∀ p, p < (N * N) * (N * N) → fT2 p < N := fun p hp => xor_lt_pow_two (hfX1 p hp) (hfY1 p hp)
  have hfT3 : ∀ p, p < (N * N) * (N * N) → fT3 p < N := fun p hp => xor_lt_pow_two (hfX1 p hp) (hfY2 p hp)
  have hfS  : ∀ p, p < (N * N) * (N * N) → fS  p < N := fun p hp =>
    xor_lt_pow_two (xor_lt_pow_two (hfX1 p hp) (hfX2 p hp)) (xor_lt_pow_two (hfY1 p hp) (hfY2 p hp))
  -- Exact XOR relations between `T₁, T₂, T₃, S`!
  have hT21 : ∀ p, p < (N * N) * (N * N) → fT2 p ^^^ fT1 p = fT3 p ^^^ fS p := by
    intro p _; simp only [fT1, fT2, fT3, fS]
    have hL : (fX1 p ^^^ fY1 p) ^^^ (fX1 p ^^^ fX2 p) = fY1 p ^^^ fX2 p := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc (fY1 p), Nat.xor_comm (fY1 p) (fX1 p), Nat.xor_assoc (fX1 p), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hR : (fX1 p ^^^ fY2 p) ^^^ ((fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p)) = fY1 p ^^^ fX2 p := by
      have hs : (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p) = (fX1 p ^^^ fY2 p) ^^^ (fY1 p ^^^ fX2 p) := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc (fX2 p), Nat.xor_comm (fX2 p) (fY1 p), Nat.xor_assoc (fY1 p),
            Nat.xor_comm (fX2 p) (fY2 p), ← Nat.xor_assoc (fY1 p), Nat.xor_comm (fY1 p) (fY2 p),
            Nat.xor_assoc (fY2 p), ← Nat.xor_assoc]
      rw [hs, xor_cancel_left]
    rw [hL, hR]
  have hT23 : ∀ p, p < (N * N) * (N * N) → fT2 p ^^^ fT3 p = fT1 p ^^^ fS p := by
    intro p _; simp only [fT1, fT2, fT3, fS]
    have hL : (fX1 p ^^^ fY1 p) ^^^ (fX1 p ^^^ fY2 p) = fY1 p ^^^ fY2 p := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc (fY1 p), Nat.xor_comm (fY1 p) (fX1 p), Nat.xor_assoc (fX1 p), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hL, xor_cancel_left]
  have hT31 : ∀ p, p < (N * N) * (N * N) → fT3 p ^^^ fT1 p = fT2 p ^^^ fS p := by
    intro p _; simp only [fT1, fT2, fT3, fS]
    have hL : (fX1 p ^^^ fY2 p) ^^^ (fX1 p ^^^ fX2 p) = fY2 p ^^^ fX2 p := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc (fY2 p), Nat.xor_comm (fY2 p) (fX1 p), Nat.xor_assoc (fX1 p), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hR : (fX1 p ^^^ fY1 p) ^^^ ((fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p)) = fY2 p ^^^ fX2 p := by
      have hs : (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p) = (fX1 p ^^^ fY1 p) ^^^ (fY2 p ^^^ fX2 p) := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc (fX2 p), Nat.xor_comm (fX2 p) (fY1 p), Nat.xor_assoc (fY1 p),
            ← Nat.xor_assoc, Nat.xor_comm (fX2 p) (fY2 p)]
      rw [hs, xor_cancel_left]
    rw [hL, hR]
  let HT1 := entOf M Ω fT1 hfT1
  let HT2 := entOf M Ω fT2 hfT2
  let HT3 := entOf M Ω fT3 hfT3
  let HS  := entOf M Ω fS hfS
  let HT1S := entOf M Ω (pairFn N fT1 fS) (pairFn_lt hfT1 hfS)
  let HT2S := entOf M Ω (pairFn N fT2 fS) (pairFn_lt hfT2 hfS)
  let HT3S := entOf M Ω (pairFn N fT3 fS) (pairFn_lt hfT3 hfS)
  let H21S := entOf M Ω (pairFn N (pairFn N fT2 fT1) fS) (pairFn_lt (pairFn_lt hfT2 hfT1) hfS)
  let H23S := entOf M Ω (pairFn N (pairFn N fT2 fT3) fS) (pairFn_lt (pairFn_lt hfT2 hfT3) hfS)
  let H31S := entOf M Ω (pairFn N (pairFn N fT3 fT1) fS) (pairFn_lt (pairFn_lt hfT3 hfT1) hfS)
  let I1 : Int := HT2S + HT1S - HS - H21S
  let I3 : Int := HT2S + HT3S - HS - H23S
  let I2 : Int := HT3S + HT1S - HS - H31S
  have hΩD : (Ω.D : Int) = (X₁.D : Int) * (X₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) := by
    change (((X₁.D * X₂.D) * (X₁.D * X₂.D) : Nat) : Int) = _; simp only [Int.natCast_mul]; ac_rfl
  have hD12_pos : 0 < X₁.D * X₂.D := Nat.mul_pos X₁.hD X₂.hD
  -- Exact pushforward marginal weights of `T₁`, `T₂`, `T₃`, `S` on `Ω`!
  have hT1_w : ∀ u, u < N → (Dist.push Ω fT1 hfT1).w u = (X₁.D * X₂.D) * (Dist.convF2 n X₁ X₂).w u := by
    intro u hu
    simp only [Dist.push, Dist.prod, Ω, fT1, fX1, fX2]
    change sumRangeNat (fun p => if p / (N * N) / N ^^^ p / (N * N) % N = u
      then (X₁.w (p / (N * N) / N) * X₂.w (p / (N * N) % N)) * (X₁.w (p % (N * N) / N) * X₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
    rw [sumRangeNat_prod (fun p1 p2 => if p1 / N ^^^ p1 % N = u
      then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) (N * N)]
    have hinner : ∀ p1, p1 < N * N →
        sumRangeNat (fun p2 => if p1 / N ^^^ p1 % N = u
          then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
        (if p1 / N ^^^ p1 % N = u then X₁.w (p1 / N) * X₂.w (p1 % N) else 0) * (X₁.D * X₂.D) := by
      intro p1 _
      by_cases h : p1 / N ^^^ p1 % N = u
      · rw [ite_pos'' h, sumRangeNat_congr (fun _ _ => ite_pos'' h _ _), sumRangeNat_mul_left]
        have hsum2 : sumRangeNat (fun p2 => X₁.w (p2 / N) * X₂.w (p2 % N)) (N * N) = X₁.D * X₂.D := (Dist.prod X₁ X₂).hsum
        rw [hsum2]
      · rw [ite_neg'' h, sumRangeNat_congr (fun _ _ => ite_neg'' h _ _), sumRangeNat_zero, Nat.zero_mul]
    rw [sumRangeNat_congr hinner, sumRangeNat_mul_right, Nat.mul_comm]
    congr 1; exact push_xor_eq_convF2 n X₁ X₂ u hu
  have hT2_w : ∀ u, u < N → (Dist.push Ω fT2 hfT2).w u = (X₂.D * X₂.D) * (Dist.convF2 n X₁ X₁).w u := by
    intro u hu
    simp only [Dist.push, Dist.prod, Ω, fT2, fX1, fY1]
    change sumRangeNat (fun p => if p / (N * N) / N ^^^ p % (N * N) / N = u
      then (X₁.w (p / (N * N) / N) * X₂.w (p / (N * N) % N)) * (X₁.w (p % (N * N) / N) * X₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
    rw [sumRangeNat_prod (fun p1 p2 => if p1 / N ^^^ p2 / N = u
      then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) (N * N)]
    rw [sumRangeNat_prod (fun x1 x2 => sumRangeNat (fun p2 => if x1 ^^^ p2 / N = u
      then (X₁.w x1 * X₂.w x2) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N)) N N]
    have h1 : ∀ x1, x1 < N →
        sumRangeNat (fun x2 => sumRangeNat (fun p2 => if x1 ^^^ p2 / N = u
          then (X₁.w x1 * X₂.w x2) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N)) N =
        X₂.D * X₂.D * (X₁.w x1 * X₁.w (x1 ^^^ u)) := by
      intro x1 hx1
      have h2 : ∀ x2, x2 < N →
          sumRangeNat (fun p2 => if x1 ^^^ p2 / N = u
            then (X₁.w x1 * X₂.w x2) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
          X₂.w x2 * (X₂.D * (X₁.w x1 * X₁.w (x1 ^^^ u))) := by
        intro x2 _
        rw [sumRangeNat_prod (fun y1 y2 => if x1 ^^^ y1 = u then (X₁.w x1 * X₂.w x2) * (X₁.w y1 * X₂.w y2) else 0) N N]
        have h3 : ∀ y1, y1 < N →
            sumRangeNat (fun y2 => if x1 ^^^ y1 = u then (X₁.w x1 * X₂.w x2) * (X₁.w y1 * X₂.w y2) else 0) N =
            if y1 = x1 ^^^ u then X₂.w x2 * (X₂.D * (X₁.w x1 * X₁.w (x1 ^^^ u))) else 0 := by
          intro y1 _
          have hiff : x1 ^^^ y1 = u ↔ y1 = x1 ^^^ u := ⟨fun h => by rw [← h, xor_cancel_left], fun h => by rw [h, xor_cancel_left]⟩
          by_cases h : y1 = x1 ^^^ u
          · have h' := hiff.mpr h; rw [ite_pos'' h]
            have hc : sumRangeNat (fun y2 => if x1 ^^^ y1 = u then (X₁.w x1 * X₂.w x2) * (X₁.w y1 * X₂.w y2) else 0) N =
                      sumRangeNat (fun y2 => ((X₁.w x1 * X₂.w x2) * X₁.w (x1 ^^^ u)) * X₂.w y2) N :=
              sumRangeNat_congr (fun y2 _ => by rw [ite_pos'' h', h]; ac_rfl)
            rw [hc, sumRangeNat_mul_left, X₂.hsum]; ac_rfl
          · have h' : x1 ^^^ y1 ≠ u := fun he => h (hiff.mp he)
            rw [ite_neg'' h]
            rw [sumRangeNat_congr (g := fun _ => 0) (fun _ _ => ite_neg'' h' _ _), sumRangeNat_zero]
        rw [sumRangeNat_congr h3, sumRangeNat_delta (xor_lt_pow_two hx1 hu)]
      rw [sumRangeNat_congr h2, sumRangeNat_mul_right, X₂.hsum]; ac_rfl
    rw [sumRangeNat_congr h1, sumRangeNat_mul_left]; rfl
  -- Coordinate swap involution `swap24 : (x1, x2, y1, y2) ↦ (x1, y2, y1, x2)` on `Ω`!
  let swap24 : Nat → Nat := fun p =>
    (fX1 p * N + fY2 p) * (N * N) + (fY1 p * N + fX2 p)
  have hswap_lt : ∀ p, p < (N * N) * (N * N) → swap24 p < (N * N) * (N * N) := fun p hp => by
    have h1 := pairFn_lt hfX1 hfY2 p hp; have h2 := pairFn_lt hfY1 hfX2 p hp
    exact pairFn_lt (fun _ _ => h1) (fun _ _ => h2) p hp
  have hswap_coords : ∀ p, p < (N * N) * (N * N) →
      fX1 (swap24 p) = fX1 p ∧ fX2 (swap24 p) = fY2 p ∧ fY1 (swap24 p) = fY1 p ∧ fY2 (swap24 p) = fX2 p := by
    intro p hp
    have h1 := pairFn_lt hfX1 hfY2 p hp; have h2 := pairFn_lt hfY1 hfX2 p hp
    simp only [pairFn] at h1 h2
    have d0 : swap24 p / (N * N) = fX1 p * N + fY2 p := by
      simp only [swap24]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_div hNN, Nat.div_eq_of_lt h2, Nat.add_zero]
    have m0 : swap24 p % (N * N) = fY1 p * N + fX2 p := by
      simp only [swap24]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [fX1, d0]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfY2 p hp), Nat.add_zero]
    · simp only [fX2, d0]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfY2 p hp)]
    · simp only [fY1, m0]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfX2 p hp), Nat.add_zero]
    · simp only [fY2, m0]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfX2 p hp)]
  have hswap_inv : ∀ p, p < (N * N) * (N * N) → swap24 (swap24 p) = p := by
    intro p hp
    have hc := hswap_coords p hp
    simp only [swap24, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    have r1 : fX1 p * N + fX2 p = p / (N * N) := by simp only [fX1, fX2]; rw [Nat.mul_comm]; exact Nat.div_add_mod (p / (N * N)) N
    have r2 : fY1 p * N + fY2 p = p % (N * N) := by simp only [fY1, fY2]; rw [Nat.mul_comm]; exact Nat.div_add_mod (p % (N * N)) N
    rw [r1, r2, Nat.mul_comm]; exact Nat.div_add_mod p (N * N)
  have hswap_w : ∀ p, p < (N * N) * (N * N) → Ω.w (swap24 p) = Ω.w p := by
    intro p hp
    have hc := hswap_coords p hp
    simp only [Ω, Dist.prod]
    change (X₁.w (fX1 (swap24 p)) * X₂.w (fX2 (swap24 p))) * (X₁.w (fY1 (swap24 p)) * X₂.w (fY2 (swap24 p))) =
           (X₁.w (fX1 p) * X₂.w (fX2 p)) * (X₁.w (fY1 p) * X₂.w (fY2 p))
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; ac_rfl
  have hswap_T : ∀ p, p < (N * N) * (N * N) →
      fT1 (swap24 p) = fT3 p ∧ fT3 (swap24 p) = fT1 p ∧ fT2 (swap24 p) = fT2 p ∧ fS (swap24 p) = fS p := by
    intro p hp
    have hc := hswap_coords p hp
    refine ⟨by simp only [fT1, fT3, hc.1, hc.2.1], by simp only [fT1, fT3, hc.1, hc.2.2.2],
            by simp only [fT2, hc.1, hc.2.2.1], ?_⟩
    simp only [fS, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    rw [Nat.xor_assoc, ← Nat.xor_assoc (fY2 p), Nat.xor_comm (fY2 p) (fY1 p), Nat.xor_assoc (fY1 p),
        Nat.xor_comm (fY2 p) (fX2 p), ← Nat.xor_assoc (fY1 p), Nat.xor_comm (fY1 p) (fX2 p),
        Nat.xor_assoc (fX2 p), ← Nat.xor_assoc]
  -- (A) Exact symmetry: `T₃` has identical distribution to `T₁`, AND `I₃ = I₁` IDENTICALLY!
  have hT3_w : ∀ u, u < N → (Dist.push Ω fT3 hfT3).w u = (X₁.D * X₂.D) * (Dist.convF2 n X₁ X₂).w u := by
    intro u hu
    rw [← hT1_w u hu]
    simp only [Dist.push]
    exact sumRangeNat_eq_of_bij (n := (N * N) * (N * N)) _ _ swap24 swap24 hswap_lt hswap_lt hswap_inv hswap_inv
      (fun p hp => by rw [(hswap_T p hp).1, hswap_w p hp])
  have hI3_eq_I1 : I3 = I1 := by
    have hT3S_eq : HT3S = HT1S := by
      unfold HT3S HT1S entOf; apply entNum_congr; intro q _
      simp only [Dist.push]
      exact sumRangeNat_eq_of_bij (n := (N * N) * (N * N)) _ _ swap24 swap24 hswap_lt hswap_lt hswap_inv hswap_inv
        (fun p hp => by simp only [pairFn, (hswap_T p hp).1, (hswap_T p hp).2.2.2, hswap_w p hp]; rfl)
    have h23S_eq : H23S = H21S := by
      unfold H23S H21S entOf; apply entNum_congr; intro q _
      simp only [Dist.push]
      exact sumRangeNat_eq_of_bij (n := (N * N) * (N * N)) _ _ swap24 swap24 hswap_lt hswap_lt hswap_inv hswap_inv
        (fun p hp => by simp only [pairFn, (hswap_T p hp).1, (hswap_T p hp).2.2.1, (hswap_T p hp).2.2.2, hswap_w p hp]; rfl)
    simp only [I3, I1, hT3S_eq, h23S_eq]
  -- (B) Exact entropy values `HT1S`, `HT2S`, `HT3S`, `HS`!
  have hS_eq : HS = entNum M (Dist.convF2 n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₁ X₂)) := by
    unfold HS entOf; apply entNum_congr; intro s hs
    -- Pushforward of `Ω` under `fS` is `convF2 (convF2 X₁ X₂) (convF2 X₁ X₂)`!
    simp only [Dist.push, Dist.convF2, Dist.prod, Ω, fS, fX1, fX2, fY1, fY2]
    change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p / (N * N) % N) ^^^ (p % (N * N) / N ^^^ p % (N * N) % N) = s
      then (X₁.w (p / (N * N) / N) * X₂.w (p / (N * N) % N)) * (X₁.w (p % (N * N) / N) * X₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
    rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p1 % N) ^^^ (p2 / N ^^^ p2 % N) = s
      then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) (N * N)]
    have hinner : ∀ p1, p1 < N * N →
        sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) ^^^ (p2 / N ^^^ p2 % N) = s
          then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
        (X₁.w (p1 / N) * X₂.w (p1 % N)) * (Dist.convF2 n X₁ X₂).w ((p1 / N ^^^ p1 % N) ^^^ s) := by
      intro p1 hp1
      have hu : p1 / N ^^^ p1 % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp1)) (Nat.mod_lt p1 hN)
      have hc : sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) ^^^ (p2 / N ^^^ p2 % N) = s
          then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
          sumRangeNat (fun p2 => (X₁.w (p1 / N) * X₂.w (p1 % N)) *
            (if p2 / N ^^^ p2 % N = (p1 / N ^^^ p1 % N) ^^^ s then X₁.w (p2 / N) * X₂.w (p2 % N) else 0)) (N * N) :=
        sumRangeNat_congr (fun p2 _ => by
          have hiff : (p1 / N ^^^ p1 % N) ^^^ (p2 / N ^^^ p2 % N) = s ↔ p2 / N ^^^ p2 % N = (p1 / N ^^^ p1 % N) ^^^ s :=
            ⟨fun h => by rw [← h, xor_cancel_left], fun h => by rw [h, xor_cancel_left]⟩
          by_cases h : p2 / N ^^^ p2 % N = (p1 / N ^^^ p1 % N) ^^^ s
          · rw [ite_pos'' (hiff.mpr h), ite_pos'' h]
          · rw [ite_neg'' (fun he => h (hiff.mp he)), ite_neg'' h, Nat.mul_zero])
      rw [hc, sumRangeNat_mul_left]; congr 1
      exact push_xor_eq_convF2 n X₁ X₂ _ (xor_lt_pow_two hu hs)
    rw [sumRangeNat_congr hinner]
    -- Partition `p1 < N * N` by `u = p1 / N ^^^ p1 % N`!
    have hpart : ∀ p1, p1 < N * N →
        (X₁.w (p1 / N) * X₂.w (p1 % N)) * (Dist.convF2 n X₁ X₂).w ((p1 / N ^^^ p1 % N) ^^^ s) =
        sumRangeNat (fun u => if p1 / N ^^^ p1 % N = u then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (Dist.convF2 n X₁ X₂).w (u ^^^ s) else 0) N := by
      intro p1 hp1
      have hu : p1 / N ^^^ p1 % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp1)) (Nat.mod_lt p1 hN)
      have hc : sumRangeNat (fun u => if p1 / N ^^^ p1 % N = u then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (Dist.convF2 n X₁ X₂).w (u ^^^ s) else 0) N =
                sumRangeNat (fun u => if u = p1 / N ^^^ p1 % N then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (Dist.convF2 n X₁ X₂).w ((p1 / N ^^^ p1 % N) ^^^ s) else 0) N :=
        sumRangeNat_congr (fun u _ => by
          by_cases h : u = p1 / N ^^^ p1 % N
          · rw [ite_pos'' h.symm, ite_pos'' h, h]
          · rw [ite_neg'' (fun he => h he.symm), ite_neg'' h])
      rw [hc, sumRangeNat_delta hu]
    rw [sumRangeNat_congr hpart, sumRangeNat_swap]
    apply sumRangeNat_congr; intro u hu
    have hc : sumRangeNat (fun p1 => if p1 / N ^^^ p1 % N = u then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (Dist.convF2 n X₁ X₂).w (u ^^^ s) else 0) (N * N) =
              sumRangeNat (fun p1 => (if p1 / N ^^^ p1 % N = u then X₁.w (p1 / N) * X₂.w (p1 % N) else 0) * (Dist.convF2 n X₁ X₂).w (u ^^^ s)) (N * N) :=
      sumRangeNat_congr (fun p1 _ => by by_cases h : p1 / N ^^^ p1 % N = u <;> simp only [h, ↓reduceIte, Nat.zero_mul])
    rw [hc, sumRangeNat_mul_right]; congr 1
    exact push_xor_eq_convF2 n X₁ X₂ u hu
  -- `HT1S = entNum ((X₁ ⊕ X₂) × (X₁ ⊕ X₂))` and `HT2S = entNum ((X₁ ⊕ X₁) × (X₂ ⊕ X₂))`!
  have hT1S_ge : 2 * ((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂) - (Ω.D : Int) ≤ HT1S := by
    have hbij : HT1S = entNum M (Dist.prod (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₁ X₂)) := by
      let fU2 : Nat → Nat := fun p => fY1 p ^^^ fY2 p
      have hfU2 : ∀ p, p < (N * N) * (N * N) → fU2 p < N := fun p hp => xor_lt_pow_two (hfY1 p hp) (hfY2 p hp)
      have hb1 : HT1S = entOf M Ω (pairFn N fT1 fU2) (pairFn_lt hfT1 hfU2) := by
        apply entOf_eq_of_bij_comp M Ω _ _ (fun r => r / N * N + (r / N ^^^ r % N)) (fun r => r / N * N + (r / N ^^^ r % N))
        · intro r hr
          have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
          have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        · intro r hr
          have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
          have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        · intro p hp
          simp only [pairFn, fT1, fU2, fS]
          have hd : ((fX1 p ^^^ fX2 p) * N + ((fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p))) / N = fX1 p ^^^ fX2 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
          have hm : ((fX1 p ^^^ fX2 p) * N + ((fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p))) % N = (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p) := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
          rw [hd, hm, xor_cancel_left]
        · intro p hp
          simp only [pairFn, fT1, fU2, fS]
          have hd : ((fX1 p ^^^ fX2 p) * N + (fY1 p ^^^ fY2 p)) / N = fX1 p ^^^ fX2 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfU2 p hp), Nat.add_zero]
          have hm : ((fX1 p ^^^ fX2 p) * N + (fY1 p ^^^ fY2 p)) % N = fY1 p ^^^ fY2 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfU2 p hp)]
          rw [hd, hm]
      rw [hb1]; unfold entOf; apply entNum_congr; intro q hq
      have hq1 : q / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
      have hq2 : q % N < N := Nat.mod_lt q hN
      simp only [Dist.push, Dist.prod, Dist.convF2, Ω, pairFn, fT1, fU2, fX1, fX2, fY1, fY2]
      change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p / (N * N) % N) * N + (p % (N * N) / N ^^^ p % (N * N) % N) = q
        then (X₁.w (p / (N * N) / N) * X₂.w (p / (N * N) % N)) * (X₁.w (p % (N * N) / N) * X₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
      rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q
        then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) (N * N)]
      have hsp : ∀ p1 p2, p1 < N * N → p2 < N * N →
          ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q ↔ (p1 / N ^^^ p1 % N = q / N) ∧ (p2 / N ^^^ p2 % N = q % N)) := by
        intro p1 p2 _ hp2
        have h2lt : p2 / N ^^^ p2 % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)) (Nat.mod_lt p2 hN)
        constructor
        · intro heq
          have hd : ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N)) / N = p1 / N ^^^ p1 % N := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt h2lt, Nat.add_zero]
          have hm : ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N)) % N = p2 / N ^^^ p2 % N := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt h2lt]
          exact ⟨by rw [← hd, heq], by rw [← hm, heq]⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2, Nat.mul_comm]; exact Nat.div_add_mod q N
      have hpf : ∀ p1, p1 < N * N →
          sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q
            then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
          (if p1 / N ^^^ p1 % N = q / N then X₁.w (p1 / N) * X₂.w (p1 % N) else 0) *
          sumRangeNat (fun x => X₁.w x * X₂.w (x ^^^ q % N)) N := by
        intro p1 hp1
        by_cases h1 : p1 / N ^^^ p1 % N = q / N
        · rw [ite_pos'' h1]
          have hc : sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q
              then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
              sumRangeNat (fun p2 => (X₁.w (p1 / N) * X₂.w (p1 % N)) *
                (if p2 / N ^^^ p2 % N = q % N then X₁.w (p2 / N) * X₂.w (p2 % N) else 0)) (N * N) :=
            sumRangeNat_congr (fun p2 hp2 => by
              by_cases h2 : p2 / N ^^^ p2 % N = q % N
              · have hp' := (hsp p1 p2 hp1 hp2).mpr ⟨h1, h2⟩; rw [ite_pos'' hp', ite_pos'' h2]
              · have hn' : (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) ≠ q := fun he => h2 ((hsp p1 p2 hp1 hp2).mp he).2
                rw [ite_neg'' hn', ite_neg'' h2, Nat.mul_zero])
          rw [hc, sumRangeNat_mul_left]; congr 1; exact push_xor_eq_convF2 n X₁ X₂ (q % N) hq2
        · rw [ite_neg'' h1, Nat.zero_mul]
          rw [sumRangeNat_congr (g := fun _ => 0) (fun p2 hp2 => by
            have hn' : (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) ≠ q := fun he => h1 ((hsp p1 p2 hp1 hp2).mp he).1
            rw [ite_neg'' hn']), sumRangeNat_zero]
      rw [sumRangeNat_congr hpf, sumRangeNat_mul_right]; congr 1; exact push_xor_eq_convF2 n X₁ X₂ (q / N) hq1
    have hpr := (entNum_prod_bounds M (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₁ X₂)).1
    have hD : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
    rw [hD] at hpr; rw [hbij]
    have eΩ : ((X₁.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e2 : 2 * ((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂) =
              2 * (((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂)) := by ac_rfl
    rw [eΩ] at hpr; rw [e2]; omega
  have hT3S_ge : 2 * ((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂) - (Ω.D : Int) ≤ HT3S := by
    have hT3S_eq : HT3S = HT1S := by
      unfold HT3S HT1S entOf; apply entNum_congr; intro q _
      simp only [Dist.push]
      exact sumRangeNat_eq_of_bij (n := (N * N) * (N * N)) _ _ swap24 swap24 hswap_lt hswap_lt hswap_inv hswap_inv
        (fun p hp => by simp only [pairFn, (hswap_T p hp).1, (hswap_T p hp).2.2.2, hswap_w p hp]; rfl)
    rw [hT3S_eq]; exact hT1S_ge
  have hT2S_ge : (X₂.D : Int) * (X₂.D : Int) * entNum M (Dist.convF2 n X₁ X₁) +
                 (X₁.D : Int) * (X₁.D : Int) * entNum M (Dist.convF2 n X₂ X₂) - (Ω.D : Int) ≤ HT2S := by
    have hbij : HT2S = entNum M (Dist.prod (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) := by
      let fV2 : Nat → Nat := fun p => fX2 p ^^^ fY2 p
      have hfV2 : ∀ p, p < (N * N) * (N * N) → fV2 p < N := fun p hp => xor_lt_pow_two (hfX2 p hp) (hfY2 p hp)
      have hb1 : HT2S = entOf M Ω (pairFn N fT2 fV2) (pairFn_lt hfT2 hfV2) := by
        apply entOf_eq_of_bij_comp M Ω _ _ (fun r => r / N * N + (r / N ^^^ r % N)) (fun r => r / N * N + (r / N ^^^ r % N))
        · intro r hr
          have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
          have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        · intro r hr
          have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
          have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        · intro p hp
          simp only [pairFn, fT2, fV2, fS]
          have hd : ((fX1 p ^^^ fY1 p) * N + ((fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p))) / N = fX1 p ^^^ fY1 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
          have hm : ((fX1 p ^^^ fY1 p) * N + ((fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p))) % N = (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p) := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
          rw [hd, hm]
          have hs : (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p) = (fX1 p ^^^ fY1 p) ^^^ (fX2 p ^^^ fY2 p) := by
            rw [Nat.xor_assoc, ← Nat.xor_assoc (fX2 p), Nat.xor_comm (fX2 p) (fY1 p), Nat.xor_assoc (fY1 p), ← Nat.xor_assoc]
          rw [hs, xor_cancel_left]
        · intro p hp
          simp only [pairFn, fT2, fV2, fS]
          have hd : ((fX1 p ^^^ fY1 p) * N + (fX2 p ^^^ fY2 p)) / N = fX1 p ^^^ fY1 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfV2 p hp), Nat.add_zero]
          have hm : ((fX1 p ^^^ fY1 p) * N + (fX2 p ^^^ fY2 p)) % N = fX2 p ^^^ fY2 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfV2 p hp)]
          rw [hd, hm]
          have hs : (fX1 p ^^^ fY1 p) ^^^ (fX2 p ^^^ fY2 p) = (fX1 p ^^^ fX2 p) ^^^ (fY1 p ^^^ fY2 p) := by
            rw [Nat.xor_assoc, ← Nat.xor_assoc (fY1 p), Nat.xor_comm (fY1 p) (fX2 p), Nat.xor_assoc (fX2 p), ← Nat.xor_assoc]
          rw [hs]
      rw [hb1]; unfold entOf; apply entNum_congr; intro q hq
      have hq1 : q / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
      have hq2 : q % N < N := Nat.mod_lt q hN
      simp only [Dist.push, Dist.prod, Dist.convF2, Ω, pairFn, fT2, fV2, fX1, fX2, fY1, fY2]
      change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p % (N * N) / N) * N + (p / (N * N) % N ^^^ p % (N * N) % N) = q
        then (X₁.w (p / (N * N) / N) * X₂.w (p / (N * N) % N)) * (X₁.w (p % (N * N) / N) * X₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
      rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p2 / N) * N + (p1 % N ^^^ p2 % N) = q
        then (X₁.w (p1 / N) * X₂.w (p1 % N)) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) (N * N)]
      rw [sumRangeNat_prod (fun a1 b1 => sumRangeNat (fun p2 => if (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = q
        then (X₁.w a1 * X₂.w b1) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N)) N N]
      have hinner : ∀ a1, a1 < N → ∀ b1, b1 < N →
          sumRangeNat (fun p2 => if (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = q
            then (X₁.w a1 * X₂.w b1) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
          (X₁.w a1 * X₁.w (a1 ^^^ q / N)) * (X₂.w b1 * X₂.w (b1 ^^^ q % N)) := by
        intro a1 ha1 b1 hb1
        let p20 := (a1 ^^^ q / N) * N + (b1 ^^^ q % N)
        have ha20 : a1 ^^^ q / N < N := xor_lt_pow_two ha1 hq1
        have hb20 : b1 ^^^ q % N < N := xor_lt_pow_two hb1 hq2
        have hp20_lt : p20 < N * N := by
          have hm : ((a1 ^^^ q / N) + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : (a1 ^^^ q / N) + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; simp only [p20]; omega
        have hiff : ∀ p2, p2 < N * N → ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = q ↔ p2 = p20) := by
          intro p2 hp2
          have ha2 : p2 / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)
          have hb2 : p2 % N < N := Nat.mod_lt p2 hN
          constructor
          · intro heq
            have d1 : ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) / N = a1 ^^^ p2 / N := by
              rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (xor_lt_pow_two hb1 hb2), Nat.add_zero]
            have m1 : ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) % N = b1 ^^^ p2 % N := by
              rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (xor_lt_pow_two hb1 hb2)]
            have ha2_eq : p2 / N = a1 ^^^ q / N := by rw [heq] at d1; rw [d1, xor_cancel_left]
            have hb2_eq : p2 % N = b1 ^^^ q % N := by rw [heq] at m1; rw [m1, xor_cancel_left]
            have hrec : p2 / N * N + p2 % N = p2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod p2 N
            rw [← hrec, ha2_eq, hb2_eq]
          · intro heq; rw [heq]
            have d1 : p20 / N = a1 ^^^ q / N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb20, Nat.add_zero]
            have m1 : p20 % N = b1 ^^^ q % N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb20]
            rw [d1, m1, xor_cancel_left, xor_cancel_left, Nat.mul_comm]; exact Nat.div_add_mod q N
        have hc : sumRangeNat (fun p2 => if (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = q
            then (X₁.w a1 * X₂.w b1) * (X₁.w (p2 / N) * X₂.w (p2 % N)) else 0) (N * N) =
            sumRangeNat (fun p2 => if p2 = p20 then (X₁.w a1 * X₁.w (a1 ^^^ q / N)) * (X₂.w b1 * X₂.w (b1 ^^^ q % N)) else 0) (N * N) :=
          sumRangeNat_congr (fun p2 hp2 => by
            by_cases h : p2 = p20
            · have h1 := (hiff p2 hp2).mpr h; rw [ite_pos'' h1, ite_pos'' h, h]
              have d1 : p20 / N = a1 ^^^ q / N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb20, Nat.add_zero]
              have m1 : p20 % N = b1 ^^^ q % N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb20]
              rw [d1, m1]; ac_rfl
            · have h1 : (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) ≠ q := fun he => h ((hiff p2 hp2).mp he)
              rw [ite_neg'' h1, ite_neg'' h])
        rw [hc, sumRangeNat_delta hp20_lt]
      rw [sumRangeNat_congr (fun a1 ha1 => sumRangeNat_congr (fun b1 hb1 => hinner a1 ha1 b1 hb1))]
      have hf : sumRangeNat (fun a1 => sumRangeNat (fun b1 => (X₁.w a1 * X₁.w (a1 ^^^ q / N)) * (X₂.w b1 * X₂.w (b1 ^^^ q % N))) N) N =
                sumRangeNat (fun a1 => (X₁.w a1 * X₁.w (a1 ^^^ q / N)) * sumRangeNat (fun b1 => X₂.w b1 * X₂.w (b1 ^^^ q % N)) N) N :=
        sumRangeNat_congr (fun a1 _ => sumRangeNat_mul_left _ _ _)
      rw [hf, sumRangeNat_mul_right]
    have hpr := (entNum_prod_bounds M (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)).1
    have hD1 : ((Dist.convF2 n X₁ X₁).D : Int) = (X₁.D : Int) * (X₁.D : Int) := Int.natCast_mul X₁.D X₁.D
    have hD2 : ((Dist.convF2 n X₂ X₂).D : Int) = (X₂.D : Int) * (X₂.D : Int) := Int.natCast_mul X₂.D X₂.D
    rw [hD1, hD2] at hpr; rw [hbij]
    have eΩ : ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e1 : (X₂.D : Int) * (X₂.D : Int) * entNum M (Dist.convF2 n X₁ X₁) = ((X₂.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₁) := by ac_rfl
    have e2 : (X₁.D : Int) * (X₁.D : Int) * entNum M (Dist.convF2 n X₂ X₂) = ((X₁.D : Int) * (X₁.D : Int)) * entNum M (Dist.convF2 n X₂ X₂) := by ac_rfl
    omega
  -- (C) Upper bound on `I₁` from `fibring_identity_f2 M n X₁ X₂ X₁ X₂`!
  -- `50 * E_den * I1 ≤ 100 * M * Ω.D + 4 * E_den * X₁.D * X₂.D * ruzsaNum(X₁, X₂) + 400 * E_den * Ω.D`!
  have hI1_le :
      50 * (E_den : Int) * I1 ≤
      100 * (M : Int) * (Ω.D : Int) +
      4 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      400 * (E_den : Int) * (Ω.D : Int) := by
    have hfib := fibring_identity_f2 M n X₁ X₂ X₁ X₂
    dsimp only [] at hfib
    -- Notice `I_cond` in `fibring_identity_f2 M n X₁ X₂ X₁ X₂` is IDENTICAL to `I1` (up to swapping `T₁, T₂` in `(T₁, T₂, S)` vs `(T₂, T₁, S)`)!
    have h21_eq_12 : H21S = entOf M Ω (pairFn N (pairFn N fT1 fT2) fS) (pairFn_lt (pairFn_lt hfT1 hfT2) hfS) := by
      apply entOf_eq_of_bij_comp M Ω _ _
        (fun r => ((r / N % N) * N + (r / N / N)) * N + r % N)
        (fun r => ((r / N % N) * N + (r / N / N)) * N + r % N)
      · intro r hr
        have h1 : r / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        have ha : r / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
        have hb : r / N % N < N := Nat.mod_lt _ hN
        have hc : r % N < N := Nat.mod_lt r hN
        have hm1 : (r / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N % N + 1 ≤ N)
        rw [Nat.add_mul, Nat.one_mul] at hm1
        have hm2 : (r / N % N * N + r / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by omega : r / N % N * N + r / N / N + 1 ≤ N * N)
        rw [Nat.add_mul, Nat.one_mul] at hm2; omega
      · intro r hr
        have h1 : r / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        have ha : r / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
        have hb : r / N % N < N := Nat.mod_lt _ hN
        have hc : r % N < N := Nat.mod_lt r hN
        have hm1 : (r / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N % N + 1 ≤ N)
        rw [Nat.add_mul, Nat.one_mul] at hm1
        have hm2 : (r / N % N * N + r / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by omega : r / N % N * N + r / N / N + 1 ≤ N * N)
        rw [Nat.add_mul, Nat.one_mul] at hm2; omega
      · intro p hp
        simp only [pairFn]
        have d1 : ((fT2 p * N + fT1 p) * N + fS p) / N = fT2 p * N + fT1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
        have m1 : ((fT2 p * N + fT1 p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
        have d2 : (fT2 p * N + fT1 p) / N = fT2 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfT1 p hp), Nat.add_zero]
        have m2 : (fT2 p * N + fT1 p) % N = fT1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfT1 p hp)]
        rw [d1, m1, d2, m2]
      · intro p hp
        simp only [pairFn]
        have d1 : ((fT1 p * N + fT2 p) * N + fS p) / N = fT1 p * N + fT2 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
        have m1 : ((fT1 p * N + fT2 p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
        have d2 : (fT1 p * N + fT2 p) / N = fT1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfT2 p hp), Nat.add_zero]
        have m2 : (fT1 p * N + fT2 p) % N = fT2 p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfT2 p hp)]
        rw [d1, m1, d2, m2]
    have hI1_fib : 2 * I1 ≤
        2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
        ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂) -
        condRuzsaNum M n (sumPairDist n X₁ X₁) (sumPairDist n X₂ X₂) +
        8 * (Ω.D : Int) := by
      have hcomm : HT2S + HT1S - HS - H21S = HT1S + HT2S - HS - entOf M Ω (pairFn N (pairFn N fT1 fT2) fS) (pairFn_lt (pairFn_lt hfT1 hfT2) hfS) := by
        rw [h21_eq_12]; omega
      change 2 * (HT2S + HT1S - HS - H21S) ≤ _
      rw [hcomm]
      have h2r : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ =
                 (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by
        have e : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        omega
      rw [h2r]; exact hfib
    -- (C1) Bound `X₁.D X₂.D ruzsaNum(X₁, X₂) - ruzsaNum(X₁⊕X₁, X₂⊕X₂)` from `hmin (X₁⊕X₁) (X₂⊕X₂)`!
    have hC1 : 25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                                     ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) ≤
               50 * (M : Int) * (Ω.D : Int) +
               2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
               50 * (E_den : Int) * (Ω.D : Int) := by
      have hm := hmin (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)
      unfold tauLePlusEps tauNum at hm
      have hD1 : ((Dist.convF2 n X₁ X₁).D : Int) = (X₁.D : Int) * (X₁.D : Int) := Int.natCast_mul X₁.D X₁.D
      have hD2 : ((Dist.convF2 n X₂ X₂).D : Int) = (X₂.D : Int) * (X₂.D : Int) := Int.natCast_mul X₂.D X₂.D
      rw [hD1, hD2] at hm
      have hr1 := ruzsaNum_conv_left_le M n X₁ X₁ X0₁
      have hr2 := ruzsaNum_conv_left_le M n X₂ X₂ X0₂
      have hs1 := entNum_self_conv_sub_le M n X₁ X₂
      have hs2 := entNum_self_conv_sub_le M n X₂ X₁
      have hr_sym : ruzsaNum M n X₂ X₁ = ruzsaNum M n X₁ X₂ := by
        unfold ruzsaNum; rw [convF2_comm_entNum M n X₂ X₁]; omega
      rw [hr_sym] at hs2
      -- Multiply `hm` by nothing, combine `hr1`, `hr2`, `hs1`, `hs2`, then cancel `X₁.D * X₂.D * X0₁.D * X0₂.D > 0`!
      have hc1 : (X₂.D : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₁) X0₁ ≤
                 (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ +
                 (X0₁.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂ +
                 22 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) := by
        have m1 := Int.mul_le_mul_of_nonneg_left hr1 (Int.natCast_nonneg X₂.D)
        have m2 := Int.mul_le_mul_of_nonneg_left hs1 (Int.natCast_nonneg X0₁.D)
        rw [Int.mul_add, Int.mul_add] at m1; rw [Int.mul_add] at m2
        have a1 : (X₂.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X0₁) = (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ := by ac_rfl
        have a2 : (X₂.D : Int) * ((X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₁) - (X₁.D : Int) * entNum M X₁)) =
                  (X0₁.D : Int) * ((X₂.D : Int) * (entNum M (Dist.convF2 n X₁ X₁) - (X₁.D : Int) * entNum M X₁)) := by ac_rfl
        have a3 : (X₂.D : Int) * (12 * (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int)) = 12 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a4 : (X0₁.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X₂) = (X0₁.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
        have a5 : (X0₁.D : Int) * (10 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) = 10 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a6 : 22 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) = 22 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        rw [a1, a2, a3] at m1; rw [a4, a5] at m2; rw [a6]; omega
      have hc2 : (X₁.D : Int) * ruzsaNum M n (Dist.convF2 n X₂ X₂) X0₂ ≤
                 (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ +
                 (X0₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
                 22 * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by
        have m1 := Int.mul_le_mul_of_nonneg_left hr2 (Int.natCast_nonneg X₁.D)
        have m2 := Int.mul_le_mul_of_nonneg_left hs2 (Int.natCast_nonneg X0₂.D)
        rw [Int.mul_add, Int.mul_add] at m1; rw [Int.mul_add] at m2
        have a1 : (X₁.D : Int) * ((X₂.D : Int) * ruzsaNum M n X₂ X0₂) = (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ := by ac_rfl
        have a2 : (X₁.D : Int) * ((X0₂.D : Int) * (entNum M (Dist.convF2 n X₂ X₂) - (X₂.D : Int) * entNum M X₂)) =
                  (X0₂.D : Int) * ((X₁.D : Int) * (entNum M (Dist.convF2 n X₂ X₂) - (X₂.D : Int) * entNum M X₂)) := by ac_rfl
        have a3 : (X₁.D : Int) * (12 * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) = 12 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a4 : (X0₂.D : Int) * ((X₂.D : Int) * ruzsaNum M n X₁ X₂) = (X0₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
        have a5 : (X0₂.D : Int) * (10 * (X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int)) = 10 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a6 : 22 * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) = 22 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        rw [a1, a2, a3] at m1; rw [a4, a5] at m2; rw [a6]; omega
      -- Scale `hc1` by `E_den * X₁.D * X₂.D * X₂.D * X0₂.D` and `hc2` by `E_den * X₁.D * X₁.D * X₂.D * X0₁.D`!
      let C_fac : Int := (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
      have hC_pos : 0 < C_fac := by
        have : 0 < X₁.D * X₂.D * X0₁.D * X0₂.D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos X₁.hD X₂.hD) X0₁.hD) X0₂.hD
        have heq : ((X₁.D * X₂.D * X0₁.D * X0₂.D : Nat) : Int) = C_fac := by simp only [Int.natCast_mul, C_fac]
        rw [← heq]; exact Int.natCast_pos.mpr this
      have hm1 := Int.mul_le_mul_of_nonneg_left hc1 (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₂.D))
      have hm2 := Int.mul_le_mul_of_nonneg_left hc2 (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₁.D))
      -- Compare `C_fac * LHS ≤ C_fac * RHS`!
      have hC_le : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂))) ≤
                   C_fac * (50 * (M : Int) * (Ω.D : Int) + 2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 50 * (E_den : Int) * (Ω.D : Int)) := by
        simp only [Int.mul_add] at hm hm1 hm2 ⊢
        have hΩ_nn : (0 : Int) ≤ C_fac * ((E_den : Int) * (Ω.D : Int)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D))
        have p1 : (E_den : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by simp only [C_fac]; ac_rfl
        have p2 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) =
                  C_fac * (25 * (E_den : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) := by simp only [C_fac]; ac_rfl
        have p3 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₂.D : Int) * (X₂.D : Int)) * (X0₂.D : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₁) X0₁) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ((X₂.D : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₁) X0₁) := by ac_rfl
        have p4 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₁.D : Int) * (X₁.D : Int)) * (X0₁.D : Int) * ruzsaNum M n (Dist.convF2 n X₂ X₂) X0₂) =
                  (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ((X₁.D : Int) * ruzsaNum M n (Dist.convF2 n X₂ X₂) X0₂) := by ac_rfl
        have p5 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁) =
                  (E_den : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁) := by ac_rfl
        have p6 : (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂) =
                  (E_den : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) := by ac_rfl
        have p7 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ((X0₁.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by simp only [C_fac]; ac_rfl
        have p8 : (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ((X0₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by simp only [C_fac]; ac_rfl
        have p9 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * (22 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) =
                  22 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p10 : (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (22 * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) =
                   22 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p11 : 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * (X0₁.D : Int) * (X0₂.D : Int) =
                   C_fac * (50 * (M : Int) * (Ω.D : Int)) := by simp only [C_fac, hΩD]; ac_rfl
        have p12 : C_fac * (2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
                   2 * (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by ac_rfl
        have p13 : C_fac * (50 * (E_den : Int) * (Ω.D : Int)) = 50 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by ac_rfl
        have p14 : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂))) =
                   C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) -
                   C_fac * (25 * (E_den : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) := by
          rw [Int.mul_sub, Int.mul_sub]
        rw [p1, p2, p3, p4, p11] at hm; rw [p5, p7, p9] at hm1; rw [p6, p8, p10] at hm2
        rw [p14, p12, p13]; omega
      exact le_of_mul_pos_left hC_pos hC_le
    -- (C2) Bound `X₁.D X₂.D ruzsaNum(X₁, X₂) - condRuzsaNum(sumPairDist X₁ X₁, sumPairDist X₂ X₂)` from `condRuzsa_tau_ge`!
    have hC2 : 25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                                     condRuzsaNum M n (sumPairDist n X₁ X₁) (sumPairDist n X₂ X₂)) ≤
               50 * (M : Int) * (Ω.D : Int) +
               2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
               50 * (E_den : Int) * (Ω.D : Int) := by
      let J1 := sumPairDist n X₁ X₁
      let J2 := sumPairDist n X₂ X₂
      have hc := condRuzsa_tau_ge M n E_den X0₁ X0₂ X₁ X₂ hmin J1 J2
      have hJ1D : (J1.D : Int) = (X₁.D : Int) * (X₁.D : Int) := Int.natCast_mul X₁.D X₁.D
      have hJ2D : (J2.D : Int) = (X₂.D : Int) * (X₂.D : Int) := Int.natCast_mul X₂.D X₂.D
      have hJ1_c : (X₂.D : Int) * condRuzsaNum M n J1 (Dist.lift1 X0₁) ≤
                   (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ +
                   (X0₁.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂ +
                   19 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) := by
        have h1 := condRuzsaNum_lift1_le M n J1 X0₁
        have hsc_e := entNum_scale M X₁.D X₁.hD X₁ (Dist.marg1 J1) (fun x hx => sumPairDist_marg1 n X₁ X₁ x hx)
        have hsc_c : ∀ u, u < N → (Dist.convF2 n (Dist.marg1 J1) X0₁).w u = X₁.D * (Dist.convF2 n X₁ X0₁).w u := by
          intro u _; simp only [Dist.convF2]
          rw [← sumRangeNat_mul_left]
          exact sumRangeNat_congr (fun x hx => by rw [sumPairDist_marg1 n X₁ X₁ x hx]; ac_rfl)
        have hsc_conv := (entNum_scale M X₁.D X₁.hD (Dist.convF2 n X₁ X0₁) (Dist.convF2 n (Dist.marg1 J1) X0₁) hsc_c).2
        have hruz_sc : ruzsaNum M n (Dist.marg1 J1) X0₁ ≤ (X₁.D : Int) * ruzsaNum M n X₁ X0₁ + 3 * (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int) := by
          unfold ruzsaNum
          have hDm1 : ((Dist.marg1 J1).D : Int) = (X₁.D : Int) * (X₁.D : Int) := hJ1D
          have hDc : ((Dist.convF2 n X₁ X0₁).D : Int) = (X₁.D : Int) * (X0₁.D : Int) := Int.natCast_mul X₁.D X0₁.D
          rw [hDm1]; rw [hDc] at hsc_conv
          have hm_e := Int.mul_le_mul_of_nonneg_left hsc_e.1 (Int.natCast_nonneg X0₁.D)
          rw [Int.mul_sub] at hm_e; rw [Int.mul_sub, Int.mul_sub]
          have a1 : (X₁.D : Int) * (2 * entNum M (Dist.convF2 n X₁ X0₁)) = 2 * ((X₁.D : Int) * entNum M (Dist.convF2 n X₁ X0₁)) := by ac_rfl
          have a2 : (X₁.D : Int) * ((X0₁.D : Int) * entNum M X₁) = (X0₁.D : Int) * ((X₁.D : Int) * entNum M X₁) := by ac_rfl
          have a3 : (X₁.D : Int) * ((X₁.D : Int) * entNum M X0₁) = (X₁.D : Int) * (X₁.D : Int) * entNum M X0₁ := by ac_rfl
          have a4 : (X₁.D : Int) * ((X₁.D : Int) * (X0₁.D : Int)) = (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int) := by ac_rfl
          have a5 : (X0₁.D : Int) * ((X₁.D : Int) * (X₁.D : Int)) = (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int) := by ac_rfl
          have a6 : 3 * (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int) = 3 * ((X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int)) := by ac_rfl
          rw [a4] at hsc_conv; rw [a5] at hm_e; rw [a1, a2, a3, a6]; omega
        have hce := (sumPairDist_condEntNum_bounds M n X₁ X₁).1
        change _ ≤ condEntNum M J1 at hce
        have hself := entNum_self_conv_sub_le M n X₁ X₂
        have hdrop : (X₂.D : Int) * (entNum M (Dist.marg1 J1) - condEntNum M J1) ≤
                     (X₁.D : Int) * ruzsaNum M n X₁ X₂ + 12 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) := by
          have h1d : entNum M (Dist.marg1 J1) - condEntNum M J1 ≤
                     entNum M (Dist.convF2 n X₁ X₁) - (X₁.D : Int) * entNum M X₁ + 2 * (X₁.D : Int) * (X₁.D : Int) := by
            have := hsc_e.2
            have e : 2 * (X₁.D : Int) * (X₁.D : Int) = 2 * ((X₁.D : Int) * (X₁.D : Int)) := by ac_rfl
            rw [e]; omega
          have hm := Int.mul_le_mul_of_nonneg_left h1d (Int.natCast_nonneg X₂.D)
          rw [Int.mul_add] at hm
          have e1 : (X₂.D : Int) * (2 * (X₁.D : Int) * (X₁.D : Int)) = 2 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) := by ac_rfl
          have e2 : 10 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) = 10 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) := by ac_rfl
          have e3 : 12 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) = 12 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) := by ac_rfl
          rw [e1] at hm; rw [e2] at hself; rw [e3]; omega
        have hm_1 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg X₂.D)
        have hm_r := Int.mul_le_mul_of_nonneg_left hruz_sc (Int.natCast_nonneg X₂.D)
        have hm_d := Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg X0₁.D)
        rw [hJ1D] at hm_1; rw [Int.mul_add, Int.mul_add] at hm_1; rw [Int.mul_add] at hm_r hm_d
        have a1 : (X₂.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X0₁) = (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ := by ac_rfl
        have a2 : (X₂.D : Int) * (3 * (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int)) = 3 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a3 : (X₂.D : Int) * ((X0₁.D : Int) * (entNum M (Dist.marg1 J1) - condEntNum M J1)) = (X0₁.D : Int) * ((X₂.D : Int) * (entNum M (Dist.marg1 J1) - condEntNum M J1)) := by ac_rfl
        have a4 : (X₂.D : Int) * (4 * ((X₁.D : Int) * (X₁.D : Int)) * (X0₁.D : Int)) = 4 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a5 : (X0₁.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X₂) = (X0₁.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
        have a6 : (X0₁.D : Int) * (12 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) = 12 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a9 : 19 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) = 19 * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        rw [a3, a4] at hm_1; rw [a1, a2] at hm_r; rw [a5, a6] at hm_d; rw [a9]; omega
      have hJ2_c : (X₁.D : Int) * condRuzsaNum M n J2 (Dist.lift1 X0₂) ≤
                   (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ +
                   (X0₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
                   19 * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by
        have h1 := condRuzsaNum_lift1_le M n J2 X0₂
        have hsc_e := entNum_scale M X₂.D X₂.hD X₂ (Dist.marg1 J2) (fun x hx => sumPairDist_marg1 n X₂ X₂ x hx)
        have hsc_c : ∀ u, u < N → (Dist.convF2 n (Dist.marg1 J2) X0₂).w u = X₂.D * (Dist.convF2 n X₂ X0₂).w u := by
          intro u _; simp only [Dist.convF2]
          rw [← sumRangeNat_mul_left]
          exact sumRangeNat_congr (fun x hx => by rw [sumPairDist_marg1 n X₂ X₂ x hx]; ac_rfl)
        have hsc_conv := (entNum_scale M X₂.D X₂.hD (Dist.convF2 n X₂ X0₂) (Dist.convF2 n (Dist.marg1 J2) X0₂) hsc_c).2
        have hruz_sc : ruzsaNum M n (Dist.marg1 J2) X0₂ ≤ (X₂.D : Int) * ruzsaNum M n X₂ X0₂ + 3 * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by
          unfold ruzsaNum
          have hDm1 : ((Dist.marg1 J2).D : Int) = (X₂.D : Int) * (X₂.D : Int) := hJ2D
          have hDc : ((Dist.convF2 n X₂ X0₂).D : Int) = (X₂.D : Int) * (X0₂.D : Int) := Int.natCast_mul X₂.D X0₂.D
          rw [hDm1]; rw [hDc] at hsc_conv
          have hm_e := Int.mul_le_mul_of_nonneg_left hsc_e.1 (Int.natCast_nonneg X0₂.D)
          rw [Int.mul_sub] at hm_e; rw [Int.mul_sub, Int.mul_sub]
          have a1 : (X₂.D : Int) * (2 * entNum M (Dist.convF2 n X₂ X0₂)) = 2 * ((X₂.D : Int) * entNum M (Dist.convF2 n X₂ X0₂)) := by ac_rfl
          have a2 : (X₂.D : Int) * ((X0₂.D : Int) * entNum M X₂) = (X0₂.D : Int) * ((X₂.D : Int) * entNum M X₂) := by ac_rfl
          have a3 : (X₂.D : Int) * ((X₂.D : Int) * entNum M X0₂) = (X₂.D : Int) * (X₂.D : Int) * entNum M X0₂ := by ac_rfl
          have a4 : (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int)) = (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by ac_rfl
          have a5 : (X0₂.D : Int) * ((X₂.D : Int) * (X₂.D : Int)) = (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by ac_rfl
          have a6 : 3 * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) = 3 * ((X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
          rw [a4] at hsc_conv; rw [a5] at hm_e; rw [a1, a2, a3, a6]; omega
        have hce := (sumPairDist_condEntNum_bounds M n X₂ X₂).1
        change _ ≤ condEntNum M J2 at hce
        have hself := entNum_self_conv_sub_le M n X₂ X₁
        have hr_sym : ruzsaNum M n X₂ X₁ = ruzsaNum M n X₁ X₂ := by unfold ruzsaNum; rw [convF2_comm_entNum M n X₂ X₁]; omega
        rw [hr_sym] at hself
        have hdrop : (X₁.D : Int) * (entNum M (Dist.marg1 J2) - condEntNum M J2) ≤
                     (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 12 * (X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int) := by
          have h1d : entNum M (Dist.marg1 J2) - condEntNum M J2 ≤
                     entNum M (Dist.convF2 n X₂ X₂) - (X₂.D : Int) * entNum M X₂ + 2 * (X₂.D : Int) * (X₂.D : Int) := by
            have := hsc_e.2
            have e : 2 * (X₂.D : Int) * (X₂.D : Int) = 2 * ((X₂.D : Int) * (X₂.D : Int)) := by ac_rfl
            rw [e]; omega
          have hm := Int.mul_le_mul_of_nonneg_left h1d (Int.natCast_nonneg X₁.D)
          rw [Int.mul_add] at hm
          have e1 : (X₁.D : Int) * (2 * (X₂.D : Int) * (X₂.D : Int)) = 2 * ((X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int)) := by ac_rfl
          have e2 : 10 * (X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int) = 10 * ((X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int)) := by ac_rfl
          have e3 : 12 * (X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int) = 12 * ((X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int)) := by ac_rfl
          rw [e1] at hm; rw [e2] at hself; rw [e3]; omega
        have hm_1 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg X₁.D)
        have hm_r := Int.mul_le_mul_of_nonneg_left hruz_sc (Int.natCast_nonneg X₁.D)
        have hm_d := Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg X0₂.D)
        rw [hJ2D] at hm_1; rw [Int.mul_add, Int.mul_add] at hm_1; rw [Int.mul_add] at hm_r hm_d
        have a1 : (X₁.D : Int) * ((X₂.D : Int) * ruzsaNum M n X₂ X0₂) = (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ := by ac_rfl
        have a2 : (X₁.D : Int) * (3 * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) = 3 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a3 : (X₁.D : Int) * ((X0₂.D : Int) * (entNum M (Dist.marg1 J2) - condEntNum M J2)) = (X0₂.D : Int) * ((X₁.D : Int) * (entNum M (Dist.marg1 J2) - condEntNum M J2)) := by ac_rfl
        have a4 : (X₁.D : Int) * (4 * ((X₂.D : Int) * (X₂.D : Int)) * (X0₂.D : Int)) = 4 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a5 : (X0₂.D : Int) * ((X₂.D : Int) * ruzsaNum M n X₁ X₂) = (X0₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
        have a6 : (X0₂.D : Int) * (12 * (X₂.D : Int) * (X₂.D : Int) * (X₁.D : Int)) = 12 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a9 : 19 * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) = 19 * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        rw [a3, a4] at hm_1; rw [a1, a2] at hm_r; rw [a5, a6] at hm_d; rw [a9]; omega
      -- Combine `hc`, `hJ1_c`, `hJ2_c` and cancel `C_fac`!
      let C_fac : Int := (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
      have hC_pos : 0 < C_fac := by
        have : 0 < X₁.D * X₂.D * X0₁.D * X0₂.D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos X₁.hD X₂.hD) X0₁.hD) X0₂.hD
        have heq : ((X₁.D * X₂.D * X0₁.D * X0₂.D : Nat) : Int) = C_fac := by simp only [Int.natCast_mul, C_fac]
        rw [← heq]; exact Int.natCast_pos.mpr this
      unfold tauNum at hc; rw [hJ1D, hJ2D] at hc
      have hm1 := Int.mul_le_mul_of_nonneg_left hJ1_c (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₂.D))
      have hm2 := Int.mul_le_mul_of_nonneg_left hJ2_c (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₁.D))
      have hC_le : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n J1 J2)) ≤
                   C_fac * (50 * (M : Int) * (Ω.D : Int) + 2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 50 * (E_den : Int) * (Ω.D : Int)) := by
        simp only [Int.mul_add] at hc hm1 hm2 ⊢
        have hΩ_nn : (0 : Int) ≤ C_fac * ((E_den : Int) * (Ω.D : Int)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D))
        have p1 : (E_den : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by simp only [C_fac]; ac_rfl
        have p2 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J1 J2) =
                  C_fac * (25 * (E_den : Int) * condRuzsaNum M n J1 J2) := by simp only [C_fac]; ac_rfl
        have p3 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₂.D : Int) * (X₂.D : Int)) * (X0₂.D : Int) * condRuzsaNum M n J1 (Dist.lift1 X0₁)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ((X₂.D : Int) * condRuzsaNum M n J1 (Dist.lift1 X0₁)) := by ac_rfl
        have p4 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₁.D : Int) * (X₁.D : Int)) * (X0₁.D : Int) * condRuzsaNum M n J2 (Dist.lift1 X0₂)) =
                  (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ((X₁.D : Int) * condRuzsaNum M n J2 (Dist.lift1 X0₂)) := by ac_rfl
        have p5 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁) =
                  (E_den : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁) := by ac_rfl
        have p6 : (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂) =
                  (E_den : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) := by ac_rfl
        have p7 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ((X0₁.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by simp only [C_fac]; ac_rfl
        have p8 : (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ((X0₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by simp only [C_fac]; ac_rfl
        have p9 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * (19 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) =
                  19 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p10 : (E_den : Int) * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (19 * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) =
                   19 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p11 : 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X₂.D : Int)) * (X0₁.D : Int) * (X0₂.D : Int) =
                   C_fac * (50 * (M : Int) * (Ω.D : Int)) := by simp only [C_fac, hΩD]; ac_rfl
        have p12 : C_fac * (2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
                   2 * (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by ac_rfl
        have p13 : C_fac * (50 * (E_den : Int) * (Ω.D : Int)) = 50 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by ac_rfl
        have p14 : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n J1 J2)) =
                   C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) -
                   C_fac * (25 * (E_den : Int) * condRuzsaNum M n J1 J2) := by rw [Int.mul_sub, Int.mul_sub]
        rw [p1, p2, p3, p4, p11] at hc; rw [p5, p7, p9] at hm1; rw [p6, p8, p10] at hm2
        rw [p14, p12, p13]; omega
      exact le_of_mul_pos_left hC_pos hC_le
    -- Combine `hI1_fib`, `hC1`, `hC2`!
    have hmul := Int.mul_le_mul_of_nonneg_left hI1_fib (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (Int.natCast_nonneg E_den))
    have eL : 25 * (E_den : Int) * (2 * I1) = 50 * (E_den : Int) * I1 := by
      calc 25 * (E_den : Int) * (2 * I1) = (25 * 2) * ((E_den : Int) * I1) := by ac_rfl
        _ = 50 * (E_den : Int) * I1 := by ac_rfl
    have eR : 25 * (E_den : Int) * (2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂) -
                condRuzsaNum M n (sumPairDist n X₁ X₁) (sumPairDist n X₂ X₂) + 8 * (Ω.D : Int)) =
              25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) +
              25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n (sumPairDist n X₁ X₁) (sumPairDist n X₂ X₂)) +
              200 * ((E_den : Int) * (Ω.D : Int)) := by
      have hsub : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                  ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂) -
                  condRuzsaNum M n (sumPairDist n X₁ X₁) (sumPairDist n X₂ X₂) + 8 * (Ω.D : Int) =
                  ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₁) (Dist.convF2 n X₂ X₂)) +
                  ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n (sumPairDist n X₁ X₁) (sumPairDist n X₂ X₂)) +
                  8 * (Ω.D : Int) := by
        have e : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        omega
      rw [hsub, Int.mul_add, Int.mul_add]; congr 1
      calc 25 * (E_den : Int) * (8 * (Ω.D : Int)) = (25 * 8) * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
        _ = 200 * ((E_den : Int) * (Ω.D : Int)) := rfl
    have eΩ1 : 50 * (E_den : Int) * (Ω.D : Int) = 50 * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
    have eΩ2 : 400 * (E_den : Int) * (Ω.D : Int) = 400 * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
    have eM1 : 50 * (M : Int) * (Ω.D : Int) = 50 * ((M : Int) * (Ω.D : Int)) := by ac_rfl
    have eM2 : 100 * (M : Int) * (Ω.D : Int) = 100 * ((M : Int) * (Ω.D : Int)) := by ac_rfl
    have eK1 : 2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have eK2 : 4 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 4 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have hnn : (0 : Int) ≤ (E_den : Int) * (Ω.D : Int) := Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D)
    rw [eL, eR] at hmul; rw [eΩ1, eM1, eK1] at hC1 hC2; rw [eΩ2, eM2, eK2]
    omega
  -- (D) Upper bound on `I₂` from `fibring_identity_f2 M n X₁ X₂ X₂ X₁`!
  have hI2_le :
      50 * (E_den : Int) * I2 ≤
      100 * (M : Int) * (Ω.D : Int) +
      2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      400 * (E_den : Int) * (Ω.D : Int) := by
    have hfib := fibring_identity_f2 M n X₁ X₂ X₂ X₁
    dsimp only [] at hfib
    -- Coordinate swap `swap34 : (x1, x2, y1, y2) ↦ (x1, x2, y2, y1)` between `Ω` and `Ω' := (X₁×X₂)×(X₂×X₁)`!
    let Ω' : Dist ((N * N) * (N * N)) := Dist.prod (Dist.prod X₁ X₂) (Dist.prod X₂ X₁)
    let swap34 : Nat → Nat := fun p =>
      (p / (N * N)) * (N * N) + ((p % (N * N) % N) * N + (p % (N * N) / N))
    have hsw_lt : ∀ p, p < (N * N) * (N * N) → swap34 p < (N * N) * (N * N) := fun p hp => by
      have h1 : p / (N * N) < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have h2 := pairFn_lt hfY2 hfY1 p hp
      exact pairFn_lt (fun _ _ => h1) (fun _ _ => h2) p hp
    have hsw_coords : ∀ p, p < (N * N) * (N * N) →
        swap34 p / (N * N) = p / (N * N) ∧
        swap34 p % (N * N) / N = fY2 p ∧
        swap34 p % (N * N) % N = fY1 p := by
      intro p hp
      have h2 := pairFn_lt hfY2 hfY1 p hp
      simp only [pairFn] at h2
      have d0 : swap34 p / (N * N) = p / (N * N) := by
        simp only [swap34]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_div hNN, Nat.div_eq_of_lt h2, Nat.add_zero]
      have m0 : swap34 p % (N * N) = fY2 p * N + fY1 p := by
        simp only [swap34, fY1, fY2]; rw [Nat.mul_comm _ (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      refine ⟨d0, ?_, ?_⟩
      · rw [m0, Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfY1 p hp), Nat.add_zero]
      · rw [m0, Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfY1 p hp)]
    have hsw_inv : ∀ p, p < (N * N) * (N * N) → swap34 (swap34 p) = p := by
      intro p hp
      have hc := hsw_coords p hp
      simp only [swap34, hc.1, hc.2.1, hc.2.2]
      have r2 : fY1 p * N + fY2 p = p % (N * N) := by simp only [fY1, fY2]; rw [Nat.mul_comm]; exact Nat.div_add_mod (p % (N * N)) N
      rw [r2, Nat.mul_comm]; exact Nat.div_add_mod p (N * N)
    have hsw_w : ∀ p, p < (N * N) * (N * N) → Ω'.w (swap34 p) = Ω.w p := by
      intro p hp
      have hc := hsw_coords p hp
      simp only [Ω', Ω, Dist.prod, hc.1, hc.2.1, hc.2.2, fY1, fY2]; ac_rfl
    -- Match each of the 4 `entOf` terms of `fibring_identity_f2 M n X₁ X₂ X₂ X₁` with `HT1S, HT3S, HS, H31S`!
    have hmatch_push : ∀ (M1 : Nat) (g g' : Nat → Nat) (hg : ∀ p, p < (N * N) * (N * N) → g p < M1)
        (hg' : ∀ p, p < (N * N) * (N * N) → g' p < M1),
        (∀ p, p < (N * N) * (N * N) → g' (swap34 p) = g p) →
        entOf M Ω' g' hg' = entOf M Ω g hg := by
      intro M1 g g' hg hg' hgg
      unfold entOf; apply entNum_congr; intro q _
      simp only [Dist.push]
      exact (sumRangeNat_eq_of_bij (n := (N * N) * (N * N)) _ _ swap34 swap34 hsw_lt hsw_lt hsw_inv hsw_inv
        (fun p hp => by rw [hgg p hp, hsw_w p hp])).symm
    have h31_eq_13 : H31S = entOf M Ω (pairFn N (pairFn N fT1 fT3) fS) (pairFn_lt (pairFn_lt hfT1 hfT3) hfS) := by
      apply entOf_eq_of_bij_comp M Ω _ _
        (fun r => ((r / N % N) * N + (r / N / N)) * N + r % N)
        (fun r => ((r / N % N) * N + (r / N / N)) * N + r % N)
      · intro r hr
        have h1 : r / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        have ha : r / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
        have hb : r / N % N < N := Nat.mod_lt _ hN
        have hc : r % N < N := Nat.mod_lt r hN
        have hm1 : (r / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N % N + 1 ≤ N)
        rw [Nat.add_mul, Nat.one_mul] at hm1
        have hm2 : (r / N % N * N + r / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by omega : r / N % N * N + r / N / N + 1 ≤ N * N)
        rw [Nat.add_mul, Nat.one_mul] at hm2; omega
      · intro r hr
        have h1 : r / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        have ha : r / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
        have hb : r / N % N < N := Nat.mod_lt _ hN
        have hc : r % N < N := Nat.mod_lt r hN
        have hm1 : (r / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : r / N % N + 1 ≤ N)
        rw [Nat.add_mul, Nat.one_mul] at hm1
        have hm2 : (r / N % N * N + r / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by omega : r / N % N * N + r / N / N + 1 ≤ N * N)
        rw [Nat.add_mul, Nat.one_mul] at hm2; omega
      · intro p hp
        simp only [pairFn]
        have d1 : ((fT3 p * N + fT1 p) * N + fS p) / N = fT3 p * N + fT1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
        have m1 : ((fT3 p * N + fT1 p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
        have d2 : (fT3 p * N + fT1 p) / N = fT3 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfT1 p hp), Nat.add_zero]
        have m2 : (fT3 p * N + fT1 p) % N = fT1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfT1 p hp)]
        rw [d1, m1, d2, m2]
      · intro p hp
        simp only [pairFn]
        have d1 : ((fT1 p * N + fT3 p) * N + fS p) / N = fT1 p * N + fT3 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
        have m1 : ((fT1 p * N + fT3 p) * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
        have d2 : (fT1 p * N + fT3 p) / N = fT1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfT3 p hp), Nat.add_zero]
        have m2 : (fT1 p * N + fT3 p) % N = fT3 p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfT3 p hp)]
        rw [d1, m1, d2, m2]
    have hm_1 : entOf M Ω' (pairFn N fT1 fS) (pairFn_lt hfT1 hfS) = HT1S :=
      hmatch_push (N * N) _ _ _ _ (fun p hp => by
        have hc := hsw_coords p hp
        simp only [pairFn, fT1, fS, fX1, fX2, fY1, fY2, hc.1, hc.2.1, hc.2.2]
        rw [Nat.xor_comm (p % (N * N) % N) (p % (N * N) / N)])
    have hm_2 : entOf M Ω' (pairFn N fT2 fS) (pairFn_lt hfT2 hfS) = HT3S :=
      hmatch_push (N * N) _ _ _ _ (fun p hp => by
        have hc := hsw_coords p hp
        simp only [pairFn, fT2, fT3, fS, fX1, fX2, fY1, fY2, hc.1, hc.2.1, hc.2.2]
        rw [Nat.xor_comm (p % (N * N) % N) (p % (N * N) / N)])
    have hm_3 : entOf M Ω' fS hfS = HS :=
      hmatch_push N _ _ _ _ (fun p hp => by
        have hc := hsw_coords p hp
        simp only [fS, fX1, fX2, fY1, fY2, hc.1, hc.2.1, hc.2.2]
        rw [Nat.xor_comm (p % (N * N) % N) (p % (N * N) / N)])
    have hm_4 : entOf M Ω' (pairFn N (pairFn N fT1 fT2) fS) (pairFn_lt (pairFn_lt hfT1 hfT2) hfS) = H31S := by
      rw [h31_eq_13]
      exact hmatch_push ((N * N) * N) _ _ _ _ (fun p hp => by
        have hc := hsw_coords p hp
        simp only [pairFn, fT1, fT2, fT3, fS, fX1, fX2, fY1, fY2, hc.1, hc.2.1, hc.2.2]
        rw [Nat.xor_comm (p % (N * N) % N) (p % (N * N) / N)])
    have hI2_fib : 2 * I2 ≤
        2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
        ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁) -
        condRuzsaNum M n (sumPairDist n X₁ X₂) (sumPairDist n X₂ X₁) +
        8 * (Ω.D : Int) := by
      have hr_sym : ruzsaNum M n X₂ X₁ = ruzsaNum M n X₁ X₂ := by unfold ruzsaNum; rw [convF2_comm_entNum M n X₂ X₁]; omega
      have hΩ'D : (Ω'.D : Int) = (Ω.D : Int) := by
        change (((X₁.D * X₂.D) * (X₂.D * X₁.D) : Nat) : Int) = (((X₁.D * X₂.D) * (X₁.D * X₂.D) : Nat) : Int)
        simp only [Int.natCast_mul]; ac_rfl
      rw [hm_1, hm_2, hm_3, hm_4, hr_sym, hΩ'D] at hfib
      have e1 : (X₂.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂ + (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ =
                2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by
        have a : (X₂.D : Int) * (X₁.D : Int) * ruzsaNum M n X₁ X₂ = (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
        have b : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        omega
      have hcomm : HT3S + HT1S - HS - H31S = HT1S + HT3S - HS - H31S := by omega
      change 2 * (HT3S + HT1S - HS - H31S) ≤ _
      rw [hcomm, ← e1]; exact hfib
    -- (D1) `hmin (X₁⊕X₂) (X₂⊕X₁)`!
    have hD1 : 25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                                     ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)) ≤
               50 * (M : Int) * (Ω.D : Int) +
               (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
               50 * (E_den : Int) * (Ω.D : Int) := by
      have hm := hmin (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)
      unfold tauLePlusEps tauNum at hm
      have hD1 : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
      have hD2 : ((Dist.convF2 n X₂ X₁).D : Int) = (X₂.D : Int) * (X₁.D : Int) := Int.natCast_mul X₂.D X₁.D
      rw [hD1, hD2] at hm
      have hr1 := ruzsaNum_conv_left_le M n X₁ X₂ X0₁
      have hr2 := ruzsaNum_conv_left_le M n X₂ X₁ X0₂
      rw [convF2_comm_entNum M n X₂ X₁] at hr2
      let C_fac : Int := (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
      have hC_pos : 0 < C_fac := by
        have : 0 < X₁.D * X₂.D * X0₁.D * X0₂.D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos X₁.hD X₂.hD) X0₁.hD) X0₂.hD
        have heq : ((X₁.D * X₂.D * X0₁.D * X0₂.D : Nat) : Int) = C_fac := by simp only [Int.natCast_mul, C_fac]
        rw [← heq]; exact Int.natCast_pos.mpr this
      have hm1 := Int.mul_le_mul_of_nonneg_left hr1 (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X0₂.D))))
      have hm2 := Int.mul_le_mul_of_nonneg_left hr2 (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X0₁.D))))
      have hC_le : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁))) ≤
                   C_fac * (50 * (M : Int) * (Ω.D : Int) + (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 50 * (E_den : Int) * (Ω.D : Int)) := by
        simp only [Int.mul_add] at hm hm1 hm2 ⊢
        have hΩ_nn : (0 : Int) ≤ C_fac * ((E_den : Int) * (Ω.D : Int)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D))
        have hsum_ruz : (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) +
                        (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) = ruzsaNum M n X₁ X₂ := by
          unfold ruzsaNum; omega
        have p1 : (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by simp only [C_fac]; ac_rfl
        have p2 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)) =
                  C_fac * (25 * (E_den : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)) := by simp only [C_fac]; ac_rfl
        have p3 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₂.D : Int) * (X₁.D : Int)) * (X0₂.D : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₂) X0₁) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * ruzsaNum M n (Dist.convF2 n X₁ X₂) X0₁ := by ac_rfl
        have p4 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₁.D : Int) * (X₂.D : Int)) * (X0₁.D : Int) * ruzsaNum M n (Dist.convF2 n X₂ X₁) X0₂) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * ruzsaNum M n (Dist.convF2 n X₂ X₁) X0₂ := by ac_rfl
        have p5 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * ((X₂.D : Int) * ruzsaNum M n X₁ X0₁) =
                  (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁) := by ac_rfl
        have p6 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * ((X₁.D : Int) * ruzsaNum M n X₂ X0₂) =
                  (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) := by ac_rfl
        have p7 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * ((X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁)) =
                  (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) := by simp only [C_fac]; ac_rfl
        have p8 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * ((X0₂.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂)) =
                  (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) := by simp only [C_fac]; ac_rfl
        have p78 : (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) +
                   (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) =
                   C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by
          rw [← Int.mul_add, hsum_ruz]; ac_rfl
        have p9 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * (12 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) =
                  12 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p10 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * (12 * (X₂.D : Int) * (X₁.D : Int) * (X0₂.D : Int)) =
                   12 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p11 : 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * (X0₁.D : Int) * (X0₂.D : Int) =
                   C_fac * (50 * (M : Int) * (Ω.D : Int)) := by simp only [C_fac, hΩD]; ac_rfl
        have p13 : C_fac * (50 * (E_den : Int) * (Ω.D : Int)) = 50 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by ac_rfl
        have p14 : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁))) =
                   C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) -
                   C_fac * (25 * (E_den : Int) * ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)) := by rw [Int.mul_sub, Int.mul_sub]
        rw [p1, p2, p3, p4, p11] at hm; rw [p5, p7, p9] at hm1; rw [p6, p8, p10] at hm2
        rw [p14, p13]; omega
      exact le_of_mul_pos_left hC_pos hC_le
    -- (D2) `condRuzsa_tau_ge (sumPairDist X₁ X₂) (sumPairDist X₂ X₁)`!
    have hD2 : 25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                                     condRuzsaNum M n (sumPairDist n X₁ X₂) (sumPairDist n X₂ X₁)) ≤
               50 * (M : Int) * (Ω.D : Int) +
               (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
               50 * (E_den : Int) * (Ω.D : Int) := by
      let J1 := sumPairDist n X₁ X₂
      let J2 := sumPairDist n X₂ X₁
      have hc := condRuzsa_tau_ge M n E_den X0₁ X0₂ X₁ X₂ hmin J1 J2
      have hJ1D : (J1.D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
      have hJ2D : (J2.D : Int) = (X₂.D : Int) * (X₁.D : Int) := Int.natCast_mul X₂.D X₁.D
      have hJ1_c : condRuzsaNum M n J1 (Dist.lift1 X0₁) ≤
                   (X₂.D : Int) * ruzsaNum M n X₁ X0₁ +
                   (X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) +
                   9 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) := by
        have h1 := condRuzsaNum_lift1_le M n J1 X0₁
        have hsc_e := entNum_scale M X₂.D X₂.hD X₁ (Dist.marg1 J1) (fun x hx => sumPairDist_marg1 n X₁ X₂ x hx)
        have hsc_c : ∀ u, u < N → (Dist.convF2 n (Dist.marg1 J1) X0₁).w u = X₂.D * (Dist.convF2 n X₁ X0₁).w u := by
          intro u _; simp only [Dist.convF2]
          rw [← sumRangeNat_mul_left]
          exact sumRangeNat_congr (fun x hx => by rw [sumPairDist_marg1 n X₁ X₂ x hx]; ac_rfl)
        have hsc_conv := (entNum_scale M X₂.D X₂.hD (Dist.convF2 n X₁ X0₁) (Dist.convF2 n (Dist.marg1 J1) X0₁) hsc_c).2
        have hruz_sc : ruzsaNum M n (Dist.marg1 J1) X0₁ ≤ (X₂.D : Int) * ruzsaNum M n X₁ X0₁ + 3 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) := by
          unfold ruzsaNum
          have hDm1 : ((Dist.marg1 J1).D : Int) = (X₁.D : Int) * (X₂.D : Int) := hJ1D
          have hDc : ((Dist.convF2 n X₁ X0₁).D : Int) = (X₁.D : Int) * (X0₁.D : Int) := Int.natCast_mul X₁.D X0₁.D
          rw [hDm1]; rw [hDc] at hsc_conv
          have hm_e := Int.mul_le_mul_of_nonneg_left hsc_e.1 (Int.natCast_nonneg X0₁.D)
          rw [Int.mul_sub] at hm_e; rw [Int.mul_sub, Int.mul_sub]
          have a1 : (X₂.D : Int) * (2 * entNum M (Dist.convF2 n X₁ X0₁)) = 2 * ((X₂.D : Int) * entNum M (Dist.convF2 n X₁ X0₁)) := by ac_rfl
          have a2 : (X₂.D : Int) * ((X0₁.D : Int) * entNum M X₁) = (X0₁.D : Int) * ((X₂.D : Int) * entNum M X₁) := by ac_rfl
          have a3 : (X₂.D : Int) * ((X₁.D : Int) * entNum M X0₁) = (X₁.D : Int) * (X₂.D : Int) * entNum M X0₁ := by ac_rfl
          have a4 : (X₂.D : Int) * ((X₁.D : Int) * (X0₁.D : Int)) = (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) := by ac_rfl
          have a5 : (X0₁.D : Int) * ((X₂.D : Int) * (X₁.D : Int)) = (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) := by ac_rfl
          have a6 : 3 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) = 3 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
          rw [a4] at hsc_conv; rw [a5] at hm_e; rw [a1, a2, a3, a6]; omega
        have hce := (sumPairDist_condEntNum_bounds M n X₁ X₂).1
        change _ ≤ condEntNum M J1 at hce
        have hdrop : entNum M (Dist.marg1 J1) - condEntNum M J1 ≤
                     entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂ + 2 * (X₁.D : Int) * (X₂.D : Int) := by
          have hsc2 := hsc_e.2
          have e1 : (X₂.D : Int) * (X₁.D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.mul_comm _ _
          have e2 : 2 * (X₁.D : Int) * (X₂.D : Int) = 2 * ((X₁.D : Int) * (X₂.D : Int)) := by ac_rfl
          rw [e1] at hsc2; rw [e2]; omega
        have hm_d := Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg X0₁.D)
        rw [Int.mul_add] at hm_d; rw [hJ1D] at h1
        have a1 : (X0₁.D : Int) * (2 * (X₁.D : Int) * (X₂.D : Int)) = 2 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a2 : 3 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) = 3 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a3 : 4 * ((X₁.D : Int) * (X₂.D : Int)) * (X0₁.D : Int) = 4 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        have a4 : 9 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) = 9 * ((X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) := by ac_rfl
        rw [a1] at hm_d; rw [a2] at hruz_sc; rw [a3] at h1; rw [a4]; omega
      have hJ2_c : condRuzsaNum M n J2 (Dist.lift1 X0₂) ≤
                   (X₁.D : Int) * ruzsaNum M n X₂ X0₂ +
                   (X0₂.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) +
                   9 * (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by
        have h1 := condRuzsaNum_lift1_le M n J2 X0₂
        have hsc_e := entNum_scale M X₁.D X₁.hD X₂ (Dist.marg1 J2) (fun x hx => sumPairDist_marg1 n X₂ X₁ x hx)
        have hsc_c : ∀ u, u < N → (Dist.convF2 n (Dist.marg1 J2) X0₂).w u = X₁.D * (Dist.convF2 n X₂ X0₂).w u := by
          intro u _; simp only [Dist.convF2]
          rw [← sumRangeNat_mul_left]
          exact sumRangeNat_congr (fun x hx => by rw [sumPairDist_marg1 n X₂ X₁ x hx]; ac_rfl)
        have hsc_conv := (entNum_scale M X₁.D X₁.hD (Dist.convF2 n X₂ X0₂) (Dist.convF2 n (Dist.marg1 J2) X0₂) hsc_c).2
        have hruz_sc : ruzsaNum M n (Dist.marg1 J2) X0₂ ≤ (X₁.D : Int) * ruzsaNum M n X₂ X0₂ + 3 * (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by
          unfold ruzsaNum
          have hDm1 : ((Dist.marg1 J2).D : Int) = (X₂.D : Int) * (X₁.D : Int) := hJ2D
          have hDc : ((Dist.convF2 n X₂ X0₂).D : Int) = (X₂.D : Int) * (X0₂.D : Int) := Int.natCast_mul X₂.D X0₂.D
          rw [hDm1]; rw [hDc] at hsc_conv
          have hm_e := Int.mul_le_mul_of_nonneg_left hsc_e.1 (Int.natCast_nonneg X0₂.D)
          rw [Int.mul_sub] at hm_e; rw [Int.mul_sub, Int.mul_sub]
          have a1 : (X₁.D : Int) * (2 * entNum M (Dist.convF2 n X₂ X0₂)) = 2 * ((X₁.D : Int) * entNum M (Dist.convF2 n X₂ X0₂)) := by ac_rfl
          have a2 : (X₁.D : Int) * ((X0₂.D : Int) * entNum M X₂) = (X0₂.D : Int) * ((X₁.D : Int) * entNum M X₂) := by ac_rfl
          have a3 : (X₁.D : Int) * ((X₂.D : Int) * entNum M X0₂) = (X₂.D : Int) * (X₁.D : Int) * entNum M X0₂ := by ac_rfl
          have a4 : (X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int)) = (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by ac_rfl
          have a5 : (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int)) = (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) := by ac_rfl
          have a6 : 3 * (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) = 3 * ((X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
          rw [a4] at hsc_conv; rw [a5] at hm_e; rw [a1, a2, a3, a6]; omega
        have hce := (sumPairDist_condEntNum_bounds M n X₂ X₁).1
        change _ ≤ condEntNum M J2 at hce
        rw [convF2_comm_entNum M n X₂ X₁] at hce
        have hdrop : entNum M (Dist.marg1 J2) - condEntNum M J2 ≤
                     entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁ + 2 * (X₁.D : Int) * (X₂.D : Int) := by
          have hsc2 := hsc_e.2
          have e1 : (X₂.D : Int) * (X₁.D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.mul_comm _ _
          have e2 : 2 * (X₁.D : Int) * (X₂.D : Int) = 2 * ((X₁.D : Int) * (X₂.D : Int)) := by ac_rfl
          rw [e1] at hce; rw [e2]; omega
        have hm_d := Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg X0₂.D)
        rw [Int.mul_add] at hm_d; rw [hJ2D] at h1
        have a1 : (X0₂.D : Int) * (2 * (X₁.D : Int) * (X₂.D : Int)) = 2 * ((X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a2 : 3 * (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) = 3 * ((X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a3 : 4 * ((X₂.D : Int) * (X₁.D : Int)) * (X0₂.D : Int) = 4 * ((X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        have a4 : 9 * (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) = 9 * ((X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) := by ac_rfl
        rw [a1] at hm_d; rw [a2] at hruz_sc; rw [a3] at h1; rw [a4]; omega
      let C_fac : Int := (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
      have hC_pos : 0 < C_fac := by
        have : 0 < X₁.D * X₂.D * X0₁.D * X0₂.D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos X₁.hD X₂.hD) X0₁.hD) X0₂.hD
        have heq : ((X₁.D * X₂.D * X0₁.D * X0₂.D : Nat) : Int) = C_fac := by simp only [Int.natCast_mul, C_fac]
        rw [← heq]; exact Int.natCast_pos.mpr this
      unfold tauNum at hc; rw [hJ1D, hJ2D] at hc
      have hm1 := Int.mul_le_mul_of_nonneg_left hJ1_c (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X0₂.D))))
      have hm2 := Int.mul_le_mul_of_nonneg_left hJ2_c (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)) (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X0₁.D))))
      have hC_le : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n J1 J2)) ≤
                   C_fac * (50 * (M : Int) * (Ω.D : Int) + (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 50 * (E_den : Int) * (Ω.D : Int)) := by
        simp only [Int.mul_add] at hc hm1 hm2 ⊢
        have hΩ_nn : (0 : Int) ≤ C_fac * ((E_den : Int) * (Ω.D : Int)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D))
        have hsum_ruz : (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) +
                        (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) = ruzsaNum M n X₁ X₂ := by
          unfold ruzsaNum; omega
        have p1 : (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂) =
                  C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by simp only [C_fac]; ac_rfl
        have p2 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * condRuzsaNum M n J1 J2) =
                  C_fac * (25 * (E_den : Int) * condRuzsaNum M n J1 J2) := by simp only [C_fac]; ac_rfl
        have p3 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₂.D : Int) * (X₁.D : Int)) * (X0₂.D : Int) * condRuzsaNum M n J1 (Dist.lift1 X0₁)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * condRuzsaNum M n J1 (Dist.lift1 X0₁) := by ac_rfl
        have p4 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (((X₁.D : Int) * (X₂.D : Int)) * (X0₁.D : Int) * condRuzsaNum M n J2 (Dist.lift1 X0₂)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * condRuzsaNum M n J2 (Dist.lift1 X0₂) := by ac_rfl
        have p5 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * ((X₂.D : Int) * ruzsaNum M n X₁ X0₁) =
                  (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁) := by ac_rfl
        have p6 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * ((X₁.D : Int) * ruzsaNum M n X₂ X0₂) =
                  (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) := by ac_rfl
        have p7 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * ((X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂)) =
                  (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) := by simp only [C_fac]; ac_rfl
        have p8 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * ((X0₂.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁)) =
                  (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) := by simp only [C_fac]; ac_rfl
        have p78 : (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₁.D : Int) * entNum M X₂) +
                   (C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int))) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) =
                   C_fac * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by
          rw [← Int.mul_add, hsum_ruz]; ac_rfl
        have p9 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₂.D : Int))) * (9 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) =
                  9 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p10 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ((X₂.D : Int) * (X0₁.D : Int))) * (9 * (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int)) =
                   9 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by simp only [C_fac, hΩD]; ac_rfl
        have p11 : 50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int)) * ((X₂.D : Int) * (X₁.D : Int)) * (X0₁.D : Int) * (X0₂.D : Int) =
                   C_fac * (50 * (M : Int) * (Ω.D : Int)) := by simp only [C_fac, hΩD]; ac_rfl
        have p13 : C_fac * (50 * (E_den : Int) * (Ω.D : Int)) = 50 * (C_fac * ((E_den : Int) * (Ω.D : Int))) := by ac_rfl
        have p14 : C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n J1 J2)) =
                   C_fac * (25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) -
                   C_fac * (25 * (E_den : Int) * condRuzsaNum M n J1 J2) := by rw [Int.mul_sub, Int.mul_sub]
        rw [p1, p2, p3, p4, p11] at hc; rw [p5, p7, p9] at hm1; rw [p6, p8, p10] at hm2
        rw [p14, p13]; omega
      exact le_of_mul_pos_left hC_pos hC_le
    -- Combine `hI2_fib`, `hD1`, `hD2`!
    have hmul := Int.mul_le_mul_of_nonneg_left hI2_fib (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (Int.natCast_nonneg E_den))
    have eL : 25 * (E_den : Int) * (2 * I2) = 50 * (E_den : Int) * I2 := by
      calc 25 * (E_den : Int) * (2 * I2) = (25 * 2) * ((E_den : Int) * I2) := by ac_rfl
        _ = 50 * (E_den : Int) * I2 := by ac_rfl
    have eR : 25 * (E_den : Int) * (2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁) -
                condRuzsaNum M n (sumPairDist n X₁ X₂) (sumPairDist n X₂ X₁) + 8 * (Ω.D : Int)) =
              25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)) +
              25 * (E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n (sumPairDist n X₁ X₂) (sumPairDist n X₂ X₁)) +
              200 * ((E_den : Int) * (Ω.D : Int)) := by
      have hsub : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ -
                  ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁) -
                  condRuzsaNum M n (sumPairDist n X₁ X₂) (sumPairDist n X₂ X₁) + 8 * (Ω.D : Int) =
                  ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - ruzsaNum M n (Dist.convF2 n X₁ X₂) (Dist.convF2 n X₂ X₁)) +
                  ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ - condRuzsaNum M n (sumPairDist n X₁ X₂) (sumPairDist n X₂ X₁)) +
                  8 * (Ω.D : Int) := by
        have e : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        omega
      rw [hsub, Int.mul_add, Int.mul_add]; congr 1
      calc 25 * (E_den : Int) * (8 * (Ω.D : Int)) = (25 * 8) * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
        _ = 200 * ((E_den : Int) * (Ω.D : Int)) := rfl
    have eΩ1 : 50 * (E_den : Int) * (Ω.D : Int) = 50 * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
    have eΩ2 : 400 * (E_den : Int) * (Ω.D : Int) = 400 * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
    have eM1 : 50 * (M : Int) * (Ω.D : Int) = 50 * ((M : Int) * (Ω.D : Int)) := by ac_rfl
    have eM2 : 100 * (M : Int) * (Ω.D : Int) = 100 * ((M : Int) * (Ω.D : Int)) := by ac_rfl
    have eK2 : 2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have hnn : (0 : Int) ≤ (E_den : Int) * (Ω.D : Int) := Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D)
    rw [eL, eR] at hmul; rw [eΩ1, eM1] at hD1 hD2; rw [eΩ2, eM2, eK2]
    omega
  -- Total mutual information sum `I1 + I2 + I3`!
  have hI_sum : 50 * (E_den : Int) * (I1 + I2 + I3) ≤
      300 * (M : Int) * (Ω.D : Int) +
      10 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      1200 * (E_den : Int) * (Ω.D : Int) := by
    rw [hI3_eq_I1]
    have eL : 50 * (E_den : Int) * (I1 + I2 + I1) = 2 * (50 * (E_den : Int) * I1) + 50 * (E_den : Int) * I2 := by
      rw [Int.mul_add, Int.mul_add]; omega
    have eM1 : 100 * (M : Int) * (Ω.D : Int) = 100 * ((M : Int) * (Ω.D : Int)) := by ac_rfl
    have eM3 : 300 * (M : Int) * (Ω.D : Int) = 300 * ((M : Int) * (Ω.D : Int)) := by ac_rfl
    have eK4 : 4 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 4 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have eK2 : 2 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have eK10 : 10 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 10 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have eΩ4 : 400 * (E_den : Int) * (Ω.D : Int) = 400 * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
    have eΩ12 : 1200 * (E_den : Int) * (Ω.D : Int) = 1200 * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
    rw [eL, eM3, eK10, eΩ12]; rw [eM1, eK4, eΩ4] at hI1_le; rw [eM1, eK2, eΩ4] at hI2_le
    omega
  -- (E) Three cyclic calls to `triple_bsg_tau_bound`!
  have hB1 := triple_bsg_tau_bound M n E_den X0₁ X0₂ X₁ X₂ hmin Ω fT2 fT1 fT3 fS hfT2 hfT1 hfT3 hfS hT21
  have hB2 := triple_bsg_tau_bound M n E_den X0₁ X0₂ X₁ X₂ hmin Ω fT2 fT3 fT1 fS hfT2 hfT3 hfT1 hfS hT23
  have hB3 := triple_bsg_tau_bound M n E_den X0₁ X0₂ X₁ X₂ hmin Ω fT3 fT1 fT2 fS hfT3 hfT1 hfT2 hfS hT31
  dsimp only [] at hB1 hB2 hB3
  -- Bound the 3 conditioning drops `HT1 - HT1S + HS`, `HT3 - HT3S + HS`, `HT2 - HT2S + HS`!
  have hT1_sc := entNum_scale M (X₁.D * X₂.D) hD12_pos (Dist.convF2 n X₁ X₂) (Dist.push Ω fT1 hfT1) hT1_w
  have hT3_sc := entNum_scale M (X₁.D * X₂.D) hD12_pos (Dist.convF2 n X₁ X₂) (Dist.push Ω fT3 hfT3) hT3_w
  have hT2_sc := entNum_scale M (X₂.D * X₂.D) (Nat.mul_pos X₂.hD X₂.hD) (Dist.convF2 n X₁ X₁) (Dist.push Ω fT2 hfT2) hT2_w
  have hdrop_T1 : HT1 - HT1S + HS ≤ 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 28 * (Ω.D : Int) := by
    have h4 := entNum_four_sum_le M n X₁ X₂
    have h12D : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
    have hsc2 := hT1_sc.2
    rw [h12D, Int.natCast_mul] at hsc2
    have eΩ : ((X₁.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e26 : 26 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) = 26 * (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e2 : 2 * ((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂) =
              2 * (((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂)) := by ac_rfl
    rw [eΩ] at hsc2; rw [e26] at h4; rw [e2] at hT1S_ge; rw [hS_eq]
    change entNum M (Dist.push Ω fT1 hfT1) - HT1S + _ ≤ _; omega
  have hdrop_T3 : HT3 - HT3S + HS ≤ 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 28 * (Ω.D : Int) := by
    have h4 := entNum_four_sum_le M n X₁ X₂
    have h12D : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
    have hsc2 := hT3_sc.2
    rw [h12D, Int.natCast_mul] at hsc2
    have eΩ : ((X₁.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e26 : 26 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) = 26 * (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e2 : 2 * ((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂) =
              2 * (((X₁.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₂)) := by ac_rfl
    rw [eΩ] at hsc2; rw [e26] at h4; rw [e2] at hT3S_ge; rw [hS_eq]
    change entNum M (Dist.push Ω fT3 hfT3) - HT3S + _ ≤ _; omega
  have hdrop_T2 : HT2 - HT2S + HS ≤ 3 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 36 * (Ω.D : Int) := by
    have h4 := entNum_four_sum_le M n X₁ X₂
    have hsub := entNum_convF2_sub_left_le M n X₂ X₁
    rw [convF2_comm_entNum M n X₂ X₁] at hsub
    have hr_sym : ruzsaNum M n X₂ X₁ = ruzsaNum M n X₁ X₂ := by unfold ruzsaNum; rw [convF2_comm_entNum M n X₂ X₁]; omega
    rw [hr_sym] at hsub
    have hge2 := entNum_convF2_ge_left M n X₂ X₂
    have hsc2 := hT2_sc.2
    have h11D : ((Dist.convF2 n X₁ X₁).D : Int) = (X₁.D : Int) * (X₁.D : Int) := Int.natCast_mul X₁.D X₁.D
    rw [h11D, Int.natCast_mul] at hsc2
    have hm_sub := Int.mul_le_mul_of_nonneg_left hsub (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D))
    have hm_ge2 := Int.mul_le_mul_of_nonneg_left hge2 (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₁.D))
    rw [Int.mul_sub, Int.mul_add] at hm_sub; rw [Int.mul_sub] at hm_ge2
    have eΩ : ((X₂.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₁.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e26 : 26 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) = 26 * (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e4a : (X₁.D : Int) * (X₂.D : Int) * (4 * (X₂.D : Int) * (X₁.D : Int)) = 4 * (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have e4b : (X₁.D : Int) * (X₁.D : Int) * (4 * (X₂.D : Int) * (X₂.D : Int)) = 4 * (Ω.D : Int) := by rw [hΩD]; ac_rfl
    have eX2 : (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * entNum M X₂) = (X₁.D : Int) * (X₁.D : Int) * ((X₂.D : Int) * entNum M X₂) := by ac_rfl
    have e11 : ((X₂.D : Int) * (X₂.D : Int)) * entNum M (Dist.convF2 n X₁ X₁) = (X₂.D : Int) * (X₂.D : Int) * entNum M (Dist.convF2 n X₁ X₁) := by ac_rfl
    have e22 : (X₁.D : Int) * (X₁.D : Int) * entNum M (Dist.convF2 n X₂ X₂) = (X₁.D : Int) * (X₁.D : Int) * entNum M (Dist.convF2 n X₂ X₂) := rfl
    have eK2 : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have eK3 : 3 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 3 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    rw [eΩ, e11] at hsc2; rw [e26, eK2] at h4; rw [eX2, e4a] at hm_sub; rw [e4b] at hm_ge2; rw [hS_eq, eK3]
    change entNum M (Dist.push Ω fT2 hfT2) - HT2S + _ ≤ _; omega
  -- Bound the 4 unconditional Ruzsa distances `ruzsaNum (push T_i) X0_j`!
  have hruz_scale : ∀ (c : Nat) (hc : 0 < c) (P Q R : Dist (2 ^ n)),
      (∀ u, u < N → Q.w u = c * P.w u) →
      ruzsaNum M n Q R ≤ (c : Int) * ruzsaNum M n P R + 3 * (c : Int) * (P.D : Int) * (R.D : Int) := by
    intro c hc P Q R hw
    have hse := entNum_scale M c hc P Q hw
    have hcw : ∀ u, u < N → (Dist.convF2 n Q R).w u = c * (Dist.convF2 n P R).w u := by
      intro u _; simp only [Dist.convF2]; rw [← sumRangeNat_mul_left]
      exact sumRangeNat_congr (fun x hx => by rw [hw x hx]; ac_rfl)
    have hsc := (entNum_scale M c hc (Dist.convF2 n P R) (Dist.convF2 n Q R) hcw).2
    have hQD : (Q.D : Int) = (c : Int) * (P.D : Int) := by
      have : Q.D = c * P.D := by rw [← Q.hsum, sumRangeNat_congr hw, sumRangeNat_mul_left, P.hsum]
      exact_mod_cast this
    have hCD : ((Dist.convF2 n P R).D : Int) = (P.D : Int) * (R.D : Int) := Int.natCast_mul P.D R.D
    rw [hCD] at hsc
    have hme := Int.mul_le_mul_of_nonneg_left hse.1 (Int.natCast_nonneg R.D)
    rw [Int.mul_sub] at hme
    unfold ruzsaNum; rw [hQD, Int.mul_sub, Int.mul_sub]
    have a1 : (c : Int) * (2 * entNum M (Dist.convF2 n P R)) = 2 * ((c : Int) * entNum M (Dist.convF2 n P R)) := by ac_rfl
    have a2 : (c : Int) * ((R.D : Int) * entNum M P) = (R.D : Int) * ((c : Int) * entNum M P) := by ac_rfl
    have a3 : (c : Int) * ((P.D : Int) * entNum M R) = (c : Int) * (P.D : Int) * entNum M R := by ac_rfl
    have a4 : (c : Int) * ((P.D : Int) * (R.D : Int)) = (c : Int) * (P.D : Int) * (R.D : Int) := by ac_rfl
    have a5 : (R.D : Int) * ((c : Int) * (P.D : Int)) = (c : Int) * (P.D : Int) * (R.D : Int) := by ac_rfl
    have a6 : 3 * (c : Int) * (P.D : Int) * (R.D : Int) = 3 * ((c : Int) * (P.D : Int) * (R.D : Int)) := by ac_rfl
    rw [a4] at hsc; rw [a5] at hme; rw [a1, a2, a3, a6]; omega
  have hR_T2_1 : ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ ≤
      (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ +
      (X0₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      25 * (Ω.D : Int) * (X0₁.D : Int) := by
    have hs := hruz_scale (X₂.D * X₂.D) (Nat.mul_pos X₂.hD X₂.hD) (Dist.convF2 n X₁ X₁) (Dist.push Ω fT2 hfT2) X0₁ hT2_w
    have hr := ruzsaNum_conv_left_le M n X₁ X₁ X0₁
    have hself := entNum_self_conv_sub_le M n X₁ X₂
    have hm_r := Int.mul_le_mul_of_nonneg_left hr (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X₂.D))
    have hm_s := Int.mul_le_mul_of_nonneg_left hself (Int.mul_nonneg (Int.natCast_nonneg X₂.D) (Int.natCast_nonneg X0₁.D))
    rw [Int.mul_add, Int.mul_add] at hm_r; rw [Int.mul_add] at hm_s
    have h11D : ((Dist.convF2 n X₁ X₁).D : Int) = (X₁.D : Int) * (X₁.D : Int) := Int.natCast_mul X₁.D X₁.D
    rw [h11D, Int.natCast_mul] at hs
    have a1 : 3 * ((X₂.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₁.D : Int)) * (X0₁.D : Int) = 3 * ((Ω.D : Int) * (X0₁.D : Int)) := by rw [hΩD]; ac_rfl
    have a2 : (X₂.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X0₁) = (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ := by ac_rfl
    have a3 : (X₂.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₁) - (X₁.D : Int) * entNum M X₁)) =
              (X₂.D : Int) * (X0₁.D : Int) * ((X₂.D : Int) * (entNum M (Dist.convF2 n X₁ X₁) - (X₁.D : Int) * entNum M X₁)) := by ac_rfl
    have a4 : (X₂.D : Int) * (X₂.D : Int) * (12 * (X₁.D : Int) * (X₁.D : Int) * (X0₁.D : Int)) = 12 * ((Ω.D : Int) * (X0₁.D : Int)) := by rw [hΩD]; ac_rfl
    have a5 : (X₂.D : Int) * (X0₁.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₁ X₂) = (X0₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
    have a6 : (X₂.D : Int) * (X0₁.D : Int) * (10 * (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int)) = 10 * ((Ω.D : Int) * (X0₁.D : Int)) := by rw [hΩD]; ac_rfl
    have a7 : 25 * (Ω.D : Int) * (X0₁.D : Int) = 25 * ((Ω.D : Int) * (X0₁.D : Int)) := by ac_rfl
    rw [a1] at hs; rw [a2, a3, a4] at hm_r; rw [a5, a6] at hm_s; rw [a7]; omega
  have hR_T1_2 : ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ ≤
      (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ +
      (X0₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      19 * (Ω.D : Int) * (X0₂.D : Int) := by
    have hs := hruz_scale (X₁.D * X₂.D) hD12_pos (Dist.convF2 n X₁ X₂) (Dist.push Ω fT1 hfT1) X0₂ hT1_w
    have hcomm : ruzsaNum M n (Dist.convF2 n X₁ X₂) X0₂ = ruzsaNum M n (Dist.convF2 n X₂ X₁) X0₂ := by
      unfold ruzsaNum
      have hD : (Dist.convF2 n X₁ X₂).D = (Dist.convF2 n X₂ X₁).D := Nat.mul_comm X₁.D X₂.D
      have h1 := convF2_comm_entNum M n X₁ X₂
      have h2 : entNum M (Dist.convF2 n (Dist.convF2 n X₁ X₂) X0₂) = entNum M (Dist.convF2 n (Dist.convF2 n X₂ X₁) X0₂) := by
        apply entNum_congr; intro z _
        simp only [Dist.convF2]
        apply sumRangeNat_congr; intro u hu; congr 1
        exact sumRangeNat_eq_of_bij (n := N) _ _ (fun x => x ^^^ u) (fun y => y ^^^ u)
          (fun _ hx => xor_lt_pow_two hx hu) (fun _ hy => xor_lt_pow_two hy hu)
          (fun x _ => xor_cancel_right x u) (fun y _ => xor_cancel_right y u)
          (fun x _ => by rw [xor_cancel_right, Nat.mul_comm])
      rw [hD, h1, h2]
    have hr := ruzsaNum_conv_left_le M n X₂ X₁ X0₂
    have hsub := entNum_convF2_sub_left_le M n X₂ X₁
    have hr_sym : ruzsaNum M n X₂ X₁ = ruzsaNum M n X₁ X₂ := by unfold ruzsaNum; rw [convF2_comm_entNum M n X₂ X₁]; omega
    rw [hr_sym] at hsub
    rw [hcomm] at hs
    have h12D : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
    rw [h12D, Int.natCast_mul] at hs
    have hm_r := Int.mul_le_mul_of_nonneg_left hr (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D))
    have hm_s := Int.mul_le_mul_of_nonneg_left hsub (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₂.D))
    rw [Int.mul_add, Int.mul_add] at hm_r; rw [Int.mul_add] at hm_s
    have a1 : 3 * ((X₁.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₂.D : Int)) * (X0₂.D : Int) = 3 * ((Ω.D : Int) * (X0₂.D : Int)) := by rw [hΩD]; ac_rfl
    have a2 : (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * ruzsaNum M n X₂ X0₂) = (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ := by ac_rfl
    have a3 : (X₁.D : Int) * (X₂.D : Int) * ((X0₂.D : Int) * (entNum M (Dist.convF2 n X₂ X₁) - (X₁.D : Int) * entNum M X₂)) =
              (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * (entNum M (Dist.convF2 n X₂ X₁) - (X₁.D : Int) * entNum M X₂) := by ac_rfl
    have a4 : (X₁.D : Int) * (X₂.D : Int) * (12 * (X₂.D : Int) * (X₁.D : Int) * (X0₂.D : Int)) = 12 * ((Ω.D : Int) * (X0₂.D : Int)) := by rw [hΩD]; ac_rfl
    have a5 : (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂ = (X0₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
    have a6 : (X₁.D : Int) * (X₂.D : Int) * (X0₂.D : Int) * (4 * (X₂.D : Int) * (X₁.D : Int)) = 4 * ((Ω.D : Int) * (X0₂.D : Int)) := by rw [hΩD]; ac_rfl
    have a7 : 19 * (Ω.D : Int) * (X0₂.D : Int) = 19 * ((Ω.D : Int) * (X0₂.D : Int)) := by ac_rfl
    rw [a1] at hs; rw [a2, a3, a4] at hm_r; rw [a5, a6] at hm_s; rw [a7]; omega
  have hR_T3_2 : ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₂ ≤
      (X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂ +
      (X0₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      19 * (Ω.D : Int) * (X0₂.D : Int) := by
    have heq : ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₂ = ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ := by
      unfold ruzsaNum
      have hD : (Dist.push Ω fT3 hfT3).D = (Dist.push Ω fT1 hfT1).D := rfl
      have h1 : entNum M (Dist.push Ω fT3 hfT3) = entNum M (Dist.push Ω fT1 hfT1) :=
        entNum_congr M _ _ (fun u hu => by rw [hT3_w u hu, hT1_w u hu])
      have h2 : entNum M (Dist.convF2 n (Dist.push Ω fT3 hfT3) X0₂) = entNum M (Dist.convF2 n (Dist.push Ω fT1 hfT1) X0₂) :=
        entNum_congr M _ _ (fun u _ => by simp only [Dist.convF2]; exact sumRangeNat_congr (fun x hx => by rw [hT3_w x hx, hT1_w x hx]))
      rw [hD, h1, h2]
    rw [heq]; exact hR_T1_2
  have hR_T3_1 : ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₁ ≤
      (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ +
      (X0₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
      19 * (Ω.D : Int) * (X0₁.D : Int) := by
    have hs := hruz_scale (X₁.D * X₂.D) hD12_pos (Dist.convF2 n X₁ X₂) (Dist.push Ω fT3 hfT3) X0₁ hT3_w
    have hr := ruzsaNum_conv_left_le M n X₁ X₂ X0₁
    have hsub := entNum_convF2_sub_left_le M n X₁ X₂
    have h12D : ((Dist.convF2 n X₁ X₂).D : Int) = (X₁.D : Int) * (X₂.D : Int) := Int.natCast_mul X₁.D X₂.D
    rw [h12D, Int.natCast_mul] at hs
    have hm_r := Int.mul_le_mul_of_nonneg_left hr (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D))
    have hm_s := Int.mul_le_mul_of_nonneg_left hsub (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg X₁.D) (Int.natCast_nonneg X₂.D)) (Int.natCast_nonneg X0₁.D))
    rw [Int.mul_add, Int.mul_add] at hm_r; rw [Int.mul_add] at hm_s
    have a1 : 3 * ((X₁.D : Int) * (X₂.D : Int)) * ((X₁.D : Int) * (X₂.D : Int)) * (X0₁.D : Int) = 3 * ((Ω.D : Int) * (X0₁.D : Int)) := by rw [hΩD]; ac_rfl
    have a2 : (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * ruzsaNum M n X₁ X0₁) = (X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁ := by ac_rfl
    have a3 : (X₁.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁)) =
              (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (entNum M (Dist.convF2 n X₁ X₂) - (X₂.D : Int) * entNum M X₁) := by ac_rfl
    have a4 : (X₁.D : Int) * (X₂.D : Int) * (12 * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int)) = 12 * ((Ω.D : Int) * (X0₁.D : Int)) := by rw [hΩD]; ac_rfl
    have a5 : (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₁ X₂ = (X0₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ := by ac_rfl
    have a6 : (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (4 * (X₁.D : Int) * (X₂.D : Int)) = 4 * ((Ω.D : Int) * (X0₁.D : Int)) := by rw [hΩD]; ac_rfl
    have a7 : 19 * (Ω.D : Int) * (X0₁.D : Int) = 19 * ((Ω.D : Int) * (X0₁.D : Int)) := by ac_rfl
    rw [a1] at hs; rw [a2, a3, a4] at hm_r; rw [a5, a6] at hm_s; rw [a7]; omega
  -- (F) Sum `hB1 + hB2 + hB3`, cancel `X₁.D * X₂.D * X0₁.D * X0₂.D > 0`, plug in `hI_sum`, and cancel `X₁.D * X₂.D > 0`!
  -- First sum the inner brackets of `hB1, hB2, hB3`!
  have hsum_inner :
      (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I1 + 4 * (HT3S - HS) - 2 * (HT2S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
       (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ + (X0₁.D : Int) * (HT2 - HT2S + HS + I1 + HT3S - HT1S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
       (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ + (X0₂.D : Int) * (HT1 - HT1S + HS + I1 + HT3S - HT2S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
      (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I3 + 4 * (HT1S - HS) - 2 * (HT2S - HS) - 2 * (HT3S - HS) + 40 * (Ω.D : Int)) +
       (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ + (X0₁.D : Int) * (HT2 - HT2S + HS + I3 + HT1S - HT3S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
       (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₂ + (X0₂.D : Int) * (HT3 - HT3S + HS + I3 + HT1S - HT2S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
      (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I2 + 4 * (HT2S - HS) - 2 * (HT3S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
       (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₁ + (X0₁.D : Int) * (HT3 - HT3S + HS + I2 + HT2S - HT1S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
       (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ + (X0₂.D : Int) * (HT1 - HT1S + HS + I2 + HT2S - HT3S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) ≤
      (X0₁.D : Int) * (X0₂.D : Int) * (
        152 * (I1 + I2 + I3) +
        20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
        3500 * (Ω.D : Int)) +
      3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ + (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) := by
    have hX012_nn : (0 : Int) ≤ (X0₁.D : Int) * (X0₂.D : Int) := Int.mul_nonneg (Int.natCast_nonneg X0₁.D) (Int.natCast_nonneg X0₂.D)
    have hΩ0_nn : (0 : Int) ≤ (X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int) := Int.mul_nonneg hX012_nn (Int.natCast_nonneg Ω.D)
    -- Step F1: Exact algebraic collapse of the 3 cyclic brackets (`4H - 2H - 2H = 0` AND `2H - H - H = 0`)!
    have hcol :
        (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I1 + 4 * (HT3S - HS) - 2 * (HT2S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
         (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ + (X0₁.D : Int) * (HT2 - HT2S + HS + I1 + HT3S - HT1S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
         (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ + (X0₂.D : Int) * (HT1 - HT1S + HS + I1 + HT3S - HT2S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
        (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I3 + 4 * (HT1S - HS) - 2 * (HT2S - HS) - 2 * (HT3S - HS) + 40 * (Ω.D : Int)) +
         (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ + (X0₁.D : Int) * (HT2 - HT2S + HS + I3 + HT1S - HT3S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
         (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₂ + (X0₂.D : Int) * (HT3 - HT3S + HS + I3 + HT1S - HT2S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
        (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I2 + 4 * (HT2S - HS) - 2 * (HT3S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
         (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₁ + (X0₁.D : Int) * (HT3 - HT3S + HS + I2 + HT2S - HT1S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
         (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ + (X0₂.D : Int) * (HT1 - HT1S + HS + I2 + HT2S - HT3S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) =
        (X0₁.D : Int) * (X0₂.D : Int) * (
          152 * (I1 + I2 + I3) +
          2 * (HT1 - HT1S + HS) + 2 * (HT2 - HT2S + HS) + 2 * (HT3 - HT3S + HS) +
          3048 * (Ω.D : Int)) +
        2 * ((X0₂.D : Int) * ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁) +
        (X0₂.D : Int) * ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₁ +
        2 * ((X0₁.D : Int) * ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂) +
        (X0₁.D : Int) * ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₂ := by
      -- Factor out `(X0₁.D : Int) * (X0₂.D : Int)` from every entropy/Ω term!
      have f1 : ∀ (a b c : Int), 25 * (X0₁.D : Int) * (X0₂.D : Int) * a + 25 * (X0₁.D : Int) * (X0₂.D : Int) * b + 25 * (X0₁.D : Int) * (X0₂.D : Int) * c =
                (X0₁.D : Int) * (X0₂.D : Int) * (25 * (a + b + c)) := by
        intro a b c; rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have t1 : 25 * (X0₁.D : Int) * (X0₂.D : Int) * a = (X0₁.D : Int) * (X0₂.D : Int) * (25 * a) := by ac_rfl
        have t2 : 25 * (X0₁.D : Int) * (X0₂.D : Int) * b = (X0₁.D : Int) * (X0₂.D : Int) * (25 * b) := by ac_rfl
        have t3 : 25 * (X0₁.D : Int) * (X0₂.D : Int) * c = (X0₁.D : Int) * (X0₂.D : Int) * (25 * c) := by ac_rfl
        rw [t1, t2, t3]
      have f2 : ∀ (r x : Int), (X0₂.D : Int) * (r + (X0₁.D : Int) * x + 8 * (Ω.D : Int) * (X0₁.D : Int)) =
                (X0₂.D : Int) * r + (X0₁.D : Int) * (X0₂.D : Int) * (x + 8 * (Ω.D : Int)) := by
        intro r x; rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.add_assoc]
        congr 1; congr 1 <;> ac_rfl
      have f3 : ∀ (r x : Int), (X0₁.D : Int) * (r + (X0₂.D : Int) * x + 8 * (Ω.D : Int) * (X0₂.D : Int)) =
                (X0₁.D : Int) * r + (X0₁.D : Int) * (X0₂.D : Int) * (x + 8 * (Ω.D : Int)) := by
        intro r x; rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.add_assoc]
        congr 1; congr 1 <;> ac_rfl
      rw [f2, f2, f2, f3, f3, f3]
      have hmid_lin :
          25 * ((6 * I1 + 4 * (HT3S - HS) - 2 * (HT2S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
                (6 * I3 + 4 * (HT1S - HS) - 2 * (HT2S - HS) - 2 * (HT3S - HS) + 40 * (Ω.D : Int)) +
                (6 * I2 + 4 * (HT2S - HS) - 2 * (HT3S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int))) +
          ((HT2 - HT2S + HS + I1 + HT3S - HT1S + 8 * (Ω.D : Int)) +
           (HT1 - HT1S + HS + I1 + HT3S - HT2S + 8 * (Ω.D : Int)) +
           (HT2 - HT2S + HS + I3 + HT1S - HT3S + 8 * (Ω.D : Int)) +
           (HT3 - HT3S + HS + I3 + HT1S - HT2S + 8 * (Ω.D : Int)) +
           (HT3 - HT3S + HS + I2 + HT2S - HT1S + 8 * (Ω.D : Int)) +
           (HT1 - HT1S + HS + I2 + HT2S - HT3S + 8 * (Ω.D : Int))) =
          152 * (I1 + I2 + I3) +
          2 * (HT1 - HT1S + HS) + 2 * (HT2 - HT2S + HS) + 2 * (HT3 - HT3S + HS) +
          3048 * (Ω.D : Int) := by omega
      have hcomb := congrArg ((X0₁.D : Int) * (X0₂.D : Int) * ·) hmid_lin
      have e_add : (X0₁.D : Int) * (X0₂.D : Int) *
          (25 * ((6 * I1 + 4 * (HT3S - HS) - 2 * (HT2S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
                 (6 * I3 + 4 * (HT1S - HS) - 2 * (HT2S - HS) - 2 * (HT3S - HS) + 40 * (Ω.D : Int)) +
                 (6 * I2 + 4 * (HT2S - HS) - 2 * (HT3S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int))) +
           ((HT2 - HT2S + HS + I1 + HT3S - HT1S + 8 * (Ω.D : Int)) +
            (HT1 - HT1S + HS + I1 + HT3S - HT2S + 8 * (Ω.D : Int)) +
            (HT2 - HT2S + HS + I3 + HT1S - HT3S + 8 * (Ω.D : Int)) +
            (HT3 - HT3S + HS + I3 + HT1S - HT2S + 8 * (Ω.D : Int)) +
            (HT3 - HT3S + HS + I2 + HT2S - HT1S + 8 * (Ω.D : Int)) +
            (HT1 - HT1S + HS + I2 + HT2S - HT3S + 8 * (Ω.D : Int)))) =
          25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I1 + 4 * (HT3S - HS) - 2 * (HT2S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
          25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I3 + 4 * (HT1S - HS) - 2 * (HT2S - HS) - 2 * (HT3S - HS) + 40 * (Ω.D : Int)) +
          25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I2 + 4 * (HT2S - HS) - 2 * (HT3S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
          (X0₁.D : Int) * (X0₂.D : Int) * (HT2 - HT2S + HS + I1 + HT3S - HT1S + 8 * (Ω.D : Int)) +
          (X0₁.D : Int) * (X0₂.D : Int) * (HT1 - HT1S + HS + I1 + HT3S - HT2S + 8 * (Ω.D : Int)) +
          (X0₁.D : Int) * (X0₂.D : Int) * (HT2 - HT2S + HS + I3 + HT1S - HT3S + 8 * (Ω.D : Int)) +
          (X0₁.D : Int) * (X0₂.D : Int) * (HT3 - HT3S + HS + I3 + HT1S - HT2S + 8 * (Ω.D : Int)) +
          (X0₁.D : Int) * (X0₂.D : Int) * (HT3 - HT3S + HS + I2 + HT2S - HT1S + 8 * (Ω.D : Int)) +
          (X0₁.D : Int) * (X0₂.D : Int) * (HT1 - HT1S + HS + I2 + HT2S - HT3S + 8 * (Ω.D : Int)) := by
        rw [Int.mul_add, ← f1]
        simp only [Int.mul_add, Int.add_assoc]
      omega
    rw [hcol]
    -- Step F2: Substitute `hdrop_T1`, `hdrop_T2`, `hdrop_T3` and `hR_T2_1`, `hR_T3_1`, `hR_T1_2`, `hR_T3_2`!
    have hd_comb : 2 * (HT1 - HT1S + HS) + 2 * (HT2 - HT2S + HS) + 2 * (HT3 - HT3S + HS) ≤
                   14 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) + 184 * (Ω.D : Int) := by
      have k2 : 2 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 2 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
      have k3 : 3 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ = 3 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
      rw [k2] at hdrop_T1 hdrop_T3; rw [k3] at hdrop_T2; omega
    have hm_d := Int.mul_le_mul_of_nonneg_left hd_comb hX012_nn
    have hm_R21 := Int.mul_le_mul_of_nonneg_left hR_T2_1 (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.natCast_nonneg X0₂.D))
    have hm_R31 := Int.mul_le_mul_of_nonneg_left hR_T3_1 (Int.natCast_nonneg X0₂.D)
    have hm_R12 := Int.mul_le_mul_of_nonneg_left hR_T1_2 (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.natCast_nonneg X0₁.D))
    have hm_R32 := Int.mul_le_mul_of_nonneg_left hR_T3_2 (Int.natCast_nonneg X0₁.D)
    simp only [Int.mul_add] at hm_d hm_R21 hm_R31 hm_R12 hm_R32 ⊢
    -- Canonicalize products!
    have b1 : 2 * (X0₂.D : Int) * ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ = 2 * ((X0₂.D : Int) * ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁) := by ac_rfl
    have b2 : 2 * (X0₁.D : Int) * ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ = 2 * ((X0₁.D : Int) * ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂) := by ac_rfl
    have c1 : 2 * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁) =
              2 * ((X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁)) := by ac_rfl
    have c2 : (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X0₁) =
              (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁) := by ac_rfl
    have c3 : 2 * (X0₁.D : Int) * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂) =
              2 * ((X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) := by ac_rfl
    have c4 : (X0₁.D : Int) * ((X₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₂ X0₂) =
              (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) := by ac_rfl
    have c5 : 3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁) =
              3 * ((X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁)) := by ac_rfl
    have c6 : 3 * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂) =
              3 * ((X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) := by ac_rfl
    have d1 : (X0₁.D : Int) * (X0₂.D : Int) * (14 * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) =
              14 * ((X0₁.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by ac_rfl
    have d2 : 2 * (X0₂.D : Int) * ((X0₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
              2 * ((X0₁.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by ac_rfl
    have d3 : (X0₂.D : Int) * ((X0₁.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
              (X0₁.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have d4 : 2 * (X0₁.D : Int) * ((X0₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
              2 * ((X0₁.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by ac_rfl
    have d5 : (X0₁.D : Int) * ((X0₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
              (X0₁.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have d6 : (X0₁.D : Int) * (X0₂.D : Int) * (20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) =
              20 * ((X0₁.D : Int) * (X0₂.D : Int) * ((X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) := by ac_rfl
    have g1 : (X0₁.D : Int) * (X0₂.D : Int) * (184 * (Ω.D : Int)) = 184 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    have g2 : (X0₁.D : Int) * (X0₂.D : Int) * (3048 * (Ω.D : Int)) = 3048 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    have g3 : 2 * (X0₂.D : Int) * (25 * (Ω.D : Int) * (X0₁.D : Int)) = 50 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    have g4 : (X0₂.D : Int) * (19 * (Ω.D : Int) * (X0₁.D : Int)) = 19 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    have g5 : 2 * (X0₁.D : Int) * (19 * (Ω.D : Int) * (X0₂.D : Int)) = 38 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    have g6 : (X0₁.D : Int) * (19 * (Ω.D : Int) * (X0₂.D : Int)) = 19 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    have g7 : (X0₁.D : Int) * (X0₂.D : Int) * (3500 * (Ω.D : Int)) = 3500 * ((X0₁.D : Int) * (X0₂.D : Int) * (Ω.D : Int)) := by ac_rfl
    rw [d1, g1] at hm_d
    rw [b1, c1, d2, g3] at hm_R21
    rw [c2, d3, g4] at hm_R31
    rw [b2, c3, d4, g5] at hm_R12
    rw [c4, d5, g6] at hm_R32
    rw [g2, g7, d6, c5, c6]
    omega
  -- Now combine `hB1 + hB2 + hB3` with `hsum_inner`, cancel `X₁.D * X₂.D * X0₁.D * X0₂.D > 0`!
  have hEX_nn : (0 : Int) ≤ (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg X₁.D)) (Int.natCast_nonneg X₂.D)
  have hm_inner := Int.mul_le_mul_of_nonneg_left hsum_inner hEX_nn
  have hBsum :
      3 * ((E_den : Int) * (Ω.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂) ≤
      (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
        (X0₁.D : Int) * (X0₂.D : Int) * (152 * (I1 + I2 + I3) + 20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 3500 * (Ω.D : Int)) +
        3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ + (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) +
      150 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := by
    have hB1' : (E_den : Int) * (Ω.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
        (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) *
          (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I1 + 4 * (HT3S - HS) - 2 * (HT2S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
           (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ + (X0₁.D : Int) * (HT2 - HT2S + HS + I1 + HT3S - HT1S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
           (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ + (X0₂.D : Int) * (HT1 - HT1S + HS + I1 + HT3S - HT2S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
        50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := hB1
    have hB2' : (E_den : Int) * (Ω.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
        (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) *
          (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I3 + 4 * (HT1S - HS) - 2 * (HT2S - HS) - 2 * (HT3S - HS) + 40 * (Ω.D : Int)) +
           (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT2 hfT2) X0₁ + (X0₁.D : Int) * (HT2 - HT2S + HS + I3 + HT1S - HT3S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
           (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₂ + (X0₂.D : Int) * (HT3 - HT3S + HS + I3 + HT1S - HT2S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
        50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := hB2
    have hB3' : (E_den : Int) * (Ω.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ≤
        (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) *
          (25 * (X0₁.D : Int) * (X0₂.D : Int) * (6 * I2 + 4 * (HT2S - HS) - 2 * (HT3S - HS) - 2 * (HT1S - HS) + 40 * (Ω.D : Int)) +
           (X0₂.D : Int) * (ruzsaNum M n (Dist.push Ω fT3 hfT3) X0₁ + (X0₁.D : Int) * (HT3 - HT3S + HS + I2 + HT2S - HT1S) + 8 * (Ω.D : Int) * (X0₁.D : Int)) +
           (X0₁.D : Int) * (ruzsaNum M n (Dist.push Ω fT1 hfT1) X0₂ + (X0₂.D : Int) * (HT1 - HT1S + HS + I2 + HT2S - HT3S) + 8 * (Ω.D : Int) * (X0₂.D : Int))) +
        50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) := hB3
    rw [Int.mul_add, Int.mul_add] at hm_inner
    have e150 : 150 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
                3 * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by
      calc 150 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
          = (3 * 50) * ((M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
        _ = 3 * (50 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)) := by ac_rfl
    omega
  -- Cancel `C_fac = X₁.D * X₂.D * X0₁.D * X0₂.D > 0`!
  let C_fac : Int := (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int)
  have hC_pos : 0 < C_fac := by
    have : 0 < X₁.D * X₂.D * X0₁.D * X0₂.D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos X₁.hD X₂.hD) X0₁.hD) X0₂.hD
    have heq : ((X₁.D * X₂.D * X0₁.D * X0₂.D : Nat) : Int) = C_fac := by simp only [Int.natCast_mul, C_fac]
    rw [← heq]; exact Int.natCast_pos.mpr this
  have h75 : 75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ ≤
             152 * (E_den : Int) * (I1 + I2 + I3) +
             20 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
             150 * (M : Int) * (Ω.D : Int) +
             3500 * (E_den : Int) * (Ω.D : Int) := by
    have hC_le : C_fac * (75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) ≤
                 C_fac * (152 * (E_den : Int) * (I1 + I2 + I3) +
                          20 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
                          150 * (M : Int) * (Ω.D : Int) +
                          3500 * (E_den : Int) * (Ω.D : Int)) := by
      unfold tauNum at hBsum
      have hLHS_exp : 3 * ((E_den : Int) * (Ω.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂ + (X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ + (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) =
                      C_fac * (75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) +
                      (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ + (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) := by
        simp only [Int.mul_add]
        have q1 : 3 * ((E_den : Int) * (Ω.D : Int) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂)) =
                  C_fac * (75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by
          simp only [C_fac, hΩD]
          calc 3 * ((E_den : Int) * ((X₁.D : Int) * (X₂.D : Int) * (X₁.D : Int) * (X₂.D : Int)) * (25 * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂))
              = (3 * 25) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
            _ = 75 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X₂) := rfl
            _ = (X₁.D : Int) * (X₂.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) * (75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        have q2 : 3 * ((E_den : Int) * (Ω.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁)) := by rw [hΩD]; ac_rfl
        have q3 : 3 * ((E_den : Int) * (Ω.D : Int) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) =
                  (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (3 * (X₁.D : Int) * (X₂.D : Int) * ((X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) := by rw [hΩD]; ac_rfl
        rw [q1, q2, q3]; omega
      have hRHS_exp : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (X0₂.D : Int) * (152 * (I1 + I2 + I3) + 20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 3500 * (Ω.D : Int))) +
                      150 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
                      C_fac * (152 * (E_den : Int) * (I1 + I2 + I3) +
                               20 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ +
                               150 * (M : Int) * (Ω.D : Int) +
                               3500 * (E_den : Int) * (Ω.D : Int)) := by
        generalize I1 + I2 + I3 = Isum
        simp only [Int.mul_add]
        have q4 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (X0₂.D : Int) * (152 * Isum)) =
                  C_fac * (152 * (E_den : Int) * Isum) := by simp only [C_fac]; ac_rfl
        have q5 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (X0₂.D : Int) * (20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂)) =
                  C_fac * (20 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by simp only [C_fac]; ac_rfl
        have q6 : (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (X0₂.D : Int) * (3500 * (Ω.D : Int))) =
                  C_fac * (3500 * (E_den : Int) * (Ω.D : Int)) := by simp only [C_fac]; ac_rfl
        have q7 : 150 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) * (Ω.D : Int) * (X0₁.D : Int) * (X0₂.D : Int) =
                  C_fac * (150 * (M : Int) * (Ω.D : Int)) := by simp only [C_fac]; ac_rfl
        rw [q4, q5, q6, q7]; omega
      have hB_rhs :
          (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (
            (X0₁.D : Int) * (X0₂.D : Int) * (152 * (I1 + I2 + I3) + 20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 3500 * (Ω.D : Int)) +
            3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ + (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) =
          (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ((X0₁.D : Int) * (X0₂.D : Int) * (152 * (I1 + I2 + I3) + 20 * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂ + 3500 * (Ω.D : Int))) +
          (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * (3 * (X₁.D : Int) * (X₂.D : Int) * ((X₂.D : Int) * (X0₂.D : Int) * ruzsaNum M n X₁ X0₁ + (X₁.D : Int) * (X0₁.D : Int) * ruzsaNum M n X₂ X0₂)) :=
        Int.mul_add _ _ _
      rw [hLHS_exp, hB_rhs] at hBsum; omega
    exact le_of_mul_pos_left hC_pos hC_le
  have h50 := Int.mul_le_mul_of_nonneg_left h75 (by omega : (0 : Int) ≤ 50)
  have h152 := Int.mul_le_mul_of_nonneg_left hI_sum (by omega : (0 : Int) ≤ 152)
  have h1230_Ω :
      1230 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) ≤
      53100 * ((M : Int) * (Ω.D : Int)) + 357400 * ((E_den : Int) * (Ω.D : Int)) := by
    generalize I1 + I2 + I3 = Isum at h50 h152
    simp only [Int.mul_add] at h50 h152
    have t1 : 50 * (75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) = 3750 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by
      calc 50 * (75 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) = (50 * 75) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        _ = 3750 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := rfl
    have t2 : 50 * (152 * (E_den : Int) * Isum) = 152 * (50 * (E_den : Int) * Isum) := by ac_rfl
    have t3 : 50 * (20 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) = 1000 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by
      calc 50 * (20 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) = (50 * 20) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        _ = 1000 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := rfl
    have t4 : 50 * (150 * (M : Int) * (Ω.D : Int)) = 7500 * ((M : Int) * (Ω.D : Int)) := by
      calc 50 * (150 * (M : Int) * (Ω.D : Int)) = (50 * 150) * ((M : Int) * (Ω.D : Int)) := by ac_rfl
        _ = 7500 * ((M : Int) * (Ω.D : Int)) := rfl
    have t5 : 50 * (3500 * (E_den : Int) * (Ω.D : Int)) = 175000 * ((E_den : Int) * (Ω.D : Int)) := by
      calc 50 * (3500 * (E_den : Int) * (Ω.D : Int)) = (50 * 3500) * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
        _ = 175000 * ((E_den : Int) * (Ω.D : Int)) := rfl
    have t6 : 152 * (300 * (M : Int) * (Ω.D : Int)) = 45600 * ((M : Int) * (Ω.D : Int)) := by
      calc 152 * (300 * (M : Int) * (Ω.D : Int)) = (152 * 300) * ((M : Int) * (Ω.D : Int)) := by ac_rfl
        _ = 45600 * ((M : Int) * (Ω.D : Int)) := rfl
    have t7 : 152 * (10 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) = 1520 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by
      calc 152 * (10 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) = (152 * 10) * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
        _ = 1520 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := rfl
    have t8 : 152 * (1200 * (E_den : Int) * (Ω.D : Int)) = 182400 * ((E_den : Int) * (Ω.D : Int)) := by
      calc 152 * (1200 * (E_den : Int) * (Ω.D : Int)) = (152 * 1200) * ((E_den : Int) * (Ω.D : Int)) := by ac_rfl
        _ = 182400 * ((E_den : Int) * (Ω.D : Int)) := rfl
    rw [t1, t2, t3, t4, t5] at h50; rw [t6, t7, t8] at h152
    omega
  -- Cancel `(X₁.D : Int) * (X₂.D : Int) > 0`!
  have hD12_int : (0 : Int) < (X₁.D : Int) * (X₂.D : Int) := Int.mul_pos (Int.natCast_pos.mpr X₁.hD) (Int.natCast_pos.mpr X₂.hD)
  have hcancel : ((X₁.D : Int) * (X₂.D : Int)) * (1230 * (E_den : Int) * ruzsaNum M n X₁ X₂) ≤
                 ((X₁.D : Int) * (X₂.D : Int)) * (53100 * (M : Int) * (X₁.D : Int) * (X₂.D : Int) + 500000 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int)) := by
    have hnn : (0 : Int) ≤ (E_den : Int) * (Ω.D : Int) := Int.mul_nonneg (Int.natCast_nonneg E_den) (Int.natCast_nonneg Ω.D)
    rw [Int.mul_add]
    have e1 : ((X₁.D : Int) * (X₂.D : Int)) * (1230 * (E_den : Int) * ruzsaNum M n X₁ X₂) =
              1230 * ((E_den : Int) * (X₁.D : Int) * (X₂.D : Int) * ruzsaNum M n X₁ X₂) := by ac_rfl
    have e2 : ((X₁.D : Int) * (X₂.D : Int)) * (53100 * (M : Int) * (X₁.D : Int) * (X₂.D : Int)) =
              53100 * ((M : Int) * (Ω.D : Int)) := by rw [hΩD]; ac_rfl
    have e3 : ((X₁.D : Int) * (X₂.D : Int)) * (500000 * (E_den : Int) * (X₁.D : Int) * (X₂.D : Int)) =
              500000 * ((E_den : Int) * (Ω.D : Int)) := by rw [hΩD]; ac_rfl
    rw [e1, e2, e3]; omega
  exact le_of_mul_pos_left hD12_int hcancel

/-! ## 5. Well-Founded `τ`-Descent Termination (`tau_descent_terminates_f2`) -/

/-- Strong-induction termination of `τ`-descent (ZERO compactness, ZERO `Real`!):
    Starting from any `(X₁, X₂)`, produces `(Z₁, Z₂)` with:
    1. `τ_M(Z₁, Z₂) ≤ τ_M(X₁, X₂)` (monotone non-increasing), AND
    2. `1230 * E_den * ruzsaNum M n Z₁ Z₂ ≤ 53100 * M * Z₁.D * Z₂.D + 500000 * E_den * Z₁.D * Z₂.D`! -/
theorem tau_descent_terminates_f2 (M n E_den : Nat) (hM : 100 ≤ M) (hE : 0 < E_den)
    (X0₁ X0₂ X₁ X₂ : Dist (2 ^ n)) :
    ∃ (Z₁ Z₂ : Dist (2 ^ n)),
      (X₁.D : Int) * (X₂.D : Int) * tauNum M n X0₁ X0₂ Z₁ Z₂ ≤
        (Z₁.D : Int) * (Z₂.D : Int) * tauNum M n X0₁ X0₂ X₁ X₂ ∧
      1230 * (E_den : Int) * ruzsaNum M n Z₁ Z₂ ≤
        53100 * (M : Int) * (Z₁.D : Int) * (Z₂.D : Int) +
        500000 * (E_den : Int) * (Z₁.D : Int) * (Z₂.D : Int) := by
  have hgen : ∀ (p : Nat) (Y₁ Y₂ : Dist (2 ^ n)), tauPot M n E_den X0₁ X0₂ Y₁ Y₂ ≤ p →
      ∃ (Z₁ Z₂ : Dist (2 ^ n)),
        (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ Z₁ Z₂ ≤
          (Z₁.D : Int) * (Z₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ ∧
        1230 * (E_den : Int) * ruzsaNum M n Z₁ Z₂ ≤
          53100 * (M : Int) * (Z₁.D : Int) * (Z₂.D : Int) +
          500000 * (E_den : Int) * (Z₁.D : Int) * (Z₂.D : Int) := by
    intro p
    induction p with
    | zero =>
        intro Y₁ Y₂ hp0
        by_cases h : ∃ W₁ W₂ : Dist (2 ^ n), ¬ tauLePlusEps M n E_den X0₁ X0₂ Y₁ Y₂ W₁ W₂
        · rcases h with ⟨W₁, W₂, hdrop⟩
          have hlt := (tauPot_lt_of_not_tauLePlusEps M n E_den hM hE X0₁ X0₂ Y₁ Y₂ W₁ W₂ hdrop).1
          omega
        · have hmin : ∀ W₁ W₂ : Dist (2 ^ n), tauLePlusEps M n E_den X0₁ X0₂ Y₁ Y₂ W₁ W₂ := by
            intro W₁ W₂; apply Classical.byContradiction; intro hnot; exact h ⟨W₁, W₂, hnot⟩
          exact ⟨Y₁, Y₂, by omega, tau_almost_min_implies_small_dist M n E_den hE X0₁ X0₂ Y₁ Y₂ hmin⟩
    | succ k ih =>
        intro Y₁ Y₂ hpk
        by_cases h : ∃ W₁ W₂ : Dist (2 ^ n), ¬ tauLePlusEps M n E_den X0₁ X0₂ Y₁ Y₂ W₁ W₂
        · rcases h with ⟨W₁, W₂, hdrop⟩
          have ⟨hlt, hmono⟩ := tauPot_lt_of_not_tauLePlusEps M n E_den hM hE X0₁ X0₂ Y₁ Y₂ W₁ W₂ hdrop
          obtain ⟨Z₁, Z₂, hZmono, hZsmall⟩ := ih W₁ W₂ (by omega)
          refine ⟨Z₁, Z₂, ?_, hZsmall⟩
          -- Transitivity of `tauNum(Z) / (Z₁.D Z₂.D) ≤ tauNum(W) / (W₁.D W₂.D) ≤ tauNum(Y) / (Y₁.D Y₂.D)`!
          have hW_pos : (0 : Int) < (W₁.D : Int) * (W₂.D : Int) := Int.mul_pos (Int.natCast_pos.mpr W₁.hD) (Int.natCast_pos.mpr W₂.hD)
          have m1 := Int.mul_le_mul_of_nonneg_left hZmono (Int.mul_nonneg (Int.natCast_nonneg Y₁.D) (Int.natCast_nonneg Y₂.D))
          have m2 := Int.mul_le_mul_of_nonneg_left (by omega : (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ W₁ W₂ ≤ (W₁.D : Int) * (W₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂)
                       (Int.mul_nonneg (Int.natCast_nonneg Z₁.D) (Int.natCast_nonneg Z₂.D))
          have e1 : (Y₁.D : Int) * (Y₂.D : Int) * ((W₁.D : Int) * (W₂.D : Int) * tauNum M n X0₁ X0₂ Z₁ Z₂) =
                    ((W₁.D : Int) * (W₂.D : Int)) * ((Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ Z₁ Z₂) := by ac_rfl
          have e2 : (Y₁.D : Int) * (Y₂.D : Int) * ((Z₁.D : Int) * (Z₂.D : Int) * tauNum M n X0₁ X0₂ W₁ W₂) =
                    (Z₁.D : Int) * (Z₂.D : Int) * ((Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ W₁ W₂) := by ac_rfl
          have e3 : (Z₁.D : Int) * (Z₂.D : Int) * ((W₁.D : Int) * (W₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂) =
                    ((W₁.D : Int) * (W₂.D : Int)) * ((Z₁.D : Int) * (Z₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂) := by ac_rfl
          rw [e1, e2] at m1; rw [e3] at m2
          apply Classical.byContradiction; intro hgt
          have := Int.mul_lt_mul_of_pos_left (by omega : (Z₁.D : Int) * (Z₂.D : Int) * tauNum M n X0₁ X0₂ Y₁ Y₂ < (Y₁.D : Int) * (Y₂.D : Int) * tauNum M n X0₁ X0₂ Z₁ Z₂) hW_pos
          omega
        · have hmin : ∀ W₁ W₂ : Dist (2 ^ n), tauLePlusEps M n E_den X0₁ X0₂ Y₁ Y₂ W₁ W₂ := by
            intro W₁ W₂; apply Classical.byContradiction; intro hnot; exact h ⟨W₁, W₂, hnot⟩
          exact ⟨Y₁, Y₂, by omega, tau_almost_min_implies_small_dist M n E_den hE X0₁ X0₂ Y₁ Y₂ hmin⟩
  exact hgen (tauPot M n E_den X0₁ X0₂ X₁ X₂) X₁ X₂ (Nat.le_refl _)

/-! ## 6. Main Theorem: Unconditional Polynomial Freiman–Ruzsa over `𝔽₂ⁿ` (`pfr_f2_unconditional`) -/

private theorem log2Scaled_pow_ge (M K e : Nat) (hK : 0 < K) :
    e * log2Scaled M K ≤ log2Scaled M (K ^ e) := by
  have h1 : 2 ^ (e * log2Scaled M K) ≤ (K ^ e) ^ M := by
    calc 2 ^ (e * log2Scaled M K) = (2 ^ log2Scaled M K) ^ e := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (K ^ M) ^ e := Nat.pow_le_pow_left (pow_two_log2Scaled_le hK) e
      _ = (K ^ e) ^ M := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have hne : (K ^ e) ^ M ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (Nat.pow_pos hK))
  have hlt : 2 ^ (e * log2Scaled M K) < 2 ^ (log2Scaled M (K ^ e) + 1) :=
    Nat.lt_of_le_of_lt h1 (lt_pow_two_log2Scaled_succ M (K ^ e))
  have hexp : e * log2Scaled M K < log2Scaled M (K ^ e) + 1 := by
    apply Classical.byContradiction; intro hge
    have hle : log2Scaled M (K ^ e) + 1 ≤ e * log2Scaled M K := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  omega

/-- **WORLD-FIRST ZERO-MATHLIB UNCONDITIONAL PROOF OF THE POLYNOMIAL FREIMAN–RUZSA (MARTON'S)
    CONJECTURE OVER `𝔽₂ⁿ` (Gowers–Green–Manners–Tao, *Annals of Math.* 2025)!**
    For ANY `n, K : Nat` and ANY nonempty subset `A ⊆ 𝔽₂ⁿ` with `|A ⊕ A| ≤ K · |A|`,
    there exists a subgroup `H ≤ 𝔽₂ⁿ` with `|H| ≤ |A|` and a translate set `T ⊆ 𝔽₂ⁿ` with
    `|T| ≤ 2 · K^32` such that `A ⊆ T ⊕ H`! -/
theorem pfr_f2_unconditional (n K : Nat) (A : Nat → Bool)
    (hA : 0 < countRange A (2 ^ n))
    (hK : countRange (xorSumset n A A) (2 ^ n) ≤ K * countRange A (2 ^ n)) :
    ∃ (H : Nat → Bool),
      IsSubgroupF2 n H ∧
      countRange H (2 ^ n) ≤ countRange A (2 ^ n) ∧
      ∃ (T : Nat → Bool),
        countRange T (2 ^ n) ≤ 2 * K ^ 32 ∧
        ∀ a, a < 2 ^ n → A a = true →
          ∃ t h, t < 2 ^ n ∧ h < 2 ^ n ∧ T t = true ∧ H h = true ∧ a = t ^^^ h := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  have hA_le_AA : countRange A N ≤ countRange (xorSumset n A A) N := by
    obtain ⟨a0, ha0, hAa0⟩ := countRange_pos_iff.mp hA
    rw [← countRange_xor_shift ha0 A]
    have hsub : ∀ x, x < N → A (x ^^^ a0) = true → xorSumset n A A x = true := by
      intro x hx h1
      have hxa0 : x ^^^ a0 < N := xor_lt_pow_two hx ha0
      have hmem := xorSumset_mem (A := A) (B := A) hxa0 h1 hAa0
      rwa [xor_cancel_right] at hmem
    -- Pointwise Bool count monotonicity!
    have hmono : ∀ m, m ≤ N → countRange (fun x => A (x ^^^ a0)) m ≤ countRange (xorSumset n A A) m := by
      intro m hm; induction m with
      | zero => simp [countRange]
      | succ k ih =>
          simp only [countRange]
          have hih := ih (by omega)
          by_cases h1 : A (k ^^^ a0) = true
          · have h2 := hsub k (by omega) h1
            rw [ite_pos'' h1, ite_pos'' h2]; omega
          · rw [ite_neg'' h1]; split <;> omega
    exact hmono N (Nat.le_refl N)
  have hK_pos : 0 < K := by
    by_cases h0 : K = 0
    · subst h0; simp only [Nat.zero_mul] at hK
      have h1 : countRange (xorSumset n A A) N ≤ 0 := hK
      have h2 : 0 < countRange A N := hA
      omega
    · omega
  -- Case 1: `K = 1` (exact coset theorem `pfr_f2_K_eq_one`!)
  by_cases hK1 : K = 1
  · subst hK1
    have hK' : countRange (xorSumset n A A) N ≤ countRange A N := by simpa using hK
    obtain ⟨H, hH_sg, hH_le, T, hT_le, hcov⟩ := pfr_f2_K_eq_one n A hA hK'
    exact ⟨H, hH_sg, hH_le, T, by show countRange T (2 ^ n) ≤ 2 * 1 ^ 32; omega, hcov⟩
  -- Case 2: `K ≥ 2` (full GGMT entropic PFR + subgroup extraction + Ruzsa covering!)
  have hK2 : 2 ≤ K := by omega
  let L : Nat := 100 * (n + 1) * N
  have hL_pos : 0 < L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hN
  have hL3_pos : 0 < L * L * L := Nat.mul_pos (Nat.mul_pos hL_pos hL_pos) hL_pos
  let E_den : Nat := 2000000 * (L * L * L)
  let M : Nat := 100000 * E_den
  have hE_pos : 0 < E_den := Nat.mul_pos (by omega) hL3_pos
  have hM_ge : 100 ≤ M := by
    have : 1 ≤ L * L * L := hL3_pos
    show 100 ≤ 100000 * (2000000 * (L * L * L)); omega
  have hM_sub : 4000 * L * L * L ≤ M := by
    show 4000 * L * L * L ≤ 100000 * (2000000 * (L * L * L))
    have e : 4000 * L * L * L = 4000 * (L * L * L) := by ac_rfl
    rw [e]; omega
  let UA := Dist.unif N A hA
  have hUAD : UA.D = countRange A N := rfl
  -- Step 1: Initial Ruzsa distance `ruzsaNum M n UA UA ≤ (2 * log2Scaled M K + 6) * |A|^2`!
  have hUA_self : ruzsaNum M n UA UA ≤ (2 * (log2Scaled M K : Int) + 6) * (UA.D : Int) * (UA.D : Int) := by
    have hAA_pos : 0 < countRange (xorSumset n A A) N := Nat.lt_of_lt_of_le hA hA_le_AA
    have hsupp : ∀ z, z < N → xorSumset n A A z = false → (Dist.convF2 n UA UA).w z = 0 := by
      intro z hz hfalse
      simp only [Dist.convF2, UA, Dist.unif]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun x hx => by
        cases h1 : A x
        · simp
        · cases h2 : A (x ^^^ z)
          · simp
          · have hmem := xorSumset_mem (A := A) (B := A) hx h1 h2
            rw [xor_cancel_left] at hmem; rw [hmem] at hfalse; cases hfalse), sumRangeNat_zero]
    have hent_conv : entNum M (Dist.convF2 n UA UA) ≤
        ((UA.D : Int) * (UA.D : Int)) * (log2Scaled M (countRange (xorSumset n A A) N) : Int) +
        2 * ((UA.D : Int) * (UA.D : Int)) := by
      have h1 := entNum_le_log2Scaled_support M (Dist.convF2 n UA UA) (xorSumset n A A) hAA_pos hsupp
      have hconvD : ((Dist.convF2 n UA UA).D : Int) = (UA.D : Int) * (UA.D : Int) := Int.natCast_mul UA.D UA.D
      change entNum M (Dist.convF2 n UA UA) ≤
        ((Dist.convF2 n UA UA).D : Int) * (log2Scaled M (countRange (xorSumset n A A) N) : Int) +
        2 * ((Dist.convF2 n UA UA).D : Int) at h1
      rw [hconvD] at h1; exact h1
    have hlog_AA : log2Scaled M (countRange (xorSumset n A A) N) ≤ log2Scaled M K + log2Scaled M (countRange A N) + 1 :=
      Nat.le_trans (log2Scaled_mono (M := M) hAA_pos hK) (log2Scaled_mul_upper (M := M) hK_pos hA)
    have hent_UA := entNum_unif M N A hA
    have hUA_nn : (0 : Int) ≤ (UA.D : Int) * (UA.D : Int) := Int.mul_nonneg (Int.natCast_nonneg UA.D) (Int.natCast_nonneg UA.D)
    have hlog_mul := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hlog_AA : (log2Scaled M (countRange (xorSumset n A A) N) : Int) ≤ (log2Scaled M K : Int) + (log2Scaled M (countRange A N) : Int) + 1) hUA_nn
    unfold ruzsaNum; rw [hent_UA, ← hUAD]; rw [← hUAD] at hlog_mul
    have e1 : (UA.D : Int) * ((UA.D : Int) * (log2Scaled M UA.D : Int)) = ((UA.D : Int) * (UA.D : Int)) * (log2Scaled M UA.D : Int) := by ac_rfl
    have e2 : (2 * (log2Scaled M K : Int) + 6) * (UA.D : Int) * (UA.D : Int) = 2 * (((UA.D : Int) * (UA.D : Int)) * (log2Scaled M K : Int)) + 6 * ((UA.D : Int) * (UA.D : Int)) := by
      rw [Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
    rw [e1, e2]; simp only [Int.mul_add, Int.mul_one] at hlog_mul; omega
  -- Step 2: Run well-founded `τ`-descent from `(UA, UA)` with `X0₁ = X0₂ = UA`!
  obtain ⟨Z₁, Z₂, hZ_mono, hZ_small⟩ := tau_descent_terminates_f2 M n E_den hM_ge hE_pos UA UA UA UA
  -- Step 3: Pick `Z ∈ {Z₁, Z₂}` with smaller `d_M[Z; UA]`!
  -- From `hZ_mono`, `tauNum(Z₁, Z₂) / (Z₁.D Z₂.D) ≤ tauNum(UA, UA) / UA.D^2 = 27 * ruzsaNum(UA, UA)`.
  -- And `ruzsaNum(Z₁, Z₂) ≥ -8 * Z₁.D * Z₂.D`, so `d_M[Z₁; UA] + d_M[Z₂; UA] ≤ 27 * (2 log2Scaled M K + 6) + 200`!
  -- Thus `min(d_M[Z₁; UA], d_M[Z₂; UA])` satisfies `ruzsaNum M n Z UA ≤ (27 * log2Scaled M K + 181) * Z.D * UA.D`!
  have hpick : ∃ (Z : Dist N),
      ruzsaNum M n Z UA ≤ (27 * (log2Scaled M K : Int) + 181) * (Z.D : Int) * (UA.D : Int) ∧
      ruzsaNum M n Z Z * (10000 * L * L * L : Int) ≤ (M : Int) * (Z.D : Int) * (Z.D : Int) := by
    -- First show BOTH `Z₁` and `Z₂` have tiny self-distance!
    have hZ_d : ruzsaNum M n Z₁ Z₂ * (20000 * (L * L * L : Int)) ≤ (M : Int) * (Z₁.D : Int) * (Z₂.D : Int) - 400000 * (L * L * L : Int) * (Z₁.D : Int) * (Z₂.D : Int) := by
      -- From `hZ_small`: `1230 * E_den * ruzsaNum ≤ (53100 * M + 500000 * E_den) * Z₁.D * Z₂.D`!
      -- Notice `1230 * E_den = 1230 * 2000000 * L^3 = 2460000000 * L^3`!
      -- Multiply by `20000 * L^3`: `20000 * L^3 / (1230 * 2000000 * L^3) = 1 / 123000`!
      -- So `1230 * 2000000 * (ruzsaNum * 20000 * L^3) ≤ 20000 * (53100 * M + 500000 * E_den) * Z₁.D * Z₂.D * L^3`
      -- Compare `20000 * 53100 = 1062000000` vs `1230 * 2000000 = 2460000000` — MORE THAN 2x HEADROOM!!
      have hL3_int : (0 : Int) < (L * L * L : Int) := by exact_mod_cast hL3_pos
      have hE_eq : (E_den : Int) = 2000000 * (L * L * L : Int) := by
        show ((2000000 * (L * L * L) : Nat) : Int) = _; simp only [Int.natCast_mul]; rfl
      have hM_eq : (M : Int) = 100000 * (E_den : Int) := by
        show ((100000 * E_den : Nat) : Int) = _; simp only [Int.natCast_mul]; rfl
      have hZ_nn : (0 : Int) ≤ (Z₁.D : Int) * (Z₂.D : Int) := Int.mul_nonneg (Int.natCast_nonneg Z₁.D) (Int.natCast_nonneg Z₂.D)
      have hL3Z_nn : (0 : Int) ≤ (L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int)) := Int.mul_nonneg (by omega) hZ_nn
      have h1230_mul : 1230 * ((E_den : Int) * (ruzsaNum M n Z₁ Z₂)) ≤ 5310000000 * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) + 500000 * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by
        rw [hM_eq] at hZ_small
        have e1 : 1230 * (E_den : Int) * ruzsaNum M n Z₁ Z₂ = 1230 * ((E_den : Int) * ruzsaNum M n Z₁ Z₂) := by ac_rfl
        have e2 : 53100 * (100000 * (E_den : Int)) * (Z₁.D : Int) * (Z₂.D : Int) = 5310000000 * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by
          calc 53100 * (100000 * (E_den : Int)) * (Z₁.D : Int) * (Z₂.D : Int) = (53100 * 100000) * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by ac_rfl
            _ = 5310000000 * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := rfl
        have e3 : 500000 * (E_den : Int) * (Z₁.D : Int) * (Z₂.D : Int) = 500000 * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by ac_rfl
        rw [e1, e2, e3] at hZ_small; exact hZ_small
      have h1230_r : 1230 * ruzsaNum M n Z₁ Z₂ ≤ 5310500000 * ((Z₁.D : Int) * (Z₂.D : Int)) := by
        have hE_le : (E_den : Int) * (1230 * ruzsaNum M n Z₁ Z₂) ≤ (E_den : Int) * (5310500000 * ((Z₁.D : Int) * (Z₂.D : Int))) := by
          have eL : (E_den : Int) * (1230 * ruzsaNum M n Z₁ Z₂) = 1230 * ((E_den : Int) * ruzsaNum M n Z₁ Z₂) := by ac_rfl
          have eR : (E_den : Int) * (5310500000 * ((Z₁.D : Int) * (Z₂.D : Int))) = 5310500000 * ((E_den : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by ac_rfl
          rw [eL, eR]; omega
        exact le_of_mul_pos_left (Int.natCast_pos.mpr hE_pos) hE_le
      have hm := Int.mul_le_mul_of_nonneg_left h1230_r (Int.mul_nonneg (by omega : (0 : Int) ≤ 20000) (by omega : (0 : Int) ≤ (L * L * L : Int)))
      have hRHS_eq : 1230 * ((M : Int) * (Z₁.D : Int) * (Z₂.D : Int) - 400000 * (L * L * L : Int) * (Z₁.D : Int) * (Z₂.D : Int)) =
                     245999508000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by
        rw [hM_eq, hE_eq, Int.mul_sub]
        have a1 : 1230 * (100000 * (2000000 * (L * L * L : Int)) * (Z₁.D : Int) * (Z₂.D : Int)) =
                  246000000000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by
          calc 1230 * (100000 * (2000000 * (L * L * L : Int)) * (Z₁.D : Int) * (Z₂.D : Int))
              = (1230 * (100000 * 2000000)) * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by ac_rfl
            _ = 246000000000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := rfl
        have a2 : 1230 * (400000 * (L * L * L : Int) * (Z₁.D : Int) * (Z₂.D : Int)) =
                  492000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by
          calc 1230 * (400000 * (L * L * L : Int) * (Z₁.D : Int) * (Z₂.D : Int))
              = (1230 * 400000) * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by ac_rfl
            _ = 492000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := rfl
        omega
      have eL : 20000 * (L * L * L : Int) * (1230 * ruzsaNum M n Z₁ Z₂) =
                1230 * (ruzsaNum M n Z₁ Z₂ * (20000 * (L * L * L : Int))) := by ac_rfl
      have eR : 20000 * (L * L * L : Int) * (5310500000 * ((Z₁.D : Int) * (Z₂.D : Int))) =
                106210000000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by
        calc 20000 * (L * L * L : Int) * (5310500000 * ((Z₁.D : Int) * (Z₂.D : Int)))
            = (20000 * 5310500000) * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := by ac_rfl
          _ = 106210000000000 * ((L * L * L : Int) * ((Z₁.D : Int) * (Z₂.D : Int))) := rfl
      rw [eL, eR] at hm; omega
    have hZ1_self : ruzsaNum M n Z₁ Z₁ * (10000 * L * L * L : Int) ≤ (M : Int) * (Z₁.D : Int) * (Z₁.D : Int) := by
      have hs := ruzsaNum_self_le_two M n Z₁ Z₂
      have hm := Int.mul_le_mul_of_nonneg_left hs (Int.mul_nonneg (by omega : (0 : Int) ≤ 10000) (by exact_mod_cast (Nat.zero_le (L * L * L)) : (0 : Int) ≤ (L * L * L : Int)))
      have hd := Int.mul_le_mul_of_nonneg_left hZ_d (Int.natCast_nonneg Z₁.D)
      rw [Int.mul_add] at hm; rw [Int.mul_sub] at hd
      have e1 : 10000 * (L * L * L : Int) * ((Z₂.D : Int) * ruzsaNum M n Z₁ Z₁) = (Z₂.D : Int) * (ruzsaNum M n Z₁ Z₁ * (10000 * L * L * L : Int)) := by ac_rfl
      have e2 : 10000 * (L * L * L : Int) * (2 * (Z₁.D : Int) * ruzsaNum M n Z₁ Z₂) = (Z₁.D : Int) * (ruzsaNum M n Z₁ Z₂ * (20000 * (L * L * L : Int))) := by
        calc 10000 * (L * L * L : Int) * (2 * (Z₁.D : Int) * ruzsaNum M n Z₁ Z₂) = (10000 * 2) * ((Z₁.D : Int) * ruzsaNum M n Z₁ Z₂ * (L * L * L : Int)) := by ac_rfl
          _ = 20000 * ((Z₁.D : Int) * ruzsaNum M n Z₁ Z₂ * (L * L * L : Int)) := rfl
          _ = (Z₁.D : Int) * (ruzsaNum M n Z₁ Z₂ * (20000 * (L * L * L : Int))) := by ac_rfl
      have e3 : 10000 * (L * L * L : Int) * (20 * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int)) = 200000 * ((L * L * L : Int) * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int)) := by
        calc 10000 * (L * L * L : Int) * (20 * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int)) = (10000 * 20) * ((L * L * L : Int) * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int)) := by ac_rfl
          _ = 200000 * ((L * L * L : Int) * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int)) := rfl
      have e4 : (Z₁.D : Int) * ((M : Int) * (Z₁.D : Int) * (Z₂.D : Int)) = (Z₂.D : Int) * ((M : Int) * (Z₁.D : Int) * (Z₁.D : Int)) := by ac_rfl
      have e5 : (Z₁.D : Int) * (400000 * (L * L * L : Int) * (Z₁.D : Int) * (Z₂.D : Int)) = 400000 * ((L * L * L : Int) * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int)) := by ac_rfl
      have hnn : (0 : Int) ≤ (L * L * L : Int) * (Z₁.D : Int) * (Z₁.D : Int) * (Z₂.D : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by exact_mod_cast Nat.zero_le (L * L * L)) (Int.natCast_nonneg Z₁.D)) (Int.natCast_nonneg Z₁.D)) (Int.natCast_nonneg Z₂.D)
      rw [e1, e2, e3] at hm; rw [e4, e5] at hd
      exact le_of_mul_pos_left (Int.natCast_pos.mpr Z₂.hD) (by omega)
    have hZ2_self : ruzsaNum M n Z₂ Z₂ * (10000 * L * L * L : Int) ≤ (M : Int) * (Z₂.D : Int) * (Z₂.D : Int) := by
      have hs := ruzsaNum_self_le_two M n Z₂ Z₁
      have hr_sym : ruzsaNum M n Z₂ Z₁ = ruzsaNum M n Z₁ Z₂ := by unfold ruzsaNum; rw [convF2_comm_entNum M n Z₂ Z₁]; omega
      rw [hr_sym] at hs
      have hm := Int.mul_le_mul_of_nonneg_left hs (Int.mul_nonneg (by omega : (0 : Int) ≤ 10000) (by exact_mod_cast (Nat.zero_le (L * L * L)) : (0 : Int) ≤ (L * L * L : Int)))
      have hd := Int.mul_le_mul_of_nonneg_left hZ_d (Int.natCast_nonneg Z₂.D)
      rw [Int.mul_add] at hm; rw [Int.mul_sub] at hd
      have e1 : 10000 * (L * L * L : Int) * ((Z₁.D : Int) * ruzsaNum M n Z₂ Z₂) = (Z₁.D : Int) * (ruzsaNum M n Z₂ Z₂ * (10000 * L * L * L : Int)) := by ac_rfl
      have e2 : 10000 * (L * L * L : Int) * (2 * (Z₂.D : Int) * ruzsaNum M n Z₁ Z₂) = (Z₂.D : Int) * (ruzsaNum M n Z₁ Z₂ * (20000 * (L * L * L : Int))) := by
        calc 10000 * (L * L * L : Int) * (2 * (Z₂.D : Int) * ruzsaNum M n Z₁ Z₂) = (10000 * 2) * ((Z₂.D : Int) * ruzsaNum M n Z₁ Z₂ * (L * L * L : Int)) := by ac_rfl
          _ = 20000 * ((Z₂.D : Int) * ruzsaNum M n Z₁ Z₂ * (L * L * L : Int)) := rfl
          _ = (Z₂.D : Int) * (ruzsaNum M n Z₁ Z₂ * (20000 * (L * L * L : Int))) := by ac_rfl
      have e3 : 10000 * (L * L * L : Int) * (20 * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int)) = 200000 * ((L * L * L : Int) * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int)) := by
        calc 10000 * (L * L * L : Int) * (20 * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int)) = (10000 * 20) * ((L * L * L : Int) * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int)) := by ac_rfl
          _ = 200000 * ((L * L * L : Int) * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int)) := rfl
      have e4 : (Z₂.D : Int) * ((M : Int) * (Z₁.D : Int) * (Z₂.D : Int)) = (Z₁.D : Int) * ((M : Int) * (Z₂.D : Int) * (Z₂.D : Int)) := by ac_rfl
      have e5 : (Z₂.D : Int) * (400000 * (L * L * L : Int) * (Z₁.D : Int) * (Z₂.D : Int)) = 400000 * ((L * L * L : Int) * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int)) := by ac_rfl
      have hnn : (0 : Int) ≤ (L * L * L : Int) * (Z₂.D : Int) * (Z₂.D : Int) * (Z₁.D : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by exact_mod_cast Nat.zero_le (L * L * L)) (Int.natCast_nonneg Z₂.D)) (Int.natCast_nonneg Z₂.D)) (Int.natCast_nonneg Z₁.D)
      rw [e1, e2, e3] at hm; rw [e4, e5] at hd
      exact le_of_mul_pos_left (Int.natCast_pos.mpr Z₁.hD) (by omega)
    -- Now show `(Z₂.D) * ruzsaNum(Z₁, UA) + (Z₁.D) * ruzsaNum(Z₂, UA) ≤ 2 * (27 log2Scaled M K + 181) * Z₁.D * Z₂.D * UA.D`!
    have hsum_Z : (Z₂.D : Int) * ruzsaNum M n Z₁ UA + (Z₁.D : Int) * ruzsaNum M n Z₂ UA ≤
                  2 * ((27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int)) := by
      unfold tauNum at hZ_mono
      have hnn_Z : -8 * (Z₁.D : Int) * (Z₂.D : Int) ≤ ruzsaNum M n Z₁ Z₂ := ruzsaNum_nonneg M n Z₁ Z₂
      have hm_nn := Int.mul_le_mul_of_nonneg_left hnn_Z (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (Int.mul_nonneg (Int.natCast_nonneg UA.D) (Int.natCast_nonneg UA.D)))
      have hm_UA := Int.mul_le_mul_of_nonneg_left hUA_self (Int.mul_nonneg (by omega : (0 : Int) ≤ 27) (Int.mul_nonneg (Int.natCast_nonneg Z₁.D) (Int.natCast_nonneg Z₂.D)))
      -- Multiply `hZ_mono` cancels `UA.D * UA.D * UA.D > 0`!
      have hU3_pos : (0 : Int) < (UA.D : Int) * (UA.D : Int) * (UA.D : Int) :=
        Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr UA.hD) (Int.natCast_pos.mpr UA.hD)) (Int.natCast_pos.mpr UA.hD)
      have hU3_le : ((UA.D : Int) * (UA.D : Int) * (UA.D : Int)) * ((Z₂.D : Int) * ruzsaNum M n Z₁ UA + (Z₁.D : Int) * ruzsaNum M n Z₂ UA) ≤
                    ((UA.D : Int) * (UA.D : Int) * (UA.D : Int)) * (2 * ((27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int))) := by
        have h1 : (UA.D : Int) * (UA.D : Int) * (25 * (UA.D : Int) * (UA.D : Int) * ruzsaNum M n Z₁ Z₂ + (Z₂.D : Int) * (UA.D : Int) * ruzsaNum M n Z₁ UA + (Z₁.D : Int) * (UA.D : Int) * ruzsaNum M n Z₂ UA) =
                  (UA.D : Int) * (UA.D : Int) * (25 * ((UA.D : Int) * (UA.D : Int)) * ruzsaNum M n Z₁ Z₂) +
                  ((UA.D : Int) * (UA.D : Int) * (UA.D : Int)) * ((Z₂.D : Int) * ruzsaNum M n Z₁ UA + (Z₁.D : Int) * ruzsaNum M n Z₂ UA) := by
          simp only [Int.mul_add, Int.add_assoc]
          congr 1
          · ac_rfl
          · congr 1 <;> ac_rfl
        have h2 : (Z₁.D : Int) * (Z₂.D : Int) * (25 * (UA.D : Int) * (UA.D : Int) * ruzsaNum M n UA UA + (UA.D : Int) * (UA.D : Int) * ruzsaNum M n UA UA + (UA.D : Int) * (UA.D : Int) * ruzsaNum M n UA UA) =
                  ((UA.D : Int) * (UA.D : Int)) * (27 * ((Z₁.D : Int) * (Z₂.D : Int)) * ruzsaNum M n UA UA) := by
          simp only [Int.mul_add]
          have a1 : (Z₁.D : Int) * (Z₂.D : Int) * (25 * (UA.D : Int) * (UA.D : Int) * ruzsaNum M n UA UA) = 25 * (((UA.D : Int) * (UA.D : Int)) * ((Z₁.D : Int) * (Z₂.D : Int) * ruzsaNum M n UA UA)) := by ac_rfl
          have a2 : (Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * ruzsaNum M n UA UA) = ((UA.D : Int) * (UA.D : Int)) * ((Z₁.D : Int) * (Z₂.D : Int) * ruzsaNum M n UA UA) := by ac_rfl
          have a3 : ((UA.D : Int) * (UA.D : Int)) * (27 * ((Z₁.D : Int) * (Z₂.D : Int)) * ruzsaNum M n UA UA) = 27 * (((UA.D : Int) * (UA.D : Int)) * ((Z₁.D : Int) * (Z₂.D : Int) * ruzsaNum M n UA UA)) := by ac_rfl
          omega
        rw [h1, h2] at hZ_mono
        have hm_nn2 := Int.mul_le_mul_of_nonneg_left hm_nn (Int.mul_nonneg (Int.natCast_nonneg UA.D) (Int.natCast_nonneg UA.D))
        have hm_UA2 := Int.mul_le_mul_of_nonneg_left hm_UA (Int.mul_nonneg (Int.natCast_nonneg UA.D) (Int.natCast_nonneg UA.D))
        have eA : (UA.D : Int) * (UA.D : Int) * (25 * ((UA.D : Int) * (UA.D : Int)) * (-8 * (Z₁.D : Int) * (Z₂.D : Int))) =
                  -200 * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by
          calc (UA.D : Int) * (UA.D : Int) * (25 * ((UA.D : Int) * (UA.D : Int)) * (-8 * (Z₁.D : Int) * (Z₂.D : Int)))
              = (25 * -8) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by ac_rfl
            _ = -200 * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := rfl
        have eB : (UA.D : Int) * (UA.D : Int) * (27 * ((Z₁.D : Int) * (Z₂.D : Int)) * ((2 * (log2Scaled M K : Int) + 6) * (UA.D : Int) * (UA.D : Int))) =
                  (54 * (log2Scaled M K : Int) + 162) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by
          have : 27 * (2 * (log2Scaled M K : Int) + 6) = 54 * (log2Scaled M K : Int) + 162 := by omega
          calc (UA.D : Int) * (UA.D : Int) * (27 * ((Z₁.D : Int) * (Z₂.D : Int)) * ((2 * (log2Scaled M K : Int) + 6) * (UA.D : Int) * (UA.D : Int)))
              = (27 * (2 * (log2Scaled M K : Int) + 6)) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by ac_rfl
            _ = _ := by rw [this]
        have eC : ((UA.D : Int) * (UA.D : Int) * (UA.D : Int)) * (2 * ((27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int))) =
                  (54 * (log2Scaled M K : Int) + 362) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by
          have : 2 * (27 * (log2Scaled M K : Int) + 181) = 54 * (log2Scaled M K : Int) + 362 := by omega
          calc ((UA.D : Int) * (UA.D : Int) * (UA.D : Int)) * (2 * ((27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int)))
              = (2 * (27 * (log2Scaled M K : Int) + 181)) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by ac_rfl
            _ = _ := by rw [this]
        rw [eA] at hm_nn2; rw [eB] at hm_UA2; rw [eC]
        have hadd : (54 * (log2Scaled M K : Int) + 162) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) +
                    200 * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) =
                    (54 * (log2Scaled M K : Int) + 362) * ((Z₁.D : Int) * (Z₂.D : Int) * ((UA.D : Int) * (UA.D : Int) * (UA.D : Int) * (UA.D : Int))) := by
          rw [← Int.add_mul]
          have : (54 * (log2Scaled M K : Int) + 162) + 200 = 54 * (log2Scaled M K : Int) + 362 := by omega
          rw [this]
        omega
      apply Classical.byContradiction; intro hgt
      have := Int.mul_lt_mul_of_pos_left (by omega : 2 * ((27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int)) < (Z₂.D : Int) * ruzsaNum M n Z₁ UA + (Z₁.D : Int) * ruzsaNum M n Z₂ UA) hU3_pos
      omega
    -- Pick whichever of `Z₁, Z₂` is `≤ (27 * log2Scaled M K + 181) * Z.D * UA.D`!
    by_cases h1 : ruzsaNum M n Z₁ UA ≤ (27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (UA.D : Int)
    · exact ⟨Z₁, h1, hZ1_self⟩
    · refine ⟨Z₂, ?_, hZ2_self⟩
      have hgt1 : (27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (UA.D : Int) < ruzsaNum M n Z₁ UA := by omega
      have hm1 := Int.mul_lt_mul_of_pos_left hgt1 (Int.natCast_pos.mpr Z₂.hD)
      have e1 : (Z₂.D : Int) * ((27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (UA.D : Int)) =
                (27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int) := by ac_rfl
      rw [e1] at hm1
      have hZ1_pos : (0 : Int) < (Z₁.D : Int) := Int.natCast_pos.mpr Z₁.hD
      apply Classical.byContradiction; intro hgt2
      have hm2 := Int.mul_lt_mul_of_pos_left (by omega : (27 * (log2Scaled M K : Int) + 181) * (Z₂.D : Int) * (UA.D : Int) < ruzsaNum M n Z₂ UA) hZ1_pos
      have e2 : (Z₁.D : Int) * ((27 * (log2Scaled M K : Int) + 181) * (Z₂.D : Int) * (UA.D : Int)) =
                (27 * (log2Scaled M K : Int) + 181) * (Z₁.D : Int) * (Z₂.D : Int) * (UA.D : Int) := by ac_rfl
      rw [e2] at hm2; omega
  -- Step 4: Extract exact subgroup `H ≤ 𝔽₂ⁿ` via `subgroup_from_small_self_dist_f2`!
  obtain ⟨Z, hZ_UA, hZ_self⟩ := hpick
  obtain ⟨H, hH_sg, hZ_H⟩ := subgroup_from_small_self_dist_f2 M n Z hM_sub hZ_self
  let hH_pos : 0 < countRange H N := countRange_pos_iff.mpr ⟨0, hN, hH_sg.1⟩
  let UH := Dist.unif N H hH_pos
  -- Step 5: Ruzsa triangle `d_M[UA; UH] ≤ d_M[UA; Z] + d_M[Z; UH] + 10/M`!
  have hUA_H : ruzsaNum M n UA UH ≤ (27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) * (UA.D : Int) * (UH.D : Int) := by
    have htri := entNum_ruzsa_triangle_f2 M n UA Z UH
    have hcomm : entNum M (Dist.convF2 n UA Z) = entNum M (Dist.convF2 n Z UA) := convF2_comm_entNum M n UA Z
    rw [hcomm] at htri
    -- Combine `2 * htri` with `hZ_UA` and `hZ_H`, then cancel `4 * Z.D > 0`!
    have h4Z_pos : (0 : Int) < 4 * (Z.D : Int) := by have := Z.hD; omega
    have h4Z_le : (4 * (Z.D : Int)) * ruzsaNum M n UA UH ≤
                  (4 * (Z.D : Int)) * ((27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) * (UA.D : Int) * (UH.D : Int)) := by
      have hm_tri := Int.mul_le_mul_of_nonneg_left htri (by omega : (0 : Int) ≤ 8)
      have hm_UA := Int.mul_le_mul_of_nonneg_left hZ_UA (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.natCast_nonneg UH.D))
      have hm_H := Int.mul_le_mul_of_nonneg_left hZ_H (Int.natCast_nonneg UA.D)
      have hM_div : (M : Int) ≤ 4 * ((M : Int) / 4) + 3 := by omega
      have hU_nn : (0 : Int) ≤ (Z.D : Int) * (UA.D : Int) * (UH.D : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg Z.D) (Int.natCast_nonneg UA.D)) (Int.natCast_nonneg UH.D)
      have hm_M := Int.mul_le_mul_of_nonneg_right hM_div hU_nn
      unfold ruzsaNum at hm_UA hm_H ⊢
      change (UA.D : Int) * ((2 * entNum M (Dist.convF2 n Z UH) - (UH.D : Int) * entNum M Z - (Z.D : Int) * entNum M UH) * 4) ≤
             (UA.D : Int) * ((M : Int) * (Z.D : Int) * (UH.D : Int)) at hm_H
      have h2_eq : 8 * ((Z.D : Int) * entNum M (Dist.convF2 n UA UH) + (UA.D : Int) * (UH.D : Int) * entNum M Z) =
                   (4 * (Z.D : Int)) * (2 * entNum M (Dist.convF2 n UA UH) - (UH.D : Int) * entNum M UA - (UA.D : Int) * entNum M UH) +
                   4 * (UH.D : Int) * ((Z.D : Int) * entNum M UA + (UA.D : Int) * entNum M Z) +
                   (UA.D : Int) * ((UH.D : Int) * entNum M Z + (Z.D : Int) * entNum M UH) * 4 := by
        simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
        have p1 : 8 * ((Z.D : Int) * entNum M (Dist.convF2 n UA UH)) = 4 * (Z.D : Int) * (2 * entNum M (Dist.convF2 n UA UH)) := by
          calc 8 * ((Z.D : Int) * entNum M (Dist.convF2 n UA UH)) = (4 * 2) * ((Z.D : Int) * entNum M (Dist.convF2 n UA UH)) := rfl
            _ = 4 * (Z.D : Int) * (2 * entNum M (Dist.convF2 n UA UH)) := by ac_rfl
        have p2 : 4 * (Z.D : Int) * ((UH.D : Int) * entNum M UA) = 4 * (UH.D : Int) * ((Z.D : Int) * entNum M UA) := by ac_rfl
        have p3 : 4 * (Z.D : Int) * ((UA.D : Int) * entNum M UH) = (UA.D : Int) * ((Z.D : Int) * entNum M UH) * 4 := by ac_rfl
        have p4 : 4 * (UH.D : Int) * ((UA.D : Int) * entNum M Z) = 4 * ((UA.D : Int) * (UH.D : Int) * entNum M Z) := by ac_rfl
        have p5 : (UA.D : Int) * ((UH.D : Int) * entNum M Z) * 4 = 4 * ((UA.D : Int) * (UH.D : Int) * entNum M Z) := by ac_rfl
        have p6 : 8 * ((UA.D : Int) * (UH.D : Int) * entNum M Z) = 4 * ((UA.D : Int) * (UH.D : Int) * entNum M Z) + 4 * ((UA.D : Int) * (UH.D : Int) * entNum M Z) := by omega
        omega
      have h3_eq : 8 * ((UH.D : Int) * entNum M (Dist.convF2 n Z UA) + (UA.D : Int) * entNum M (Dist.convF2 n Z UH) + 10 * (UA.D : Int) * (Z.D : Int) * (UH.D : Int)) =
                   4 * (UH.D : Int) * (2 * entNum M (Dist.convF2 n Z UA)) +
                   (UA.D : Int) * (2 * entNum M (Dist.convF2 n Z UH)) * 4 +
                   80 * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by
        simp only [Int.mul_add]
        have p1 : 8 * ((UH.D : Int) * entNum M (Dist.convF2 n Z UA)) = 4 * (UH.D : Int) * (2 * entNum M (Dist.convF2 n Z UA)) := by
          calc 8 * ((UH.D : Int) * entNum M (Dist.convF2 n Z UA)) = (4 * 2) * ((UH.D : Int) * entNum M (Dist.convF2 n Z UA)) := rfl
            _ = 4 * (UH.D : Int) * (2 * entNum M (Dist.convF2 n Z UA)) := by ac_rfl
        have p2 : 8 * ((UA.D : Int) * entNum M (Dist.convF2 n Z UH)) = (UA.D : Int) * (2 * entNum M (Dist.convF2 n Z UH)) * 4 := by
          calc 8 * ((UA.D : Int) * entNum M (Dist.convF2 n Z UH)) = (4 * 2) * ((UA.D : Int) * entNum M (Dist.convF2 n Z UH)) := rfl
            _ = (UA.D : Int) * (2 * entNum M (Dist.convF2 n Z UH)) * 4 := by ac_rfl
        have p3 : 8 * (10 * (UA.D : Int) * (Z.D : Int) * (UH.D : Int)) = 80 * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by
          calc 8 * (10 * (UA.D : Int) * (Z.D : Int) * (UH.D : Int)) = (8 * 10) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by ac_rfl
            _ = 80 * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := rfl
        rw [p1, p2, p3]
      rw [h2_eq, h3_eq] at hm_tri
      have h4_UA : 4 * (UH.D : Int) * (2 * entNum M (Dist.convF2 n Z UA) - (UA.D : Int) * entNum M Z - (Z.D : Int) * entNum M UA) =
                   4 * (UH.D : Int) * (2 * entNum M (Dist.convF2 n Z UA)) - 4 * (UH.D : Int) * ((Z.D : Int) * entNum M UA + (UA.D : Int) * entNum M Z) := by
        simp only [Int.mul_sub, Int.mul_add]; omega
      have h4_H : (UA.D : Int) * ((2 * entNum M (Dist.convF2 n Z UH) - (UH.D : Int) * entNum M Z - (Z.D : Int) * entNum M UH) * 4) =
                  (UA.D : Int) * (2 * entNum M (Dist.convF2 n Z UH)) * 4 - (UA.D : Int) * ((UH.D : Int) * entNum M Z + (Z.D : Int) * entNum M UH) * 4 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
      rw [h4_UA] at hm_UA; rw [h4_H] at hm_H
      have eUA : 4 * (UH.D : Int) * ((27 * (log2Scaled M K : Int) + 181) * (Z.D : Int) * (UA.D : Int)) =
                 (108 * (log2Scaled M K : Int) + 724) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by
        have : 4 * (27 * (log2Scaled M K : Int) + 181) = 108 * (log2Scaled M K : Int) + 724 := by omega
        calc 4 * (UH.D : Int) * ((27 * (log2Scaled M K : Int) + 181) * (Z.D : Int) * (UA.D : Int))
            = (4 * (27 * (log2Scaled M K : Int) + 181)) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by ac_rfl
          _ = _ := by rw [this]
      have eH : (UA.D : Int) * ((M : Int) * (Z.D : Int) * (UH.D : Int)) = (M : Int) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by ac_rfl
      have eRHS : (4 * (Z.D : Int)) * ((27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) * (UA.D : Int) * (UH.D : Int)) =
                  (108 * (log2Scaled M K : Int) + 4 * ((M : Int) / 4) + 840) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by
        have : 4 * (27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) = 108 * (log2Scaled M K : Int) + 4 * ((M : Int) / 4) + 840 := by omega
        calc (4 * (Z.D : Int)) * ((27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) * (UA.D : Int) * (UH.D : Int))
            = (4 * (27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210)) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by ac_rfl
          _ = _ := by rw [this]
      rw [eUA] at hm_UA; rw [eH] at hm_H; rw [eRHS]
      have hcoef : (108 * (log2Scaled M K : Int) + 724) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) +
                   (4 * ((M : Int) / 4) + 3) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) +
                   80 * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) ≤
                   (108 * (log2Scaled M K : Int) + 4 * ((M : Int) / 4) + 840) * ((Z.D : Int) * (UA.D : Int) * (UH.D : Int)) := by
        rw [← Int.add_mul, ← Int.add_mul]
        exact Int.mul_le_mul_of_nonneg_right (by omega) hU_nn
      omega
    apply Classical.byContradiction; intro hgt
    have := Int.mul_lt_mul_of_pos_left (by omega : (27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) * (UA.D : Int) * (UH.D : Int) < ruzsaNum M n UA UH) h4Z_pos
    omega
  -- Step 6: Ruzsa covering via `covering_from_subgroup_ruzsa_dist_f2`!
  obtain ⟨H', T, hH'_sg, hH'_le, hT_pos, hT_log, hcov⟩ :=
    covering_from_subgroup_ruzsa_dist_f2 M n K (27 * (log2Scaled M K : Int) + (M : Int) / 4 + 210) A H hA hH_sg hK hUA_H
  -- Step 7: Deduce `countRange T N ≤ 2 * K ^ 32` from `log2Scaled M |T| < log2Scaled M (2 * K ^ 32)`!
  have hT_le : countRange T N ≤ 2 * K ^ 32 := by
    have hlog2K : log2Scaled M (2 * K) ≤ M + log2Scaled M K + 1 := by
      have hu := log2Scaled_mul_upper (M := M) (by omega : 0 < 2) hK_pos
      have h2 : log2Scaled M 2 = M := by simpa using log2Scaled_pow_two M 1
      omega
    have hlogK_ge_M : M ≤ log2Scaled M K := by
      have h2 : log2Scaled M 2 = M := by simpa using log2Scaled_pow_two M 1
      have hm := log2Scaled_mono (M := M) (by omega : 0 < 2) hK2
      omega
    have hlog_pow : M + 32 * log2Scaled M K ≤ log2Scaled M (2 * K ^ 32) := by
      have hm := log2Scaled_mul_lower (M := M) (b := K ^ 32) (by omega : 0 < 2) (Nat.pow_pos hK_pos)
      have h2 : log2Scaled M 2 = M := by simpa using log2Scaled_pow_two M 1
      have hp := log2Scaled_pow_ge M K 32 hK_pos
      omega
    have hM_big : 10000 ≤ M := by
      have : 1 ≤ L * L * L := hL3_pos
      show 10000 ≤ 100000 * (2000000 * (L * L * L)); omega
    change (log2Scaled M (countRange T N) : Int) ≤ _ at hT_log
    have hlt_log : log2Scaled M (countRange T N) < log2Scaled M (2 * K ^ 32) := by omega
    apply Classical.byContradiction; intro hgt
    have hle : 2 * K ^ 32 ≤ countRange T N := by omega
    have hmono := log2Scaled_mono (M := M) (Nat.mul_pos (by omega) (Nat.pow_pos hK_pos)) hle
    omega
  exact ⟨H', hH'_sg, hH'_le, T, hT_le, hcov⟩

end PFRFrontier

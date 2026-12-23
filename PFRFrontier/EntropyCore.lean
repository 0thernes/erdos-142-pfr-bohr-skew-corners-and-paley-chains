/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.Core

/-!
# Zero-Mathlib Finite Rational Entropy, Submodularity & Zero-Sqrt Pinsker (`PFRFrontier/EntropyCore.lean`)

Builds complete finite Shannon information theory with **zero `Real`, zero `MeasureTheory`,
and zero Mathlib** using exact precision-scaled integer logarithms `log2Scaled M k := Nat.log2 (k ^ M)`:
1. `Dist N`: exact integer-weighted finite probability distributions (`∑ w_i = D > 0`).
2. `entQ M hM X`: rational Shannon entropy `H_M[X] = (D·L_M(D) - ∑ w_i·L_M(w_i)) / (M·D)`.
3. Exact Zero-Error Chain Rule (`ent_chain_rule`), Independence (`ent_prod_le`/`ge`),
   Uniform Entropy (`ent_unif`), Max-Probability Bound (`ent_ge_log_ratio_max`),
   Gibbs / KL Non-Negativity (`kl_nonneg`), Conditioning Reduces Entropy,
   Strong Subadditivity / Submodularity (`submodularity_triple`),
   and **Zero-Square-Root Pure-Rational Pinsker's Inequality (`pinsker_event_qrat`)**
   via our `(u₁, u₂) = ((a+b)/(2a), 2b/(a+b))` weighted AM-GM decomposition!
-/

namespace PFRFrontier

open QRat

/-! ## 1. Additional `QRat` Algebra & Sum Helpers -/

namespace QRat

def zero : QRat := ofInt 0
def one : QRat := ofInt 1
def invNat (m : Nat) (hm : 0 < m) : QRat := ⟨1, m, hm⟩
def frac (num : Int) (den : Nat) (hd : 0 < den) : QRat := ⟨num, den, hd⟩

theorem eqv_trans {a b c : QRat} (hab : a ≈q b) (hbc : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) h1

theorem le_of_eqv_left {a b c : QRat} (h : a ≈q b) (hbc : b ≤q c) : a ≤q c :=
  le_trans (eqv_le h) hbc

theorem le_of_eqv_right {a b c : QRat} (hab : a ≤q b) (h : b ≈q c) : a ≤q c :=
  le_trans hab (eqv_le h)

theorem add_comm_eqv (a b : QRat) : (a +q b) ≈q (b +q a) := by
  unfold eqv add; simp only [Int.natCast_mul]
  have e1 : a.num * (b.den : Int) + b.num * (a.den : Int) = b.num * (a.den : Int) + a.num * (b.den : Int) := Int.add_comm _ _
  have e2 : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := Int.mul_comm _ _
  rw [e1, e2]

theorem add_assoc_eqv (a b c : QRat) : ((a +q b) +q c) ≈q (a +q (b +q c)) := by
  unfold eqv add; simp only [Int.natCast_mul]
  have hL : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den : Int) * (b.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul]
    have t1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) := by ac_rfl
    have t2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have t3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    omega
  rw [hL]
  ac_rfl

theorem add_zero_eqv (a : QRat) : (a +q zero) ≈q a := by
  unfold eqv add zero ofInt; simp

theorem sub_eq_add_neg (a b : QRat) : (a -q b) = (a +q neg b) := rfl

theorem neg_le_neg {a b : QRat} (h : a ≤q b) : neg b ≤q neg a := by
  unfold le neg at *
  dsimp only
  have h1 : -b.num * (a.den : Int) = -(b.num * (a.den : Int)) := Int.neg_mul _ _
  have h2 : -a.num * (b.den : Int) = -(a.num * (b.den : Int)) := Int.neg_mul _ _
  omega

theorem sub_le_sub {a b c d : QRat} (hab : a ≤q b) (hdc : d ≤q c) :
    (a -q c) ≤q (b -q d) :=
  add_le_add hab (neg_le_neg hdc)

theorem add_neg_cancel_eqv (a : QRat) : (a +q neg a) ≈q zero := by
  unfold eqv add neg zero ofInt
  dsimp only
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1, Int.mul_one, Int.zero_mul]
  have : -a.num * (a.den : Int) = -(a.num * (a.den : Int)) := Int.neg_mul _ _
  omega

theorem le_add_of_sub_le {a b c : QRat} (h : (a -q b) ≤q c) : a ≤q (c +q b) := by
  have h1 := add_le_add h (le_refl b)
  have h2 : ((a -q b) +q b) ≈q a := by
    apply eqv_trans (add_assoc_eqv a (neg b) b)
    have hbb : (neg b +q b) ≈q zero := eqv_trans (add_comm_eqv (neg b) b) (add_neg_cancel_eqv b)
    have hadd : (a +q (neg b +q b)) ≈q (a +q zero) := by
      unfold eqv at *
      have hl : (a +q (neg b +q b)) ≤q (a +q zero) := add_le_add (le_refl a) (eqv_le hbb)
      have hr : (a +q zero) ≤q (a +q (neg b +q b)) := add_le_add (le_refl a) (eqv_le (eqv_symm hbb))
      unfold le at hl hr; omega
    exact eqv_trans hadd (add_zero_eqv a)
  exact le_of_eqv_left (eqv_symm h2) h1

theorem sub_le_iff_le_add {a b c : QRat} : (a -q b) ≤q c ↔ a ≤q (c +q b) := by
  constructor
  · exact le_add_of_sub_le
  · intro h
    have h1 := add_le_add h (le_refl (neg b))
    have h2 : ((c +q b) +q neg b) ≈q c := by
      apply eqv_trans (add_assoc_eqv c b (neg b))
      have hbb := add_neg_cancel_eqv b
      have hadd : (c +q (b +q neg b)) ≈q (c +q zero) := by
        have hl := add_le_add (le_refl c) (eqv_le hbb)
        have hr := add_le_add (le_refl c) (eqv_le (eqv_symm hbb))
        unfold le at hl hr; unfold eqv; omega
      exact eqv_trans hadd (add_zero_eqv c)
    exact le_of_eqv_right h1 h2

theorem mul_le_mul_of_nonneg_left {c a b : QRat} (hc : zero ≤q c) (hab : a ≤q b) :
    (c *q a) ≤q (c *q b) := by
  unfold le mul zero ofInt at *
  dsimp only at *
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1, Int.zero_mul, Int.mul_one] at hc
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg _
  have hmul := Int.mul_le_mul_of_nonneg_left hab hc
  have hmul2 := Int.mul_le_mul_of_nonneg_right hmul hcd
  have eL : c.num * a.num * ((c.den : Int) * (b.den : Int)) = c.num * (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
  have eR : c.num * b.num * ((c.den : Int) * (a.den : Int)) = c.num * (b.num * (a.den : Int)) * (c.den : Int) := by ac_rfl
  rw [eL, eR]; exact hmul2

theorem frac_add_same_den (x y : Int) (d : Nat) (hd : 0 < d) :
    (frac x d hd +q frac y d hd) ≈q frac (x + y) d hd := by
  unfold eqv add frac; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : x * (d : Int) * (d : Int) = x * ((d : Int) * (d : Int)) := by ac_rfl
  have t2 : y * (d : Int) * (d : Int) = y * ((d : Int) * (d : Int)) := by ac_rfl
  omega

theorem frac_scale (x : Int) (d k : Nat) (hd : 0 < d) (hk : 0 < k) :
    frac (x * (k : Int)) (d * k) (Nat.mul_pos hd hk) ≈q frac x d hd := by
  unfold eqv frac; simp only [Int.natCast_mul]; ac_rfl

theorem frac_le_same_den {x y : Int} {d : Nat} (hd : 0 < d) (h : x ≤ y) :
    frac x d hd ≤q frac y d hd := by
  unfold le frac
  exact Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg d)

theorem eqv_of_le_le {a b : QRat} (h1 : a ≤q b) (h2 : b ≤q a) : a ≈q b := by
  unfold eqv le at *; omega

end QRat

/-! ## 2. Exact Finite Integer-Weighted Probability Distributions `Dist N` -/

structure Dist (N : Nat) where
  w : Nat → Nat
  D : Nat
  hD : 0 < D
  hsum : sumRangeNat w N = D

namespace Dist

/-- Uniform distribution on a nonempty subset `A ⊆ [0, N)`. -/
def unif (N : Nat) (A : Nat → Bool) (hA : 0 < countRange A N) : Dist N where
  w := fun i => if A i then 1 else 0
  D := countRange A N
  hD := hA
  hsum := (countRange_eq_sumRangeNat A N).symm

/-- Independent product distribution `(X, Y)` on `[0, N₁ * N₂)` via `(i, j) ↦ i * N₂ + j`. -/
def prod {N₁ N₂ : Nat} (X : Dist N₁) (Y : Dist N₂) : Dist (N₁ * N₂) where
  w := fun p => X.w (p / N₂) * Y.w (p % N₂)
  D := X.D * Y.D
  hD := Nat.mul_pos X.hD Y.hD
  hsum := by
    rw [sumRangeNat_prod (fun i j => X.w i * Y.w j) N₁ N₂]
    have h1 : sumRangeNat (fun i => sumRangeNat (fun j => X.w i * Y.w j) N₂) N₁ =
              sumRangeNat (fun i => X.w i * Y.D) N₁ := by
      apply sumRangeNat_congr
      intro i _
      rw [sumRangeNat_mul_left, Y.hsum]
    rw [h1, sumRangeNat_mul_right, X.hsum]

/-- Pushforward distribution `f(X)` on `[0, N₂)`. -/
def push {N₁ N₂ : Nat} (X : Dist N₁) (f : Nat → Nat)
    (hf : ∀ i, i < N₁ → f i < N₂) : Dist N₂ where
  w := fun y => sumRangeNat (fun i => if f i = y then X.w i else 0) N₁
  D := X.D
  hD := X.hD
  hsum := by
    rw [sumRangeNat_swap]
    have h1 : sumRangeNat (fun i => sumRangeNat (fun y => if f i = y then X.w i else 0) N₂) N₁ =
              sumRangeNat X.w N₁ := by
      apply sumRangeNat_congr
      intro i hi
      have hδ : ∀ m, (f i < m → sumRangeNat (fun y => if f i = y then X.w i else 0) m = X.w i) ∧
                     (m ≤ f i → sumRangeNat (fun y => if f i = y then X.w i else 0) m = 0) := by
        intro m
        induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            constructor
            · intro hlt
              simp only [sumRangeNat]
              by_cases heq : f i = k
              · have h0 := ih.2 (by omega)
                rw [h0, Nat.zero_add]; simp only [heq, ↓reduceIte]
              · simp only [heq, ↓reduceIte, Nat.add_zero]; exact ih.1 (by omega)
            · intro hle
              simp only [sumRangeNat]
              have hne : f i ≠ k := by omega
              simp only [hne, ↓reduceIte, Nat.add_zero]; exact ih.2 (by omega)
      exact (hδ N₂).1 (hf i hi)
    rw [h1, X.hsum]

/-- XOR convolution `X ⊕ Y` on `𝔽₂ⁿ` (`[0, 2^n)`). -/
def convF2 (n : Nat) (X Y : Dist (2 ^ n)) : Dist (2 ^ n) where
  w := fun z => sumRangeNat (fun x => X.w x * Y.w (x ^^^ z)) (2 ^ n)
  D := X.D * Y.D
  hD := Nat.mul_pos X.hD Y.hD
  hsum := by
    rw [sumRangeNat_swap]
    have h1 : sumRangeNat (fun x => sumRangeNat (fun z => X.w x * Y.w (x ^^^ z)) (2 ^ n)) (2 ^ n) =
              sumRangeNat (fun x => X.w x * Y.D) (2 ^ n) := by
      apply sumRangeNat_congr
      intro x hx
      rw [sumRangeNat_mul_left]
      have hsh : sumRangeNat (fun z => Y.w (x ^^^ z)) (2 ^ n) = sumRangeNat Y.w (2 ^ n) := by
        have := sumRangeNat_xor_shift hx Y.w
        have hcomm : sumRangeNat (fun z => Y.w (x ^^^ z)) (2 ^ n) =
                     sumRangeNat (fun z => Y.w (z ^^^ x)) (2 ^ n) :=
          sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
        rw [hcomm, this]
      rw [hsh, Y.hsum]
    rw [h1, sumRangeNat_mul_right, X.hsum]

/-- XOR translate `X ⊕ a` on `𝔽₂ⁿ`. -/
def shiftF2 (n : Nat) (X : Dist (2 ^ n)) (a : Nat) (ha : a < 2 ^ n) : Dist (2 ^ n) where
  w := fun x => X.w (x ^^^ a)
  D := X.D
  hD := X.hD
  hsum := by rw [sumRangeNat_xor_shift ha X.w, X.hsum]

/-- Second marginal of a joint distribution `J : Dist (N₁ * N₂)`. -/
def marg2 {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) : Dist N₂ where
  w := fun y => sumRangeNat (fun x => J.w (x * N₂ + y)) N₁
  D := J.D
  hD := J.hD
  hsum := by
    rw [sumRangeNat_swap]
    have hprod := sumRangeNat_prod (fun x y => J.w (x * N₂ + y)) N₁ N₂
    rw [← hprod]
    have hcongr : sumRangeNat (fun p => J.w (p / N₂ * N₂ + p % N₂)) (N₁ * N₂) =
                  sumRangeNat J.w (N₁ * N₂) := by
      apply sumRangeNat_congr
      intro p _
      have hdiv : p / N₂ * N₂ + p % N₂ = p := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
      rw [hdiv]
    rw [hcongr, J.hsum]

/-- First marginal of a joint distribution `J : Dist (N₁ * N₂)`. -/
def marg1 {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) : Dist N₁ where
  w := fun x => sumRangeNat (fun y => J.w (x * N₂ + y)) N₂
  D := J.D
  hD := J.hD
  hsum := by
    have hprod := sumRangeNat_prod (fun x y => J.w (x * N₂ + y)) N₁ N₂
    rw [← hprod]
    have hcongr : sumRangeNat (fun p => J.w (p / N₂ * N₂ + p % N₂)) (N₁ * N₂) =
                  sumRangeNat J.w (N₁ * N₂) := by
      apply sumRangeNat_congr
      intro p _
      have hdiv : p / N₂ * N₂ + p % N₂ = p := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
      rw [hdiv]
    rw [hcongr, J.hsum]

/-- Conditional distribution `(X | Y = y)` for a joint `J : Dist (N₁ * N₂)` when `(marg2 J).w y > 0`. -/
def cond2 {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) (y : Nat) (hpos : 0 < (marg2 J).w y) : Dist N₁ where
  w := fun x => J.w (x * N₂ + y)
  D := (marg2 J).w y
  hD := hpos
  hsum := rfl

theorem w_le_D {N : Nat} (X : Dist N) {i : Nat} (hi : i < N) : X.w i ≤ X.D := by
  rw [← X.hsum]; exact sumRangeNat_le_of_mem hi

end Dist

/-! ## 3. Exact Scaled Shannon Entropy `entQ` & Exact Chain Rule -/

/-- Integer-scaled Shannon entropy numerator: `D · L_M(D) - ∑_{i < N} w_i · L_M(w_i)`.
    Dividing by `M · D` yields `H_M[X] ∈ (H[X] - 1/M, H[X] + 1/M)` with ZERO `Real`! -/
def entNum (M : Nat) {N : Nat} (X : Dist N) : Int :=
  (X.D : Int) * (log2Scaled M X.D : Int) -
  sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N

def entQ (M : Nat) (hM : 0 < M) {N : Nat} (X : Dist N) : QRat :=
  ⟨entNum M X, M * X.D, Nat.mul_pos hM X.hD⟩

/-- Exact conditional entropy `H_M[X | Y]` numerator (cleared by `J.D`!):
    `∑_y w_Y(y) · L_M(w_Y(y)) - ∑_{x,y} w(x,y) · L_M(w(x,y))`. -/
def condEntNum (M : Nat) {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) : Int :=
  sumRange (fun y =>
    if 0 < (Dist.marg2 J).w y
    then ((Dist.marg2 J).w y : Int) * (log2Scaled M ((Dist.marg2 J).w y) : Int)
    else 0) N₂ -
  sumRange (fun p =>
    if 0 < J.w p then (J.w p : Int) * (log2Scaled M (J.w p) : Int) else 0) (N₁ * N₂)

def condEntQ (M : Nat) (hM : 0 < M) {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) : QRat :=
  ⟨condEntNum M J, M * J.D, Nat.mul_pos hM J.hD⟩

/-- **Exact Zero-Error Chain Rule (`H_M[X, Y] = H_M[Y] + H_M[X | Y]`):**
    Holds as an EXACT algebraic identity in `Int` with ZERO approximation error! -/
theorem entNum_chain_rule (M : Nat) {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) :
    entNum M J = entNum M (Dist.marg2 J) + condEntNum M J := by
  unfold entNum condEntNum Dist.marg2
  simp only []
  omega

theorem entQ_chain_rule (M : Nat) (hM : 0 < M) {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) :
    entQ M hM J ≈q (entQ M hM (Dist.marg2 J) +q condEntQ M hM J) := by
  unfold entQ condEntQ QRat.eqv QRat.add
  dsimp only
  have hD : (Dist.marg2 J).D = J.D := rfl
  rw [hD, Int.natCast_mul]
  have hcr : entNum M J = entNum M (Dist.marg2 J) + condEntNum M J := entNum_chain_rule M J
  rw [hcr, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

/-- Conditional entropy `condEntNum M J` equals the exact weighted sum of fiber entropies `entNum M (cond2 J y)`! -/
theorem condEntNum_eq_sum_fibers (M : Nat) {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) :
    condEntNum M J =
    sumRange (fun y =>
      if h : 0 < (Dist.marg2 J).w y then entNum M (Dist.cond2 J y h) else 0) N₂ := by
  unfold condEntNum
  have hprod : sumRange (fun p => if 0 < J.w p then (J.w p : Int) * (log2Scaled M (J.w p) : Int) else 0) (N₁ * N₂) =
               sumRange (fun y => sumRange (fun x =>
                 if 0 < J.w (x * N₂ + y) then (J.w (x * N₂ + y) : Int) * (log2Scaled M (J.w (x * N₂ + y)) : Int) else 0) N₁) N₂ := by
    rw [← sumRange_swap]
    rw [← sumRange_prod]
    apply sumRange_congr
    intro p _
    have hdiv : p / N₂ * N₂ + p % N₂ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
    rw [hdiv]
  rw [hprod, ← sumRange_sub]
  apply sumRange_congr
  intro y _
  by_cases h : 0 < (Dist.marg2 J).w y
  · simp only [h, ↓reduceDIte, ↓reduceIte, entNum, Dist.cond2]; rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    have hzero : ∀ x, x < N₁ → J.w (x * N₂ + y) = 0 := by
      intro x hx
      have hle : J.w (x * N₂ + y) ≤ (Dist.marg2 J).w y :=
        sumRangeNat_le_of_mem (f := fun i => J.w (i * N₂ + y)) hx
      omega
    have hsum0 : sumRange (fun x =>
        if 0 < J.w (x * N₂ + y) then (J.w (x * N₂ + y) : Int) * (log2Scaled M (J.w (x * N₂ + y)) : Int) else 0) N₁ = 0 := by
      have hc : sumRange (fun x =>
          if 0 < J.w (x * N₂ + y) then (J.w (x * N₂ + y) : Int) * (log2Scaled M (J.w (x * N₂ + y)) : Int) else 0) N₁ =
          sumRange (fun _ => (0 : Int)) N₁ := by
        apply sumRange_congr
        intro x hx; rw [hzero x hx]; simp
      rw [hc, sumRange_zero]
    rw [hsum0]; omega

/-- Non-negativity of entropy: `0 ≤ entNum M X` (zero approximation error!). -/
theorem entNum_nonneg (M : Nat) {N : Nat} (X : Dist N) : 0 ≤ entNum M X := by
  unfold entNum
  have hle : sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N ≤
             sumRange (fun i => (X.w i : Int) * (log2Scaled M X.D : Int)) N := by
    apply sumRange_le
    intro i hi
    by_cases hp : 0 < X.w i
    · simp only [hp, ↓reduceIte]
      have hmono : log2Scaled M (X.w i) ≤ log2Scaled M X.D :=
        log2Scaled_mono hp (X.w_le_D hi)
      exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hmono) (Int.natCast_nonneg _)
    · have hz : X.w i = 0 := by omega
      simp [hz]
  rw [sumRange_mul_right, sumRange_ofNat, X.hsum] at hle
  omega

theorem entQ_nonneg (M : Nat) (hM : 0 < M) {N : Nat} (X : Dist N) :
    QRat.zero ≤q entQ M hM X := by
  unfold QRat.le QRat.zero QRat.ofInt entQ
  dsimp only
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1, Int.zero_mul, Int.mul_one]
  exact entNum_nonneg M X

/-- Exact uniform entropy: `entNum M (Dist.unif N A hA) = |A| * log2Scaled M |A|`. -/
theorem entNum_unif (M N : Nat) (A : Nat → Bool) (hA : 0 < countRange A N) :
    entNum M (Dist.unif N A hA) = (countRange A N : Int) * (log2Scaled M (countRange A N) : Int) := by
  unfold entNum Dist.unif
  simp only []
  have hsum0 : sumRange (fun i =>
      if 0 < (if A i = true then 1 else 0)
      then ((if A i = true then 1 else 0 : Nat) : Int) * (log2Scaled M (if A i = true then 1 else 0) : Int)
      else 0) N = 0 := by
    have hc : sumRange (fun i =>
        if 0 < (if A i = true then 1 else 0)
        then ((if A i = true then 1 else 0 : Nat) : Int) * (log2Scaled M (if A i = true then 1 else 0) : Int)
        else 0) N = sumRange (fun _ => (0 : Int)) N := by
      apply sumRange_congr
      intro i _
      cases A i <;> simp [log2Scaled_one]
    rw [hc, sumRange_zero]
  rw [hsum0]; omega

/-- Exact max-probability lower bound on entropy (zero error!):
    If `X.w i ≤ m` for all `i < N` (`0 < m`), then
    `X.D * (log2Scaled M X.D - log2Scaled M m) ≤ entNum M X`. -/
theorem entNum_ge_of_max_weight (M : Nat) {N : Nat} (X : Dist N) (m : Nat)
    (hm : ∀ i, i < N → X.w i ≤ m) :
    (X.D : Int) * ((log2Scaled M X.D : Int) - (log2Scaled M m : Int)) ≤ entNum M X := by
  unfold entNum
  have hle : sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N ≤
             sumRange (fun i => (X.w i : Int) * (log2Scaled M m : Int)) N := by
    apply sumRange_le
    intro i hi
    by_cases hp : 0 < X.w i
    · simp only [hp, ↓reduceIte]
      have hmono : log2Scaled M (X.w i) ≤ log2Scaled M m := log2Scaled_mono hp (hm i hi)
      exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hmono) (Int.natCast_nonneg _)
    · have hz : X.w i = 0 := by omega
      simp [hz]
  rw [sumRange_mul_right, sumRange_ofNat, X.hsum] at hle
  rw [Int.mul_sub]
  omega

/-- Exact bijection invariance of `entNum`! -/
theorem entNum_eq_of_bij (M : Nat) {N : Nat} (X Y : Dist N) (σ σinv : Nat → Nat)
    (hD : X.D = Y.D)
    (hσ : ∀ i, i < N → σ i < N)
    (hσinv : ∀ j, j < N → σinv j < N)
    (hLR : ∀ i, i < N → σinv (σ i) = i)
    (hRL : ∀ j, j < N → σ (σinv j) = j)
    (hw : ∀ i, i < N → X.w i = Y.w (σ i)) :
    entNum M X = entNum M Y := by
  unfold entNum
  rw [hD]
  congr 1
  exact sumRange_eq_of_bij _ _ σ σinv hσ hσinv hLR hRL (fun i hi => by rw [hw i hi])

/-- Exact XOR shift invariance of `entNum` on `𝔽₂ⁿ`! -/
theorem entNum_shiftF2 (M n : Nat) (X : Dist (2 ^ n)) (a : Nat) (ha : a < 2 ^ n) :
    entNum M (Dist.shiftF2 n X a ha) = entNum M X :=
  entNum_eq_of_bij M (Dist.shiftF2 n X a ha) X (fun x => x ^^^ a) (fun y => y ^^^ a) rfl
    (fun _ hx => xor_lt_pow_two hx ha)
    (fun _ hy => xor_lt_pow_two hy ha)
    (fun x _ => xor_cancel_right x a)
    (fun y _ => xor_cancel_right y a)
    (fun _ _ => rfl)

/-- **Independence Entropy Bounds (`|H_M[X, Y] - (H_M[X] + H_M[Y])| ≤ 1/M`):**
    Cleared denominator form:
    `X.D * entNum M Y + Y.D * entNum M X - X.D * Y.D ≤ entNum M (X.prod Y) ≤ X.D * entNum M Y + Y.D * entNum M X + X.D * Y.D`. -/
theorem entNum_prod_bounds (M : Nat) {N₁ N₂ : Nat} (X : Dist N₁) (Y : Dist N₂) :
    (Y.D : Int) * entNum M X + (X.D : Int) * entNum M Y - (X.D : Int) * (Y.D : Int) ≤
      entNum M (Dist.prod X Y) ∧
    entNum M (Dist.prod X Y) ≤
      (Y.D : Int) * entNum M X + (X.D : Int) * entNum M Y + (X.D : Int) * (Y.D : Int) := by
  unfold entNum Dist.prod
  simp only []
  have hDlo : log2Scaled M X.D + log2Scaled M Y.D ≤ log2Scaled M (X.D * Y.D) :=
    log2Scaled_mul_lower X.hD Y.hD
  have hDhi : log2Scaled M (X.D * Y.D) ≤ log2Scaled M X.D + log2Scaled M Y.D + 1 :=
    log2Scaled_mul_upper X.hD Y.hD
  -- Rewrite the product sum over i < N₁, j < N₂
  have hsum_eq : sumRange (fun p =>
      if 0 < X.w (p / N₂) * Y.w (p % N₂)
      then ((X.w (p / N₂) * Y.w (p % N₂) : Nat) : Int) * (log2Scaled M (X.w (p / N₂) * Y.w (p % N₂)) : Int)
      else 0) (N₁ * N₂) =
      sumRange (fun i => sumRange (fun j =>
        if 0 < X.w i * Y.w j
        then ((X.w i * Y.w j : Nat) : Int) * (log2Scaled M (X.w i * Y.w j) : Int)
        else 0) N₂) N₁ :=
    sumRange_prod (fun i j =>
      if 0 < X.w i * Y.w j
      then ((X.w i * Y.w j : Nat) : Int) * (log2Scaled M (X.w i * Y.w j) : Int)
      else 0) N₁ N₂
  rw [hsum_eq]
  -- Compare inner sum against X.w i * Y.w j * (L_M(X.w i) + L_M(Y.w j)) and (+ 1)
  let SX : Int := sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N₁
  let SY : Int := sumRange (fun j => if 0 < Y.w j then (Y.w j : Int) * (log2Scaled M (Y.w j) : Int) else 0) N₂
  have hbase : sumRange (fun i => sumRange (fun j =>
      (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) * (Y.w j : Int) +
      (X.w i : Int) * (if 0 < Y.w j then (Y.w j : Int) * (log2Scaled M (Y.w j) : Int) else 0)) N₂) N₁ =
      (Y.D : Int) * SX + (X.D : Int) * SY := by
    have h1 : ∀ i, sumRange (fun j =>
        (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) * (Y.w j : Int) +
        (X.w i : Int) * (if 0 < Y.w j then (Y.w j : Int) * (log2Scaled M (Y.w j) : Int) else 0)) N₂ =
        (if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) * (Y.D : Int) +
        (X.w i : Int) * SY := by
      intro i
      rw [sumRange_add, sumRange_mul_left, sumRange_mul_left, sumRange_ofNat, Y.hsum]
    rw [sumRange_congr (fun i _ => h1 i), sumRange_add, sumRange_mul_right, sumRange_mul_right, sumRange_ofNat, X.hsum]
    change SX * (Y.D : Int) + (X.D : Int) * SY = (Y.D : Int) * SX + (X.D : Int) * SY
    rw [Int.mul_comm SX (Y.D : Int)]
  have hXY : sumRange (fun i => sumRange (fun j => ((X.w i * Y.w j : Nat) : Int)) N₂) N₁ =
             (X.D : Int) * (Y.D : Int) := by
    have h1 : ∀ i, sumRange (fun j => ((X.w i * Y.w j : Nat) : Int)) N₂ = (X.w i : Int) * (Y.D : Int) := by
      intro i
      have hc : sumRange (fun j => ((X.w i * Y.w j : Nat) : Int)) N₂ =
                sumRange (fun j => (X.w i : Int) * (Y.w j : Int)) N₂ :=
        sumRange_congr (fun j _ => Int.natCast_mul _ _)
      rw [hc, sumRange_mul_left, sumRange_ofNat, Y.hsum]
    rw [sumRange_congr (fun i _ => h1 i), sumRange_mul_right, sumRange_ofNat, X.hsum]
  have hSlo : (Y.D : Int) * SX + (X.D : Int) * SY ≤
      sumRange (fun i => sumRange (fun j =>
        if 0 < X.w i * Y.w j
        then ((X.w i * Y.w j : Nat) : Int) * (log2Scaled M (X.w i * Y.w j) : Int)
        else 0) N₂) N₁ := by
    rw [← hbase]
    apply sumRange_le; intro i _
    apply sumRange_le; intro j _
    by_cases hxi : 0 < X.w i
    · by_cases hyj : 0 < Y.w j
      · have hpos : 0 < X.w i * Y.w j := Nat.mul_pos hxi hyj
        simp only [hxi, hyj, hpos, ↓reduceIte, Int.natCast_mul]
        have hlm := log2Scaled_mul_lower (M := M) hxi hyj
        have hlmZ : (log2Scaled M (X.w i) : Int) + (log2Scaled M (Y.w j) : Int) ≤
                    (log2Scaled M (X.w i * Y.w j) : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hlmZ
          (Int.mul_nonneg (Int.natCast_nonneg (X.w i)) (Int.natCast_nonneg (Y.w j)))
        rw [Int.mul_add] at hmul
        have e1 : (X.w i : Int) * (log2Scaled M (X.w i) : Int) * (Y.w j : Int) =
                  (X.w i : Int) * (Y.w j : Int) * (log2Scaled M (X.w i) : Int) := by ac_rfl
        have e2 : (X.w i : Int) * ((Y.w j : Int) * (log2Scaled M (Y.w j) : Int)) =
                  (X.w i : Int) * (Y.w j : Int) * (log2Scaled M (Y.w j) : Int) := by ac_rfl
        omega
      · have hy0 : Y.w j = 0 := by omega
        simp [hy0]
    · have hx0 : X.w i = 0 := by omega
      simp [hx0]
  have hShi : sumRange (fun i => sumRange (fun j =>
        if 0 < X.w i * Y.w j
        then ((X.w i * Y.w j : Nat) : Int) * (log2Scaled M (X.w i * Y.w j) : Int)
        else 0) N₂) N₁ ≤
      (Y.D : Int) * SX + (X.D : Int) * SY + (X.D : Int) * (Y.D : Int) := by
    rw [← hbase, ← hXY, ← sumRange_add]
    apply sumRange_le; intro i _
    rw [← sumRange_add]
    apply sumRange_le; intro j _
    by_cases hxi : 0 < X.w i
    · by_cases hyj : 0 < Y.w j
      · have hpos : 0 < X.w i * Y.w j := Nat.mul_pos hxi hyj
        simp only [hxi, hyj, hpos, ↓reduceIte, Int.natCast_mul]
        have hlm := log2Scaled_mul_upper (M := M) hxi hyj
        have hlmZ : (log2Scaled M (X.w i * Y.w j) : Int) ≤
                    (log2Scaled M (X.w i) : Int) + (log2Scaled M (Y.w j) : Int) + 1 := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hlmZ
          (Int.mul_nonneg (Int.natCast_nonneg (X.w i)) (Int.natCast_nonneg (Y.w j)))
        rw [Int.mul_add, Int.mul_add, Int.mul_one] at hmul
        have e1 : (X.w i : Int) * (log2Scaled M (X.w i) : Int) * (Y.w j : Int) =
                  (X.w i : Int) * (Y.w j : Int) * (log2Scaled M (X.w i) : Int) := by ac_rfl
        have e2 : (X.w i : Int) * ((Y.w j : Int) * (log2Scaled M (Y.w j) : Int)) =
                  (X.w i : Int) * (Y.w j : Int) * (log2Scaled M (Y.w j) : Int) := by ac_rfl
        omega
      · have hy0 : Y.w j = 0 := by omega
        simp [hy0]
    · have hx0 : X.w i = 0 := by omega
      simp [hx0]
  -- Combine D-term bounds and sum-term bounds
  have hDn : (0 : Int) ≤ (X.D : Int) * (Y.D : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hD1 : (X.D : Int) * (Y.D : Int) * ((log2Scaled M X.D : Int) + (log2Scaled M Y.D : Int)) ≤
             ((X.D * Y.D : Nat) : Int) * (log2Scaled M (X.D * Y.D) : Int) := by
    rw [Int.natCast_mul]
    exact Int.mul_le_mul_of_nonneg_left (by omega) hDn
  have hD2 : ((X.D * Y.D : Nat) : Int) * (log2Scaled M (X.D * Y.D) : Int) ≤
             (X.D : Int) * (Y.D : Int) * ((log2Scaled M X.D : Int) + (log2Scaled M Y.D : Int) + 1) := by
    rw [Int.natCast_mul]
    exact Int.mul_le_mul_of_nonneg_left (by omega) hDn
  have hmul_expand : (Y.D : Int) * ((X.D : Int) * (log2Scaled M X.D : Int) - SX) +
                     (X.D : Int) * ((Y.D : Int) * (log2Scaled M Y.D : Int) - SY) =
                     (X.D : Int) * (Y.D : Int) * ((log2Scaled M X.D : Int) + (log2Scaled M Y.D : Int)) -
                     ((Y.D : Int) * SX + (X.D : Int) * SY) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
    have t1 : (Y.D : Int) * ((X.D : Int) * (log2Scaled M X.D : Int)) =
              (X.D : Int) * (Y.D : Int) * (log2Scaled M X.D : Int) := by ac_rfl
    have t2 : (X.D : Int) * ((Y.D : Int) * (log2Scaled M Y.D : Int)) =
              (X.D : Int) * (Y.D : Int) * (log2Scaled M Y.D : Int) := by ac_rfl
    omega
  have hD2' : (X.D : Int) * (Y.D : Int) * ((log2Scaled M X.D : Int) + (log2Scaled M Y.D : Int) + 1) =
              (X.D : Int) * (Y.D : Int) * ((log2Scaled M X.D : Int) + (log2Scaled M Y.D : Int)) +
              (X.D : Int) * (Y.D : Int) := by
    rw [Int.mul_add, Int.mul_one]
  change (Y.D : Int) * ((X.D : Int) * (log2Scaled M X.D : Int) - SX) +
         (X.D : Int) * ((Y.D : Int) * (log2Scaled M Y.D : Int) - SY) - (X.D : Int) * (Y.D : Int) ≤
         ((X.D * Y.D : Nat) : Int) * (log2Scaled M (X.D * Y.D) : Int) -
         sumRange (fun i => sumRange (fun j =>
           if 0 < X.w i * Y.w j
           then ((X.w i * Y.w j : Nat) : Int) * (log2Scaled M (X.w i * Y.w j) : Int)
           else 0) N₂) N₁ ∧
         ((X.D * Y.D : Nat) : Int) * (log2Scaled M (X.D * Y.D) : Int) -
         sumRange (fun i => sumRange (fun j =>
           if 0 < X.w i * Y.w j
           then ((X.w i * Y.w j : Nat) : Int) * (log2Scaled M (X.w i * Y.w j) : Int)
           else 0) N₂) N₁ ≤
         (Y.D : Int) * ((X.D : Int) * (log2Scaled M X.D : Int) - SX) +
         (X.D : Int) * ((Y.D : Int) * (log2Scaled M Y.D : Int) - SY) + (X.D : Int) * (Y.D : Int)
  constructor <;> omega

/-! ## 4. Exact Log-Product Lemma, Gibbs/KL Non-Negativity & Strong Subadditivity -/

private theorem pow_two_sum_log2Scaled_le (M : Nat) (w a : Nat → Nat) (m : Nat)
    (ha : ∀ i, i < m → 0 < w i → 0 < a i) :
    2 ^ sumRangeNat (fun i => w i * log2Scaled M (a i)) m ≤
    (prodRangeNat (fun i => a i ^ w i) m) ^ M := by
  induction m with
  | zero => simp [sumRangeNat, prodRangeNat]
  | succ k ih =>
      simp only [sumRangeNat, prodRangeNat, Nat.pow_add, Nat.mul_pow]
      have h1 := ih (fun i hi hw => ha i (Nat.lt_succ_of_lt hi) hw)
      have h2 : 2 ^ (w k * log2Scaled M (a k)) ≤ (a k ^ w k) ^ M := by
        by_cases hwk : 0 < w k
        · have hak : 0 < a k := ha k (Nat.lt_succ_self k) hwk
          have hstep : 2 ^ log2Scaled M (a k) ≤ a k ^ M := pow_two_log2Scaled_le hak
          calc
            2 ^ (w k * log2Scaled M (a k))
              = (2 ^ log2Scaled M (a k)) ^ w k := by rw [Nat.mul_comm, Nat.pow_mul]
            _ ≤ (a k ^ M) ^ w k := Nat.pow_le_pow_left hstep (w k)
            _ = (a k ^ w k) ^ M := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        · have hz : w k = 0 := by omega
          simp [hz]
      exact Nat.mul_le_mul h1 h2

private theorem prod_pow_le_pow_two_sum_log2Scaled_succ (M : Nat) (w b : Nat → Nat) (m : Nat) :
    (prodRangeNat (fun i => b i ^ w i) m) ^ M ≤
    2 ^ sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m := by
  induction m with
  | zero => simp [sumRangeNat, prodRangeNat]
  | succ k ih =>
      simp only [sumRangeNat, prodRangeNat, Nat.pow_add, Nat.mul_pow]
      have h2 : (b k ^ w k) ^ M ≤ 2 ^ (w k * (log2Scaled M (b k) + 1)) := by
        have hstep : b k ^ M ≤ 2 ^ (log2Scaled M (b k) + 1) :=
          Nat.le_of_lt (lt_pow_two_log2Scaled_succ M (b k))
        calc
          (b k ^ w k) ^ M
            = (b k ^ M) ^ w k := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
          _ ≤ (2 ^ (log2Scaled M (b k) + 1)) ^ w k := Nat.pow_le_pow_left hstep (w k)
          _ = 2 ^ (w k * (log2Scaled M (b k) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      exact Nat.mul_le_mul ih h2

/-- **Master Log-Product Inequality (Zero `Real`):**
    If `∏_{i < m} a_i^{w_i} ≤ K * ∏_{i < m} b_i^{w_i}` (with `a_i > 0` whenever `w_i > 0`),
    then `∑ w_i · L_M(a_i) ≤ L_M(K) + ∑ w_i · (L_M(b_i) + 1)`! -/
theorem sum_log2Scaled_le_of_prod_pow_le (M : Nat) (w a b : Nat → Nat) (K m : Nat)
    (ha : ∀ i, i < m → 0 < w i → 0 < a i)
    (hprod : prodRangeNat (fun i => a i ^ w i) m ≤ K * prodRangeNat (fun i => b i ^ w i) m) :
    sumRangeNat (fun i => w i * log2Scaled M (a i)) m ≤
    log2Scaled M K + sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m := by
  have h1 := pow_two_sum_log2Scaled_le M w a m ha
  have h2 : (prodRangeNat (fun i => a i ^ w i) m) ^ M ≤
            K ^ M * (prodRangeNat (fun i => b i ^ w i) m) ^ M := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hprod M
  have h3 : K ^ M * (prodRangeNat (fun i => b i ^ w i) m) ^ M <
            2 ^ (log2Scaled M K + 1) * 2 ^ sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m := by
    have hK := lt_pow_two_log2Scaled_succ M K
    have hB := prod_pow_le_pow_two_sum_log2Scaled_succ M w b m
    have hBpos : 0 < 2 ^ sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m := Nat.pow_pos (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (K ^ M) hB) (Nat.mul_lt_mul_of_pos_right hK hBpos)
  have hlt : 2 ^ sumRangeNat (fun i => w i * log2Scaled M (a i)) m <
             2 ^ (log2Scaled M K + sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m + 1) := by
    have hpow : 2 ^ (log2Scaled M K + 1) * 2 ^ sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m =
                2 ^ (log2Scaled M K + sumRangeNat (fun i => w i * (log2Scaled M (b i) + 1)) m + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← hpow]
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3
  exact Nat.le_of_not_lt fun hgt =>
    Nat.not_le_of_gt hlt (Nat.pow_le_pow_right (by omega : 0 < 2) hgt)

/-- Helper: product of all positive `b j` except `j = i` gives an exact common multiple `Q`
    so `b i * q i = Q` for every `i < m`! -/
def prodExcept (f : Nat → Nat) (m i : Nat) : Nat :=
  prodRangeNat (fun j => if j = i then 1 else f j) m

theorem mul_prodExcept (f : Nat → Nat) {m i : Nat} (hi : i < m) :
    f i * prodExcept f m i = prodRangeNat f m := by
  unfold prodExcept
  induction m with
  | zero => omega
  | succ k ih =>
      simp only [prodRangeNat]
      by_cases heq : k = i
      · subst heq
        simp only [↓reduceIte, Nat.mul_one]
        have hcongr : prodRangeNat (fun j => if j = k then 1 else f j) k = prodRangeNat f k :=
          prodRangeNat_congr (fun j hj => by
            have hne : j ≠ k := by omega
            simp only [hne, ↓reduceIte])
        rw [hcongr, Nat.mul_comm]
      · simp only [heq, ↓reduceIte]
        have hlt : i < k := by omega
        have hk := ih hlt
        calc
          f i * (prodRangeNat (fun j => if j = i then 1 else f j) k * f k)
            = (f i * prodRangeNat (fun j => if j = i then 1 else f j) k) * f k := by ac_rfl
          _ = prodRangeNat f k * f k := by rw [hk]

/-- **Master Gibbs / Jensen Inequality in Pure `Nat` (Cleared Ratios, Zero `Real`):**
    Suppose `w i` are nonnegative integer weights (`D = ∑ w_i > 0`), `a i, b i` are positive whenever
    `w i > 0`, and `∑_{i < m, w_i > 0} (w i * a i / b i) ≤ U / V` in the cleared-denominator sense:
    with `b' i := if 0 < w i then b i else 1`, `Q := ∏ b'`, `q i := prodExcept b' m i`,
    we have `V * ∑_{i < m} w i * a i * q i ≤ U * Q` (where `U > 0`, `V > 0`).
    Then:
    `∑ w_i · L_M(a_i) + D · L_M(V) ≤ ∑ w_i · L_M(b_i) + D · L_M(U) - D · L_M(D) + ...`
    Specifically for `U = D * V` (i.e. `∑ w_i * (a_i / b_i) ≤ D` — exact probability sum `≤ 1`!):
    `∏_{i < m} a_i^{w_i} ≤ ∏_{i < m} b_i^{w_i}`, hence:
    `∑_{i < m} w_i · L_M(a_i) ≤ ∑_{i < m} w_i · (L_M(b_i) + 1)`!! -/
theorem gibbs_prod_le (w a b : Nat → Nat) (m : Nat)
    (hb : ∀ i, i < m → 0 < w i → 0 < b i)
    (hsum : let b' := fun i => if 0 < w i then b i else 1
            let Q := prodRangeNat b' m
            sumRangeNat (fun i => w i * (a i * prodExcept b' m i)) m ≤ sumRangeNat w m * Q) :
    prodRangeNat (fun i => a i ^ w i) m ≤ prodRangeNat (fun i => b i ^ w i) m := by
  let b' : Nat → Nat := fun i => if 0 < w i then b i else 1
  let Q : Nat := prodRangeNat b' m
  let q : Nat → Nat := fun i => prodExcept b' m i
  have hQpos : 0 < Q := by
    have hpos : ∀ k, k ≤ m → 0 < prodRangeNat b' k := by
      intro k hk
      induction k with
      | zero => simp [prodRangeNat]
      | succ r ihr =>
          simp only [prodRangeNat]
          apply Nat.mul_pos (ihr (by omega))
          by_cases hw : 0 < w r
          · simp only [b', hw, ↓reduceIte]; exact hb r (by omega) hw
          · simp only [b', hw, ↓reduceIte]; omega
    exact hpos m (Nat.le_refl m)
  have hbq : ∀ i, i < m → b' i * q i = Q := fun i hi => mul_prodExcept b' hi
  have ham := nat_weighted_ratio_am_gm w a b' q Q m hbq
  have hD := sumRangeNat w m
  have hsum_pow : (sumRangeNat (fun i => w i * (a i * q i)) m) ^ (sumRangeNat w m) ≤
                  (sumRangeNat w m * Q) ^ (sumRangeNat w m) :=
    Nat.pow_le_pow_left hsum (sumRangeNat w m)
  rw [Nat.mul_pow] at hsum_pow
  have hstep : (sumRangeNat w m) ^ (sumRangeNat w m) * Q ^ (sumRangeNat w m) *
      prodRangeNat (fun i => a i ^ w i) m ≤
      (sumRangeNat w m) ^ (sumRangeNat w m) * Q ^ (sumRangeNat w m) *
      prodRangeNat (fun i => b' i ^ w i) m := by
    have hm1 := Nat.mul_le_mul_right (prodRangeNat (fun i => b' i ^ w i) m) hsum_pow
    exact Nat.le_trans ham hm1
  have hbb' : prodRangeNat (fun i => b' i ^ w i) m = prodRangeNat (fun i => b i ^ w i) m := by
    apply prodRangeNat_congr
    intro i _
    by_cases hw : 0 < w i
    · simp only [b', hw, ↓reduceIte]
    · have hz : w i = 0 := by omega
      simp [hz]
  rw [hbb'] at hstep
  by_cases hD0 : sumRangeNat w m = 0
  · have hall0 : ∀ i, i < m → w i = 0 := by
      intro i hi
      have hle := sumRangeNat_le_of_mem (f := w) hi
      omega
    have hprod1 : ∀ r, prodRangeNat (fun _ => 1) r = 1 := by
      intro r
      induction r with
      | zero => rfl
      | succ k ih => simp [prodRangeNat, ih]
    have hpa : prodRangeNat (fun i => a i ^ w i) m = 1 := by
      have hc : prodRangeNat (fun i => a i ^ w i) m = prodRangeNat (fun _ => 1) m :=
        prodRangeNat_congr (fun i hi => by rw [hall0 i hi]; rfl)
      rw [hc, hprod1]
    have hpb : prodRangeNat (fun i => b i ^ w i) m = 1 := by
      have hc : prodRangeNat (fun i => b i ^ w i) m = prodRangeNat (fun _ => 1) m :=
        prodRangeNat_congr (fun i hi => by rw [hall0 i hi]; rfl)
      rw [hc, hprod1]
    rw [hpa, hpb]; exact Nat.le_refl 1
  · have hfac_pos : 0 < (sumRangeNat w m) ^ (sumRangeNat w m) * Q ^ (sumRangeNat w m) :=
      Nat.mul_pos (Nat.pow_pos (Nat.pos_of_ne_zero hD0)) (Nat.pow_pos hQpos)
    exact Nat.le_of_mul_le_mul_left hstep hfac_pos

/-- **Gibbs / KL Divergence Non-Negativity (Exact Scaled Integer Form, Zero `Real`):**
    For any `P, Q : Dist N` with `∀ i < N, 0 < P.w i → 0 < Q.w i`:
    `∑_{i < N, P.w i > 0} P.w i · L_M(Q.w i * P.D) ≤ ∑_{i < N, P.w i > 0} P.w i · (L_M(P.w i * Q.D) + 1)`.
    Equivalently, `KL_M(P || Q) ≥ -1/M`!! -/
def klNum (M : Nat) {N : Nat} (P Q : Dist N) : Int :=
  sumRange (fun i =>
    if 0 < P.w i
    then (P.w i : Int) * ((log2Scaled M (P.w i * Q.D) : Int) - (log2Scaled M (Q.w i * P.D) : Int))
    else 0) N

def klQ (M : Nat) (hM : 0 < M) {N : Nat} (P Q : Dist N) : QRat :=
  ⟨klNum M P Q, M * P.D, Nat.mul_pos hM P.hD⟩

theorem klNum_nonneg (M : Nat) {N : Nat} (P Q : Dist N)
    (habs : ∀ i, i < N → 0 < P.w i → 0 < Q.w i) :
    -(P.D : Int) ≤ klNum M P Q := by
  let a : Nat → Nat := fun i => Q.w i * P.D
  let b : Nat → Nat := fun i => P.w i * Q.D
  have hprod : prodRangeNat (fun i => a i ^ P.w i) N ≤ prodRangeNat (fun i => b i ^ P.w i) N := by
    apply gibbs_prod_le P.w a b N
    · intro i _ hw; exact Nat.mul_pos hw Q.hD
    · dsimp only
      let b' : Nat → Nat := fun i => if 0 < P.w i then b i else 1
      let Qprod : Nat := prodRangeNat b' N
      have hmulQD : Q.D * sumRangeNat (fun i => P.w i * (a i * prodExcept b' N i)) N ≤
                    Q.D * (sumRangeNat P.w N * Qprod) := by
        rw [← sumRangeNat_mul_left]
        have hle : sumRangeNat (fun i => Q.D * (P.w i * (a i * prodExcept b' N i))) N ≤
                   sumRangeNat (fun i => Q.w i * (P.D * Qprod)) N := by
          apply sumRangeNat_le
          intro i hi
          by_cases hw : 0 < P.w i
          · have hb'i : b' i = P.w i * Q.D := by simp only [b', b, hw, ↓reduceIte]
            have hpe : b' i * prodExcept b' N i = Qprod := mul_prodExcept b' hi
            have heq : Q.D * (P.w i * (a i * prodExcept b' N i)) = Q.w i * (P.D * Qprod) := by
              calc
                Q.D * (P.w i * (a i * prodExcept b' N i))
                  = Q.w i * (P.D * ((P.w i * Q.D) * prodExcept b' N i)) := by simp only [a]; ac_rfl
                _ = Q.w i * (P.D * (b' i * prodExcept b' N i)) := by rw [hb'i]
                _ = Q.w i * (P.D * Qprod) := by rw [hpe]
            rw [heq]; exact Nat.le_refl _
          · have hz : P.w i = 0 := by omega
            simp [hz]
        rw [sumRangeNat_mul_right, Q.hsum] at hle
        rw [P.hsum]
        exact hle
      exact Nat.le_of_mul_le_mul_left hmulQD Q.hD
  have hlog := sum_log2Scaled_le_of_prod_pow_le M P.w a b 1 N
    (fun i hi hw => Nat.mul_pos (habs i hi hw) P.hD)
    (by simpa [Nat.one_mul] using hprod)
  rw [log2Scaled_one, Nat.zero_add] at hlog
  -- Expand RHS: ∑ P.w i * (L_M(b i) + 1) = ∑ P.w i * L_M(b i) + P.D
  have hrhs : sumRangeNat (fun i => P.w i * (log2Scaled M (b i) + 1)) N =
              sumRangeNat (fun i => P.w i * log2Scaled M (b i)) N + P.D := by
    have hc : sumRangeNat (fun i => P.w i * (log2Scaled M (b i) + 1)) N =
              sumRangeNat (fun i => P.w i * log2Scaled M (b i) + P.w i) N :=
      sumRangeNat_congr (fun i _ => by rw [Nat.mul_add, Nat.mul_one])
    rw [hc, sumRangeNat_add, P.hsum]
  rw [hrhs] at hlog
  -- Relate to klNum M P Q
  unfold klNum
  have hkl : sumRange (fun i =>
      if 0 < P.w i then (P.w i : Int) * ((log2Scaled M (b i) : Int) - (log2Scaled M (a i) : Int)) else 0) N =
      (sumRangeNat (fun i => P.w i * log2Scaled M (b i)) N : Int) -
      (sumRangeNat (fun i => P.w i * log2Scaled M (a i)) N : Int) := by
    rw [← sumRange_ofNat, ← sumRange_ofNat, ← sumRange_sub]
    apply sumRange_congr
    intro i _
    by_cases hw : 0 < P.w i
    · simp only [hw, ↓reduceIte, Int.natCast_mul, Int.mul_sub]
    · have hz : P.w i = 0 := by omega
      simp [hz]
  change -(P.D : Int) ≤ sumRange (fun i =>
      if 0 < P.w i then (P.w i : Int) * ((log2Scaled M (b i) : Int) - (log2Scaled M (a i) : Int)) else 0) N
  rw [hkl]
  omega

/-- **Conditioning Reduces Entropy (`H_M[X | Y] ≤ H_M[X] + 2/M`):**
    Exact cleared-denominator form: `condEntNum M J ≤ entNum M (Dist.marg1 J) + 2 * J.D`!
    Proof: apply `klNum_nonneg` to `J` vs the independent product `(marg1 J).prod (marg2 J)`! -/
theorem condEntNum_le_entNum_marg1 (M : Nat) {N₁ N₂ : Nat} (J : Dist (N₁ * N₂)) :
    condEntNum M J ≤ entNum M (Dist.marg1 J) + 2 * (J.D : Int) := by
  let X := Dist.marg1 J
  let Y := Dist.marg2 J
  let Q := Dist.prod X Y
  have habs : ∀ p, p < N₁ * N₂ → 0 < J.w p → 0 < Q.w p := by
    intro p hp hpos
    have hN₂ : 0 < N₂ := by
      by_cases h0 : N₂ = 0
      · subst h0; simp at hp
      · exact Nat.pos_of_ne_zero h0
    have hi : p / N₂ < N₁ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hj : p % N₂ < N₂ := Nat.mod_lt p hN₂
    have hdiv : p / N₂ * N₂ + p % N₂ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
    have hx : 0 < X.w (p / N₂) := by
      have hle : J.w (p / N₂ * N₂ + p % N₂) ≤ X.w (p / N₂) :=
        sumRangeNat_le_of_mem (f := fun j => J.w (p / N₂ * N₂ + j)) hj
      rw [hdiv] at hle; omega
    have hy : 0 < Y.w (p % N₂) := by
      have hle : J.w (p / N₂ * N₂ + p % N₂) ≤ Y.w (p % N₂) :=
        sumRangeNat_le_of_mem (f := fun i => J.w (i * N₂ + p % N₂)) hi
      rw [hdiv] at hle; omega
    exact Nat.mul_pos hx hy
  have hprod : prodRangeNat (fun p => (X.w (p / N₂) * Y.w (p % N₂)) ^ J.w p) (N₁ * N₂) ≤
               prodRangeNat (fun p => (J.w p * J.D) ^ J.w p) (N₁ * N₂) := by
    apply gibbs_prod_le J.w (fun p => X.w (p / N₂) * Y.w (p % N₂)) (fun p => J.w p * J.D) (N₁ * N₂)
    · intro p _ hw; exact Nat.mul_pos hw J.hD
    · dsimp only
      let b' : Nat → Nat := fun p => if 0 < J.w p then J.w p * J.D else 1
      let Qp : Nat := prodRangeNat b' (N₁ * N₂)
      have hmulD : J.D * sumRangeNat (fun p => J.w p * (X.w (p / N₂) * Y.w (p % N₂) * prodExcept b' (N₁ * N₂) p)) (N₁ * N₂) ≤
                   J.D * (sumRangeNat J.w (N₁ * N₂) * Qp) := by
        rw [← sumRangeNat_mul_left]
        have hle : sumRangeNat (fun p => J.D * (J.w p * (X.w (p / N₂) * Y.w (p % N₂) * prodExcept b' (N₁ * N₂) p))) (N₁ * N₂) ≤
                   sumRangeNat (fun p => X.w (p / N₂) * Y.w (p % N₂) * Qp) (N₁ * N₂) := by
          apply sumRangeNat_le
          intro p hp
          by_cases hw : 0 < J.w p
          · have hb'p : b' p = J.w p * J.D := by simp only [b', hw, ↓reduceIte]
            have hpe : b' p * prodExcept b' (N₁ * N₂) p = Qp := mul_prodExcept b' hp
            have heq : J.D * (J.w p * (X.w (p / N₂) * Y.w (p % N₂) * prodExcept b' (N₁ * N₂) p)) =
                       X.w (p / N₂) * Y.w (p % N₂) * Qp := by
              calc
                J.D * (J.w p * (X.w (p / N₂) * Y.w (p % N₂) * prodExcept b' (N₁ * N₂) p))
                  = X.w (p / N₂) * Y.w (p % N₂) * ((J.w p * J.D) * prodExcept b' (N₁ * N₂) p) := by ac_rfl
                _ = X.w (p / N₂) * Y.w (p % N₂) * (b' p * prodExcept b' (N₁ * N₂) p) := by rw [hb'p]
                _ = X.w (p / N₂) * Y.w (p % N₂) * Qp := by rw [hpe]
            rw [heq]; exact Nat.le_refl _
          · have hz : J.w p = 0 := by omega
            simp [hz]
        have hsumXY : sumRangeNat (fun p => X.w (p / N₂) * Y.w (p % N₂) * Qp) (N₁ * N₂) =
                      J.D * (J.D * Qp) := by
          rw [sumRangeNat_mul_right, sumRangeNat_prod (fun i j => X.w i * Y.w j) N₁ N₂]
          have h1 : sumRangeNat (fun i => sumRangeNat (fun j => X.w i * Y.w j) N₂) N₁ = X.D * Y.D := by
            have hc : sumRangeNat (fun i => sumRangeNat (fun j => X.w i * Y.w j) N₂) N₁ =
                      sumRangeNat (fun i => X.w i * Y.D) N₁ :=
              sumRangeNat_congr (fun i _ => by rw [sumRangeNat_mul_left, Y.hsum])
            rw [hc, sumRangeNat_mul_right, X.hsum]
          rw [h1]
          have hXD : X.D = J.D := rfl
          have hYD : Y.D = J.D := rfl
          rw [hXD, hYD]; ac_rfl
        rw [hsumXY] at hle
        rw [J.hsum]
        exact hle
      exact Nat.le_of_mul_le_mul_left hmulD J.hD
  have hlog := sum_log2Scaled_le_of_prod_pow_le M J.w
    (fun p => X.w (p / N₂) * Y.w (p % N₂)) (fun p => J.w p * J.D) 1 (N₁ * N₂)
    (fun p hp hw => habs p hp hw) (by simpa [Nat.one_mul] using hprod)
  rw [log2Scaled_one, Nat.zero_add] at hlog
  -- Lower bound LHS using log2Scaled_mul_lower: L_M(X.w(p/N₂)) + L_M(Y.w(p%N₂)) ≤ L_M(X.w * Y.w)
  have hlo : sumRangeNat (fun p => J.w p * log2Scaled M (X.w (p / N₂))) (N₁ * N₂) +
             sumRangeNat (fun p => J.w p * log2Scaled M (Y.w (p % N₂))) (N₁ * N₂) ≤
             sumRangeNat (fun p => J.w p * log2Scaled M (X.w (p / N₂) * Y.w (p % N₂))) (N₁ * N₂) := by
    rw [← sumRangeNat_add]
    apply sumRangeNat_le
    intro p hp
    by_cases hw : 0 < J.w p
    · have hxy := habs p hp hw
      have hx : 0 < X.w (p / N₂) := Nat.pos_of_mul_pos_right hxy
      have hy : 0 < Y.w (p % N₂) := Nat.pos_of_mul_pos_left hxy
      have hml := log2Scaled_mul_lower (M := M) hx hy
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (J.w p) hml
    · have hz : J.w p = 0 := by omega
      simp [hz]
  -- Upper bound RHS using log2Scaled_mul_upper: L_M(J.w p * J.D) ≤ L_M(J.w p) + L_M(J.D) + 1
  have hhi : sumRangeNat (fun p => J.w p * (log2Scaled M (J.w p * J.D) + 1)) (N₁ * N₂) ≤
             sumRangeNat (fun p => J.w p * log2Scaled M (J.w p)) (N₁ * N₂) +
             J.D * log2Scaled M J.D + 2 * J.D := by
    have h1 : sumRangeNat (fun p => J.w p * (log2Scaled M (J.w p * J.D) + 1)) (N₁ * N₂) ≤
              sumRangeNat (fun p => J.w p * log2Scaled M (J.w p) + J.w p * log2Scaled M J.D + 2 * J.w p) (N₁ * N₂) := by
      apply sumRangeNat_le
      intro p _
      by_cases hw : 0 < J.w p
      · have hmu := log2Scaled_mul_upper (M := M) hw J.hD
        have hstep : log2Scaled M (J.w p * J.D) + 1 ≤ log2Scaled M (J.w p) + log2Scaled M J.D + 2 := by omega
        calc
          J.w p * (log2Scaled M (J.w p * J.D) + 1)
            ≤ J.w p * (log2Scaled M (J.w p) + log2Scaled M J.D + 2) := Nat.mul_le_mul_left _ hstep
          _ = J.w p * log2Scaled M (J.w p) + J.w p * log2Scaled M J.D + 2 * J.w p := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (J.w p) 2]
      · have hz : J.w p = 0 := by omega
        simp [hz]
    rw [sumRangeNat_add, sumRangeNat_add, sumRangeNat_mul_right, sumRangeNat_mul_left, J.hsum] at h1
    exact h1
  -- Collapse marginal sums:
  have hSX : sumRangeNat (fun p => J.w p * log2Scaled M (X.w (p / N₂))) (N₁ * N₂) =
             sumRangeNat (fun i => X.w i * log2Scaled M (X.w i)) N₁ := by
    have hc : sumRangeNat (fun p => J.w p * log2Scaled M (X.w (p / N₂))) (N₁ * N₂) =
              sumRangeNat (fun p => J.w (p / N₂ * N₂ + p % N₂) * log2Scaled M (X.w (p / N₂))) (N₁ * N₂) :=
      sumRangeNat_congr (fun p _ => by
        have hdiv : p / N₂ * N₂ + p % N₂ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
        rw [hdiv])
    rw [hc, sumRangeNat_prod (fun i j => J.w (i * N₂ + j) * log2Scaled M (X.w i)) N₁ N₂]
    apply sumRangeNat_congr
    intro i _
    rw [sumRangeNat_mul_right]
    rfl
  have hSY : sumRangeNat (fun p => J.w p * log2Scaled M (Y.w (p % N₂))) (N₁ * N₂) =
             sumRangeNat (fun j => Y.w j * log2Scaled M (Y.w j)) N₂ := by
    have hc : sumRangeNat (fun p => J.w p * log2Scaled M (Y.w (p % N₂))) (N₁ * N₂) =
              sumRangeNat (fun p => J.w (p / N₂ * N₂ + p % N₂) * log2Scaled M (Y.w (p % N₂))) (N₁ * N₂) :=
      sumRangeNat_congr (fun p _ => by
        have hdiv : p / N₂ * N₂ + p % N₂ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
        rw [hdiv])
    rw [hc, sumRangeNat_prod (fun i j => J.w (i * N₂ + j) * log2Scaled M (Y.w j)) N₁ N₂, sumRangeNat_swap]
    apply sumRangeNat_congr
    intro j _
    rw [sumRangeNat_mul_right]
    rfl
  have hcomb := Nat.le_trans (Nat.le_trans hlo hlog) hhi
  rw [hSX, hSY] at hcomb
  -- Convert Nat sums to Int sums matching condEntNum and entNum
  have hconv : ∀ (f : Nat → Nat) (n : Nat),
      sumRange (fun i => if 0 < f i then (f i : Int) * (log2Scaled M (f i) : Int) else 0) n =
      (sumRangeNat (fun i => f i * log2Scaled M (f i)) n : Int) := by
    intro f n
    rw [← sumRange_ofNat]
    apply sumRange_congr
    intro i _
    by_cases hw : 0 < f i
    · simp only [hw, ↓reduceIte, Int.natCast_mul]
    · have hz : f i = 0 := by omega
      simp [hz]
  unfold condEntNum entNum
  change sumRange (fun j => if 0 < Y.w j then (Y.w j : Int) * (log2Scaled M (Y.w j) : Int) else 0) N₂ -
         sumRange (fun p => if 0 < J.w p then (J.w p : Int) * (log2Scaled M (J.w p) : Int) else 0) (N₁ * N₂) ≤
         (X.D : Int) * (log2Scaled M X.D : Int) -
         sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N₁ +
         2 * (J.D : Int)
  rw [hconv Y.w N₂, hconv J.w (N₁ * N₂), hconv X.w N₁]
  have hXD : X.D = J.D := rfl
  rw [hXD]
  omega

/-- **Strong Subadditivity / Submodularity (`H_M[X, Y, Z] + H_M[Z] ≤ H_M[X, Z] + H_M[Y, Z] + 2/M`):**
    Represented on `(N₁ * N₂) * N₃` where `z ∈ [0, N₃)` is the conditioning variable!
    Exact cleared-denominator form:
    `entNum M J + entNum M (margZ J) ≤ entNum M (margXZ J) + entNum M (margYZ J) + 2 * J.D`!
    Proof: apply `condEntNum_le_entNum_marg1` fiberwise to each `z < N₃` with `(margZ J).w z > 0`
    and sum over `z`! Zero extra error beyond `2 * J.D`!! -/
def margXZ {N₁ N₂ N₃ : Nat} (J : Dist ((N₁ * N₂) * N₃)) : Dist (N₁ * N₃) where
  w := fun p => sumRangeNat (fun y => J.w ((p / N₃ * N₂ + y) * N₃ + p % N₃)) N₂
  D := J.D
  hD := J.hD
  hsum := by
    rw [sumRangeNat_prod (fun x z => sumRangeNat (fun y => J.w ((x * N₂ + y) * N₃ + z)) N₂) N₁ N₃,
        sumRangeNat_swap]
    have hswap : sumRangeNat (fun z => sumRangeNat (fun x => sumRangeNat (fun y => J.w ((x * N₂ + y) * N₃ + z)) N₂) N₁) N₃ =
                 sumRangeNat J.w ((N₁ * N₂) * N₃) := by
      rw [sumRangeNat_swap]
      have h1 : sumRangeNat (fun x => sumRangeNat (fun z => sumRangeNat (fun y => J.w ((x * N₂ + y) * N₃ + z)) N₂) N₃) N₁ =
                sumRangeNat (fun x => sumRangeNat (fun y => sumRangeNat (fun z => J.w ((x * N₂ + y) * N₃ + z)) N₃) N₂) N₁ :=
        sumRangeNat_congr (fun x _ => sumRangeNat_swap _ N₃ N₂)
      rw [h1, ← sumRangeNat_prod (fun x y => sumRangeNat (fun z => J.w ((x * N₂ + y) * N₃ + z)) N₃) N₁ N₂,
          ← sumRangeNat_prod (fun xy z => J.w ((xy / N₂ * N₂ + xy % N₂) * N₃ + z)) (N₁ * N₂) N₃]
      apply sumRangeNat_congr
      intro p _
      have hdiv1 : p / N₃ * N₃ + p % N₃ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₃
      have hdiv2 : (p / N₃) / N₂ * N₂ + (p / N₃) % N₂ = p / N₃ := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (p / N₃) N₂
      rw [hdiv2, hdiv1]
    rw [hswap, J.hsum]

def margYZ {N₁ N₂ N₃ : Nat} (J : Dist ((N₁ * N₂) * N₃)) : Dist (N₂ * N₃) where
  w := fun p => sumRangeNat (fun x => J.w ((x * N₂ + p / N₃) * N₃ + p % N₃)) N₁
  D := J.D
  hD := J.hD
  hsum := by
    rw [sumRangeNat_prod (fun y z => sumRangeNat (fun x => J.w ((x * N₂ + y) * N₃ + z)) N₁) N₂ N₃,
        sumRangeNat_swap]
    have hswap : sumRangeNat (fun z => sumRangeNat (fun y => sumRangeNat (fun x => J.w ((x * N₂ + y) * N₃ + z)) N₁) N₂) N₃ =
                 sumRangeNat J.w ((N₁ * N₂) * N₃) := by
      have h1 : sumRangeNat (fun z => sumRangeNat (fun y => sumRangeNat (fun x => J.w ((x * N₂ + y) * N₃ + z)) N₁) N₂) N₃ =
                sumRangeNat (fun z => sumRangeNat (fun x => sumRangeNat (fun y => J.w ((x * N₂ + y) * N₃ + z)) N₂) N₁) N₃ :=
        sumRangeNat_congr (fun z _ => sumRangeNat_swap _ N₂ N₁)
      rw [h1, sumRangeNat_swap]
      have h2 : sumRangeNat (fun x => sumRangeNat (fun z => sumRangeNat (fun y => J.w ((x * N₂ + y) * N₃ + z)) N₂) N₃) N₁ =
                sumRangeNat (fun x => sumRangeNat (fun y => sumRangeNat (fun z => J.w ((x * N₂ + y) * N₃ + z)) N₃) N₂) N₁ :=
        sumRangeNat_congr (fun x _ => sumRangeNat_swap _ N₃ N₂)
      rw [h2, ← sumRangeNat_prod (fun x y => sumRangeNat (fun z => J.w ((x * N₂ + y) * N₃ + z)) N₃) N₁ N₂,
          ← sumRangeNat_prod (fun xy z => J.w ((xy / N₂ * N₂ + xy % N₂) * N₃ + z)) (N₁ * N₂) N₃]
      apply sumRangeNat_congr
      intro p _
      have hdiv1 : p / N₃ * N₃ + p % N₃ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₃
      have hdiv2 : (p / N₃) / N₂ * N₂ + (p / N₃) % N₂ = p / N₃ := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (p / N₃) N₂
      rw [hdiv2, hdiv1]
    rw [hswap, J.hsum]

theorem submodularity_triple (M : Nat) {N₁ N₂ N₃ : Nat} (J : Dist ((N₁ * N₂) * N₃)) :
    entNum M J + entNum M (Dist.marg2 J) ≤
    entNum M (margXZ J) + entNum M (margYZ J) + 2 * (J.D : Int) := by
  have hmargZ_XZ_lt : ∀ z, z < N₃ → (Dist.marg2 (margXZ J)).w z = (Dist.marg2 J).w z := by
    intro z hz
    have hN₃pos : 0 < N₃ := by omega
    simp only [Dist.marg2, margXZ]
    have h1 : sumRangeNat (fun x => sumRangeNat (fun y => J.w (((x * N₃ + z) / N₃ * N₂ + y) * N₃ + (x * N₃ + z) % N₃)) N₂) N₁ =
              sumRangeNat (fun x => sumRangeNat (fun y => J.w ((x * N₂ + y) * N₃ + z)) N₂) N₁ := by
      apply sumRangeNat_congr; intro x _
      have hd : (x * N₃ + z) / N₃ = x := by
        rw [Nat.mul_comm x N₃, Nat.mul_add_div hN₃pos, Nat.div_eq_of_lt hz, Nat.add_zero]
      have hm : (x * N₃ + z) % N₃ = z := by
        rw [Nat.mul_comm x N₃, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
      rw [hd, hm]
    rw [h1, ← sumRangeNat_prod]
    apply sumRangeNat_congr; intro p _
    have hdiv : p / N₂ * N₂ + p % N₂ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
    rw [hdiv]
  have hmargZ_YZ_lt : ∀ z, z < N₃ → (Dist.marg2 (margYZ J)).w z = (Dist.marg2 J).w z := by
    intro z hz
    have hN₃pos : 0 < N₃ := by omega
    simp only [Dist.marg2, margYZ]
    have h1 : sumRangeNat (fun y => sumRangeNat (fun x => J.w ((x * N₂ + (y * N₃ + z) / N₃) * N₃ + (y * N₃ + z) % N₃)) N₁) N₂ =
              sumRangeNat (fun y => sumRangeNat (fun x => J.w ((x * N₂ + y) * N₃ + z)) N₁) N₂ := by
      apply sumRangeNat_congr; intro y _
      have hd : (y * N₃ + z) / N₃ = y := by
        rw [Nat.mul_comm y N₃, Nat.mul_add_div hN₃pos, Nat.div_eq_of_lt hz, Nat.add_zero]
      have hm : (y * N₃ + z) % N₃ = z := by
        rw [Nat.mul_comm y N₃, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
      rw [hd, hm]
    rw [h1, sumRangeNat_swap, ← sumRangeNat_prod]
    apply sumRangeNat_congr; intro p _
    have hdiv : p / N₂ * N₂ + p % N₂ = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N₂
    rw [hdiv]
  have hentZ_XZ : entNum M (Dist.marg2 (margXZ J)) = entNum M (Dist.marg2 J) := by
    unfold entNum
    have hD : (Dist.marg2 (margXZ J)).D = (Dist.marg2 J).D := rfl
    rw [hD]; congr 1
    exact sumRange_congr (fun z hz => by rw [hmargZ_XZ_lt z hz])
  have hentZ_YZ : entNum M (Dist.marg2 (margYZ J)) = entNum M (Dist.marg2 J) := by
    unfold entNum
    have hD : (Dist.marg2 (margYZ J)).D = (Dist.marg2 J).D := rfl
    rw [hD]; congr 1
    exact sumRange_congr (fun z hz => by rw [hmargZ_YZ_lt z hz])
  -- Chain rules!
  have hcrJ := entNum_chain_rule M J
  have hcrXZ := entNum_chain_rule M (margXZ J)
  have hcrYZ := entNum_chain_rule M (margYZ J)
  rw [hentZ_XZ] at hcrXZ
  rw [hentZ_YZ] at hcrYZ
  -- Fiberwise comparison!
  have hfib : condEntNum M J ≤ condEntNum M (margXZ J) + condEntNum M (margYZ J) + 2 * (J.D : Int) := by
    rw [condEntNum_eq_sum_fibers, condEntNum_eq_sum_fibers, condEntNum_eq_sum_fibers]
    have h2D : 2 * (J.D : Int) = sumRange (fun z => 2 * ((Dist.marg2 J).w z : Int)) N₃ := by
      rw [sumRange_mul_left, sumRange_ofNat, (Dist.marg2 J).hsum]; rfl
    rw [h2D, ← sumRange_add, ← sumRange_add]
    apply sumRange_le
    intro z hz
    have hN₃pos : 0 < N₃ := by omega
    by_cases hpos : 0 < (Dist.marg2 J).w z
    · have hposX : 0 < (Dist.marg2 (margXZ J)).w z := by rw [hmargZ_XZ_lt z hz]; exact hpos
      have hposY : 0 < (Dist.marg2 (margYZ J)).w z := by rw [hmargZ_YZ_lt z hz]; exact hpos
      simp only [hpos, hposX, hposY, ↓reduceDIte]
      let Jz : Dist (N₁ * N₂) := Dist.cond2 J z hpos
      have hstep := condEntNum_le_entNum_marg1 M Jz
      have hcrJz := entNum_chain_rule M Jz
      -- Match Dist.marg1 Jz with Dist.cond2 (margXZ J) z hposX, and Dist.marg2 Jz with Dist.cond2 (margYZ J) z hposY
      have heqX : entNum M (Dist.marg1 Jz) = entNum M (Dist.cond2 (margXZ J) z hposX) := by
        unfold entNum
        have hD : (Dist.marg1 Jz).D = (Dist.cond2 (margXZ J) z hposX).D := by
          simp only [Dist.marg1, Dist.cond2, Jz]; exact (hmargZ_XZ_lt z hz).symm
        rw [hD]; congr 1
        apply sumRange_congr; intro x _
        have hw : (Dist.marg1 Jz).w x = (Dist.cond2 (margXZ J) z hposX).w x := by
          simp only [Dist.marg1, Dist.cond2, margXZ, Jz]
          have hd : (x * N₃ + z) / N₃ = x := by
            rw [Nat.mul_comm x N₃, Nat.mul_add_div hN₃pos, Nat.div_eq_of_lt hz, Nat.add_zero]
          have hm : (x * N₃ + z) % N₃ = z := by
            rw [Nat.mul_comm x N₃, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          rw [hd, hm]
        rw [hw]
      have heqY : entNum M (Dist.marg2 Jz) = entNum M (Dist.cond2 (margYZ J) z hposY) := by
        unfold entNum
        have hD : (Dist.marg2 Jz).D = (Dist.cond2 (margYZ J) z hposY).D := by
          simp only [Dist.marg2, Dist.cond2, Jz]; exact (hmargZ_YZ_lt z hz).symm
        rw [hD]; congr 1
        apply sumRange_congr; intro y _
        have hw : (Dist.marg2 Jz).w y = (Dist.cond2 (margYZ J) z hposY).w y := by
          simp only [Dist.marg2, Dist.cond2, margYZ, Jz]
          have hd : (y * N₃ + z) / N₃ = y := by
            rw [Nat.mul_comm y N₃, Nat.mul_add_div hN₃pos, Nat.div_eq_of_lt hz, Nat.add_zero]
          have hm : (y * N₃ + z) % N₃ = z := by
            rw [Nat.mul_comm y N₃, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          rw [hd, hm]
        rw [hw]
      have hJzD : Jz.D = (Dist.marg2 J).w z := rfl
      have hJzEq : entNum M Jz = entNum M (Dist.cond2 J z hpos) := rfl
      rw [hJzD] at hstep
      omega
    · have hposX : ¬(0 < (Dist.marg2 (margXZ J)).w z) := by rw [hmargZ_XZ_lt z hz]; exact hpos
      have hposY : ¬(0 < (Dist.marg2 (margYZ J)).w z) := by rw [hmargZ_YZ_lt z hz]; exact hpos
      simp only [hpos, hposX, hposY, ↓reduceDIte]
      omega
  omega

/-! ## 5. Zero-Square-Root Exact Rational Pinsker's Inequality (`pinsker_event_klNum`) -/

/-- **Zero-Square-Root 2-Term Rational Pinsker Product Inequality (Pure `Nat`!):**
    For integers `0 ≤ a, b ≤ D` with `0 < D` (`a` = `D * p(E)`, `b` = `D * q(E)`):
    Using our 4-term weighted AM-GM factorization `(u₁, u₂) = ((a+b)/(2a), 2b/(a+b))`
    and `(v₁, v₂) = ((2D-a-b)/(2(D-a)), 2(D-b)/(2D-a-b))`, we prove WITHOUT ANY SQUARE ROOTS:
    `(2 * D^2)^D * b^a * (D - b)^(D - a) ≤ (2 * D^2 - (a - b)^2)^D * a^a * (D - a)^(D - a)`!
    (In rational form: `(b/a)^a ((1-b)/(1-a))^{1-a} ≤ (1 - (a-b)^2 / (2 D^2))^D`!) -/
theorem pinsker_binary_nat_prod {D a b : Nat} (hD : 0 < D) (ha : a ≤ D) (hb : b ≤ D) :
    (2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a)) ≤
    (2 * D * D - (if a ≥ b then a - b else b - a) ^ 2) ^ D * (a ^ a * (D - a) ^ (D - a)) := by
  let diff := if a ≥ b then a - b else b - a
  change (2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a)) ≤
         (2 * D * D - diff ^ 2) ^ D * (a ^ a * (D - a) ^ (D - a))
  have hdiff_le : diff ≤ D := by simp only [diff]; split <;> omega
  have hdiff_sq : diff ^ 2 ≤ D * D := by
    have : diff * diff ≤ D * D := Nat.mul_le_mul hdiff_le hdiff_le
    simpa [Nat.pow_two] using this
  by_cases hab : a = b
  · have hd0 : diff = 0 := by simp only [diff, hab, Nat.le_refl, ↓reduceIte, Nat.sub_self]
    rw [hd0, hab]; simp only [Nat.zero_pow (by omega : 0 < 2), Nat.sub_zero]
    exact Nat.le_refl _
  by_cases ha0 : a = 0
  · have hd : diff = b := by simp only [diff, ha0]; split <;> omega
    rw [hd, ha0]; simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have hb2 : b ^ 2 ≤ 2 * D * b := by
      have : b * b ≤ 2 * D * b := Nat.mul_le_mul_right b (by omega)
      simpa [Nat.pow_two] using this
    have hstep : 2 * D * D * (D - b) = (2 * D * D - 2 * D * b) * D := by
      have hle : 2 * D * b ≤ 2 * D * D := Nat.mul_le_mul_left (2 * D) hb
      have hint : ((2 * D * D * (D - b) : Nat) : Int) = (((2 * D * D - 2 * D * b) * D : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_sub hb, Int.natCast_sub hle]
        rw [Int.mul_sub, Int.sub_mul]
        congr 1 <;> ac_rfl
      exact Int.ofNat.inj hint
    rw [hstep]
    exact Nat.mul_le_mul_right D (Nat.sub_le_sub_left hb2 (2 * D * D))
  by_cases haD : a = D
  · have hd : diff = D - b := by simp only [diff, haD, hb, ↓reduceIte]
    rw [hd, haD]; simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have hdb : (D - b) ^ 2 ≤ 2 * D * (D - b) := by
      have : (D - b) * (D - b) ≤ 2 * D * (D - b) := Nat.mul_le_mul_right (D - b) (by omega)
      simpa [Nat.pow_two] using this
    have hstep : 2 * D * D * b = (2 * D * D - 2 * D * (D - b)) * D := by
      have hle : 2 * D * (D - b) ≤ 2 * D * D := Nat.mul_le_mul_left (2 * D) (by omega)
      have hint : ((2 * D * D * b : Nat) : Int) = (((2 * D * D - 2 * D * (D - b)) * D : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_sub hle, Int.natCast_sub hb]
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
        have e1 : (2 : Int) * (D : Int) * (D : Int) * (b : Int) =
                  (2 : Int) * (D : Int) * (b : Int) * (D : Int) := by ac_rfl
        have e2 : ((2 : Nat) : Int) = 2 := rfl
        rw [e2]
        omega
      exact Int.ofNat.inj hint
    rw [hstep]
    exact Nat.mul_le_mul_right D (Nat.sub_le_sub_left hdb (2 * D * D))
  -- Interior case: 0 < a < D!
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hDa_pos : 0 < D - a := by omega
  have hs1_pos : 0 < a + b := by omega
  have hs2_pos : 0 < 2 * D - a - b := by omega
  -- Apply 4-term weighted ratio AM-GM with total weight 2*D:
  --   weight a on u₁ = (a + b) / (2 a)
  --   weight a on u₂ = (2 b) / (a + b)
  --   weight (D - a) on v₁ = (2D - a - b) / (2 (D - a))
  --   weight (D - a) on v₂ = (2 (D - b)) / (2D - a - b)
  -- Notice: (u₁ * u₂)^a * (v₁ * v₂)^(D - a) = (b / a)^a * ((D - b) / (D - a))^(D - a)!!
  -- And the weighted sum S / (2 D) = 1 - diff^2 * D / (2 * D * (a+b) * (2D-a-b)) ≤ 1 - diff^2 / (2 D^2)!!
  let w : Nat → Nat := fun i => match i with | 0 => a | 1 => a | 2 => D - a | 3 => D - a | _ => 0
  let num : Nat → Nat := fun i => match i with | 0 => a + b | 1 => 2 * b | 2 => 2 * D - a - b | 3 => 2 * (D - b) | _ => 1
  let den : Nat → Nat := fun i => match i with | 0 => 2 * a | 1 => a + b | 2 => 2 * (D - a) | 3 => 2 * D - a - b | _ => 1
  let Q : Nat := 4 * a * (D - a) * (a + b) * (2 * D - a - b)
  let q : Nat → Nat := fun i => match i with
    | 0 => 2 * (D - a) * (a + b) * (2 * D - a - b)
    | 1 => 4 * a * (D - a) * (2 * D - a - b)
    | 2 => 2 * a * (a + b) * (2 * D - a - b)
    | 3 => 4 * a * (D - a) * (a + b)
    | _ => 0
  have hbq : ∀ i, i < 4 → den i * q i = Q := by
    intro i hi
    have h4 : (4 : Nat) = 2 * 2 := rfl
    match i with
    | 0 => simp only [den, q, Q]; rw [h4]; ac_rfl
    | 1 => simp only [den, q, Q]; ac_rfl
    | 2 => simp only [den, q, Q]; rw [h4]; ac_rfl
    | 3 => simp only [den, q, Q]; ac_rfl
    | i + 4 => omega
  have ham := nat_weighted_ratio_am_gm w num den q Q 4 hbq
  have hsumw : sumRangeNat w 4 = 2 * D := by
    simp only [sumRangeNat, w]; omega
  rw [hsumw] at ham
  -- Simplify prodRangeNat num^w and den^w:
  have hprod_num : prodRangeNat (fun i => num i ^ w i) 4 =
      (a + b) ^ a * (2 * b) ^ a * (2 * D - a - b) ^ (D - a) * (2 * (D - b)) ^ (D - a) := by
    simp only [prodRangeNat, num, w, Nat.one_mul]
  have hprod_den : prodRangeNat (fun i => den i ^ w i) 4 =
      (2 * a) ^ a * (a + b) ^ a * (2 * (D - a)) ^ (D - a) * (2 * D - a - b) ^ (D - a) := by
    simp only [prodRangeNat, den, w, Nat.one_mul]
  -- Cancel common positive factor C = 2^D * (a + b)^a * (2D - a - b)^(D - a)!
  let C : Nat := 2 ^ D * (a + b) ^ a * (2 * D - a - b) ^ (D - a)
  have hCpos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hs1_pos)) (Nat.pow_pos hs2_pos)
  have h2pow : 2 ^ a * 2 ^ (D - a) = 2 ^ D := by rw [← Nat.pow_add]; congr 1; omega
  have hpn : prodRangeNat (fun i => num i ^ w i) 4 = C * (b ^ a * (D - b) ^ (D - a)) := by
    rw [hprod_num, Nat.mul_pow 2 b a, Nat.mul_pow 2 (D - b) (D - a)]
    calc
      (a + b) ^ a * (2 ^ a * b ^ a) * (2 * D - a - b) ^ (D - a) * (2 ^ (D - a) * (D - b) ^ (D - a))
        = (2 ^ a * 2 ^ (D - a)) * (a + b) ^ a * (2 * D - a - b) ^ (D - a) * (b ^ a * (D - b) ^ (D - a)) := by ac_rfl
      _ = C * (b ^ a * (D - b) ^ (D - a)) := by rw [h2pow]
  have hpd : prodRangeNat (fun i => den i ^ w i) 4 = C * (a ^ a * (D - a) ^ (D - a)) := by
    rw [hprod_den, Nat.mul_pow 2 a a, Nat.mul_pow 2 (D - a) (D - a)]
    calc
      2 ^ a * a ^ a * (a + b) ^ a * (2 ^ (D - a) * (D - a) ^ (D - a)) * (2 * D - a - b) ^ (D - a)
        = (2 ^ a * 2 ^ (D - a)) * (a + b) ^ a * (2 * D - a - b) ^ (D - a) * (a ^ a * (D - a) ^ (D - a)) := by ac_rfl
      _ = C * (a ^ a * (D - a) ^ (D - a)) := by rw [h2pow]
  -- Now bound the weighted arithmetic mean sum:
  -- S := ∑ w_i * num_i * q_i ≤ (2 * D * Q) * (2 D^2 - diff^2) / (2 D^2)!!
  -- Specifically prove: D * S ≤ (2 D^2 - diff^2) * Q? Wait: S has factor 2 D Q!
  -- Let's check exact Int algebra:
  -- w_0 * num_0 * q_0 + w_1 * num_1 * q_1 + w_2 * num_2 * q_2 + w_3 * num_3 * q_3
  -- = 2 a (D - a) (2D - a - b) * ((a + b)^2 + 4 a b) + 2 a (D - a) (a + b) * ((2D - a - b)^2 + 4 (D - a)(D - b))
  -- Notice: (a + b)^2 + 4 a b = 2 (a + b)^2 - (a - b)^2!!
  -- And: (2D - a - b)^2 + 4 (D - a)(D - b) = 2 (2D - a - b)^2 - (a - b)^2!!
  -- Sum = 2 a (D - a) [ 2 (a+b)(2D-a-b) * (2 D) - diff^2 * (2 D) ]
  --     = 4 D a (D - a) [ 2 (a+b)(2D-a-b) - diff^2 ]
  --     = 2 D * Q - 4 D a (D - a) * diff^2!!
  -- WAIT A SECOND!! CHECK THAT EXACT IDENTITY!!
  --   Q = 4 a (D - a) (a + b) (2 D - a - b)
  --   2 D * Q = 8 D a (D - a) (a + b) (2 D - a - b)
  --   S = 2 D * Q - 4 D a (D - a) * diff^2!!
  --   And since (a + b) * (2 D - a - b) ≤ D^2 (because (a+b) + (2D-a-b) = 2D!),
  --   Q ≤ 4 a (D - a) * D^2, so:
  --   2 * D^2 * S = 4 D^3 Q - 8 D^3 a (D - a) diff^2
  --               ≤ 4 D^3 Q - 2 D Q diff^2  (since 4 a(D-a) D^2 ≥ Q!)
  --               = 2 D Q (2 D^2 - diff^2)!!
  --   Divide by 2 D: D * S ≤ Q * (2 D^2 - diff^2)!!
  --   WAIT: THAT MEANS S / (2 D Q) ≤ (2 D^2 - diff^2) / (2 D^2) = 1 - diff^2 / (2 D^2)!!
  have hS_bound : D * sumRangeNat (fun i => w i * (num i * q i)) 4 ≤
                  Q * (2 * D * D - diff ^ 2) := by
    have hpow2I : ∀ x : Int, x ^ 2 = x * x := fun x => by
      change x ^ (1 + 1) = x * x; rw [Int.pow_succ, Int.pow_one]
    have hdiff_int : (diff : Int) ^ 2 = ((a : Int) - (b : Int)) ^ 2 := by
      simp only [diff]
      by_cases hge : a ≥ b
      · simp only [hge, ↓reduceIte, Int.natCast_sub hge]
      · simp only [hge, ↓reduceIte, Int.natCast_sub (show a ≤ b by omega)]
        rw [hpow2I, hpow2I]
        have e1 : (b : Int) - (a : Int) = -((a : Int) - (b : Int)) := by omega
        rw [e1, Int.neg_mul_neg]
    -- Prove exact identity: S + 4 * D * a * (D - a) * diff^2 = 2 * D * Q
    have hS_eq : sumRangeNat (fun i => w i * (num i * q i)) 4 + 4 * D * a * (D - a) * diff ^ 2 =
                 2 * D * Q := by
      -- Check in Int (pure polynomial identity!)
      have hint : ((sumRangeNat (fun i => w i * (num i * q i)) 4 + 4 * D * a * (D - a) * diff ^ 2 : Nat) : Int) =
                  ((2 * D * Q : Nat) : Int) := by
        simp only [sumRangeNat, w, num, q, Q, Nat.zero_add]
        have h2Dab : a + b ≤ 2 * D := by omega
        have h2Da : a ≤ 2 * D := by omega
        have hsub1 : ((2 * D - a - b : Nat) : Int) = 2 * (D : Int) - (a : Int) - (b : Int) := by
          rw [Int.natCast_sub (by omega), Int.natCast_sub h2Da, Int.natCast_mul]
          rfl
        have hsub2 : ((D - a : Nat) : Int) = (D : Int) - (a : Int) := Int.natCast_sub ha
        have hsub3 : ((D - b : Nat) : Int) = (D : Int) - (b : Int) := Int.natCast_sub hb
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, hsub1, hsub2, hsub3, hdiff_int]
        let A : Int := (a : Int)
        let B : Int := (b : Int)
        let N : Int := (D : Int)
        let S1 : Int := A + B
        let S2 : Int := 2 * N - A - B
        have h1 : A * (S1 * (2 * (N - A) * S1 * S2)) + A * (2 * B * (4 * A * (N - A) * S2)) =
                  2 * A * (N - A) * S2 * (S1 * S1 + 4 * A * B) := by
          have t1 : A * (S1 * (2 * (N - A) * S1 * S2)) = 2 * A * (N - A) * S2 * (S1 * S1) := by ac_rfl
          have t2 : A * (2 * B * (4 * A * (N - A) * S2)) = 2 * A * (N - A) * S2 * (4 * A * B) := by ac_rfl
          rw [t1, t2, ← Int.mul_add]
        have h2 : (N - A) * (S2 * (2 * A * S1 * S2)) + (N - A) * (2 * (N - B) * (4 * A * (N - A) * S1)) =
                  2 * A * (N - A) * S1 * (S2 * S2 + 4 * (N - A) * (N - B)) := by
          have t1 : (N - A) * (S2 * (2 * A * S1 * S2)) = 2 * A * (N - A) * S1 * (S2 * S2) := by ac_rfl
          have t2 : (N - A) * (2 * (N - B) * (4 * A * (N - A) * S1)) =
                    2 * A * (N - A) * S1 * (4 * (N - A) * (N - B)) := by ac_rfl
          rw [t1, t2, ← Int.mul_add]
        have hsq1 : S1 * S1 + 4 * A * B = 2 * S1 * S1 - (A - B) ^ 2 := by
          have hexp : S1 * S1 - (A - B) ^ 2 = 4 * A * B := by
            have h1' : S1 * S1 = A * A + 2 * (A * B) + B * B := by
              simp only [S1, Int.add_mul, Int.mul_add]
              have c1 : B * A = A * B := Int.mul_comm _ _
              omega
            have h2' : (A - B) ^ 2 = A * A - 2 * (A * B) + B * B := by
              rw [hpow2I]; simp only [Int.sub_mul, Int.mul_sub]
              have c1 : B * A = A * B := Int.mul_comm _ _
              omega
            have h4' : 4 * A * B = 4 * (A * B) := Int.mul_assoc _ _ _
            omega
          have h2s : 2 * S1 * S1 = 2 * (S1 * S1) := Int.mul_assoc _ _ _
          omega
        have hsq2 : S2 * S2 + 4 * (N - A) * (N - B) = 2 * S2 * S2 - (A - B) ^ 2 := by
          have hexp : S2 * S2 - (A - B) ^ 2 = 4 * (N - A) * (N - B) := by
            have h4I : (4 : Int) = 2 * 2 := rfl
            have h1' : S2 * S2 = 4 * (N * N) - 4 * (N * A) - 4 * (N * B) + A * A + 2 * (A * B) + B * B := by
              simp only [S2, Int.sub_mul, Int.mul_sub]
              have c1 : B * A = A * B := Int.mul_comm _ _
              have c2 : A * N = N * A := Int.mul_comm _ _
              have c3 : B * N = N * B := Int.mul_comm _ _
              have e1 : 2 * N * (2 * N) = 4 * (N * N) := by rw [h4I]; ac_rfl
              have e2 : 2 * N * A = 2 * (N * A) := by ac_rfl
              have e3 : 2 * N * B = 2 * (N * B) := by ac_rfl
              have e4 : A * (2 * N) = 2 * (N * A) := by ac_rfl
              have e5 : B * (2 * N) = 2 * (N * B) := by ac_rfl
              omega
            have h2' : (A - B) ^ 2 = A * A - 2 * (A * B) + B * B := by
              rw [hpow2I]; simp only [Int.sub_mul, Int.mul_sub]
              have c1 : B * A = A * B := Int.mul_comm _ _
              omega
            have h3' : 4 * (N - A) * (N - B) = 4 * (N * N) - 4 * (N * B) - 4 * (N * A) + 4 * (A * B) := by
              rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
              have f1 : 4 * N * N = 4 * (N * N) := by ac_rfl
              have f2 : 4 * N * B = 4 * (N * B) := by ac_rfl
              have f3 : 4 * A * N = 4 * (N * A) := by ac_rfl
              have f4 : 4 * A * B = 4 * (A * B) := by ac_rfl
              omega
            omega
          have h2s : 2 * S2 * S2 = 2 * (S2 * S2) := Int.mul_assoc _ _ _
          omega
        have hS12 : S1 + S2 = 2 * N := by simp only [S1, S2]; omega
        have hsum12 : 2 * A * (N - A) * S2 * (2 * S1 * S1 - (A - B) ^ 2) +
                      2 * A * (N - A) * S1 * (2 * S2 * S2 - (A - B) ^ 2) +
                      4 * N * A * (N - A) * (A - B) ^ 2 =
                      2 * N * (4 * A * (N - A) * S1 * S2) := by
          have h4I : (4 : Int) = 2 * 2 := rfl
          have p1 : 2 * A * (N - A) * S2 * (2 * S1 * S1 - (A - B) ^ 2) =
                    4 * A * (N - A) * S1 * S2 * S1 - 2 * A * (N - A) * S2 * (A - B) ^ 2 := by
            rw [Int.mul_sub]
            have t : 2 * A * (N - A) * S2 * (2 * S1 * S1) = 4 * A * (N - A) * S1 * S2 * S1 := by
              rw [h4I]; ac_rfl
            rw [t]
          have p2 : 2 * A * (N - A) * S1 * (2 * S2 * S2 - (A - B) ^ 2) =
                    4 * A * (N - A) * S1 * S2 * S2 - 2 * A * (N - A) * S1 * (A - B) ^ 2 := by
            rw [Int.mul_sub]
            have t : 2 * A * (N - A) * S1 * (2 * S2 * S2) = 4 * A * (N - A) * S1 * S2 * S2 := by
              rw [h4I]; ac_rfl
            rw [t]
          have p3 : 4 * A * (N - A) * S1 * S2 * S1 + 4 * A * (N - A) * S1 * S2 * S2 =
                    4 * A * (N - A) * S1 * S2 * (S1 + S2) := (Int.mul_add _ _ _).symm
          have p4 : 2 * A * (N - A) * S2 * (A - B) ^ 2 + 2 * A * (N - A) * S1 * (A - B) ^ 2 =
                    2 * A * (N - A) * (S1 + S2) * (A - B) ^ 2 := by
            have eL : 2 * A * (N - A) * S2 * (A - B) ^ 2 = 2 * A * (N - A) * (A - B) ^ 2 * S2 := by ac_rfl
            have eR : 2 * A * (N - A) * S1 * (A - B) ^ 2 = 2 * A * (N - A) * (A - B) ^ 2 * S1 := by ac_rfl
            rw [eL, eR, ← Int.mul_add, Int.add_comm S2 S1]
            ac_rfl
          rw [p1, p2]
          have p5 : 4 * A * (N - A) * S1 * S2 * (2 * N) = 2 * N * (4 * A * (N - A) * S1 * S2) := by ac_rfl
          have p6 : 2 * A * (N - A) * (2 * N) * (A - B) ^ 2 = 4 * N * A * (N - A) * (A - B) ^ 2 := by
            rw [h4I]; ac_rfl
          rw [hS12] at p3 p4
          omega
        change A * (S1 * (2 * (N - A) * S1 * S2)) + A * (2 * B * (4 * A * (N - A) * S2)) +
            (N - A) * (S2 * (2 * A * S1 * S2)) + (N - A) * (2 * (N - B) * (4 * A * (N - A) * S1)) +
            4 * N * A * (N - A) * (A - B) ^ 2 =
            2 * N * (4 * A * (N - A) * S1 * S2)
        have hLHS_group :
            A * (S1 * (2 * (N - A) * S1 * S2)) + A * (2 * B * (4 * A * (N - A) * S2)) +
            (N - A) * (S2 * (2 * A * S1 * S2)) + (N - A) * (2 * (N - B) * (4 * A * (N - A) * S1)) +
            4 * N * A * (N - A) * (A - B) ^ 2 =
            (A * (S1 * (2 * (N - A) * S1 * S2)) + A * (2 * B * (4 * A * (N - A) * S2))) +
            ((N - A) * (S2 * (2 * A * S1 * S2)) + (N - A) * (2 * (N - B) * (4 * A * (N - A) * S1))) +
            4 * N * A * (N - A) * (A - B) ^ 2 := by omega
        rw [hLHS_group, h1, h2, hsq1, hsq2, hsum12]
      exact Int.ofNat.inj hint
    have hprod_le_D2 : (a + b) * (2 * D - a - b) ≤ D * D := by
      have hint : (((a + b) * (2 * D - a - b) : Nat) : Int) ≤ ((D * D : Nat) : Int) := by
        have hsub : ((2 * D - a - b : Nat) : Int) = 2 * (D : Int) - ((a : Int) + (b : Int)) := by
          rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega), Int.natCast_mul]; omega
        rw [Int.natCast_mul, Int.natCast_add, hsub, Int.natCast_mul]
        let X : Int := (a : Int) + (b : Int)
        have hsq : 0 ≤ (X - (D : Int)) * (X - (D : Int)) := by
          by_cases hge : 0 ≤ X - (D : Int)
          · exact Int.mul_nonneg hge hge
          · have hneg : 0 ≤ -(X - (D : Int)) := by omega
            have heq : (X - (D : Int)) * (X - (D : Int)) = (-(X - (D : Int))) * (-(X - (D : Int))) :=
              (Int.neg_mul_neg _ _).symm
            rw [heq]; exact Int.mul_nonneg hneg hneg
        have hexp : (X - (D : Int)) * (X - (D : Int)) = (D : Int) * (D : Int) - X * (2 * (D : Int) - X) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
          have c1 : (D : Int) * X = X * (D : Int) := Int.mul_comm _ _
          have c2 : X * (2 * (D : Int)) = 2 * (X * (D : Int)) := by ac_rfl
          omega
        change X * (2 * (D : Int) - X) ≤ (D : Int) * (D : Int)
        omega
      exact Int.ofNat_le.mp hint
    have hQ_le : Q ≤ 4 * a * (D - a) * (D * D) := by
      calc
        Q = 4 * a * (D - a) * ((a + b) * (2 * D - a - b)) := by simp only [Q]; ac_rfl
        _ ≤ 4 * a * (D - a) * (D * D) := Nat.mul_le_mul_left _ hprod_le_D2
    -- From hS_eq: D * S + 4 * D^2 * a * (D - a) * diff^2 = 2 * D^2 * Q
    -- And Q * diff^2 ≤ 4 * a * (D - a) * D^2 * diff^2, so D * S + Q * diff^2 ≤ 2 * D^2 * Q!
    have hDS : D * sumRangeNat (fun i => w i * (num i * q i)) 4 + Q * diff ^ 2 ≤ Q * (2 * D * D) := by
      have h1 : D * (sumRangeNat (fun i => w i * (num i * q i)) 4 + 4 * D * a * (D - a) * diff ^ 2) =
                D * (2 * D * Q) := congrArg (D * ·) hS_eq
      rw [Nat.mul_add] at h1
      have h2 : Q * diff ^ 2 ≤ D * (4 * D * a * (D - a) * diff ^ 2) := by
        have eq1 : D * (4 * D * a * (D - a) * diff ^ 2) = (4 * a * (D - a) * (D * D)) * diff ^ 2 := by ac_rfl
        rw [eq1]; exact Nat.mul_le_mul_right _ hQ_le
      have eq2 : D * (2 * D * Q) = Q * (2 * D * D) := by ac_rfl
      omega
    have hsubQ : Q * (2 * D * D - diff ^ 2) = Q * (2 * D * D) - Q * diff ^ 2 := Nat.mul_sub _ _ _
    omega
  -- Now finish from ham and hS_bound!
  -- Multiply ham by D^(2D):
  -- (2D)^(2D) * Q^(2D) * D^(2D) * (C * b^a (D-b)^(D-a)) ≤ (D * S)^(2D) * (C * a^a (D-a)^(D-a))
  -- ≤ Q^(2D) * (2 D^2 - diff^2)^(2D) * C * a^a (D-a)^(D-a)
  -- Cancel positive Q^(2D) * C!
  -- Get: (2 D^2)^(2D) * b^a (D-b)^(D-a) ≤ (2 D^2 - diff^2)^(2D) * a^a (D-a)^(D-a)!
  -- And since (2 D^2 - diff^2) ≤ 2 D^2, we have (2 D^2 - diff^2)^D ≤ (2 D^2)^D, so
  -- (2 D^2)^D * (2 D^2)^D * LHS ≤ (2 D^2)^D * (2 D^2 - diff^2)^D * RHS => cancel (2 D^2)^D!!
  have hQpos : 0 < Q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha_pos) hDa_pos) hs1_pos) hs2_pos
  have hpow2D : (D * sumRangeNat (fun i => w i * (num i * q i)) 4) ^ (2 * D) ≤
                (Q * (2 * D * D - diff ^ 2)) ^ (2 * D) :=
    Nat.pow_le_pow_left hS_bound (2 * D)
  rw [Nat.mul_pow, Nat.mul_pow] at hpow2D
  have ham' := Nat.mul_le_mul_left (D ^ (2 * D)) ham
  rw [hpn, hpd] at ham'
  have hchain : (D ^ (2 * D) * (2 * D) ^ (2 * D)) * (Q ^ (2 * D) * C) * (b ^ a * (D - b) ^ (D - a)) ≤
                (2 * D * D - diff ^ 2) ^ (2 * D) * (Q ^ (2 * D) * C) * (a ^ a * (D - a) ^ (D - a)) := by
    calc
      (D ^ (2 * D) * (2 * D) ^ (2 * D)) * (Q ^ (2 * D) * C) * (b ^ a * (D - b) ^ (D - a))
        = D ^ (2 * D) * ((2 * D) ^ (2 * D) * Q ^ (2 * D) * (C * (b ^ a * (D - b) ^ (D - a)))) := by ac_rfl
      _ ≤ D ^ (2 * D) * ((sumRangeNat (fun i => w i * (num i * q i)) 4) ^ (2 * D) * (C * (a ^ a * (D - a) ^ (D - a)))) := ham'
      _ = (D ^ (2 * D) * (sumRangeNat (fun i => w i * (num i * q i)) 4) ^ (2 * D)) * (C * (a ^ a * (D - a) ^ (D - a))) := by ac_rfl
      _ ≤ (Q ^ (2 * D) * (2 * D * D - diff ^ 2) ^ (2 * D)) * (C * (a ^ a * (D - a) ^ (D - a))) :=
          Nat.mul_le_mul_right _ hpow2D
      _ = (2 * D * D - diff ^ 2) ^ (2 * D) * (Q ^ (2 * D) * C) * (a ^ a * (D - a) ^ (D - a)) := by ac_rfl
  have hQCpos : 0 < Q ^ (2 * D) * C := Nat.mul_pos (Nat.pow_pos hQpos) hCpos
  have hcancel1 : (2 * D * D) ^ (2 * D) * (b ^ a * (D - b) ^ (D - a)) ≤
                  (2 * D * D - diff ^ 2) ^ (2 * D) * (a ^ a * (D - a) ^ (D - a)) := by
    have hDD : D ^ (2 * D) * (2 * D) ^ (2 * D) = (2 * D * D) ^ (2 * D) := by
      rw [← Nat.mul_pow]; congr 1; ac_rfl
    rw [hDD] at hchain
    have hreord : (Q ^ (2 * D) * C) * ((2 * D * D) ^ (2 * D) * (b ^ a * (D - b) ^ (D - a))) ≤
                  (Q ^ (2 * D) * C) * ((2 * D * D - diff ^ 2) ^ (2 * D) * (a ^ a * (D - a) ^ (D - a))) := by
      calc
        (Q ^ (2 * D) * C) * ((2 * D * D) ^ (2 * D) * (b ^ a * (D - b) ^ (D - a)))
          = (2 * D * D) ^ (2 * D) * (Q ^ (2 * D) * C) * (b ^ a * (D - b) ^ (D - a)) := by ac_rfl
        _ ≤ (2 * D * D - diff ^ 2) ^ (2 * D) * (Q ^ (2 * D) * C) * (a ^ a * (D - a) ^ (D - a)) := hchain
        _ = (Q ^ (2 * D) * C) * ((2 * D * D - diff ^ 2) ^ (2 * D) * (a ^ a * (D - a) ^ (D - a))) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hreord hQCpos
  -- Drop exponent 2*D → D using (2D² - diff²) ≤ 2D²!
  have h2D_split : ∀ x, x ^ (2 * D) = x ^ D * x ^ D := fun x => by
    have : 2 * D = D + D := by omega
    rw [this, Nat.pow_add]
  rw [h2D_split, h2D_split] at hcancel1
  have hweak : (2 * D * D - diff ^ 2) ^ D ≤ (2 * D * D) ^ D :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) D
  have h2D2pos : 0 < (2 * D * D) ^ D := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) hD) hD)
  have hfinal : (2 * D * D) ^ D * ((2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a))) ≤
                (2 * D * D) ^ D * ((2 * D * D - diff ^ 2) ^ D * (a ^ a * (D - a) ^ (D - a))) := by
    calc
      (2 * D * D) ^ D * ((2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a)))
        = (2 * D * D) ^ D * (2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a)) := by ac_rfl
      _ ≤ (2 * D * D - diff ^ 2) ^ D * (2 * D * D - diff ^ 2) ^ D * (a ^ a * (D - a) ^ (D - a)) := hcancel1
      _ ≤ (2 * D * D) ^ D * (2 * D * D - diff ^ 2) ^ D * (a ^ a * (D - a) ^ (D - a)) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_right _ hweak
      _ = (2 * D * D) ^ D * ((2 * D * D - diff ^ 2) ^ D * (a ^ a * (D - a) ^ (D - a))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hfinal h2D2pos

end PFRFrontier



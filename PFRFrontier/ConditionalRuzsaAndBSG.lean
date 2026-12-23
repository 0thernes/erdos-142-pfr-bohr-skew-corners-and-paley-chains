/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.SubgroupAndCovering

/-!
# Conditional Ruzsa Distance, 4-Variable Marton Fibring & Entropic BSG (`PFRFrontier/ConditionalRuzsaAndBSG.lean`)

Pure-`Nat`/pure-`Int`, zero-Mathlib, zero-`Real` core machinery for GGMT PFR over `𝔽₂ⁿ`:
1. `condConvF2`, `condRuzsaNum`, exact zero-error fiber-sum identity `condRuzsaNum_eq_sum_fibers`,
   and conditioning upper bound `condRuzsaNum_le`.
2. `condConvSingle`, `condRuzsaSingle`, exact zero-error fiber-sum identity `condRuzsaSingle_eq_sum_fibers`,
   and conditioning upper bound `condRuzsaSingle_le`.
3. **Exact 4-Variable Marton Fibring Identity (`fibring_identity_f2`):**
   `d_M[A₁; B₁] + d_M[A₂; B₂] = d_M[A₁ ⊕ A₂; B₁ ⊕ B₂] + d_M[A₁ | A₁ ⊕ A₂; B₁ | B₁ ⊕ B₂] + I_M(A₁ ⊕ B₁ : A₁ ⊕ A₂ | S) ± O(1/M)`.
4. **Full Fiber-Averaged Entropic Balog–Szemerédi–Gowers (`entropic_bsg_f2`):**
   For ANY joint distribution `J : Dist (2^n * 2^n)` of `(U, V)` with sum `Z := U ⊕ V`,
   `∑_{z : W_z > 0} prodExcept W' z * ruzsaNum(U|_z, V|_z) ≤ QW * (6 I_M(U : V) + 4 H_M[Z] - 2 H_M[U] - 2 H_M[V] + 40 J.D)`!
-/

namespace PFRFrontier

open QRat

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-! ## 1. Conditional Convolution & Exact Fiber-Averaged Ruzsa Distance -/

/-- Fiberwise XOR convolution of two independent pairs `(X, Z) ~ J : Dist (2^n * NZ)` and
    `(Y, W) ~ K : Dist (2^n * NW)`, producing `(X ⊕ Y, (Z, W)) : Dist (2^n * (NZ * NW))`. -/
def condConvF2 (n : Nat) {NZ NW : Nat} (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW)) :
    Dist (2 ^ n * (NZ * NW)) where
  w := fun p =>
    let u := p / (NZ * NW)
    let zw := p % (NZ * NW)
    let z := zw / NW
    let w := zw % NW
    sumRangeNat (fun x => J.w (x * NZ + z) * K.w ((x ^^^ u) * NW + w)) (2 ^ n)
  D := J.D * K.D
  hD := Nat.mul_pos J.hD K.hD
  hsum := by
    let N := 2 ^ n
    rw [sumRangeNat_prod (fun u zw => sumRangeNat (fun x => J.w (x * NZ + zw / NW) * K.w ((x ^^^ u) * NW + zw % NW)) N) N (NZ * NW)]
    rw [sumRangeNat_swap]
    have hinner : ∀ zw, zw < NZ * NW →
        sumRangeNat (fun u => sumRangeNat (fun x => J.w (x * NZ + zw / NW) * K.w ((x ^^^ u) * NW + zw % NW)) N) N =
        (Dist.marg2 J).w (zw / NW) * (Dist.marg2 K).w (zw % NW) := by
      intro zw _
      rw [sumRangeNat_swap]
      have hx : ∀ x, x < N →
          sumRangeNat (fun u => J.w (x * NZ + zw / NW) * K.w ((x ^^^ u) * NW + zw % NW)) N =
          J.w (x * NZ + zw / NW) * (Dist.marg2 K).w (zw % NW) := by
        intro x hx
        rw [sumRangeNat_mul_left]
        congr 1
        have hsh := sumRangeNat_xor_shift hx (fun y => K.w (y * NW + zw % NW))
        have hcm : sumRangeNat (fun u => K.w ((x ^^^ u) * NW + zw % NW)) N =
                   sumRangeNat (fun u => K.w ((u ^^^ x) * NW + zw % NW)) N :=
          sumRangeNat_congr (fun u _ => by rw [Nat.xor_comm])
        rw [hcm, hsh]; rfl
      rw [sumRangeNat_congr hx, sumRangeNat_mul_right]; rfl
    rw [sumRangeNat_congr hinner]
    rw [sumRangeNat_prod (fun z w => (Dist.marg2 J).w z * (Dist.marg2 K).w w) NZ NW]
    have h1 : sumRangeNat (fun z => sumRangeNat (fun w => (Dist.marg2 J).w z * (Dist.marg2 K).w w) NW) NZ =
              sumRangeNat (fun z => (Dist.marg2 J).w z * K.D) NZ := by
      apply sumRangeNat_congr; intro z _
      rw [sumRangeNat_mul_left, (Dist.marg2 K).hsum]; rfl
    rw [h1, sumRangeNat_mul_right, (Dist.marg2 J).hsum]; rfl

theorem condConvF2_marg2_w (n : Nat) {NZ NW : Nat} (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW))
    {zw : Nat} (hzw : zw < NZ * NW) :
    (Dist.marg2 (condConvF2 n J K)).w zw = (Dist.marg2 J).w (zw / NW) * (Dist.marg2 K).w (zw % NW) := by
  let N := 2 ^ n
  have hNZNW : 0 < NZ * NW := Nat.lt_of_le_of_lt (Nat.zero_le _) hzw
  simp only [Dist.marg2, condConvF2]
  have hclean : ∀ u, u < N →
      (u * (NZ * NW) + zw) / (NZ * NW) = u ∧ (u * (NZ * NW) + zw) % (NZ * NW) = zw := by
    intro u _
    exact ⟨by rw [Nat.mul_comm u _, Nat.mul_add_div hNZNW, Nat.div_eq_of_lt hzw, Nat.add_zero],
           by rw [Nat.mul_comm u _, Nat.mul_add_mod, Nat.mod_eq_of_lt hzw]⟩
  have hc : sumRangeNat (fun u => sumRangeNat (fun x =>
      J.w (x * NZ + (u * (NZ * NW) + zw) % (NZ * NW) / NW) *
      K.w ((x ^^^ (u * (NZ * NW) + zw) / (NZ * NW)) * NW + (u * (NZ * NW) + zw) % (NZ * NW) % NW)) N) N =
      sumRangeNat (fun u => sumRangeNat (fun x =>
      J.w (x * NZ + zw / NW) * K.w ((x ^^^ u) * NW + zw % NW)) N) N :=
    sumRangeNat_congr (fun u hu => by rw [(hclean u hu).1, (hclean u hu).2])
  rw [hc, sumRangeNat_swap]
  have hx : ∀ x, x < N →
      sumRangeNat (fun u => J.w (x * NZ + zw / NW) * K.w ((x ^^^ u) * NW + zw % NW)) N =
      J.w (x * NZ + zw / NW) * (Dist.marg2 K).w (zw % NW) := by
    intro x hx
    rw [sumRangeNat_mul_left]; congr 1
    have hsh := sumRangeNat_xor_shift hx (fun y => K.w (y * NW + zw % NW))
    have hcm : sumRangeNat (fun u => K.w ((x ^^^ u) * NW + zw % NW)) N =
               sumRangeNat (fun u => K.w ((u ^^^ x) * NW + zw % NW)) N :=
      sumRangeNat_congr (fun u _ => by rw [Nat.xor_comm])
    rw [hcm, hsh]; rfl
  rw [sumRangeNat_congr hx, sumRangeNat_mul_right]; rfl

theorem condConvF2_marg1_w (n : Nat) {NZ NW : Nat} (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW))
    {u : Nat} (_hu : u < 2 ^ n) :
    (Dist.marg1 (condConvF2 n J K)).w u = (Dist.convF2 n (Dist.marg1 J) (Dist.marg1 K)).w u := by
  let N := 2 ^ n
  by_cases h0 : NZ * NW = 0
  · -- Impossible since J.D > 0 and K.D > 0!
    have hNZ0 : NZ = 0 ∨ NW = 0 := Nat.mul_eq_zero.mp h0
    rcases hNZ0 with hZ | hW
    · subst hZ; have := J.hsum; simp [sumRangeNat] at this; have := J.hD; omega
    · subst hW; have := K.hsum; simp [sumRangeNat] at this; have := K.hD; omega
  · have hNZNW : 0 < NZ * NW := Nat.pos_of_ne_zero h0
    simp only [Dist.marg1, condConvF2, Dist.convF2]
    have hc : sumRangeNat (fun zw => sumRangeNat (fun x =>
        J.w (x * NZ + (u * (NZ * NW) + zw) % (NZ * NW) / NW) *
        K.w ((x ^^^ (u * (NZ * NW) + zw) / (NZ * NW)) * NW + (u * (NZ * NW) + zw) % (NZ * NW) % NW)) N) (NZ * NW) =
        sumRangeNat (fun zw => sumRangeNat (fun x =>
        J.w (x * NZ + zw / NW) * K.w ((x ^^^ u) * NW + zw % NW)) N) (NZ * NW) :=
      sumRangeNat_congr (fun zw hzw => by
        have hd : (u * (NZ * NW) + zw) / (NZ * NW) = u := by
          rw [Nat.mul_comm u _, Nat.mul_add_div hNZNW, Nat.div_eq_of_lt hzw, Nat.add_zero]
        have hm : (u * (NZ * NW) + zw) % (NZ * NW) = zw := by
          rw [Nat.mul_comm u _, Nat.mul_add_mod, Nat.mod_eq_of_lt hzw]
        rw [hd, hm])
    rw [hc, sumRangeNat_swap]
    apply sumRangeNat_congr; intro x _
    rw [sumRangeNat_prod (fun z w => J.w (x * NZ + z) * K.w ((x ^^^ u) * NW + w)) NZ NW]
    have h1 : sumRangeNat (fun z => sumRangeNat (fun w => J.w (x * NZ + z) * K.w ((x ^^^ u) * NW + w)) NW) NZ =
              sumRangeNat (fun z => J.w (x * NZ + z) * sumRangeNat (fun w => K.w ((x ^^^ u) * NW + w)) NW) NZ :=
      sumRangeNat_congr (fun z _ => sumRangeNat_mul_left _ _ _)
    rw [h1, sumRangeNat_mul_right]

/-- Exact cleared-denominator conditional Ruzsa distance numerator for independent `(X, Z) ~ J`, `(Y, W) ~ K`:
    `condRuzsaNum M n J K := 2 * condEntNum M (condConvF2 n J K) - K.D * condEntNum M J - J.D * condEntNum M K`. -/
def condRuzsaNum (M n : Nat) {NZ NW : Nat} (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW)) : Int :=
  2 * condEntNum M (condConvF2 n J K) - (K.D : Int) * condEntNum M J - (J.D : Int) * condEntNum M K

/-- **Exact Zero-Error Fiber-Sum Identity for `condRuzsaNum`!** -/
theorem condRuzsaNum_eq_sum_fibers (M n : Nat) {NZ NW : Nat}
    (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW)) :
    condRuzsaNum M n J K =
    sumRange (fun z => sumRange (fun w =>
      if hz : 0 < (Dist.marg2 J).w z then
        if hw : 0 < (Dist.marg2 K).w w then
          ruzsaNum M n (Dist.cond2 J z hz) (Dist.cond2 K w hw)
        else 0
      else 0) NW) NZ := by
  have hNZpos : 0 < NZ := by
    by_cases h0 : NZ = 0
    · subst h0; have := J.hsum; simp [sumRangeNat] at this; have := J.hD; omega
    · exact Nat.pos_of_ne_zero h0
  have hNWpos : 0 < NW := by
    by_cases h0 : NW = 0
    · subst h0; have := K.hsum; simp [sumRangeNat] at this; have := K.hD; omega
    · exact Nat.pos_of_ne_zero h0
  have hNZNW : 0 < NZ * NW := Nat.mul_pos hNZpos hNWpos
  -- Step 1: Expand `condEntNum M (condConvF2 n J K)` as double sum of `entNum M (convF2 (cond2 J z) (cond2 K w))`!
  have hconv_fib : condEntNum M (condConvF2 n J K) =
      sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            entNum M (Dist.convF2 n (Dist.cond2 J z hz) (Dist.cond2 K w hw))
          else 0
        else 0) NW) NZ := by
    rw [condEntNum_eq_sum_fibers M (condConvF2 n J K)]
    have hprod := sumRange_prod (fun z w =>
      if h : 0 < (Dist.marg2 (condConvF2 n J K)).w (z * NW + w)
      then entNum M (Dist.cond2 (condConvF2 n J K) (z * NW + w) h) else 0) NZ NW
    have hcongr_p : sumRange (fun zw =>
        if h : 0 < (Dist.marg2 (condConvF2 n J K)).w zw
        then entNum M (Dist.cond2 (condConvF2 n J K) zw h) else 0) (NZ * NW) =
        sumRange (fun zw =>
        if h : 0 < (Dist.marg2 (condConvF2 n J K)).w (zw / NW * NW + zw % NW)
        then entNum M (Dist.cond2 (condConvF2 n J K) (zw / NW * NW + zw % NW) h) else 0) (NZ * NW) :=
      sumRange_congr (fun zw _ => by
        have hrec : zw / NW * NW + zw % NW = zw := by rw [Nat.mul_comm]; exact Nat.div_add_mod zw NW
        simp only [hrec])
    rw [hcongr_p, hprod]
    apply sumRange_congr; intro z hz_lt
    apply sumRange_congr; intro w hw_lt
    have hzw_lt : z * NW + w < NZ * NW := by
      have hm : (z + 1) * NW ≤ NZ * NW := Nat.mul_le_mul_right NW hz_lt
      rw [Nat.succ_mul] at hm; omega
    have hdiv : (z * NW + w) / NW = z := by
      rw [Nat.mul_comm z NW, Nat.mul_add_div hNWpos, Nat.div_eq_of_lt hw_lt, Nat.add_zero]
    have hmod : (z * NW + w) % NW = w := by
      rw [Nat.mul_comm z NW, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
    have hm2 := condConvF2_marg2_w n J K hzw_lt
    rw [hdiv, hmod] at hm2
    by_cases hz : 0 < (Dist.marg2 J).w z
    · by_cases hw : 0 < (Dist.marg2 K).w w
      · have hpos : 0 < (Dist.marg2 (condConvF2 n J K)).w (z * NW + w) := by rw [hm2]; exact Nat.mul_pos hz hw
        simp only [hz, hw, hpos, ↓reduceDIte]
        apply entNum_congr; intro u _
        simp only [Dist.cond2, condConvF2, Dist.convF2]
        have hd1 : (u * (NZ * NW) + (z * NW + w)) / (NZ * NW) = u := by
          rw [Nat.mul_comm u _, Nat.mul_add_div hNZNW, Nat.div_eq_of_lt hzw_lt, Nat.add_zero]
        have hm1 : (u * (NZ * NW) + (z * NW + w)) % (NZ * NW) = z * NW + w := by
          rw [Nat.mul_comm u _, Nat.mul_add_mod, Nat.mod_eq_of_lt hzw_lt]
        rw [hd1, hm1, hdiv, hmod]
      · have h0 : ¬ 0 < (Dist.marg2 (condConvF2 n J K)).w (z * NW + w) := by
          have : (Dist.marg2 K).w w = 0 := by omega
          rw [hm2, this, Nat.mul_zero]; omega
        simp only [hz, hw, h0, ↓reduceDIte]
    · have h0 : ¬ 0 < (Dist.marg2 (condConvF2 n J K)).w (z * NW + w) := by
        have : (Dist.marg2 J).w z = 0 := by omega
        rw [hm2, this, Nat.zero_mul]; omega
      simp only [hz, h0, ↓reduceDIte]
  -- Step 2: Expand `K.D * condEntNum M J` and `J.D * condEntNum M K` as double sums!
  have hJ_fib : (K.D : Int) * condEntNum M J =
      sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 K).w w : Int) * entNum M (Dist.cond2 J z hz)
          else 0
        else 0) NW) NZ := by
    rw [condEntNum_eq_sum_fibers M J, ← sumRange_mul_left]
    apply sumRange_congr; intro z _
    by_cases hz : 0 < (Dist.marg2 J).w z
    · simp only [hz, ↓reduceDIte]
      have h1 : sumRange (fun w => if hw : 0 < (Dist.marg2 K).w w
          then ((Dist.marg2 K).w w : Int) * entNum M (Dist.cond2 J z hz) else 0) NW =
          sumRange (fun w => ((Dist.marg2 K).w w : Int) * entNum M (Dist.cond2 J z hz)) NW :=
        sumRange_congr (fun w _ => by
          by_cases hw : 0 < (Dist.marg2 K).w w
          · simp only [hw, ↓reduceDIte]
          · have hz0 : (Dist.marg2 K).w w = 0 := by omega
            simp [hz0])
      rw [h1, sumRange_mul_right, sumRange_ofNat, (Dist.marg2 K).hsum]; rfl
    · simp only [hz, ↓reduceDIte, Int.mul_zero, sumRange_zero]
  have hK_fib : (J.D : Int) * condEntNum M K =
      sumRange (fun z => sumRange (fun w =>
        if hz : 0 < (Dist.marg2 J).w z then
          if hw : 0 < (Dist.marg2 K).w w then
            ((Dist.marg2 J).w z : Int) * entNum M (Dist.cond2 K w hw)
          else 0
        else 0) NW) NZ := by
    rw [condEntNum_eq_sum_fibers M K, sumRange_swap, ← sumRange_mul_left]
    apply sumRange_congr; intro w _
    by_cases hw : 0 < (Dist.marg2 K).w w
    · simp only [hw, ↓reduceDIte]
      have h1 : sumRange (fun z => if hz : 0 < (Dist.marg2 J).w z
          then ((Dist.marg2 J).w z : Int) * entNum M (Dist.cond2 K w hw) else 0) NZ =
          sumRange (fun z => ((Dist.marg2 J).w z : Int) * entNum M (Dist.cond2 K w hw)) NZ :=
        sumRange_congr (fun z _ => by
          by_cases hz : 0 < (Dist.marg2 J).w z
          · simp only [hz, ↓reduceDIte]
          · have hz0 : (Dist.marg2 J).w z = 0 := by omega
            simp [hz0])
      rw [h1, sumRange_mul_right, sumRange_ofNat, (Dist.marg2 J).hsum]; rfl
    · simp only [hw, ↓reduceDIte, Int.mul_zero]
      rw [sumRange_congr (g := fun _ => (0 : Int)) (fun _ _ => by split <;> rfl), sumRange_zero]
  unfold condRuzsaNum
  rw [hconv_fib, hJ_fib, hK_fib, ← sumRange_mul_left, ← sumRange_sub, ← sumRange_sub]
  apply sumRange_congr; intro z _
  rw [← sumRange_mul_left, ← sumRange_sub, ← sumRange_sub]
  apply sumRange_congr; intro w _
  by_cases hz : 0 < (Dist.marg2 J).w z
  · by_cases hw : 0 < (Dist.marg2 K).w w
    · simp only [hz, hw, ↓reduceDIte]; rfl
    · simp only [hz, hw, ↓reduceDIte]; omega
  · simp only [hz, ↓reduceDIte]; omega

/-- **Conditioning Upper Bound for `condRuzsaNum` (`condRuzsaNum_le`):** -/
theorem condRuzsaNum_le (M n : Nat) {NZ NW : Nat}
    (J : Dist (2 ^ n * NZ)) (K : Dist (2 ^ n * NW)) :
    condRuzsaNum M n J K ≤
    ruzsaNum M n (Dist.marg1 J) (Dist.marg1 K) +
    (K.D : Int) * (entNum M (Dist.marg1 J) - condEntNum M J) +
    (J.D : Int) * (entNum M (Dist.marg1 K) - condEntNum M K) +
    4 * (J.D : Int) * (K.D : Int) := by
  have hcle := condEntNum_le_entNum_marg1 M (condConvF2 n J K)
  have hm1 : entNum M (Dist.marg1 (condConvF2 n J K)) =
             entNum M (Dist.convF2 n (Dist.marg1 J) (Dist.marg1 K)) :=
    entNum_congr M _ _ (fun u hu => condConvF2_marg1_w n J K hu)
  have hD : ((condConvF2 n J K).D : Int) = (J.D : Int) * (K.D : Int) := Int.natCast_mul J.D K.D
  rw [hm1, hD] at hcle
  unfold condRuzsaNum ruzsaNum
  have hJD : (Dist.marg1 J).D = J.D := rfl
  have hKD : (Dist.marg1 K).D = K.D := rfl
  rw [hJD, hKD, Int.mul_sub, Int.mul_sub]
  have e : 4 * (J.D : Int) * (K.D : Int) = 4 * ((J.D : Int) * (K.D : Int)) := by ac_rfl
  omega

/-- Lifting a distribution `Y : Dist N` to a trivial joint `Dist (N * 1)` so `condConvF2` handles
    single-sided conditioning `(X | Z; Y)` with ZERO code duplication! -/
def Dist.lift1 {N : Nat} (Y : Dist N) : Dist (N * 1) where
  w := fun p => Y.w p
  D := Y.D
  hD := Y.hD
  hsum := by rw [Nat.mul_one]; exact Y.hsum

theorem condEntNum_lift1 (M : Nat) {N : Nat} (Y : Dist N) :
    condEntNum M (Dist.lift1 Y) = entNum M Y := by
  rw [condEntNum_eq_sum_fibers M (Dist.lift1 Y)]
  simp only [sumRange, Int.zero_add]
  have hm0 : (Dist.marg2 (Dist.lift1 Y)).w 0 = Y.D := by
    simp only [Dist.marg2, Dist.lift1, Nat.mul_one, Nat.add_zero]; exact Y.hsum
  have hpos : 0 < (Dist.marg2 (Dist.lift1 Y)).w 0 := by rw [hm0]; exact Y.hD
  simp only [hpos, ↓reduceDIte]
  apply entNum_congr; intro x _; simp [Dist.cond2, Dist.lift1]

theorem marg1_lift1_w {N : Nat} (Y : Dist N) (x : Nat) :
    (Dist.marg1 (Dist.lift1 Y)).w x = Y.w x := by
  simp [Dist.marg1, Dist.lift1, sumRangeNat]

theorem condRuzsaNum_lift1_eq_sum_fibers (M n : Nat) {NZ : Nat}
    (J : Dist (2 ^ n * NZ)) (Y : Dist (2 ^ n)) :
    condRuzsaNum M n J (Dist.lift1 Y) =
    sumRange (fun z => if hz : 0 < (Dist.marg2 J).w z
      then ruzsaNum M n (Dist.cond2 J z hz) Y else 0) NZ := by
  rw [condRuzsaNum_eq_sum_fibers M n J (Dist.lift1 Y)]
  apply sumRange_congr; intro z _
  simp only [sumRange, Int.zero_add]
  have hm0 : (Dist.marg2 (Dist.lift1 Y)).w 0 = Y.D := by
    simp only [Dist.marg2, Dist.lift1, Nat.mul_one, Nat.add_zero]; exact Y.hsum
  have hpos : 0 < (Dist.marg2 (Dist.lift1 Y)).w 0 := by rw [hm0]; exact Y.hD
  by_cases hz : 0 < (Dist.marg2 J).w z
  · simp only [hz, hpos, ↓reduceDIte]
    unfold ruzsaNum
    have hD : (Dist.cond2 (Dist.lift1 Y) 0 hpos).D = Y.D := hm0
    have hent : entNum M (Dist.cond2 (Dist.lift1 Y) 0 hpos) = entNum M Y :=
      entNum_congr M _ _ (fun x _ => by simp [Dist.cond2, Dist.lift1])
    have hconv : entNum M (Dist.convF2 n (Dist.cond2 J z hz) (Dist.cond2 (Dist.lift1 Y) 0 hpos)) =
                 entNum M (Dist.convF2 n (Dist.cond2 J z hz) Y) :=
      entNum_congr M _ _ (fun u _ => by simp [Dist.convF2, Dist.cond2, Dist.lift1])
    rw [hD, hent, hconv]
  · simp only [hz, ↓reduceDIte]

theorem condRuzsaNum_lift1_le (M n : Nat) {NZ : Nat}
    (J : Dist (2 ^ n * NZ)) (Y : Dist (2 ^ n)) :
    condRuzsaNum M n J (Dist.lift1 Y) ≤
    ruzsaNum M n (Dist.marg1 J) Y +
    (Y.D : Int) * (entNum M (Dist.marg1 J) - condEntNum M J) +
    4 * (J.D : Int) * (Y.D : Int) := by
  have h := condRuzsaNum_le M n J (Dist.lift1 Y)
  have hK_ent : entNum M (Dist.marg1 (Dist.lift1 Y)) = entNum M Y :=
    entNum_congr M _ _ (fun x _ => marg1_lift1_w Y x)
  have hruz : ruzsaNum M n (Dist.marg1 J) (Dist.marg1 (Dist.lift1 Y)) = ruzsaNum M n (Dist.marg1 J) Y := by
    unfold ruzsaNum
    have hD : (Dist.marg1 (Dist.lift1 Y)).D = Y.D := rfl
    have hconv : entNum M (Dist.convF2 n (Dist.marg1 J) (Dist.marg1 (Dist.lift1 Y))) =
                 entNum M (Dist.convF2 n (Dist.marg1 J) Y) :=
      entNum_congr M _ _ (fun u _ => by
        simp only [Dist.convF2]; exact sumRangeNat_congr (fun x _ => by rw [marg1_lift1_w]))
    rw [hD, hK_ent, hconv]
  have hLD : (Dist.lift1 Y).D = Y.D := rfl
  rw [hruz, hK_ent, condEntNum_lift1, hLD] at h
  omega

/-! ## 2. Exact 4-Variable Marton Fibring Identity (`fibring_identity_f2`) -/

/-- Pair distribution `(X, X ⊕ Y)` on `𝔽₂ⁿ × 𝔽₂ⁿ` for independent `X, Y : Dist (2^n)`. -/
def sumPairDist (n : Nat) (X Y : Dist (2 ^ n)) : Dist (2 ^ n * 2 ^ n) where
  w := fun p => X.w (p / 2 ^ n) * Y.w (p / 2 ^ n ^^^ p % 2 ^ n)
  D := X.D * Y.D
  hD := Nat.mul_pos X.hD Y.hD
  hsum := by
    let N := 2 ^ n
    rw [sumRangeNat_prod (fun x v => X.w x * Y.w (x ^^^ v)) N N]
    have h1 : sumRangeNat (fun x => sumRangeNat (fun v => X.w x * Y.w (x ^^^ v)) N) N =
              sumRangeNat (fun x => X.w x * Y.D) N := by
      apply sumRangeNat_congr; intro x hx
      rw [sumRangeNat_mul_left]
      have hsh := sumRangeNat_xor_shift hx Y.w
      have hcm : sumRangeNat (fun v => Y.w (x ^^^ v)) N = sumRangeNat (fun v => Y.w (v ^^^ x)) N :=
        sumRangeNat_congr (fun v _ => by rw [Nat.xor_comm])
      rw [hcm, hsh, Y.hsum]
    rw [h1, sumRangeNat_mul_right, X.hsum]

theorem sumPairDist_marg1 (n : Nat) (X Y : Dist (2 ^ n)) (x : Nat) (hx : x < 2 ^ n) :
    (Dist.marg1 (sumPairDist n X Y)).w x = Y.D * X.w x := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  simp only [Dist.marg1, sumPairDist]
  have hc : sumRangeNat (fun v => X.w ((x * N + v) / N) * Y.w ((x * N + v) / N ^^^ (x * N + v) % N)) N =
            sumRangeNat (fun v => X.w x * Y.w (x ^^^ v)) N :=
    sumRangeNat_congr (fun v hv => by
      have hd : (x * N + v) / N = x := by rw [Nat.mul_comm x N, Nat.mul_add_div hN, Nat.div_eq_of_lt hv, Nat.add_zero]
      have hm : (x * N + v) % N = v := by rw [Nat.mul_comm x N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      rw [hd, hm])
  rw [hc, sumRangeNat_mul_left]
  have hsh := sumRangeNat_xor_shift hx Y.w
  have hcm : sumRangeNat (fun v => Y.w (x ^^^ v)) N = sumRangeNat (fun v => Y.w (v ^^^ x)) N :=
    sumRangeNat_congr (fun v _ => by rw [Nat.xor_comm])
  rw [hcm, hsh, Y.hsum, Nat.mul_comm]

theorem sumPairDist_marg2 (n : Nat) (X Y : Dist (2 ^ n)) (v : Nat) (hv : v < 2 ^ n) :
    (Dist.marg2 (sumPairDist n X Y)).w v = (Dist.convF2 n X Y).w v := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  simp only [Dist.marg2, sumPairDist, Dist.convF2]
  exact sumRangeNat_congr (fun x _ => by
    have hd : (x * N + v) / N = x := by rw [Nat.mul_comm x N, Nat.mul_add_div hN, Nat.div_eq_of_lt hv, Nat.add_zero]
    have hm : (x * N + v) % N = v := by rw [Nat.mul_comm x N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    rw [hd, hm])

theorem sumPairDist_entNum (M n : Nat) (X Y : Dist (2 ^ n)) :
    entNum M (sumPairDist n X Y) = entNum M (Dist.prod X Y) := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  have hbij : entNum M (sumPairDist n X Y) =
      entNum M (Dist.push (Dist.prod X Y) (fun p => p / N * N + (p / N ^^^ p % N))
        (fun p hp => by
          have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have hxy : p / N ^^^ p % N < N := xor_lt_pow_two hx (Nat.mod_lt p hN)
          have hm : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
          rw [Nat.add_mul, Nat.one_mul] at hm
          show p / N * N + (p / N ^^^ p % N) < N * N; omega)) := by
    apply entNum_congr; intro q hq
    have hqx : q / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
    have hqv : q % N < N := Nat.mod_lt q hN
    simp only [sumPairDist, Dist.push, Dist.prod]
    symm
    have hinv : ∀ p, p < N * N →
        ((p / N * N + (p / N ^^^ p % N) = q) ↔ p = q / N * N + (q / N ^^^ q % N)) := by
      intro p hp
      have hpx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hpy : p % N < N := Nat.mod_lt p hN
      have hpxy : p / N ^^^ p % N < N := xor_lt_pow_two hpx hpy
      have hqxv : q / N ^^^ q % N < N := xor_lt_pow_two hqx hqv
      constructor
      · intro heq
        have hd : p / N = q / N := by
          have d1 : (p / N * N + (p / N ^^^ p % N)) / N = p / N := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpxy, Nat.add_zero]
          rw [← d1, heq]
        have hm : p / N ^^^ p % N = q % N := by
          have m1 : (p / N * N + (p / N ^^^ p % N)) % N = p / N ^^^ p % N := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hpxy]
          rw [← m1, heq]
        have hy : p % N = q / N ^^^ q % N := by
          rw [hd] at hm; have := congrArg (q / N ^^^ ·) hm; rw [xor_cancel_left] at this; exact this
        have hrec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
        rw [← hrec, hd, hy]
      · intro heq; rw [heq]
        have hd : (q / N * N + (q / N ^^^ q % N)) / N = q / N := by
          rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hqxv, Nat.add_zero]
        have hm : (q / N * N + (q / N ^^^ q % N)) % N = q / N ^^^ q % N := by
          rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hqxv]
        rw [hd, hm, xor_cancel_left]
        rw [Nat.mul_comm]; exact Nat.div_add_mod q N
    let p0 := q / N * N + (q / N ^^^ q % N)
    have hp0_lt : p0 < N * N := by
      have hqxv : q / N ^^^ q % N < N := xor_lt_pow_two hqx hqv
      have hm : (q / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hqx
      rw [Nat.succ_mul] at hm; simp only [p0]; omega
    have hcongr : sumRangeNat (fun p => if p / N * N + (p / N ^^^ p % N) = q then X.w (p / N) * Y.w (p % N) else 0) (N * N) =
                  sumRangeNat (fun p => if p = p0 then X.w (q / N) * Y.w (q / N ^^^ q % N) else 0) (N * N) := by
      apply sumRangeNat_congr; intro p hp
      by_cases h : p = p0
      · have h1 : p / N * N + (p / N ^^^ p % N) = q := (hinv p hp).mpr h
        rw [ite_pos' h1, ite_pos' h, h]
        have hqxv : q / N ^^^ q % N < N := xor_lt_pow_two hqx hqv
        have hd : p0 / N = q / N := by simp only [p0]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hqxv, Nat.add_zero]
        have hm : p0 % N = q / N ^^^ q % N := by simp only [p0]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hqxv]
        rw [hd, hm]
      · have h1 : p / N * N + (p / N ^^^ p % N) ≠ q := fun he => h ((hinv p hp).mp he)
        rw [ite_neg' h1, ite_neg' h]
    rw [hcongr, sumRangeNat_delta hp0_lt]
  rw [hbij]
  apply entNum_push_eq_of_inj
  intro p q hp hq heq
  have hpx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  have hqx : q / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have hpxy : p / N ^^^ p % N < N := xor_lt_pow_two hpx (Nat.mod_lt p hN)
  have hqxy : q / N ^^^ q % N < N := xor_lt_pow_two hqx (Nat.mod_lt q hN)
  have hx : p / N = q / N := by
    have d1 : (p / N * N + (p / N ^^^ p % N)) / N = p / N := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpxy, Nat.add_zero]
    have d2 : (q / N * N + (q / N ^^^ q % N)) / N = q / N := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hqxy, Nat.add_zero]
    rw [← d1, ← d2, heq]
  have hxy : p / N ^^^ p % N = q / N ^^^ q % N := by
    have m1 : (p / N * N + (p / N ^^^ p % N)) % N = p / N ^^^ p % N := by
      rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hpxy]
    have m2 : (q / N * N + (q / N ^^^ q % N)) % N = q / N ^^^ q % N := by
      rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hqxy]
    rw [← m1, ← m2, heq]
  rw [hx] at hxy
  have hy : p % N = q % N := by
    have := congrArg (q / N ^^^ ·) hxy; rw [xor_cancel_left, xor_cancel_left] at this; exact this
  have r1 : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
  have r2 : q / N * N + q % N = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q N
  rw [← r1, ← r2, hx, hy]

/-- Exact `condEntNum` of `sumPairDist n X Y`:
    `condEntNum M (sumPairDist n X Y) = Y.D * entNum M X + X.D * entNum M Y - entNum M (X ⊕ Y) ± X.D * Y.D`! -/
theorem sumPairDist_condEntNum_bounds (M n : Nat) (X Y : Dist (2 ^ n)) :
    (Y.D : Int) * entNum M X + (X.D : Int) * entNum M Y - entNum M (Dist.convF2 n X Y) - (X.D : Int) * (Y.D : Int)
      ≤ condEntNum M (sumPairDist n X Y) ∧
    condEntNum M (sumPairDist n X Y) ≤
    (Y.D : Int) * entNum M X + (X.D : Int) * entNum M Y - entNum M (Dist.convF2 n X Y) + (X.D : Int) * (Y.D : Int) := by
  have hcr := entNum_chain_rule M (sumPairDist n X Y)
  have hm2 : entNum M (Dist.marg2 (sumPairDist n X Y)) = entNum M (Dist.convF2 n X Y) :=
    entNum_congr M _ _ (fun v hv => sumPairDist_marg2 n X Y v hv)
  have hp := entNum_prod_bounds M X Y
  rw [sumPairDist_entNum, hm2] at hcr
  constructor <;> omega

/-- **Exact 4-Variable Marton Fibring Identity (`fibring_identity_f2`, Zero `Real`!):**
    For ANY independent `A₁, B₁, A₂, B₂ : Dist (2^n)`:
    Let `Ω := (A₁ × B₁) × (A₂ × B₂)` (`Ω.D = A₁.D * B₁.D * A₂.D * B₂.D`),
    `fU1 = A₁ ⊕ B₁`, `fV1 = A₁ ⊕ A₂`, `fS = A₁ ⊕ B₁ ⊕ A₂ ⊕ B₂`,
    and define the exact conditional mutual information numerator on `Ω`:
    `I_M(U₁ : V₁ | S) := H_Ω(U₁, S) + H_Ω(V₁, S) - H_Ω(S) - H_Ω(U₁, V₁, S)`.
    Then (in exact cleared-denominator integer form, denominator `2 M Ω.D`):
    `2 * I_M(U₁ : V₁ | S) ≤ A₂.D B₂.D ruzsaNum(A₁, B₁) + A₁.D B₁.D ruzsaNum(A₂, B₂) - ruzsaNum(A₁⊕A₂, B₁⊕B₂) - condRuzsaNum(J_A, J_B) + 8 Ω.D`!! -/
theorem fibring_identity_f2 (M n : Nat) (A₁ B₁ A₂ B₂ : Dist (2 ^ n)) :
    let N := 2 ^ n
    have hN : 0 < N := Nat.pow_pos (by omega)
    let Ω : Dist ((N * N) * (N * N)) := Dist.prod (Dist.prod A₁ B₁) (Dist.prod A₂ B₂)
    let fA1 : Nat → Nat := fun p => (p / (N * N)) / N
    let fB1 : Nat → Nat := fun p => (p / (N * N)) % N
    let fA2 : Nat → Nat := fun p => (p % (N * N)) / N
    let fB2 : Nat → Nat := fun p => (p % (N * N)) % N
    let fU1 : Nat → Nat := fun p => fA1 p ^^^ fB1 p
    let fV1 : Nat → Nat := fun p => fA1 p ^^^ fA2 p
    let fS  : Nat → Nat := fun p => (fA1 p ^^^ fB1 p) ^^^ (fA2 p ^^^ fB2 p)
    have hfA1 : ∀ p, p < (N * N) * (N * N) → fA1 p < N := fun p hp =>
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp))
    have hfB1 : ∀ p, p < (N * N) * (N * N) → fB1 p < N := fun p _ => Nat.mod_lt _ hN
    have hfA2 : ∀ p, p < (N * N) * (N * N) → fA2 p < N := fun p _ =>
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hN hN))
    have hfB2 : ∀ p, p < (N * N) * (N * N) → fB2 p < N := fun p _ => Nat.mod_lt _ hN
    have hfU1 : ∀ p, p < (N * N) * (N * N) → fU1 p < N := fun p hp => xor_lt_pow_two (hfA1 p hp) (hfB1 p hp)
    have hfV1 : ∀ p, p < (N * N) * (N * N) → fV1 p < N := fun p hp => xor_lt_pow_two (hfA1 p hp) (hfA2 p hp)
    have hfS  : ∀ p, p < (N * N) * (N * N) → fS  p < N := fun p hp =>
      xor_lt_pow_two (xor_lt_pow_two (hfA1 p hp) (hfB1 p hp)) (xor_lt_pow_two (hfA2 p hp) (hfB2 p hp))
    let I_cond : Int :=
      entOf M Ω (pairFn N fU1 fS) (pairFn_lt hfU1 hfS) +
      entOf M Ω (pairFn N fV1 fS) (pairFn_lt hfV1 hfS) -
      entOf M Ω fS hfS -
      entOf M Ω (pairFn N (pairFn N fU1 fV1) fS) (pairFn_lt (pairFn_lt hfU1 hfV1) hfS)
    2 * I_cond ≤
      (A₂.D : Int) * (B₂.D : Int) * ruzsaNum M n A₁ B₁ +
      (A₁.D : Int) * (B₁.D : Int) * ruzsaNum M n A₂ B₂ -
      ruzsaNum M n (Dist.convF2 n A₁ A₂) (Dist.convF2 n B₁ B₂) -
      condRuzsaNum M n (sumPairDist n A₁ A₂) (sumPairDist n B₁ B₂) +
      8 * (Ω.D : Int) := by
  intro N hN Ω fA1 fB1 fA2 fB2 fU1 fV1 fS hfA1 hfB1 hfA2 hfB2 hfU1 hfV1 hfS I_cond
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  let fU2 : Nat → Nat := fun p => fA2 p ^^^ fB2 p
  let fV2 : Nat → Nat := fun p => fB1 p ^^^ fB2 p
  have hfU2 : ∀ p, p < (N * N) * (N * N) → fU2 p < N := fun p hp => xor_lt_pow_two (hfA2 p hp) (hfB2 p hp)
  have hfV2 : ∀ p, p < (N * N) * (N * N) → fV2 p < N := fun p hp => xor_lt_pow_two (hfB1 p hp) (hfB2 p hp)
  -- Helper: pushforward of `Ω = (A₁ × B₁) × (A₂ × B₂)` under `pairFn` matches exact product / convF2!
  -- (1) H_Ω(U₁, S) = H_Ω(U₁, U₂) = entNum ((A₁ ⊕ B₁) × (A₂ ⊕ B₂))!
  have h1_bij : entOf M Ω (pairFn N fU1 fS) (pairFn_lt hfU1 hfS) =
                entOf M Ω (pairFn N fU1 fU2) (pairFn_lt hfU1 hfU2) := by
    apply entOf_eq_of_bij_comp M Ω _ _ (fun r => r / N * N + (r / N ^^^ r % N)) (fun r => r / N * N + (r / N ^^^ r % N))
    · intro r hr
      have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
      have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
      have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx; rw [Nat.succ_mul] at hm; omega
    · intro r hr
      have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
      have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
      have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx; rw [Nat.succ_mul] at hm; omega
    · intro p hp
      simp only [pairFn, fU1, fU2, fS]
      have hd : ((fA1 p ^^^ fB1 p) * N + (fA1 p ^^^ fB1 p ^^^ (fA2 p ^^^ fB2 p))) / N = fA1 p ^^^ fB1 p := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
      have hm : ((fA1 p ^^^ fB1 p) * N + (fA1 p ^^^ fB1 p ^^^ (fA2 p ^^^ fB2 p))) % N = fA1 p ^^^ fB1 p ^^^ (fA2 p ^^^ fB2 p) := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
      rw [hd, hm, xor_cancel_left]
    · intro p hp
      simp only [pairFn, fU1, fU2, fS]
      have hd : ((fA1 p ^^^ fB1 p) * N + (fA2 p ^^^ fB2 p)) / N = fA1 p ^^^ fB1 p := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfU2 p hp), Nat.add_zero]
      have hm : ((fA1 p ^^^ fB1 p) * N + (fA2 p ^^^ fB2 p)) % N = fA2 p ^^^ fB2 p := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfU2 p hp)]
      rw [hd, hm]
  have h1_eq : entOf M Ω (pairFn N fU1 fU2) (pairFn_lt hfU1 hfU2) =
               entNum M (Dist.prod (Dist.convF2 n A₁ B₁) (Dist.convF2 n A₂ B₂)) := by
    unfold entOf; apply entNum_congr; intro q hq
    have hq1 : q / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
    have hq2 : q % N < N := Nat.mod_lt q hN
    simp only [Dist.push, Dist.prod, Dist.convF2, Ω, pairFn, fU1, fU2, fA1, fB1, fA2, fB2]
    change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p / (N * N) % N) * N + (p % (N * N) / N ^^^ p % (N * N) % N) = q
      then (A₁.w (p / (N * N) / N) * B₁.w (p / (N * N) % N)) * (A₂.w (p % (N * N) / N) * B₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
    rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q
      then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) (N * N)]
    have hsplit_eq : ∀ p1 p2, p1 < N * N → p2 < N * N →
        ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q ↔ (p1 / N ^^^ p1 % N = q / N) ∧ (p2 / N ^^^ p2 % N = q % N)) := by
      intro p1 p2 hp1 hp2
      have h1lt : p1 / N ^^^ p1 % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp1)) (Nat.mod_lt p1 hN)
      have h2lt : p2 / N ^^^ p2 % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)) (Nat.mod_lt p2 hN)
      constructor
      · intro heq
        have hd : ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N)) / N = p1 / N ^^^ p1 % N := by
          rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt h2lt, Nat.add_zero]
        have hm : ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N)) % N = p2 / N ^^^ p2 % N := by
          rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt h2lt]
        exact ⟨by rw [← hd, heq], by rw [← hm, heq]⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2, Nat.mul_comm]; exact Nat.div_add_mod q N
    have hprod_fact : ∀ p1, p1 < N * N →
        sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q
          then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
        (if p1 / N ^^^ p1 % N = q / N then A₁.w (p1 / N) * B₁.w (p1 % N) else 0) *
        sumRangeNat (fun x => A₂.w x * B₂.w (x ^^^ q % N)) N := by
      intro p1 hp1
      by_cases h1 : p1 / N ^^^ p1 % N = q / N
      · rw [ite_pos' h1]
        have hc : sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = q
            then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
            sumRangeNat (fun p2 => (A₁.w (p1 / N) * B₁.w (p1 % N)) *
              (if p2 / N ^^^ p2 % N = q % N then A₂.w (p2 / N) * B₂.w (p2 % N) else 0)) (N * N) :=
          sumRangeNat_congr (fun p2 hp2 => by
            by_cases h2 : p2 / N ^^^ p2 % N = q % N
            · have hp' := (hsplit_eq p1 p2 hp1 hp2).mpr ⟨h1, h2⟩; rw [ite_pos' hp', ite_pos' h2]
            · have hn' : (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) ≠ q := fun he => h2 ((hsplit_eq p1 p2 hp1 hp2).mp he).2
              rw [ite_neg' hn', ite_neg' h2, Nat.mul_zero])
        rw [hc, sumRangeNat_mul_left]; congr 1
        exact push_xor_eq_convF2 n A₂ B₂ (q % N) hq2
      · simp only [h1, ↓reduceIte, Nat.zero_mul]
        rw [sumRangeNat_congr (g := fun _ => 0) (fun p2 hp2 => by
          have hn' : (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) ≠ q := fun he => h1 ((hsplit_eq p1 p2 hp1 hp2).mp he).1
          simp only [hn', ↓reduceIte]), sumRangeNat_zero]
    rw [sumRangeNat_congr hprod_fact, sumRangeNat_mul_right]
    congr 1; exact push_xor_eq_convF2 n A₁ B₁ (q / N) hq1
  -- (2) H_Ω(S) = entNum ((A₁ ⊕ A₂) ⊕ (B₁ ⊕ B₂))!
  have hS_eq : entOf M Ω fS hfS = entNum M (Dist.convF2 n (Dist.convF2 n A₁ A₂) (Dist.convF2 n B₁ B₂)) := by
    have hS1 : entOf M Ω fS hfS = entNum M (Dist.convF2 n (Dist.convF2 n A₁ B₁) (Dist.convF2 n A₂ B₂)) := by
      rw [entNum_convF2_eq_entOf]
      unfold entOf
      have hpush : entNum M (Dist.push Ω fS hfS) =
                   entNum M (Dist.push (Dist.push Ω (pairFn N fU1 fU2) (pairFn_lt hfU1 hfU2))
                     (fun r => r / N ^^^ r % N)
                     (fun r hr => xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)) (Nat.mod_lt r hN))) := by
        apply entNum_congr; intro z _
        rw [push_push_w]; simp only [Dist.push]
        exact sumRangeNat_congr (fun p hp => by
          have hd : pairFn N fU1 fU2 p / N = fU1 p := by
            simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfU2 p hp), Nat.add_zero]
          have hm : pairFn N fU1 fU2 p % N = fU2 p := by
            simp only [pairFn]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfU2 p hp)]
          have hfun : pairFn N fU1 fU2 p / N ^^^ pairFn N fU1 fU2 p % N = fS p := by rw [hd, hm]
          simp only [hfun])
      rw [hpush]
      -- Pushforward of equal distributions has equal entropy!
      apply entNum_congr; intro z _
      simp only [Dist.push]
      apply sumRangeNat_congr; intro r hr
      by_cases hrz : r / N ^^^ r % N = z
      · have hrz' : r / 2 ^ n ^^^ r % 2 ^ n = z := hrz
        rw [ite_pos' hrz, ite_pos' hrz']
        have hr1 : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        have hr2 : r % N < N := Nat.mod_lt r hN
        -- Reuse the exact same weight equality from h1_eq!
        have hw_eq : (Dist.push Ω (pairFn N fU1 fU2) (pairFn_lt hfU1 hfU2)).w r =
                     (Dist.prod (Dist.convF2 n A₁ B₁) (Dist.convF2 n A₂ B₂)).w r := by
          simp only [Dist.push, Dist.prod, Dist.convF2, Ω, pairFn, fU1, fU2, fA1, fB1, fA2, fB2]
          change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p / (N * N) % N) * N + (p % (N * N) / N ^^^ p % (N * N) % N) = r
            then (A₁.w (p / (N * N) / N) * B₁.w (p / (N * N) % N)) * (A₂.w (p % (N * N) / N) * B₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
          rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = r
            then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) (N * N)]
          have hsp : ∀ p1 p2, p1 < N * N → p2 < N * N →
              ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = r ↔ (p1 / N ^^^ p1 % N = r / N) ∧ (p2 / N ^^^ p2 % N = r % N)) := by
            intro p1 p2 hp1 hp2
            have h2lt : p2 / N ^^^ p2 % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)) (Nat.mod_lt p2 hN)
            constructor
            · intro heq
              have hd : ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N)) / N = p1 / N ^^^ p1 % N := by
                rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt h2lt, Nat.add_zero]
              have hm : ((p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N)) % N = p2 / N ^^^ p2 % N := by
                rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt h2lt]
              exact ⟨by rw [← hd, heq], by rw [← hm, heq]⟩
            · rintro ⟨h1, h2⟩; rw [h1, h2, Nat.mul_comm]; exact Nat.div_add_mod r N
          have hpf : ∀ p1, p1 < N * N →
              sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = r
                then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
              (if p1 / N ^^^ p1 % N = r / N then A₁.w (p1 / N) * B₁.w (p1 % N) else 0) *
              sumRangeNat (fun x => A₂.w x * B₂.w (x ^^^ r % N)) N := by
            intro p1 hp1
            by_cases h1 : p1 / N ^^^ p1 % N = r / N
            · rw [ite_pos' h1]
              have hc : sumRangeNat (fun p2 => if (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) = r
                  then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
                  sumRangeNat (fun p2 => (A₁.w (p1 / N) * B₁.w (p1 % N)) *
                    (if p2 / N ^^^ p2 % N = r % N then A₂.w (p2 / N) * B₂.w (p2 % N) else 0)) (N * N) :=
                sumRangeNat_congr (fun p2 hp2 => by
                  by_cases h2 : p2 / N ^^^ p2 % N = r % N
                  · have hp' := (hsp p1 p2 hp1 hp2).mpr ⟨h1, h2⟩; rw [ite_pos' hp', ite_pos' h2]
                  · have hn' : (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) ≠ r := fun he => h2 ((hsp p1 p2 hp1 hp2).mp he).2
                    rw [ite_neg' hn', ite_neg' h2, Nat.mul_zero])
              rw [hc, sumRangeNat_mul_left]; congr 1; exact push_xor_eq_convF2 n A₂ B₂ (r % N) hr2
            · simp only [h1, ↓reduceIte, Nat.zero_mul]
              rw [sumRangeNat_congr (g := fun _ => 0) (fun p2 hp2 => by
                have hn' : (p1 / N ^^^ p1 % N) * N + (p2 / N ^^^ p2 % N) ≠ r := fun he => h1 ((hsp p1 p2 hp1 hp2).mp he).1
                simp only [hn', ↓reduceIte]), sumRangeNat_zero]
          rw [sumRangeNat_congr hpf, sumRangeNat_mul_right]; congr 1; exact push_xor_eq_convF2 n A₁ B₁ (r / N) hr1
        exact hw_eq
      · have hrz' : r / 2 ^ n ^^^ r % 2 ^ n ≠ z := hrz
        rw [ite_neg' hrz, ite_neg' hrz']
    rw [hS1]
    -- Show `(A₁ ⊕ B₁) ⊕ (A₂ ⊕ B₂)` and `(A₁ ⊕ A₂) ⊕ (B₁ ⊕ B₂)` have identical weights!
    apply entNum_congr; intro w hw
    have h4 : ∀ (X₁ X₂ Y₁ Y₂ : Dist N),
        (Dist.convF2 n (Dist.convF2 n X₁ X₂) (Dist.convF2 n Y₁ Y₂)).w w =
        sumRangeNat (fun x1 => sumRangeNat (fun x2 => sumRangeNat (fun y1 =>
          X₁.w x1 * X₂.w x2 * Y₁.w y1 * Y₂.w (((x1 ^^^ x2) ^^^ y1) ^^^ w)) N) N) N := by
      intro X₁ X₂ Y₁ Y₂
      simp only [Dist.convF2]
      have h1 : sumRangeNat (fun u => sumRangeNat (fun x1 => X₁.w x1 * X₂.w (x1 ^^^ u)) N *
                  sumRangeNat (fun y1 => Y₁.w y1 * Y₂.w (y1 ^^^ (u ^^^ w))) N) N =
                sumRangeNat (fun x1 => sumRangeNat (fun u => X₁.w x1 * X₂.w (x1 ^^^ u) *
                  sumRangeNat (fun y1 => Y₁.w y1 * Y₂.w (y1 ^^^ (u ^^^ w))) N) N) N := by
        rw [sumRangeNat_swap]
        apply sumRangeNat_congr; intro u _; rw [← sumRangeNat_mul_right]
      rw [h1]
      apply sumRangeNat_congr; intro x1 hx1
      have h2 := sumRangeNat_eq_of_bij (n := N)
        (fun u => X₁.w x1 * X₂.w (x1 ^^^ u) * sumRangeNat (fun y1 => Y₁.w y1 * Y₂.w (y1 ^^^ (u ^^^ w))) N)
        (fun x2 => X₁.w x1 * X₂.w x2 * sumRangeNat (fun y1 => Y₁.w y1 * Y₂.w (y1 ^^^ ((x1 ^^^ x2) ^^^ w))) N)
        (fun u => x1 ^^^ u) (fun x2 => x1 ^^^ x2)
        (fun _ hu => xor_lt_pow_two hx1 hu) (fun _ hx2 => xor_lt_pow_two hx1 hx2)
        (fun u _ => xor_cancel_left x1 u) (fun x2 _ => xor_cancel_left x1 x2)
        (fun u _ => by rw [xor_cancel_left])
      rw [h2]
      apply sumRangeNat_congr; intro x2 _
      rw [← sumRangeNat_mul_left]
      apply sumRangeNat_congr; intro y1 _
      have hxor : y1 ^^^ ((x1 ^^^ x2) ^^^ w) = ((x1 ^^^ x2) ^^^ y1) ^^^ w := by
        rw [← Nat.xor_assoc, Nat.xor_comm y1 (x1 ^^^ x2)]
      rw [hxor]; ac_rfl
    rw [h4 A₁ B₁ A₂ B₂, h4 A₁ A₂ B₁ B₂]
    apply sumRangeNat_congr; intro x1 _
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro b1 _
    apply sumRangeNat_congr; intro a2 _
    have hxor : ((x1 ^^^ b1) ^^^ a2) ^^^ w = ((x1 ^^^ a2) ^^^ b1) ^^^ w := by
      congr 1; rw [Nat.xor_assoc, Nat.xor_comm b1 a2, ← Nat.xor_assoc]
    rw [hxor]; ac_rfl
  -- (3) H_Ω(U₁, V₁, S) - H_Ω(V₁, S) = condEntNum M (condConvF2 n (sumPairDist n A₁ A₂) (sumPairDist n B₁ B₂))!
  -- Because `(U₁, V₁, S)` is in bijection with `(U₁, (V₁, V₂))` = `condConvF2 (sumPairDist A₁ A₂) (sumPairDist B₁ B₂)`!
  have h3_eq : entOf M Ω (pairFn N (pairFn N fU1 fV1) fS) (pairFn_lt (pairFn_lt hfU1 hfV1) hfS) -
               entOf M Ω (pairFn N fV1 fS) (pairFn_lt hfV1 hfS) =
               condEntNum M (condConvF2 n (sumPairDist n A₁ A₂) (sumPairDist n B₁ B₂)) := by
    let C := condConvF2 n (sumPairDist n A₁ A₂) (sumPairDist n B₁ B₂)
    have hcr := entNum_chain_rule M C
    -- Match `entOf (U₁, V₁, S) = entNum C` and `entOf (V₁, S) = entNum (marg2 C)` via exact bijections!
    have hU1V1S : entOf M Ω (pairFn N (pairFn N fU1 fV1) fS) (pairFn_lt (pairFn_lt hfU1 hfV1) hfS) = entNum M C := by
      have hbij : entOf M Ω (pairFn N (pairFn N fU1 fV1) fS) (pairFn_lt (pairFn_lt hfU1 hfV1) hfS) =
                  entOf M Ω (pairFn (N * N) fU1 (pairFn N fV1 fV2)) (pairFn_lt hfU1 (pairFn_lt hfV1 hfV2)) := by
        apply entOf_eq_of_bij_comp M Ω _ _
          (fun r => (r / N / N) * (N * N) + ((r / N % N) * N + (r / N % N ^^^ r % N)))
          (fun r => ((r / (N * N)) * N + (r % (N * N) / N)) * N + (r % (N * N) / N ^^^ r % (N * N) % N))
        · intro r hr
          have hr1 : r / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hu : r / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr1)
          have hv1 : r / N % N < N := Nat.mod_lt _ hN
          have hv2 : r / N % N ^^^ r % N < N := xor_lt_pow_two hv1 (Nat.mod_lt r hN)
          have hm1 : (r / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hv1
          have hm2 : (r / N / N + 1) * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) hu
          rw [Nat.succ_mul] at hm1 hm2; omega
        · intro r hr
          have hu : r / (N * N) < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hv1 : r % (N * N) / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt r hNN)
          have hs : r % (N * N) / N ^^^ r % (N * N) % N < N := xor_lt_pow_two hv1 (Nat.mod_lt _ hN)
          have hm1 : (r / (N * N) + 1) * N ≤ N * N := Nat.mul_le_mul_right N hu
          have hm2 : (r / (N * N) * N + r % (N * N) / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by rw [Nat.succ_mul] at hm1; omega)
          rw [Nat.succ_mul] at hm2; omega
        · intro p hp
          simp only [pairFn]
          have hd1 : ((fU1 p * N + fV1 p) * N + fS p) / N = fU1 p * N + fV1 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
          have hm1 : ((fU1 p * N + fV1 p) * N + fS p) % N = fS p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
          have hd2 : (fU1 p * N + fV1 p) / N = fU1 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfV1 p hp), Nat.add_zero]
          have hm2 : (fU1 p * N + fV1 p) % N = fV1 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfV1 p hp)]
          rw [hd1, hm1, hd2, hm2]
          have hV2eq : fV1 p ^^^ fS p = fV2 p := by
            simp only [fV1, fV2, fS]
            have h4 : (fA1 p ^^^ fA2 p) ^^^ ((fA1 p ^^^ fB1 p) ^^^ (fA2 p ^^^ fB2 p)) =
                      (fA1 p ^^^ fA2 p) ^^^ ((fA1 p ^^^ fA2 p) ^^^ (fB1 p ^^^ fB2 p)) := by
              congr 1; rw [Nat.xor_assoc, ← Nat.xor_assoc (fB1 p), Nat.xor_comm (fB1 p) (fA2 p), Nat.xor_assoc (fA2 p), ← Nat.xor_assoc]
            rw [h4, xor_cancel_left]
          rw [hV2eq]
        · intro p hp
          simp only [pairFn]
          have hv12 : fV1 p * N + fV2 p < N * N := pairFn_lt hfV1 hfV2 p hp
          have hd1 : (fU1 p * (N * N) + (fV1 p * N + fV2 p)) / (N * N) = fU1 p := by
            rw [Nat.mul_comm _ (N * N), Nat.mul_add_div hNN, Nat.div_eq_of_lt hv12, Nat.add_zero]
          have hm1 : (fU1 p * (N * N) + (fV1 p * N + fV2 p)) % (N * N) = fV1 p * N + fV2 p := by
            rw [Nat.mul_comm _ (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hv12]
          have hd2 : (fV1 p * N + fV2 p) / N = fV1 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfV2 p hp), Nat.add_zero]
          have hm2 : (fV1 p * N + fV2 p) % N = fV2 p := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfV2 p hp)]
          rw [hd1, hm1, hd2, hm2]
          have hSeq : fV1 p ^^^ fV2 p = fS p := by
            simp only [fV1, fV2, fS]
            rw [Nat.xor_assoc, ← Nat.xor_assoc (fA2 p), Nat.xor_comm (fA2 p) (fB1 p), Nat.xor_assoc (fB1 p), ← Nat.xor_assoc]
          rw [hSeq]
      rw [hbij]; unfold entOf; apply entNum_congr; intro r hr
      have hu : r / (N * N) < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
      have hv1 : r % (N * N) / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt r hNN)
      have hv2 : r % (N * N) % N < N := Nat.mod_lt _ hN
      simp only [Dist.push, C, condConvF2, sumPairDist, Dist.prod, Ω, pairFn, fU1, fV1, fV2, fA1, fB1, fA2, fB2]
      -- Each quadruple `(a1, b1, a2, b2)` matching `(u, v1, v2)` is uniquely determined by `a1`:
      -- `b1 = a1 ^^^ u`, `a2 = a1 ^^^ v1`, `b2 = b1 ^^^ v2 = (a1 ^^^ u) ^^^ v2`!
      have hclean_C : sumRangeNat (fun x =>
          A₁.w ((x * N + r % (N * N) / N) / N) * A₂.w ((x * N + r % (N * N) / N) / N ^^^ (x * N + r % (N * N) / N) % N) *
          (B₁.w (((x ^^^ r / (N * N)) * N + r % (N * N) % N) / N) * B₂.w (((x ^^^ r / (N * N)) * N + r % (N * N) % N) / N ^^^ ((x ^^^ r / (N * N)) * N + r % (N * N) % N) % N))) N =
          sumRangeNat (fun a1 => (A₁.w a1 * B₁.w (a1 ^^^ r / (N * N))) * (A₂.w (a1 ^^^ r % (N * N) / N) * B₂.w ((a1 ^^^ r / (N * N)) ^^^ r % (N * N) % N))) N := by
        apply sumRangeNat_congr; intro a1 _
        have d1 : (a1 * N + r % (N * N) / N) / N = a1 := by rw [Nat.mul_comm a1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt hv1, Nat.add_zero]
        have m1 : (a1 * N + r % (N * N) / N) % N = r % (N * N) / N := by rw [Nat.mul_comm a1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv1]
        have d2 : ((a1 ^^^ r / (N * N)) * N + r % (N * N) % N) / N = a1 ^^^ r / (N * N) := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hv2, Nat.add_zero]
        have m2 : ((a1 ^^^ r / (N * N)) * N + r % (N * N) % N) % N = r % (N * N) % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2]
        rw [d1, m1, d2, m2]; ac_rfl
      change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p / (N * N) % N) * (N * N) +
        ((p / (N * N) / N ^^^ p % (N * N) / N) * N + (p / (N * N) % N ^^^ p % (N * N) % N)) = r
        then (A₁.w (p / (N * N) / N) * B₁.w (p / (N * N) % N)) * (A₂.w (p % (N * N) / N) * B₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
      rw [hclean_C]
      rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p1 % N) * (N * N) + ((p1 / N ^^^ p2 / N) * N + (p1 % N ^^^ p2 % N)) = r
        then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) (N * N)]
      rw [sumRangeNat_prod (fun a1 b1 => sumRangeNat (fun p2 => if (a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) = r
        then (A₁.w a1 * B₁.w b1) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N)) N N]
      apply sumRangeNat_congr; intro a1 ha1
      -- Inner sum over b1, p2 picks unique b1 = a1 ^^^ u and unique p2 = (a1 ^^^ v1) * N + (b1 ^^^ v2)!
      let u0 := r / (N * N); let v10 := r % (N * N) / N; let v20 := r % (N * N) % N
      have hinner_b1 : ∀ b1, b1 < N →
          sumRangeNat (fun p2 => if (a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) = r
            then (A₁.w a1 * B₁.w b1) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
          if b1 = a1 ^^^ u0 then (A₁.w a1 * B₁.w (a1 ^^^ u0)) * (A₂.w (a1 ^^^ v10) * B₂.w ((a1 ^^^ u0) ^^^ v20)) else 0 := by
        intro b1 hb1
        let p20 := (a1 ^^^ v10) * N + (b1 ^^^ v20)
        have ha20 : a1 ^^^ v10 < N := xor_lt_pow_two ha1 hv1
        have hb20 : b1 ^^^ v20 < N := xor_lt_pow_two hb1 hv2
        have hp20_lt : p20 < N * N := by
          have hm : ((a1 ^^^ v10) + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : (a1 ^^^ v10) + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; simp only [p20]; omega
        have hiff : ∀ p2, p2 < N * N →
            ((a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) = r ↔ b1 = a1 ^^^ u0 ∧ p2 = p20) := by
          intro p2 hp2
          have ha2 : p2 / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)
          have hb2 : p2 % N < N := Nat.mod_lt p2 hN
          have hv12 : (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) < N * N := by
            have h1 := xor_lt_pow_two ha1 ha2; have h2 := xor_lt_pow_two hb1 hb2
            have hm : ((a1 ^^^ p2 / N) + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : (a1 ^^^ p2 / N) + 1 ≤ N)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
          constructor
          · intro heq
            have h_u : a1 ^^^ b1 = u0 := by
              have d1 : ((a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N))) / (N * N) = a1 ^^^ b1 := by
                rw [Nat.mul_comm _ (N * N), Nat.mul_add_div hNN, Nat.div_eq_of_lt hv12, Nat.add_zero]
              rw [← d1, heq]
            have h_v : (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = r % (N * N) := by
              have m1 : ((a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N))) % (N * N) = (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) := by
                rw [Nat.mul_comm _ (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hv12]
              rw [← m1, heq]
            have h_v1 : a1 ^^^ p2 / N = v10 := by
              have d1 : ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) / N = a1 ^^^ p2 / N := by
                rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (xor_lt_pow_two hb1 hb2), Nat.add_zero]
              rw [← d1, h_v]
            have h_v2 : b1 ^^^ p2 % N = v20 := by
              have m1 : ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) % N = b1 ^^^ p2 % N := by
                rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (xor_lt_pow_two hb1 hb2)]
              rw [← m1, h_v]
            have hb1_eq : b1 = a1 ^^^ u0 := by rw [← h_u, xor_cancel_left]
            have ha2_eq : p2 / N = a1 ^^^ v10 := by rw [← h_v1, xor_cancel_left]
            have hb2_eq : p2 % N = b1 ^^^ v20 := by rw [← h_v2, xor_cancel_left]
            have hrec : p2 / N * N + p2 % N = p2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod p2 N
            exact ⟨hb1_eq, by rw [← hrec, ha2_eq, hb2_eq]⟩
          · rintro ⟨hb1_eq, hp2_eq⟩
            rw [hp2_eq]
            have d1 : p20 / N = a1 ^^^ v10 := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb20, Nat.add_zero]
            have m1 : p20 % N = b1 ^^^ v20 := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb20]
            rw [d1, m1, xor_cancel_left, xor_cancel_left, hb1_eq, xor_cancel_left]
            have r1 : v10 * N + v20 = r % (N * N) := by simp only [v10, v20]; rw [Nat.mul_comm]; exact Nat.div_add_mod (r % (N * N)) N
            rw [r1]; simp only [u0]; rw [Nat.mul_comm]; exact Nat.div_add_mod r (N * N)
        by_cases hb1eq : b1 = a1 ^^^ u0
        · rw [ite_pos' hb1eq]
          have hc : sumRangeNat (fun p2 => if (a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) = r
              then (A₁.w a1 * B₁.w b1) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
              sumRangeNat (fun p2 => if p2 = p20 then (A₁.w a1 * B₁.w (a1 ^^^ u0)) * (A₂.w (a1 ^^^ v10) * B₂.w ((a1 ^^^ u0) ^^^ v20)) else 0) (N * N) := by
            apply sumRangeNat_congr; intro p2 hp2
            by_cases hp2eq : p2 = p20
            · have hcond : (a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) = r := (hiff p2 hp2).mpr ⟨hb1eq, hp2eq⟩
              rw [ite_pos' hcond, ite_pos' hp2eq, hp2eq]
              have d1 : p20 / N = a1 ^^^ v10 := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb20, Nat.add_zero]
              have m1 : p20 % N = b1 ^^^ v20 := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb20]
              rw [d1, m1, hb1eq]
            · have hcond : (a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) ≠ r := fun he => hp2eq ((hiff p2 hp2).mp he).2
              rw [ite_neg' hcond, ite_neg' hp2eq]
          rw [hc, sumRangeNat_delta hp20_lt]
        · rw [ite_neg' hb1eq]
          rw [sumRangeNat_congr (g := fun _ => 0) (fun p2 hp2 => by
            have hcond : (a1 ^^^ b1) * (N * N) + ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) ≠ r := fun he => hb1eq ((hiff p2 hp2).mp he).1
            rw [ite_neg' hcond]), sumRangeNat_zero]
      rw [sumRangeNat_congr hinner_b1, sumRangeNat_delta (xor_lt_pow_two ha1 hu)]
    have hV1S : entOf M Ω (pairFn N fV1 fS) (pairFn_lt hfV1 hfS) = entNum M (Dist.marg2 C) := by
      have hbij : entOf M Ω (pairFn N fV1 fS) (pairFn_lt hfV1 hfS) =
                  entOf M Ω (pairFn N fV1 fV2) (pairFn_lt hfV1 hfV2) := by
        apply entOf_eq_of_bij_comp M Ω _ _ (fun r => r / N * N + (r / N ^^^ r % N)) (fun r => r / N * N + (r / N ^^^ r % N))
        · intro r hr
          have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
          have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx; rw [Nat.succ_mul] at hm; omega
        · intro r hr
          have hx : r / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
          have hxy : r / N ^^^ r % N < N := xor_lt_pow_two hx (Nat.mod_lt r hN)
          have hm : (r / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx; rw [Nat.succ_mul] at hm; omega
        · intro p hp
          simp only [pairFn]
          have hd : (fV1 p * N + fS p) / N = fV1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfS p hp), Nat.add_zero]
          have hm : (fV1 p * N + fS p) % N = fS p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfS p hp)]
          rw [hd, hm]
          have hV2eq : fV1 p ^^^ fS p = fV2 p := by
            simp only [fV1, fV2, fS]
            have h4 : (fA1 p ^^^ fA2 p) ^^^ ((fA1 p ^^^ fB1 p) ^^^ (fA2 p ^^^ fB2 p)) =
                      (fA1 p ^^^ fA2 p) ^^^ ((fA1 p ^^^ fA2 p) ^^^ (fB1 p ^^^ fB2 p)) := by
              congr 1; rw [Nat.xor_assoc, ← Nat.xor_assoc (fB1 p), Nat.xor_comm (fB1 p) (fA2 p), Nat.xor_assoc (fA2 p), ← Nat.xor_assoc]
            rw [h4, xor_cancel_left]
          rw [hV2eq]
        · intro p hp
          simp only [pairFn]
          have hd : (fV1 p * N + fV2 p) / N = fV1 p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (hfV2 p hp), Nat.add_zero]
          have hm : (fV1 p * N + fV2 p) % N = fV2 p := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfV2 p hp)]
          rw [hd, hm]
          have hSeq : fV1 p ^^^ fV2 p = fS p := by
            simp only [fV1, fV2, fS]
            rw [Nat.xor_assoc, ← Nat.xor_assoc (fA2 p), Nat.xor_comm (fA2 p) (fB1 p), Nat.xor_assoc (fB1 p), ← Nat.xor_assoc]
          rw [hSeq]
      rw [hbij]; unfold entOf; apply entNum_congr; intro zw hzw
      rw [condConvF2_marg2_w n (sumPairDist n A₁ A₂) (sumPairDist n B₁ B₂) hzw]
      have hz : zw / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzw)
      have hw : zw % N < N := Nat.mod_lt zw hN
      rw [sumPairDist_marg2 n A₁ A₂ (zw / N) hz, sumPairDist_marg2 n B₁ B₂ (zw % N) hw]
      simp only [Dist.push, Dist.convF2, Dist.prod, Ω, pairFn, fV1, fV2, fA1, fB1, fA2, fB2]
      change sumRangeNat (fun p => if (p / (N * N) / N ^^^ p % (N * N) / N) * N + (p / (N * N) % N ^^^ p % (N * N) % N) = zw
        then (A₁.w (p / (N * N) / N) * B₁.w (p / (N * N) % N)) * (A₂.w (p % (N * N) / N) * B₂.w (p % (N * N) % N)) else 0) ((N * N) * (N * N)) = _
      rw [sumRangeNat_prod (fun p1 p2 => if (p1 / N ^^^ p2 / N) * N + (p1 % N ^^^ p2 % N) = zw
        then (A₁.w (p1 / N) * B₁.w (p1 % N)) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) (N * N)]
      rw [sumRangeNat_prod (fun a1 b1 => sumRangeNat (fun p2 => if (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = zw
        then (A₁.w a1 * B₁.w b1) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N)) N N]
      have hinner : ∀ a1, a1 < N → ∀ b1, b1 < N →
          sumRangeNat (fun p2 => if (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = zw
            then (A₁.w a1 * B₁.w b1) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
          (A₁.w a1 * A₂.w (a1 ^^^ zw / N)) * (B₁.w b1 * B₂.w (b1 ^^^ zw % N)) := by
        intro a1 ha1 b1 hb1
        let p20 := (a1 ^^^ zw / N) * N + (b1 ^^^ zw % N)
        have ha20 : a1 ^^^ zw / N < N := xor_lt_pow_two ha1 hz
        have hb20 : b1 ^^^ zw % N < N := xor_lt_pow_two hb1 hw
        have hp20_lt : p20 < N * N := by
          have hm : ((a1 ^^^ zw / N) + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : (a1 ^^^ zw / N) + 1 ≤ N)
          rw [Nat.add_mul, Nat.one_mul] at hm; simp only [p20]; omega
        have hiff : ∀ p2, p2 < N * N → ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = zw ↔ p2 = p20) := by
          intro p2 hp2
          have ha2 : p2 / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)
          have hb2 : p2 % N < N := Nat.mod_lt p2 hN
          constructor
          · intro heq
            have d1 : ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) / N = a1 ^^^ p2 / N := by
              rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (xor_lt_pow_two hb1 hb2), Nat.add_zero]
            have m1 : ((a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N)) % N = b1 ^^^ p2 % N := by
              rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt (xor_lt_pow_two hb1 hb2)]
            have ha2_eq : p2 / N = a1 ^^^ zw / N := by rw [heq] at d1; rw [d1, xor_cancel_left]
            have hb2_eq : p2 % N = b1 ^^^ zw % N := by rw [heq] at m1; rw [m1, xor_cancel_left]
            have hrec : p2 / N * N + p2 % N = p2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod p2 N
            rw [← hrec, ha2_eq, hb2_eq]
          · intro heq; rw [heq]
            have d1 : p20 / N = a1 ^^^ zw / N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb20, Nat.add_zero]
            have m1 : p20 % N = b1 ^^^ zw % N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb20]
            rw [d1, m1, xor_cancel_left, xor_cancel_left, Nat.mul_comm]; exact Nat.div_add_mod zw N
        have hc : sumRangeNat (fun p2 => if (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) = zw
            then (A₁.w a1 * B₁.w b1) * (A₂.w (p2 / N) * B₂.w (p2 % N)) else 0) (N * N) =
            sumRangeNat (fun p2 => if p2 = p20 then (A₁.w a1 * A₂.w (a1 ^^^ zw / N)) * (B₁.w b1 * B₂.w (b1 ^^^ zw % N)) else 0) (N * N) := by
          apply sumRangeNat_congr; intro p2 hp2
          by_cases h : p2 = p20
          · have h1 := (hiff p2 hp2).mpr h
            rw [ite_pos' h1, ite_pos' h, h]
            have d1 : p20 / N = a1 ^^^ zw / N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb20, Nat.add_zero]
            have m1 : p20 % N = b1 ^^^ zw % N := by simp only [p20]; rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb20]
            rw [d1, m1]; ac_rfl
          · have h1 : (a1 ^^^ p2 / N) * N + (b1 ^^^ p2 % N) ≠ zw := fun he => h ((hiff p2 hp2).mp he)
            rw [ite_neg' h1, ite_neg' h]
        rw [hc, sumRangeNat_delta hp20_lt]
      rw [sumRangeNat_congr (fun a1 ha1 => sumRangeNat_congr (fun b1 hb1 => hinner a1 ha1 b1 hb1))]
      have hf : sumRangeNat (fun a1 => sumRangeNat (fun b1 => (A₁.w a1 * A₂.w (a1 ^^^ zw / N)) * (B₁.w b1 * B₂.w (b1 ^^^ zw % N))) N) N =
                sumRangeNat (fun a1 => (A₁.w a1 * A₂.w (a1 ^^^ zw / N)) * sumRangeNat (fun b1 => B₁.w b1 * B₂.w (b1 ^^^ zw % N)) N) N :=
        sumRangeNat_congr (fun a1 _ => sumRangeNat_mul_left _ _ _)
      rw [hf, sumRangeNat_mul_right]
    change _ = condEntNum M C
    rw [hU1V1S, hV1S, hcr]; omega
  -- (4) Assemble all 4 pieces! Every single `H(A₁), H(A₂), H(B₁), H(B₂), H(V₁), H(V₂), H(S)` cancels!
  have hP_U := (entNum_prod_bounds M (Dist.convF2 n A₁ B₁) (Dist.convF2 n A₂ B₂)).2
  have hJA := (sumPairDist_condEntNum_bounds M n A₁ A₂).1
  have hJB := (sumPairDist_condEntNum_bounds M n B₁ B₂).1
  have hΩD : (Ω.D : Int) = (A₁.D : Int) * (B₁.D : Int) * (A₂.D : Int) * (B₂.D : Int) := by
    change (((A₁.D * B₁.D) * (A₂.D * B₂.D) : Nat) : Int) = _; simp only [Int.natCast_mul]; ac_rfl
  have h12D : ((Dist.convF2 n A₁ B₁).D : Int) = (A₁.D : Int) * (B₁.D : Int) := Int.natCast_mul A₁.D B₁.D
  have h34D : ((Dist.convF2 n A₂ B₂).D : Int) = (A₂.D : Int) * (B₂.D : Int) := Int.natCast_mul A₂.D B₂.D
  have hAD : ((Dist.convF2 n A₁ A₂).D : Int) = (A₁.D : Int) * (A₂.D : Int) := Int.natCast_mul A₁.D A₂.D
  have hBD : ((Dist.convF2 n B₁ B₂).D : Int) = (B₁.D : Int) * (B₂.D : Int) := Int.natCast_mul B₁.D B₂.D
  have hJAD : ((sumPairDist n A₁ A₂).D : Int) = (A₁.D : Int) * (A₂.D : Int) := Int.natCast_mul A₁.D A₂.D
  have hJBD : ((sumPairDist n B₁ B₂).D : Int) = (B₁.D : Int) * (B₂.D : Int) := Int.natCast_mul B₁.D B₂.D
  have hmJA := Int.mul_le_mul_of_nonneg_left hJA (Int.mul_nonneg (Int.natCast_nonneg B₁.D) (Int.natCast_nonneg B₂.D))
  have hmJB := Int.mul_le_mul_of_nonneg_left hJB (Int.mul_nonneg (Int.natCast_nonneg A₁.D) (Int.natCast_nonneg A₂.D))
  dsimp only [I_cond]
  rw [h1_bij, h1_eq, hS_eq]
  have hI_eq : entNum M (Dist.prod (Dist.convF2 n A₁ B₁) (Dist.convF2 n A₂ B₂)) +
               entOf M Ω (pairFn N fV1 fS) (pairFn_lt hfV1 hfS) -
               entNum M (Dist.convF2 n (Dist.convF2 n A₁ A₂) (Dist.convF2 n B₁ B₂)) -
               entOf M Ω (pairFn N (pairFn N fU1 fV1) fS) (pairFn_lt (pairFn_lt hfU1 hfV1) hfS) =
               entNum M (Dist.prod (Dist.convF2 n A₁ B₁) (Dist.convF2 n A₂ B₂)) -
               entNum M (Dist.convF2 n (Dist.convF2 n A₁ A₂) (Dist.convF2 n B₁ B₂)) -
               condEntNum M (condConvF2 n (sumPairDist n A₁ A₂) (sumPairDist n B₁ B₂)) := by omega
  rw [hI_eq]
  unfold ruzsaNum condRuzsaNum
  rw [hAD, hBD, hJAD, hJBD]
  rw [h12D, h34D] at hP_U
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add] at hmJA hmJB
  -- Expand every term to canonical `(A₁, B₁, A₂, B₂)` ordering!
  have eΩ1 : ((A₁.D : Int) * (B₁.D : Int)) * ((A₂.D : Int) * (B₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
  have eΩ2 : ((B₁.D : Int) * (B₂.D : Int)) * ((A₁.D : Int) * (A₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
  have eΩ3 : ((A₁.D : Int) * (A₂.D : Int)) * ((B₁.D : Int) * (B₂.D : Int)) = (Ω.D : Int) := by rw [hΩD]; ac_rfl
  have eR1 : (A₂.D : Int) * (B₂.D : Int) * (2 * entNum M (Dist.convF2 n A₁ B₁) - (B₁.D : Int) * entNum M A₁ - (A₁.D : Int) * entNum M B₁) =
             2 * (((A₂.D : Int) * (B₂.D : Int)) * entNum M (Dist.convF2 n A₁ B₁)) -
             ((B₁.D : Int) * (B₂.D : Int)) * ((A₂.D : Int) * entNum M A₁) -
             ((A₁.D : Int) * (A₂.D : Int)) * ((B₂.D : Int) * entNum M B₁) := by
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : (A₂.D : Int) * (B₂.D : Int) * (2 * entNum M (Dist.convF2 n A₁ B₁)) = 2 * (((A₂.D : Int) * (B₂.D : Int)) * entNum M (Dist.convF2 n A₁ B₁)) := by ac_rfl
    have t2 : (A₂.D : Int) * (B₂.D : Int) * ((B₁.D : Int) * entNum M A₁) = ((B₁.D : Int) * (B₂.D : Int)) * ((A₂.D : Int) * entNum M A₁) := by ac_rfl
    have t3 : (A₂.D : Int) * (B₂.D : Int) * ((A₁.D : Int) * entNum M B₁) = ((A₁.D : Int) * (A₂.D : Int)) * ((B₂.D : Int) * entNum M B₁) := by ac_rfl
    rw [t1, t2, t3]
  have eR2 : (A₁.D : Int) * (B₁.D : Int) * (2 * entNum M (Dist.convF2 n A₂ B₂) - (B₂.D : Int) * entNum M A₂ - (A₂.D : Int) * entNum M B₂) =
             2 * (((A₁.D : Int) * (B₁.D : Int)) * entNum M (Dist.convF2 n A₂ B₂)) -
             ((B₁.D : Int) * (B₂.D : Int)) * ((A₁.D : Int) * entNum M A₂) -
             ((A₁.D : Int) * (A₂.D : Int)) * ((B₁.D : Int) * entNum M B₂) := by
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : (A₁.D : Int) * (B₁.D : Int) * (2 * entNum M (Dist.convF2 n A₂ B₂)) = 2 * (((A₁.D : Int) * (B₁.D : Int)) * entNum M (Dist.convF2 n A₂ B₂)) := by ac_rfl
    have t2 : (A₁.D : Int) * (B₁.D : Int) * ((B₂.D : Int) * entNum M A₂) = ((B₁.D : Int) * (B₂.D : Int)) * ((A₁.D : Int) * entNum M A₂) := by ac_rfl
    have t3 : (A₁.D : Int) * (B₁.D : Int) * ((A₂.D : Int) * entNum M B₂) = ((A₁.D : Int) * (A₂.D : Int)) * ((B₁.D : Int) * entNum M B₂) := by ac_rfl
    rw [t1, t2, t3]
  rw [eR1, eR2]; rw [eΩ1] at hP_U; rw [eΩ2] at hmJA; rw [eΩ3] at hmJB
  omega

/-! ## 3. Full Fiber-Averaged Entropic Balog–Szemerédi–Gowers (`entropic_bsg_f2`) -/

/-- Pushforward of `J : Dist (2^n * 2^n)` to `(A, A ⊕ B)` (`Dist (2^n * 2^n)`). -/
def pairToSumLeft (n : Nat) (J : Dist (2 ^ n * 2 ^ n)) : Dist (2 ^ n * 2 ^ n) where
  w := fun p => J.w (p / 2 ^ n * 2 ^ n + (p / 2 ^ n ^^^ p % 2 ^ n))
  D := J.D
  hD := J.hD
  hsum := by
    let N := 2 ^ n
    rw [sumRangeNat_prod (fun a z => J.w (a * N + (a ^^^ z))) N N]
    have hinner : ∀ a, a < N → sumRangeNat (fun z => J.w (a * N + (a ^^^ z))) N = sumRangeNat (fun b => J.w (a * N + b)) N := by
      intro a ha
      have hsh := sumRangeNat_xor_shift ha (fun b => J.w (a * N + b))
      have hcm : sumRangeNat (fun z => J.w (a * N + (a ^^^ z))) N = sumRangeNat (fun z => J.w (a * N + (z ^^^ a))) N :=
        sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
      rw [hcm, hsh]
    rw [sumRangeNat_congr hinner, ← sumRangeNat_prod (fun a b => J.w (a * N + b)) N N]
    have hc : sumRangeNat (fun p => J.w (p / N * N + p % N)) (N * N) = sumRangeNat J.w (N * N) :=
      sumRangeNat_congr (fun p _ => by
        have hrec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
        rw [hrec])
    rw [hc, J.hsum]

/-- Pushforward of `J : Dist (2^n * 2^n)` to `(B, A ⊕ B)` (`Dist (2^n * 2^n)`). -/
def pairToSumRight (n : Nat) (J : Dist (2 ^ n * 2 ^ n)) : Dist (2 ^ n * 2 ^ n) where
  w := fun p => J.w ((p / 2 ^ n ^^^ p % 2 ^ n) * 2 ^ n + p / 2 ^ n)
  D := J.D
  hD := J.hD
  hsum := by
    let N := 2 ^ n
    rw [sumRangeNat_prod (fun b z => J.w ((b ^^^ z) * N + b)) N N]
    have hinner : ∀ b, b < N → sumRangeNat (fun z => J.w ((b ^^^ z) * N + b)) N = sumRangeNat (fun a => J.w (a * N + b)) N := by
      intro b hb
      have hsh := sumRangeNat_xor_shift hb (fun a => J.w (a * N + b))
      have hcm : sumRangeNat (fun z => J.w ((b ^^^ z) * N + b)) N = sumRangeNat (fun z => J.w ((z ^^^ b) * N + b)) N :=
        sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
      rw [hcm, hsh]
    rw [sumRangeNat_congr hinner, sumRangeNat_swap, ← sumRangeNat_prod (fun a b => J.w (a * N + b)) N N]
    have hc : sumRangeNat (fun p => J.w (p / N * N + p % N)) (N * N) = sumRangeNat J.w (N * N) :=
      sumRangeNat_congr (fun p _ => by
        have hrec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
        rw [hrec])
    rw [hc, J.hsum]

theorem pairToSumLeft_marg2_w (n : Nat) (J : Dist (2 ^ n * 2 ^ n)) {z : Nat} (hz : z < 2 ^ n) :
    (Dist.marg2 (pairToSumLeft n J)).w z = sumRangeNat (fun a => J.w (a * 2 ^ n + (a ^^^ z))) (2 ^ n) := by
  let N := 2 ^ n; have hN : 0 < N := Nat.pow_pos (by omega)
  simp only [Dist.marg2, pairToSumLeft]
  exact sumRangeNat_congr (fun a _ => by
    have hd : (a * N + z) / N = a := by rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
    have hm : (a * N + z) % N = z := by rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
    rw [hd, hm])

theorem pairToSumRight_marg2_w (n : Nat) (J : Dist (2 ^ n * 2 ^ n)) {z : Nat} (hz : z < 2 ^ n) :
    (Dist.marg2 (pairToSumRight n J)).w z = (Dist.marg2 (pairToSumLeft n J)).w z := by
  let N := 2 ^ n; have hN : 0 < N := Nat.pow_pos (by omega)
  rw [pairToSumLeft_marg2_w n J hz]
  simp only [Dist.marg2, pairToSumRight]
  have hc : sumRangeNat (fun b => J.w (((b * N + z) / N ^^^ (b * N + z) % N) * N + (b * N + z) / N)) N =
            sumRangeNat (fun b => J.w ((b ^^^ z) * N + b)) N :=
    sumRangeNat_congr (fun b _ => by
      have hd : (b * N + z) / N = b := by rw [Nat.mul_comm b N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
      have hm : (b * N + z) % N = z := by rw [Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
      rw [hd, hm])
  rw [hc]
  exact sumRangeNat_eq_of_bij (n := N) _ _ (fun b => b ^^^ z) (fun a => a ^^^ z)
    (fun _ hb => xor_lt_pow_two hb hz) (fun _ ha => xor_lt_pow_two ha hz)
    (fun b _ => xor_cancel_right b z) (fun a _ => xor_cancel_right a z)
    (fun b _ => by rw [xor_cancel_right])

theorem pairToSumLeft_entNum (M n : Nat) (J : Dist (2 ^ n * 2 ^ n)) :
    entNum M (pairToSumLeft n J) = entNum M J := by
  let N := 2 ^ n; have hN : 0 < N := Nat.pow_pos (by omega)
  exact entNum_eq_of_bij M (pairToSumLeft n J) J
    (fun p => p / N * N + (p / N ^^^ p % N)) (fun p => p / N * N + (p / N ^^^ p % N)) rfl
    (fun p hp => by
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two hx (Nat.mod_lt p hN)
      have hm : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
      rw [Nat.add_mul, Nat.one_mul] at hm; show _ < N * N; omega)
    (fun p hp => by
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two hx (Nat.mod_lt p hN)
      have hm : (p / N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
      rw [Nat.add_mul, Nat.one_mul] at hm; show _ < N * N; omega)
    (fun p hp => by
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) (Nat.mod_lt p hN)
      have hd : (p / N * N + (p / N ^^^ p % N)) / N = p / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hxy, Nat.add_zero]
      have hm : (p / N * N + (p / N ^^^ p % N)) % N = p / N ^^^ p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
      rw [hd, hm, xor_cancel_left, Nat.mul_comm]; exact Nat.div_add_mod p N)
    (fun p hp => by
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) (Nat.mod_lt p hN)
      have hd : (p / N * N + (p / N ^^^ p % N)) / N = p / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hxy, Nat.add_zero]
      have hm : (p / N * N + (p / N ^^^ p % N)) % N = p / N ^^^ p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
      rw [hd, hm, xor_cancel_left, Nat.mul_comm]; exact Nat.div_add_mod p N)
    (fun _ _ => rfl)

theorem pairToSumRight_entNum (M n : Nat) (J : Dist (2 ^ n * 2 ^ n)) :
    entNum M (pairToSumRight n J) = entNum M J := by
  let N := 2 ^ n; have hN : 0 < N := Nat.pow_pos (by omega)
  exact entNum_eq_of_bij M (pairToSumRight n J) J
    (fun p => (p / N ^^^ p % N) * N + p / N) (fun p => p % N * N + (p / N ^^^ p % N)) rfl
    (fun p hp => by
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two hx (Nat.mod_lt p hN)
      have hm : ((p / N ^^^ p % N) + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega : (p / N ^^^ p % N) + 1 ≤ N)
      rw [Nat.add_mul, Nat.one_mul] at hm; show _ < N * N; omega)
    (fun p hp => by
      have hy : p % N < N := Nat.mod_lt p hN
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) hy
      have hm : (p % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N hy
      rw [Nat.add_mul, Nat.one_mul] at hm; show _ < N * N; omega)
    (fun p hp => by
      have hx : p / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      have hd : ((p / N ^^^ p % N) * N + p / N) / N = p / N ^^^ p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, Nat.add_zero]
      have hm : ((p / N ^^^ p % N) * N + p / N) % N = p / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
      rw [hd, hm, Nat.xor_comm (p / N ^^^ p % N), xor_cancel_left, Nat.mul_comm]; exact Nat.div_add_mod p N)
    (fun p hp => by
      have hxy : p / N ^^^ p % N < N := xor_lt_pow_two (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)) (Nat.mod_lt p hN)
      have hd : (p % N * N + (p / N ^^^ p % N)) / N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hxy, Nat.add_zero]
      have hm : (p % N * N + (p / N ^^^ p % N)) % N = p / N ^^^ p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
      rw [hd, hm, Nat.xor_comm (p / N), xor_cancel_left, Nat.mul_comm]; exact Nat.div_add_mod p N)
    (fun _ _ => rfl)

/-- **Full Fiber-Averaged Entropic Balog–Szemerédi–Gowers Theorem (`entropic_bsg_f2`):**
    For ANY joint distribution `J : Dist (2^n * 2^n)` of `(A, B)`, let `JL := pairToSumLeft n J`
    (`(A, A ⊕ B)`), `JR := pairToSumRight n J` (`(B, A ⊕ B)`), `Z := marg2 JL` (`A ⊕ B`),
    `W z := Z.w z`, `W' z := if 0 < W z then W z else 1`, `QW := prodRangeNat W' (2^n)`.
    Then:
    `∑_{z : W z > 0} prodExcept W' (2^n) z * ruzsaNum M n (cond2 JL z) (cond2 JR z)`
    `≤ QW * (6 * (H(A) + H(B) - H(A, B)) + 4 * H(Z) - 2 * H(A) - 2 * H(B) + 40 * J.D)`!!
    Equivalently:
    `∑_{z : W z > 0} (W z / J.D) * d_M[A|_z; B|_z] ≤ 3 I_M(A : B) + 2 H_M[Z] - H_M[A] - H_M[B] + 20/M`!! -/
theorem entropic_bsg_f2 (M n : Nat) (J : Dist (2 ^ n * 2 ^ n)) :
    let N := 2 ^ n
    let JL := pairToSumLeft n J
    let JR := pairToSumRight n J
    let Z := Dist.marg2 JL
    let W' : Nat → Nat := fun z => if 0 < Z.w z then Z.w z else 1
    let QW : Nat := prodRangeNat W' N
    sumRange (fun z =>
      if hL : 0 < (Dist.marg2 JL).w z then
        if hR : 0 < (Dist.marg2 JR).w z then
          (prodExcept W' N z : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR)
        else 0
      else 0) N ≤
    (QW : Int) * (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) -
                  6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) := by
  intro N JL JR Z W' QW
  have hN : 0 < N := Nat.pow_pos (by omega)
  let Ω := condIndepCopy n J
  have hQW_pos : 0 < QW := by
    have hpos : ∀ m, m ≤ N → 0 < prodRangeNat W' m := by
      intro m hm; induction m with
      | zero => simp [prodRangeNat]
      | succ k ih =>
          simp only [prodRangeNat]
          apply Nat.mul_pos (ih (by omega))
          by_cases h : 0 < Z.w k <;> simp only [W', h, ↓reduceIte] <;> omega
    exact hpos N (Nat.le_refl N)
  have hW_eq_cond : ∀ z, z < N → Z.w z = sumRangeNat (fun a => J.w (a * N + (a ^^^ z))) N :=
    fun z hz => pairToSumLeft_marg2_w n J hz
  have hW'_eq : ∀ z, z < N → W' z = (if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ z))) N
                                     then sumRangeNat (fun a => J.w (a * N + (a ^^^ z))) N else 1) := by
    intro z hz; simp only [W', hW_eq_cond z hz]
  have hpe_eq : ∀ z, z < N → prodExcept W' N z =
      prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N
                           then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z := by
    intro z _
    unfold prodExcept
    exact prodRangeNat_congr (fun i hi => by by_cases hiz : i = z <;> simp [hiz, hW'_eq i hi])
  have hQW_eq : QW = prodRangeNat (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N
                                            then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N :=
    prodRangeNat_congr (fun z hz => hW'_eq z hz)
  have hΩD : Ω.D = J.D * QW := by change J.D * _ = J.D * QW; rw [hQW_eq]
  -- Unpack `entropic_bsg_core_f2 M n J`!
  have hcore := entropic_bsg_core_f2 M n J
  dsimp only [] at hcore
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
  -- (1) Identify the 4 marginals of `Ω` as exact `QW`-scalings of `marg1 J` and `marg2 J`!
  have hA1_w : ∀ a, a < N → (Dist.push Ω fA1 hfA1).w a = QW * (Dist.marg1 J).w a := by
    intro a ha
    simp only [Dist.push, Ω, condIndepCopy, fA1, Dist.marg1]
    rw [sumRangeNat_prod (fun aa z => if aa / N = a then J.w (aa / N * N + (aa / N ^^^ z)) * J.w (aa % N * N + (aa % N ^^^ z)) *
        prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) (N * N) N]
    rw [sumRangeNat_prod (fun a1 a2 => sumRangeNat (fun z => if a1 = a then J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) *
        prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) N) N N]
    have houter : ∀ a1, a1 < N →
        sumRangeNat (fun a2 => sumRangeNat (fun z => if a1 = a then J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) *
          prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) N) N =
        if a1 = a then QW * sumRangeNat (fun b => J.w (a * N + b)) N else 0 := by
      intro a1 _
      by_cases h1 : a1 = a
      · subst h1; simp only [↓reduceIte]
        rw [sumRangeNat_swap]
        have hz_t : ∀ z, z < N →
            sumRangeNat (fun a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) *
              prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z) N =
            QW * J.w (a1 * N + (a1 ^^^ z)) := by
          intro z hz
          rw [sumRangeNat_mul_right, sumRangeNat_mul_left, ← hpe_eq z hz]
          by_cases hWz : 0 < Z.w z
          · have hpe := mul_prodExcept W' hz
            have hW'z : W' z = Z.w z := by simp only [W', hWz, ↓reduceIte]
            rw [hW'z] at hpe; rw [← hW_eq_cond z hz]
            calc J.w (a1 * N + (a1 ^^^ z)) * Z.w z * prodExcept W' N z
                = (Z.w z * prodExcept W' N z) * J.w (a1 * N + (a1 ^^^ z)) := by ac_rfl
              _ = QW * J.w (a1 * N + (a1 ^^^ z)) := by rw [hpe]
          · have hZ0 : Z.w z = 0 := by omega
            have hJ0 : J.w (a1 * N + (a1 ^^^ z)) = 0 := by
              have hmem := sumRangeNat_le_of_mem (f := fun x => J.w (x * N + (x ^^^ z))) ha
              rw [← hW_eq_cond z hz, hZ0] at hmem; omega
            simp [hJ0]
        rw [sumRangeNat_congr hz_t, sumRangeNat_mul_left]; congr 1
        have hsh := sumRangeNat_xor_shift ha (fun b => J.w (a1 * N + b))
        have hcm : sumRangeNat (fun z => J.w (a1 * N + (a1 ^^^ z))) N = sumRangeNat (fun z => J.w (a1 * N + (z ^^^ a1))) N :=
          sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
        rw [hcm, hsh]
      · simp only [h1, ↓reduceIte]
        rw [sumRangeNat_congr (g := fun _ => 0) (fun _ _ => sumRangeNat_zero N), sumRangeNat_zero]
    rw [sumRangeNat_congr houter, sumRangeNat_delta ha]
  have hA2_w : ∀ a, a < N → (Dist.push Ω fA2 hfA2).w a = QW * (Dist.marg1 J).w a := by
    intro a ha
    have heq : (Dist.push Ω fA2 hfA2).w a = (Dist.push Ω fA1 hfA1).w a := by
      simp only [Dist.push, Ω, condIndepCopy, fA1, fA2]
      exact sumRangeNat_eq_of_bij (n := (N * N) * N) _ _
        (fun p => (p / N % N * N + p / N / N) * N + p % N)
        (fun p => (p / N % N * N + p / N / N) * N + p % N)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have ha2 : p / N % N < N := Nat.mod_lt _ hN
          have hz : p % N < N := Nat.mod_lt p hN
          have hm1 : (p / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N ha2
          have hm2 : (p / N % N * N + p / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by rw [Nat.succ_mul] at hm1; omega)
          rw [Nat.succ_mul] at hm2; omega)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have ha2 : p / N % N < N := Nat.mod_lt _ hN
          have hz : p % N < N := Nat.mod_lt p hN
          have hm1 : (p / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N ha2
          have hm2 : (p / N % N * N + p / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by rw [Nat.succ_mul] at hm1; omega)
          rw [Nat.succ_mul] at hm2; omega)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hz : p % N < N := Nat.mod_lt p hN
          have d1 : ((p / N % N * N + p / N / N) * N + p % N) / N = p / N % N * N + p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : ((p / N % N * N + p / N / N) * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (p / N % N * N + p / N / N) / N = p / N % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt ha1, Nat.add_zero]
          have m2 : (p / N % N * N + p / N / N) % N = p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1]
          rw [d1, m1, d2, m2]
          have r1 : p / N / N * N + p / N % N = p / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (p / N) N
          rw [r1, Nat.mul_comm]; exact Nat.div_add_mod p N)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hz : p % N < N := Nat.mod_lt p hN
          have d1 : ((p / N % N * N + p / N / N) * N + p % N) / N = p / N % N * N + p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : ((p / N % N * N + p / N / N) * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (p / N % N * N + p / N / N) / N = p / N % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt ha1, Nat.add_zero]
          have m2 : (p / N % N * N + p / N / N) % N = p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1]
          rw [d1, m1, d2, m2]
          have r1 : p / N / N * N + p / N % N = p / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (p / N) N
          rw [r1, Nat.mul_comm]; exact Nat.div_add_mod p N)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hz : p % N < N := Nat.mod_lt p hN
          have d1 : ((p / N % N * N + p / N / N) * N + p % N) / N = p / N % N * N + p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : ((p / N % N * N + p / N / N) * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (p / N % N * N + p / N / N) / N = p / N % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt ha1, Nat.add_zero]
          have m2 : (p / N % N * N + p / N / N) % N = p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1]
          rw [d1, m1, d2, m2]
          by_cases h : p / N % N = a
          · rw [ite_pos' h, ite_pos' h, Nat.mul_comm (J.w (p / N % N * N + (p / N % N ^^^ p % N))) (J.w (p / N / N * N + (p / N / N ^^^ p % N)))]
          · rw [ite_neg' h, ite_neg' h])
    rw [heq, hA1_w a ha]
  have hB1_w : ∀ b, b < N → (Dist.push Ω fB1 hfB1).w b = QW * (Dist.marg2 J).w b := by
    intro b hb
    simp only [Dist.push, Ω, condIndepCopy, fB1, fA1, fZ, Dist.marg2]
    rw [sumRangeNat_prod (fun aa z => if aa / N ^^^ z = b then J.w (aa / N * N + (aa / N ^^^ z)) * J.w (aa % N * N + (aa % N ^^^ z)) *
        prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) (N * N) N]
    rw [sumRangeNat_prod (fun a1 a2 => sumRangeNat (fun z => if a1 ^^^ z = b then J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) *
        prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) N) N N]
    rw [← sumRangeNat_mul_left]
    apply sumRangeNat_congr; intro a1 ha1
    rw [sumRangeNat_swap]
    have hinner : ∀ z, z < N →
        sumRangeNat (fun a2 => if a1 ^^^ z = b then J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) *
          prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) N =
        if z = a1 ^^^ b then QW * J.w (a1 * N + b) else 0 := by
      intro z hz
      have hiff : a1 ^^^ z = b ↔ z = a1 ^^^ b := ⟨fun h => by rw [← h, xor_cancel_left], fun h => by rw [h, xor_cancel_left]⟩
      by_cases h : z = a1 ^^^ b
      · have h1 := hiff.mpr h
        rw [ite_pos' h]
        have hif : sumRangeNat (fun a2 => if a1 ^^^ z = b then J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) *
            prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z else 0) N =
            sumRangeNat (fun a2 => J.w (a1 * N + b) * J.w (a2 * N + (a2 ^^^ z)) *
            prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z) N :=
          sumRangeNat_congr (fun a2 _ => by rw [ite_pos' h1, h1])
        rw [hif, sumRangeNat_mul_right, sumRangeNat_mul_left, ← hpe_eq z hz]
        by_cases hWz : 0 < Z.w z
        · have hpe := mul_prodExcept W' hz
          have hW'z : W' z = Z.w z := by simp only [W', hWz, ↓reduceIte]
          rw [hW'z] at hpe; rw [← hW_eq_cond z hz]
          calc J.w (a1 * N + b) * Z.w z * prodExcept W' N z
              = (Z.w z * prodExcept W' N z) * J.w (a1 * N + b) := by ac_rfl
            _ = QW * J.w (a1 * N + b) := by rw [hpe]
        · have hZ0 : Z.w z = 0 := by omega
          have hJ0 : J.w (a1 * N + b) = 0 := by
            have hmem := sumRangeNat_le_of_mem (f := fun x => J.w (x * N + (x ^^^ z))) ha1
            rw [h1, ← hW_eq_cond z hz, hZ0] at hmem; omega
          simp [hJ0]
      · have h1 : a1 ^^^ z ≠ b := fun he => h (hiff.mp he)
        simp only [h1, h, ↓reduceIte, sumRangeNat_zero]
    rw [sumRangeNat_congr hinner, sumRangeNat_delta (xor_lt_pow_two ha1 hb)]
  have hB2_w : ∀ b, b < N → (Dist.push Ω fB2 hfB2).w b = QW * (Dist.marg2 J).w b := by
    intro b hb
    have heq : (Dist.push Ω fB2 hfB2).w b = (Dist.push Ω fB1 hfB1).w b := by
      simp only [Dist.push, Ω, condIndepCopy, fB1, fB2, fA1, fA2, fZ]
      exact sumRangeNat_eq_of_bij (n := (N * N) * N) _ _
        (fun p => (p / N % N * N + p / N / N) * N + p % N)
        (fun p => (p / N % N * N + p / N / N) * N + p % N)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have ha2 : p / N % N < N := Nat.mod_lt _ hN
          have hz : p % N < N := Nat.mod_lt p hN
          have hm1 : (p / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N ha2
          have hm2 : (p / N % N * N + p / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by rw [Nat.succ_mul] at hm1; omega)
          rw [Nat.succ_mul] at hm2; omega)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have ha2 : p / N % N < N := Nat.mod_lt _ hN
          have hz : p % N < N := Nat.mod_lt p hN
          have hm1 : (p / N % N + 1) * N ≤ N * N := Nat.mul_le_mul_right N ha2
          have hm2 : (p / N % N * N + p / N / N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right N (by rw [Nat.succ_mul] at hm1; omega)
          rw [Nat.succ_mul] at hm2; omega)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hz : p % N < N := Nat.mod_lt p hN
          have d1 : ((p / N % N * N + p / N / N) * N + p % N) / N = p / N % N * N + p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : ((p / N % N * N + p / N / N) * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (p / N % N * N + p / N / N) / N = p / N % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt ha1, Nat.add_zero]
          have m2 : (p / N % N * N + p / N / N) % N = p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1]
          rw [d1, m1, d2, m2]
          have r1 : p / N / N * N + p / N % N = p / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (p / N) N
          rw [r1, Nat.mul_comm]; exact Nat.div_add_mod p N)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hz : p % N < N := Nat.mod_lt p hN
          have d1 : ((p / N % N * N + p / N / N) * N + p % N) / N = p / N % N * N + p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : ((p / N % N * N + p / N / N) * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (p / N % N * N + p / N / N) / N = p / N % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt ha1, Nat.add_zero]
          have m2 : (p / N % N * N + p / N / N) % N = p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1]
          rw [d1, m1, d2, m2]
          have r1 : p / N / N * N + p / N % N = p / N := by rw [Nat.mul_comm]; exact Nat.div_add_mod (p / N) N
          rw [r1, Nat.mul_comm]; exact Nat.div_add_mod p N)
        (fun p hp => by
          have h1 : p / N < N * N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
          have ha1 : p / N / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hz : p % N < N := Nat.mod_lt p hN
          have d1 : ((p / N % N * N + p / N / N) * N + p % N) / N = p / N % N * N + p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : ((p / N % N * N + p / N / N) * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (p / N % N * N + p / N / N) / N = p / N % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt ha1, Nat.add_zero]
          have m2 : (p / N % N * N + p / N / N) % N = p / N / N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1]
          rw [d1, m1, d2, m2]
          by_cases h : p / N % N ^^^ p % N = b
          · rw [ite_pos' h, ite_pos' h, Nat.mul_comm (J.w (p / N % N * N + (p / N % N ^^^ p % N))) (J.w (p / N / N * N + (p / N / N ^^^ p % N)))]
          · rw [ite_neg' h, ite_neg' h])
    rw [heq, hB1_w b hb]
  -- (2) Lower bound `entNum M Ω ≥ QW * (2 * entNum M J - entNum M Z) - 4 * J.D * QW` via chain rule on `(A₁, A₂ | Z)`!
  have hΩ_ge : (QW : Int) * (2 * entNum M J - entNum M Z) - 4 * (J.D : Int) * (QW : Int) ≤ entNum M Ω := by
    have hcr := entNum_chain_rule M Ω
    -- marg2 Ω = Z scaled by QW!
    have hm2_w : ∀ z, z < N → (Dist.marg2 Ω).w z = QW * Z.w z := by
      intro z hz
      simp only [Dist.marg2, Ω, condIndepCopy]
      have hpre : sumRangeNat (fun aa =>
          J.w ((aa * N + z) / N / N * N + ((aa * N + z) / N / N ^^^ (aa * N + z) % N)) *
          J.w ((aa * N + z) / N % N * N + ((aa * N + z) / N % N ^^^ (aa * N + z) % N)) *
          prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N ((aa * N + z) % N)) (N * N) =
          sumRangeNat (fun aa =>
          J.w (aa / N * N + (aa / N ^^^ z)) * J.w (aa % N * N + (aa % N ^^^ z)) * prodExcept W' N z) (N * N) :=
        sumRangeNat_congr (fun aa _ => by
          have d1 : (aa * N + z) / N = aa := by rw [Nat.mul_comm aa N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : (aa * N + z) % N = z := by rw [Nat.mul_comm aa N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          rw [d1, m1, ← hpe_eq z hz])
      rw [hpre, sumRangeNat_prod (fun a1 a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) * prodExcept W' N z) N N]
      have h1 : sumRangeNat (fun a1 => sumRangeNat (fun a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) * prodExcept W' N z) N) N =
                Z.w z * Z.w z * prodExcept W' N z := by
        have hc : sumRangeNat (fun a1 => sumRangeNat (fun a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) * prodExcept W' N z) N) N =
                  sumRangeNat (fun a1 => J.w (a1 * N + (a1 ^^^ z)) * (Z.w z * prodExcept W' N z)) N := by
          apply sumRangeNat_congr; intro a1 _
          rw [sumRangeNat_mul_right, sumRangeNat_mul_left, ← hW_eq_cond z hz, Nat.mul_assoc]
        rw [hc, sumRangeNat_mul_right, ← hW_eq_cond z hz, Nat.mul_assoc]
      rw [h1]
      by_cases hWz : 0 < Z.w z
      · have hpe := mul_prodExcept W' hz
        have hW'z : W' z = Z.w z := by simp only [W', hWz, ↓reduceIte]
        rw [hW'z] at hpe
        calc Z.w z * Z.w z * prodExcept W' N z = (Z.w z * prodExcept W' N z) * Z.w z := by ac_rfl
           _ = QW * Z.w z := by rw [hpe]
      · have hZ0 : Z.w z = 0 := by omega
        simp [hZ0]
    have hm2_ge := (entNum_scale M QW hQW_pos Z (Dist.marg2 Ω) hm2_w).1
    -- condEntNum M Ω ≥ 2 * QW * condEntNum M JL - 3 * J.D * QW!
    have hcond_ge : 2 * (QW : Int) * condEntNum M JL - 3 * (J.D : Int) * (QW : Int) ≤ condEntNum M Ω := by
      rw [condEntNum_eq_sum_fibers M Ω, condEntNum_eq_sum_fibers M JL]
      have hR : 2 * (QW : Int) * sumRange (fun z => if h : 0 < (Dist.marg2 JL).w z then entNum M (Dist.cond2 JL z h) else 0) N -
                3 * (J.D : Int) * (QW : Int) =
                sumRange (fun z => (if h : 0 < Z.w z then 2 * (QW : Int) * entNum M (Dist.cond2 JL z h) else 0) - 3 * (Z.w z : Int) * (QW : Int)) N := by
        rw [sumRange_sub, ← sumRange_mul_left]
        congr 1
        · apply sumRange_congr; intro z _
          show 2 * (QW : Int) * (if h : 0 < Z.w z then entNum M (Dist.cond2 JL z h) else 0) = _
          by_cases h : 0 < Z.w z
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]; omega
        · have hc : sumRange (fun z => 3 * (Z.w z : Int) * (QW : Int)) N = sumRange (fun z => (Z.w z : Int) * (3 * (QW : Int))) N :=
            sumRange_congr (fun z _ => by ac_rfl)
          have hZD : Z.D = J.D := rfl
          rw [hc, sumRange_mul_right, sumRange_ofNat, Z.hsum, hZD]; ac_rfl
      rw [hR]
      apply sumRange_le; intro z hz
      by_cases hWz : 0 < Z.w z
      · have hposΩ : 0 < (Dist.marg2 Ω).w z := by rw [hm2_w z hz]; exact Nat.mul_pos hQW_pos hWz
        simp only [hWz, hposΩ, ↓reduceDIte]
        -- Fiber `cond2 Ω z` is `(cond2 JL z).prod (cond2 JL z)` scaled by `prodExcept W' N z`!
        let Az := Dist.cond2 JL z hWz
        let Pz := Dist.prod Az Az
        have hpe_pos : 0 < prodExcept W' N z := by
          have hpe := mul_prodExcept W' hz
          by_cases h0 : prodExcept W' N z = 0
          · rw [h0, Nat.mul_zero] at hpe; omega
          · omega
        have hfw : ∀ aa, aa < N * N → (Dist.cond2 Ω z hposΩ).w aa = prodExcept W' N z * Pz.w aa := by
          intro aa haa
          have ha1 : aa / N < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact haa)
          have ha2 : aa % N < N := Nat.mod_lt aa hN
          simp only [Dist.cond2, Ω, condIndepCopy, Pz, Dist.prod, Az, JL, pairToSumLeft]
          have d1 : (aa * N + z) / N = aa := by rw [Nat.mul_comm aa N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : (aa * N + z) % N = z := by rw [Nat.mul_comm aa N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : (aa / N * N + z) / N = aa / N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m2 : (aa / N * N + z) % N = z := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d3 : (aa % N * N + z) / N = aa % N := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m3 : (aa % N * N + z) % N = z := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          rw [d1, m1, d2, m2, d3, m3, ← hpe_eq z hz]; ac_rfl
        have hsc := (entNum_scale M (prodExcept W' N z) hpe_pos Pz (Dist.cond2 Ω z hposΩ) hfw).1
        have hpr := (entNum_prod_bounds M Az Az).1
        have hpe_mul : prodExcept W' N z * Z.w z = QW := by
          have hpe := mul_prodExcept W' hz
          have hW'z : W' z = Z.w z := by simp only [W', hWz, ↓reduceIte]
          rw [hW'z, Nat.mul_comm] at hpe; exact hpe
        have hPzD : (Pz.D : Int) = (Z.w z : Int) * (Z.w z : Int) := Int.natCast_mul (Z.w z) (Z.w z)
        have hm := Int.mul_le_mul_of_nonneg_left hpr (Int.natCast_nonneg (prodExcept W' N z))
        rw [Int.mul_sub, Int.mul_add] at hm
        have hpe_int : (prodExcept W' N z : Int) * (Z.w z : Int) = (QW : Int) := by exact_mod_cast hpe_mul
        have e1 : (prodExcept W' N z : Int) * ((Z.w z : Int) * entNum M Az) = (QW : Int) * entNum M Az := by
          rw [← Int.mul_assoc, hpe_int]
        have e2 : (prodExcept W' N z : Int) * ((Z.w z : Int) * (Z.w z : Int)) = (Z.w z : Int) * (QW : Int) := by
          calc (prodExcept W' N z : Int) * ((Z.w z : Int) * (Z.w z : Int))
              = (Z.w z : Int) * ((prodExcept W' N z : Int) * (Z.w z : Int)) := by ac_rfl
            _ = (Z.w z : Int) * (QW : Int) := by rw [hpe_int]
        have hAzD : Az.D = Z.w z := rfl
        have e3 : 2 * (QW : Int) * entNum M Az = 2 * ((QW : Int) * entNum M Az) := by ac_rfl
        have e4 : 3 * (Z.w z : Int) * (QW : Int) = 3 * ((Z.w z : Int) * (QW : Int)) := by ac_rfl
        have hnn : (0 : Int) ≤ (Z.w z : Int) * (QW : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg (Z.w z)) (Int.natCast_nonneg QW)
        rw [hAzD] at hm
        change _ ≤ (prodExcept W' N z : Int) * entNum M Pz at hm
        rw [hPzD, e2] at hsc; rw [e1, e2] at hm
        rw [e3, e4]
        omega
      · have hZ0 : Z.w z = 0 := by omega
        have hnotΩ : ¬ 0 < (Dist.marg2 Ω).w z := by rw [hm2_w z hz, hZ0, Nat.mul_zero]; omega
        simp [hnotΩ, hZ0]
    have hcrJL := entNum_chain_rule M JL
    rw [pairToSumLeft_entNum] at hcrJL
    change entNum M J = entNum M Z + condEntNum M JL at hcrJL
    have hZD : Z.D = J.D := rfl
    rw [hZD] at hm2_ge
    have hmulQW_eq : 2 * (QW : Int) * condEntNum M JL = 2 * (QW : Int) * entNum M J - 2 * (QW : Int) * entNum M Z := by
      have : condEntNum M JL = entNum M J - entNum M Z := by omega
      rw [this, Int.mul_sub]
    have eZ : 2 * (QW : Int) * entNum M Z = 2 * ((QW : Int) * entNum M Z) := by ac_rfl
    have e1 : (QW : Int) * (2 * entNum M J - entNum M Z) = 2 * (QW : Int) * entNum M J - (QW : Int) * entNum M Z := by
      rw [Int.mul_sub]; congr 1; ac_rfl
    have e2 : 4 * (J.D : Int) * (QW : Int) = 3 * (J.D : Int) * (QW : Int) + (QW : Int) * (J.D : Int) := by
      have a1 : (QW : Int) * (J.D : Int) = (J.D : Int) * (QW : Int) := Int.mul_comm _ _
      have a2 : 3 * (J.D : Int) * (QW : Int) = 3 * ((J.D : Int) * (QW : Int)) := by ac_rfl
      have a3 : 4 * (J.D : Int) * (QW : Int) = 4 * ((J.D : Int) * (QW : Int)) := by ac_rfl
      omega
    rw [eZ] at hmulQW_eq
    omega
  -- (3) Connect `sumRange (prodExcept W' z * ruzsaNum(Az, Bz))` to `2 * entOf M Ω fW - 2 * QW * condEntNum M JL`!
  -- Pushforward `(fW, fZ)` of `Ω` has `cond2` at `z` equal to `(convF2 Az Bz)` scaled by `prodExcept W' N z`!
  let WZ : Dist (N * N) := Dist.push Ω (pairFn N fW fZ) (pairFn_lt hfW hfZ)
  have hWZ_m2 : ∀ z, z < N → (Dist.marg2 WZ).w z = QW * Z.w z := by
    intro z hz
    simp only [Dist.marg2, Dist.push, WZ, pairFn, fZ]
    rw [sumRangeNat_swap]
    have hinner : ∀ p, p < (N * N) * N →
        sumRangeNat (fun w => if fW p * N + p % N = w * N + z then Ω.w p else 0) N =
        if p % N = z then Ω.w p else 0 := by
      intro p hp
      have hpw := hfW p hp; have hpz := Nat.mod_lt p hN
      have hiff : ∀ w, w < N → (fW p * N + p % N = w * N + z ↔ w = fW p ∧ p % N = z) := by
        intro w _
        constructor
        · intro heq
          have d1 : (fW p * N + p % N) / N = fW p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpz, Nat.add_zero]
          have d2 : (w * N + z) / N = w := by rw [Nat.mul_comm w N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : (fW p * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hpz]
          have m2 : (w * N + z) % N = z := by rw [Nat.mul_comm w N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          exact ⟨by rw [← d1, ← d2, heq], by rw [← m1, ← m2, heq]⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      by_cases hpz_eq : p % N = z
      · rw [ite_pos' hpz_eq]
        have hc : sumRangeNat (fun w => if fW p * N + p % N = w * N + z then Ω.w p else 0) N =
                  sumRangeNat (fun w => if w = fW p then Ω.w p else 0) N :=
          sumRangeNat_congr (fun w hw => by
            by_cases hw_eq : w = fW p
            · have h1 := (hiff w hw).mpr ⟨hw_eq, hpz_eq⟩; rw [ite_pos' h1, ite_pos' hw_eq]
            · have h1 : fW p * N + p % N ≠ w * N + z := fun he => hw_eq ((hiff w hw).mp he).1
              rw [ite_neg' h1, ite_neg' hw_eq])
        rw [hc, sumRangeNat_delta hpw]
      · rw [ite_neg' hpz_eq]
        rw [sumRangeNat_congr (g := fun _ => 0) (fun w hw => by
          have h1 : fW p * N + p % N ≠ w * N + z := fun he => hpz_eq ((hiff w hw).mp he).2
          rw [ite_neg' h1]), sumRangeNat_zero]
    change sumRangeNat (fun p => sumRangeNat (fun w => if fW p * N + p % N = w * N + z then Ω.w p else 0) N) ((N * N) * N) = _
    rw [sumRangeNat_congr hinner]
    have hrec_sum : sumRangeNat (fun p => if p % N = z then Ω.w p else 0) ((N * N) * N) =
                    sumRangeNat (fun p => if p % N = z then Ω.w (p / N * N + p % N) else 0) ((N * N) * N) :=
      sumRangeNat_congr (fun p _ => by
        have hrec : p / N * N + p % N = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p N
        rw [hrec])
    rw [hrec_sum, sumRangeNat_prod (fun aa z' => if z' = z then Ω.w (aa * N + z') else 0) (N * N) N]
    have hswap : sumRangeNat (fun aa => sumRangeNat (fun z' => if z' = z then Ω.w (aa * N + z') else 0) N) (N * N) =
                 sumRangeNat (fun aa => Ω.w (aa * N + z)) (N * N) := by
      apply sumRangeNat_congr; intro aa _
      have hc : sumRangeNat (fun z' => if z' = z then Ω.w (aa * N + z') else 0) N =
                sumRangeNat (fun z' => if z' = z then Ω.w (aa * N + z) else 0) N :=
        sumRangeNat_congr (fun z' _ => by by_cases h : z' = z <;> simp [h])
      rw [hc, sumRangeNat_delta hz]
    rw [hswap]
    change (Dist.marg2 Ω).w z = QW * Z.w z
    simp only [Dist.marg2, Ω, condIndepCopy]
    have hpre : sumRangeNat (fun aa =>
        J.w ((aa * N + z) / N / N * N + ((aa * N + z) / N / N ^^^ (aa * N + z) % N)) *
        J.w ((aa * N + z) / N % N * N + ((aa * N + z) / N % N ^^^ (aa * N + z) % N)) *
        prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N ((aa * N + z) % N)) (N * N) =
        sumRangeNat (fun aa =>
        J.w (aa / N * N + (aa / N ^^^ z)) * J.w (aa % N * N + (aa % N ^^^ z)) * prodExcept W' N z) (N * N) :=
      sumRangeNat_congr (fun aa _ => by
        have d1 : (aa * N + z) / N = aa := by rw [Nat.mul_comm aa N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
        have m1 : (aa * N + z) % N = z := by rw [Nat.mul_comm aa N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        rw [d1, m1, ← hpe_eq z hz])
    rw [hpre, sumRangeNat_prod (fun a1 a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) * prodExcept W' N z) N N]
    have h1 : sumRangeNat (fun a1 => sumRangeNat (fun a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) * prodExcept W' N z) N) N =
              Z.w z * Z.w z * prodExcept W' N z := by
      have hc : sumRangeNat (fun a1 => sumRangeNat (fun a2 => J.w (a1 * N + (a1 ^^^ z)) * J.w (a2 * N + (a2 ^^^ z)) * prodExcept W' N z) N) N =
                sumRangeNat (fun a1 => J.w (a1 * N + (a1 ^^^ z)) * (Z.w z * prodExcept W' N z)) N := by
        apply sumRangeNat_congr; intro a1 _
        rw [sumRangeNat_mul_right, sumRangeNat_mul_left, ← hW_eq_cond z hz, Nat.mul_assoc]
      rw [hc, sumRangeNat_mul_right, ← hW_eq_cond z hz, Nat.mul_assoc]
    rw [h1]
    by_cases hWz : 0 < Z.w z
    · have hpe := mul_prodExcept W' hz
      have hW'z : W' z = Z.w z := by simp only [W', hWz, ↓reduceIte]
      rw [hW'z] at hpe
      calc Z.w z * Z.w z * prodExcept W' N z = (Z.w z * prodExcept W' N z) * Z.w z := by ac_rfl
         _ = QW * Z.w z := by rw [hpe]
    · have hZ0 : Z.w z = 0 := by omega
      simp [hZ0]
  have hWZ_m1 : entNum M (Dist.marg1 WZ) = entOf M Ω fW hfW := by
    unfold entOf; apply entNum_congr; intro w hw
    simp only [Dist.marg1, Dist.push, WZ, pairFn, fZ]
    rw [sumRangeNat_swap]
    apply sumRangeNat_congr; intro p hp
    have hpw := hfW p hp; have hpz := Nat.mod_lt p hN
    have hiff : ∀ z, z < N → (fW p * N + p % N = w * N + z ↔ z = p % N ∧ fW p = w) := by
      intro z hz
      constructor
      · intro heq
        have d1 : (fW p * N + p % N) / N = fW p := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hpz, Nat.add_zero]
        have d2 : (w * N + z) / N = w := by rw [Nat.mul_comm w N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
        have m1 : (fW p * N + p % N) % N = p % N := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hpz]
        have m2 : (w * N + z) % N = z := by rw [Nat.mul_comm w N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        exact ⟨by rw [← m1, ← m2, heq], by rw [← d1, ← d2, heq]⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    change sumRangeNat (fun z => if fW p * N + p % N = w * N + z then Ω.w p else 0) N =
           if fW p = w then Ω.w p else 0
    by_cases hfw : fW p = w
    · rw [ite_pos' hfw]
      have hc : sumRangeNat (fun z => if fW p * N + p % N = w * N + z then Ω.w p else 0) N =
                sumRangeNat (fun z => if z = p % N then Ω.w p else 0) N :=
        sumRangeNat_congr (fun z hz => by
          by_cases h : z = p % N
          · have h1 := (hiff z hz).mpr ⟨h, hfw⟩; rw [ite_pos' h1, ite_pos' h]
          · have h1 : fW p * N + p % N ≠ w * N + z := fun he => h ((hiff z hz).mp he).1
            rw [ite_neg' h1, ite_neg' h])
      rw [hc, sumRangeNat_delta hpz]
    · rw [ite_neg' hfw]
      rw [sumRangeNat_congr (g := fun _ => 0) (fun z hz => by
        have h1 : fW p * N + p % N ≠ w * N + z := fun he => hfw ((hiff z hz).mp he).2
        rw [ite_neg' h1]), sumRangeNat_zero]
  -- Bound LHS sum by `2 * condEntNum M WZ - 2 * QW * condEntNum M JL + 2 * J.D * QW`!
  have hLHS_le :
      sumRange (fun z =>
        if hL : 0 < (Dist.marg2 JL).w z then
          if hR : 0 < (Dist.marg2 JR).w z then
            (prodExcept W' N z : Int) * ruzsaNum M n (Dist.cond2 JL z hL) (Dist.cond2 JR z hR)
          else 0
        else 0) N ≤
      2 * condEntNum M WZ - 2 * (QW : Int) * condEntNum M JL + 2 * (J.D : Int) * (QW : Int) := by
    rw [condEntNum_eq_sum_fibers M WZ, condEntNum_eq_sum_fibers M JL]
    have hR : 2 * sumRange (fun z => if h : 0 < (Dist.marg2 WZ).w z then entNum M (Dist.cond2 WZ z h) else 0) N -
              2 * (QW : Int) * sumRange (fun z => if h : 0 < (Dist.marg2 JL).w z then entNum M (Dist.cond2 JL z h) else 0) N +
              2 * (J.D : Int) * (QW : Int) =
              sumRange (fun z =>
                2 * (if h : 0 < (Dist.marg2 WZ).w z then entNum M (Dist.cond2 WZ z h) else 0) -
                2 * (QW : Int) * (if h : 0 < (Dist.marg2 JL).w z then entNum M (Dist.cond2 JL z h) else 0) +
                2 * (Z.w z : Int) * (QW : Int)) N := by
      rw [sumRange_add, sumRange_sub, sumRange_mul_left, sumRange_mul_left]
      congr 1
      have hc : sumRange (fun z => 2 * (Z.w z : Int) * (QW : Int)) N = sumRange (fun z => (Z.w z : Int) * (2 * (QW : Int))) N :=
        sumRange_congr (fun z _ => by ac_rfl)
      rw [hc, sumRange_mul_right, sumRange_ofNat, Z.hsum]; change _ = (J.D : Int) * (2 * (QW : Int)); ac_rfl
    rw [hR]
    apply sumRange_le; intro z hz
    have hmR : (Dist.marg2 JR).w z = Z.w z := pairToSumRight_marg2_w n J hz
    by_cases hL : 0 < Z.w z
    · have hL' : 0 < (Dist.marg2 JL).w z := hL
      have hR' : 0 < (Dist.marg2 JR).w z := by rw [hmR]; exact hL
      have hWZ_pos : 0 < (Dist.marg2 WZ).w z := by rw [hWZ_m2 z hz]; exact Nat.mul_pos hQW_pos hL
      simp only [hL', hR', hWZ_pos, ↓reduceDIte]
      -- Identify `cond2 JR z = shiftF2 (cond2 JL z) z` so `entNum (cond2 JR z) = entNum (cond2 JL z)`!
      have hJR_ent : entNum M (Dist.cond2 JR z hR') = entNum M (Dist.cond2 JL z hL') := by
        have hsh : entNum M (Dist.cond2 JR z hR') = entNum M (Dist.shiftF2 n (Dist.cond2 JL z hL') z hz) := by
          apply entNum_congr; intro b hb
          simp only [Dist.cond2, Dist.shiftF2, JR, JL, pairToSumRight, pairToSumLeft]
          have d1 : (b * N + z) / N = b := by rw [Nat.mul_comm b N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m1 : (b * N + z) % N = z := by rw [Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          have d2 : ((b ^^^ z) * N + z) / N = b ^^^ z := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
          have m2 : ((b ^^^ z) * N + z) % N = z := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
          rw [d1, m1, d2, m2, xor_cancel_right]
        rw [hsh, entNum_shiftF2]
      -- Identify `cond2 WZ z` as `convF2 (cond2 JL z) (cond2 JR z)` scaled by `prodExcept W' N z`!
      have hpe_pos : 0 < prodExcept W' N z := by
        have hpe := mul_prodExcept W' hz
        by_cases h0 : prodExcept W' N z = 0
        · rw [h0, Nat.mul_zero] at hpe; omega
        · omega
      have hWZw : ∀ w, w < N → (Dist.cond2 WZ z hWZ_pos).w w =
          prodExcept W' N z * (Dist.convF2 n (Dist.cond2 JL z hL') (Dist.cond2 JR z hR')).w w := by
        intro w hw
        simp only [Dist.cond2, WZ, Dist.push, Dist.convF2, Ω, condIndepCopy, JL, JR, pairToSumLeft, pairToSumRight, pairFn, fW, fZ, fA1, fA2, fB2]
        have hsum_eq : sumRangeNat (fun p => if (p / N / N ^^^ (p / N % N ^^^ p % N)) * N + p % N = w * N + z then
            J.w (p / N / N * N + (p / N / N ^^^ p % N)) * J.w (p / N % N * N + (p / N % N ^^^ p % N)) *
            prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N (p % N) else 0) ((N * N) * N) =
            sumRangeNat (fun a1 => prodExcept W' N z * (J.w (a1 * N + (a1 ^^^ z)) * J.w (((a1 ^^^ w) ^^^ z) * N + (a1 ^^^ w)))) N := by
          rw [sumRangeNat_prod (fun aa z' => if (aa / N ^^^ (aa % N ^^^ z')) * N + z' = w * N + z then
            J.w (aa / N * N + (aa / N ^^^ z')) * J.w (aa % N * N + (aa % N ^^^ z')) *
            prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z' else 0) (N * N) N]
          rw [sumRangeNat_prod (fun a1 a2 => sumRangeNat (fun z' => if (a1 ^^^ (a2 ^^^ z')) * N + z' = w * N + z then
            J.w (a1 * N + (a1 ^^^ z')) * J.w (a2 * N + (a2 ^^^ z')) *
            prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z' else 0) N) N N]
          apply sumRangeNat_congr; intro a1 ha1
          let a20 := (a1 ^^^ w) ^^^ z
          have ha20 : a20 < N := xor_lt_pow_two (xor_lt_pow_two ha1 hw) hz
          have hinner : ∀ a2, a2 < N →
              sumRangeNat (fun z' => if (a1 ^^^ (a2 ^^^ z')) * N + z' = w * N + z then
                J.w (a1 * N + (a1 ^^^ z')) * J.w (a2 * N + (a2 ^^^ z')) *
                prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z' else 0) N =
              if a2 = a20 then prodExcept W' N z * (J.w (a1 * N + (a1 ^^^ z)) * J.w (a20 * N + (a1 ^^^ w))) else 0 := by
            intro a2 ha2
            have hiff : ∀ z', z' < N → ((a1 ^^^ (a2 ^^^ z')) * N + z' = w * N + z ↔ z' = z ∧ a2 = a20) := by
              intro z' hz'
              constructor
              · intro heq
                have m1 : ((a1 ^^^ (a2 ^^^ z')) * N + z') % N = z' := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz']
                have m2 : (w * N + z) % N = z := by rw [Nat.mul_comm w N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
                have d1 : ((a1 ^^^ (a2 ^^^ z')) * N + z') / N = a1 ^^^ (a2 ^^^ z') := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz', Nat.add_zero]
                have d2 : (w * N + z) / N = w := by rw [Nat.mul_comm w N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
                have hz_eq : z' = z := by rw [← m1, ← m2, heq]
                have hw_eq : a1 ^^^ (a2 ^^^ z) = w := by rw [← hz_eq, ← d1, ← d2, heq]
                have ha2_eq : a2 = a20 := by
                  have h1 := congrArg (a1 ^^^ ·) hw_eq; rw [xor_cancel_left] at h1
                  have h2 := congrArg (· ^^^ z) h1; rw [xor_cancel_right] at h2; exact h2
                exact ⟨hz_eq, ha2_eq⟩
              · rintro ⟨hz_eq, ha2_eq⟩; rw [hz_eq, ha2_eq]; simp only [a20, xor_cancel_right, xor_cancel_left]
            by_cases h2 : a2 = a20
            · simp only [h2, ↓reduceIte]
              have hc : sumRangeNat (fun z' => if (a1 ^^^ (a20 ^^^ z')) * N + z' = w * N + z then
                  J.w (a1 * N + (a1 ^^^ z')) * J.w (a20 * N + (a20 ^^^ z')) *
                  prodExcept (fun u => if 0 < sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N then sumRangeNat (fun a => J.w (a * N + (a ^^^ u))) N else 1) N z' else 0) N =
                  sumRangeNat (fun z' => if z' = z then prodExcept W' N z * (J.w (a1 * N + (a1 ^^^ z)) * J.w (a20 * N + (a1 ^^^ w))) else 0) N := by
                apply sumRangeNat_congr; intro z' hz'
                by_cases hzz : z' = z
                · have hcond := (hiff z' hz').mpr ⟨hzz, h2⟩; rw [h2] at hcond
                  rw [ite_pos' hcond, ite_pos' hzz, hzz, ← hpe_eq z hz]
                  have ha2z : a20 ^^^ z = a1 ^^^ w := by simp only [a20, xor_cancel_right]
                  rw [ha2z]; ac_rfl
                · have hcond : (a1 ^^^ (a2 ^^^ z')) * N + z' ≠ w * N + z := fun he => hzz ((hiff z' hz').mp he).1
                  rw [h2] at hcond; rw [ite_neg' hcond, ite_neg' hzz]
              rw [hc, sumRangeNat_delta hz]
            · simp only [h2, ↓reduceIte]
              rw [sumRangeNat_congr (g := fun _ => 0) (fun z' hz' => by
                have hcond : (a1 ^^^ (a2 ^^^ z')) * N + z' ≠ w * N + z := fun he => h2 ((hiff z' hz').mp he).2
                simp only [hcond, ↓reduceIte]), sumRangeNat_zero]
          rw [sumRangeNat_congr hinner, sumRangeNat_delta ha20]
        rw [hsum_eq, ← sumRangeNat_mul_left]
        apply sumRangeNat_congr; intro a1 ha1
        have d1 : (a1 * N + z) / N = a1 := by rw [Nat.mul_comm a1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
        have m1 : (a1 * N + z) % N = z := by rw [Nat.mul_comm a1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        have d2 : ((a1 ^^^ w) * N + z) / N = a1 ^^^ w := by rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hz, Nat.add_zero]
        have m2 : ((a1 ^^^ w) * N + z) % N = z := by rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        rw [d1, m1, d2, m2]
      have hsc := (entNum_scale M (prodExcept W' N z) hpe_pos (Dist.convF2 n (Dist.cond2 JL z hL') (Dist.cond2 JR z hR')) (Dist.cond2 WZ z hWZ_pos) hWZw).1
      have hpe_mul : prodExcept W' N z * Z.w z = QW := by
        have hpe := mul_prodExcept W' hz
        have hW'z : W' z = Z.w z := by simp only [W', hL, ↓reduceIte]
        rw [hW'z, Nat.mul_comm] at hpe; exact hpe
      have hpe_int : (prodExcept W' N z : Int) * (Z.w z : Int) = (QW : Int) := by exact_mod_cast hpe_mul
      unfold ruzsaNum
      have hDL : (Dist.cond2 JL z hL').D = Z.w z := rfl
      have hDR : (Dist.cond2 JR z hR').D = Z.w z := hmR
      have hCD : ((Dist.convF2 n (Dist.cond2 JL z hL') (Dist.cond2 JR z hR')).D : Int) = (Z.w z : Int) * (Z.w z : Int) := by
        change ((Z.w z * (Dist.marg2 JR).w z : Nat) : Int) = _; rw [hmR, Int.natCast_mul]
      rw [hCD] at hsc; rw [hDL, hDR, hJR_ent]
      rw [Int.mul_sub, Int.mul_sub]
      have e1 : (prodExcept W' N z : Int) * (2 * entNum M (Dist.convF2 n (Dist.cond2 JL z hL') (Dist.cond2 JR z hR'))) =
                2 * ((prodExcept W' N z : Int) * entNum M (Dist.convF2 n (Dist.cond2 JL z hL') (Dist.cond2 JR z hR'))) := by ac_rfl
      have e2 : (prodExcept W' N z : Int) * ((Z.w z : Int) * entNum M (Dist.cond2 JL z hL')) =
                (QW : Int) * entNum M (Dist.cond2 JL z hL') := by rw [← Int.mul_assoc, hpe_int]
      have e3 : (prodExcept W' N z : Int) * ((Z.w z : Int) * (Z.w z : Int)) = (Z.w z : Int) * (QW : Int) := by
        calc (prodExcept W' N z : Int) * ((Z.w z : Int) * (Z.w z : Int))
            = (Z.w z : Int) * ((prodExcept W' N z : Int) * (Z.w z : Int)) := by ac_rfl
          _ = (Z.w z : Int) * (QW : Int) := by rw [hpe_int]
      have e4 : 2 * (QW : Int) * entNum M (Dist.cond2 JL z hL') = 2 * ((QW : Int) * entNum M (Dist.cond2 JL z hL')) := by ac_rfl
      have e5 : 2 * (Z.w z : Int) * (QW : Int) = 2 * ((Z.w z : Int) * (QW : Int)) := by ac_rfl
      rw [e1, e2, e4, e5]; rw [e3] at hsc; omega
    · have hL' : ¬ 0 < (Dist.marg2 JL).w z := hL
      have hZ0 : Z.w z = 0 := by omega
      have hnotWZ : ¬ 0 < (Dist.marg2 WZ).w z := by rw [hWZ_m2 z hz, hZ0, Nat.mul_zero]; omega
      simp [hL', hnotWZ, hZ0]
  -- (4) Assemble ALL 4 pieces!
  have hWZ_le := condEntNum_le_entNum_marg1 M WZ
  have hWZD : (WZ.D : Int) = (J.D : Int) * (QW : Int) := by
    change (Ω.D : Int) = _; rw [hΩD, Int.natCast_mul]
  rw [hWZ_m1, hWZD] at hWZ_le
  have hA1_le := (entNum_scale M QW hQW_pos (Dist.marg1 J) (Dist.push Ω fA1 hfA1) hA1_w).2
  have hA2_le := (entNum_scale M QW hQW_pos (Dist.marg1 J) (Dist.push Ω fA2 hfA2) hA2_w).2
  have hB1_le := (entNum_scale M QW hQW_pos (Dist.marg2 J) (Dist.push Ω fB1 hfB1) hB1_w).2
  have hB2_le := (entNum_scale M QW hQW_pos (Dist.marg2 J) (Dist.push Ω fB2 hfB2) hB2_w).2
  have hcrJL := entNum_chain_rule M JL
  rw [pairToSumLeft_entNum] at hcrJL
  change entNum M J = entNum M Z + condEntNum M JL at hcrJL
  have hM1D : (Dist.marg1 J).D = J.D := rfl
  have hM2D : (Dist.marg2 J).D = J.D := rfl
  rw [hM1D] at hA1_le hA2_le; rw [hM2D] at hB1_le hB2_le
  have hΩD_int : (Ω.D : Int) = (J.D : Int) * (QW : Int) := by rw [hΩD, Int.natCast_mul]
  rw [hΩD_int] at hcore
  have hcond_eq : 2 * (QW : Int) * condEntNum M JL = 2 * (QW : Int) * entNum M J - 2 * (QW : Int) * entNum M Z := by
    have : condEntNum M JL = entNum M J - entNum M Z := by omega
    rw [this, Int.mul_sub]
  have eJD : (QW : Int) * (J.D : Int) = (J.D : Int) * (QW : Int) := Int.mul_comm _ _
  have eΩ : (QW : Int) * (2 * entNum M J - entNum M Z) = 2 * (QW : Int) * entNum M J - (QW : Int) * entNum M Z := by
    rw [Int.mul_sub]; congr 1; ac_rfl
  have eRHS : (QW : Int) * (4 * entNum M (Dist.marg1 J) + 4 * entNum M (Dist.marg2 J) - 6 * entNum M J + 4 * entNum M Z + 40 * (J.D : Int)) =
              4 * ((QW : Int) * entNum M (Dist.marg1 J)) + 4 * ((QW : Int) * entNum M (Dist.marg2 J)) -
              6 * ((QW : Int) * entNum M J) + 4 * ((QW : Int) * entNum M Z) + 40 * ((J.D : Int) * (QW : Int)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_add]
    have t1 : (QW : Int) * (4 * entNum M (Dist.marg1 J)) = 4 * ((QW : Int) * entNum M (Dist.marg1 J)) := by ac_rfl
    have t2 : (QW : Int) * (4 * entNum M (Dist.marg2 J)) = 4 * ((QW : Int) * entNum M (Dist.marg2 J)) := by ac_rfl
    have t3 : (QW : Int) * (6 * entNum M J) = 6 * ((QW : Int) * entNum M J) := by ac_rfl
    have t4 : (QW : Int) * (4 * entNum M Z) = 4 * ((QW : Int) * entNum M Z) := by ac_rfl
    have t5 : (QW : Int) * (40 * (J.D : Int)) = 40 * ((J.D : Int) * (QW : Int)) := by ac_rfl
    rw [t1, t2, t3, t4, t5]
  have e2W : 2 * (QW : Int) * entNum M J = 2 * ((QW : Int) * entNum M J) := by ac_rfl
  have e2Z : 2 * (QW : Int) * entNum M Z = 2 * ((QW : Int) * entNum M Z) := by ac_rfl
  have e40a : 4 * (J.D : Int) * (QW : Int) = 4 * ((J.D : Int) * (QW : Int)) := by ac_rfl
  have e40b : 2 * (J.D : Int) * (QW : Int) = 2 * ((J.D : Int) * (QW : Int)) := by ac_rfl
  have hJW_nn : (0 : Int) ≤ (J.D : Int) * (QW : Int) := Int.mul_nonneg (Int.natCast_nonneg J.D) (Int.natCast_nonneg QW)
  change entNum M Ω + entNum M (Dist.push Ω fW hfW) ≤
         entNum M (Dist.push Ω fA1 hfA1) + entNum M (Dist.push Ω fB2 hfB2) +
         entNum M (Dist.push Ω fA2 hfA2) + entNum M (Dist.push Ω fB1 hfB1) +
         6 * ((J.D : Int) * (QW : Int)) at hcore
  change condEntNum M WZ ≤ entNum M (Dist.push Ω fW hfW) + 2 * ((J.D : Int) * (QW : Int)) at hWZ_le
  rw [eRHS]
  rw [eΩ, e2W, e40a] at hΩ_ge
  rw [e2W, e2Z] at hcond_eq
  rw [e40b] at hLHS_le
  rw [eJD] at hA1_le hA2_le hB1_le hB2_le
  omega

end PFRFrontier

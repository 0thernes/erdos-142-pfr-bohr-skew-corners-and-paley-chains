/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.RuzsaDistanceAndFibring

/-!
# Zero-Compactness Subgroup Extraction, Bit-Halving & Ruzsa Covering (`PFRFrontier/SubgroupAndCovering.lean`)

Pure-`Nat`/pure-`Int`, zero-Mathlib, zero-`Real`, zero-compactness endgame for GGMT PFR over `𝔽₂ⁿ`:
1. `IsSubgroupF2 n H`, `xorSumset n A B`, and the exact `K = 1` coset classification (`pfr_f2_K_eq_one`).
2. Subspace bit-halving (`subgroup_halve_to_bound`) and greedy Ruzsa covering (`ruzsa_covering_f2`),
   plus `covering_from_subgroup_ruzsa_dist_f2` turning `d_M[U_A; U_H] ≤ R` into
   `H' ≤ H` with `|H'| ≤ |A|` and `T` with `A ⊆ T ⊕ H'` and `log2Scaled M |T| ≤ log2Scaled M (2K) + R_num + 6`.
3. Linearized KL divergence `klLin`, zero-sqrt pure-`Nat` Pinsker (`pinsker_pointwise_klLin`),
   exact zero-error KL-averaging (`klLin_avg_conv_eq_self_ruzsa`), and the **Zero-Compactness
   Gap-Threshold Stabilizer Subgroup Extraction Theorem (`subgroup_from_small_self_dist_f2`)**!
-/

namespace PFRFrontier

open QRat

/-! ## 1. Subgroups, XOR Sumsets & the Exact `K = 1` Theorem -/

/-- A Boolean predicate `H : Nat → Bool` is a subgroup of `𝔽₂ⁿ` (`[0, 2^n)`) iff `0 ∈ H`
    and `H` is closed under bitwise XOR on `[0, 2^n)`. -/
def IsSubgroupF2 (n : Nat) (H : Nat → Bool) : Prop :=
  H 0 = true ∧
  ∀ x y, x < 2 ^ n → y < 2 ^ n → H x = true → H y = true → H (x ^^^ y) = true

/-- Decidable indicator of the XOR sumset `A ⊕ B ⊆ [0, 2^n)`. -/
def xorSumset (n : Nat) (A B : Nat → Bool) : Nat → Bool :=
  fun z => decide (∃ x, x < 2 ^ n ∧ A x = true ∧ B (x ^^^ z) = true)

theorem xorSumset_true_iff (n : Nat) (A B : Nat → Bool) (z : Nat) :
    xorSumset n A B z = true ↔ ∃ x, x < 2 ^ n ∧ A x = true ∧ B (x ^^^ z) = true := by
  simp [xorSumset]

theorem xorSumset_mem {n : Nat} {A B : Nat → Bool} {a b : Nat}
    (ha : a < 2 ^ n) (hAa : A a = true) (hBb : B b = true) :
    xorSumset n A B (a ^^^ b) = true := by
  rw [xorSumset_true_iff]
  exact ⟨a, ha, hAa, by rw [xor_cancel_left]; exact hBb⟩

theorem countRange_xor_shift {n a : Nat} (ha : a < 2 ^ n) (A : Nat → Bool) :
    countRange (fun x => A (x ^^^ a)) (2 ^ n) = countRange A (2 ^ n) := by
  rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
  exact sumRangeNat_xor_shift ha (fun x => if A x then 1 else 0)

theorem eq_of_imp_of_countRange_le {P Q : Nat → Bool} {m : Nat}
    (himp : ∀ i, i < m → P i = true → Q i = true)
    (hle : countRange Q m ≤ countRange P m) :
    ∀ i, i < m → Q i = true → P i = true := by
  induction m with
  | zero => intro i hi; omega
  | succ k ih =>
      simp only [countRange] at hle
      have hmono := countRange_mono (fun i hi hp => himp i (Nat.lt_succ_of_lt hi) hp)
      have hstep : ∀ i, i < k → Q i = true → P i = true := by
        apply ih (fun i hi hp => himp i (Nat.lt_succ_of_lt hi) hp)
        cases hpk : P k <;> cases hqk : Q k
        · simp [hpk, hqk] at hle; omega
        · simp [hpk, hqk] at hle; omega
        · have := himp k (Nat.lt_succ_self k) hpk; rw [this] at hqk; cases hqk
        · simp [hpk, hqk] at hle; omega
      intro i hi hqi
      by_cases hik : i = k
      · subst hik
        cases hpk : P i
        · simp [hpk, hqi] at hle; omega
        · rfl
      · exact hstep i (by omega) hqi

/-- Helper: `prodRangeNat f m = 1` when `∀ i < m, f i = 1`. -/
theorem prodRangeNat_eq_one_of {f : Nat → Nat} {m : Nat} (h : ∀ i, i < m → f i = 1) :
    prodRangeNat f m = 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [prodRangeNat, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), Nat.mul_one]

/-- Helper: sum of Kronecker delta `if i = a then c else 0` over `[0, m)` when `a < m`. -/
theorem sumRangeNat_delta {a c m : Nat} (ha : a < m) :
    sumRangeNat (fun i => if i = a then c else 0) m = c := by
  have hδ : ∀ k, (a < k → sumRangeNat (fun i => if i = a then c else 0) k = c) ∧
                 (k ≤ a → sumRangeNat (fun i => if i = a then c else 0) k = 0) := by
    intro k
    induction k with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ r ih =>
        constructor
        · intro hlt; simp only [sumRangeNat]
          by_cases heq : r = a
          · subst heq; simp only [↓reduceIte]; rw [ih.2 (by omega), Nat.zero_add]
          · simp only [heq, ↓reduceIte, Nat.add_zero]; exact ih.1 (by omega)
        · intro hle; simp only [sumRangeNat]
          have hne : r ≠ a := by omega
          simp only [hne, ↓reduceIte, Nat.add_zero]; exact ih.2 (by omega)
  exact (hδ m).1 ha

/-- Helper: existence of a maximizer of `f : Nat → Nat` on `[0, m)` (`0 < m`). -/
theorem exists_max_range (f : Nat → Nat) {m : Nat} (hm : 0 < m) :
    ∃ x0, x0 < m ∧ ∀ x, x < m → f x ≤ f x0 := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        refine ⟨0, by omega, fun x hx => ?_⟩
        have hx0 : x = 0 := by omega
        rw [hx0]; exact Nat.le_refl _
      · obtain ⟨x0, hx0, hmax⟩ := ih (by omega)
        by_cases hcmp : f x0 ≤ f k
        · refine ⟨k, Nat.lt_succ_self k, fun x hx => ?_⟩
          by_cases hxk : x = k
          · rw [hxk]; exact Nat.le_refl _
          · exact Nat.le_trans (hmax x (by omega)) hcmp
        · refine ⟨x0, Nat.lt_succ_of_lt hx0, fun x hx => ?_⟩
          by_cases hxk : x = k
          · rw [hxk]; omega
          · exact hmax x (by omega)

/-- **Exact `K = 1` Case of PFR:** If `|A ⊕ A| ≤ |A|` (`A ≠ ∅`), then `H := A ⊕ a₀` is an exact
    subgroup of `𝔽₂ⁿ` with `|H| = |A|` and `A = {a₀} ⊕ H` (`|T| = 1 ≤ 2`). -/
theorem pfr_f2_K_eq_one (n : Nat) (A : Nat → Bool)
    (hA : 0 < countRange A (2 ^ n))
    (hK : countRange (xorSumset n A A) (2 ^ n) ≤ countRange A (2 ^ n)) :
    ∃ (H : Nat → Bool),
      IsSubgroupF2 n H ∧
      countRange H (2 ^ n) ≤ countRange A (2 ^ n) ∧
      ∃ (T : Nat → Bool),
        countRange T (2 ^ n) ≤ 2 ∧
        ∀ a, a < 2 ^ n → A a = true →
          ∃ t h, t < 2 ^ n ∧ h < 2 ^ n ∧ T t = true ∧ H h = true ∧ a = t ^^^ h := by
  obtain ⟨a0, ha0, hAa0⟩ := countRange_pos_iff.mp hA
  let H : Nat → Bool := fun x => A (x ^^^ a0)
  have hH_cnt : countRange H (2 ^ n) = countRange A (2 ^ n) := countRange_xor_shift ha0 A
  have hH_sub_AA : ∀ x, x < 2 ^ n → H x = true → xorSumset n A A x = true := by
    intro x hx hHx
    have h1 := xorSumset_mem (A := A) (B := A) (xor_lt_pow_two hx ha0) hHx hAa0
    rw [xor_cancel_right] at h1; exact h1
  have hAA_sub_H : ∀ x, x < 2 ^ n → xorSumset n A A x = true → H x = true :=
    eq_of_imp_of_countRange_le hH_sub_AA (by rw [hH_cnt]; exact hK)
  have hH_sg : IsSubgroupF2 n H := by
    constructor
    · simp only [H, Nat.zero_xor]; exact hAa0
    · intro x y hx hy hHx hHy
      have hxy_AA := xorSumset_mem (A := A) (B := A) (xor_lt_pow_two hx ha0) hHx hHy
      have hsimp : (x ^^^ a0) ^^^ (y ^^^ a0) = x ^^^ y := by
        calc (x ^^^ a0) ^^^ (y ^^^ a0) = ((x ^^^ a0) ^^^ a0) ^^^ y := by
              rw [Nat.xor_comm y a0, ← Nat.xor_assoc]
           _ = x ^^^ y := by rw [xor_cancel_right]
      rw [hsimp] at hxy_AA
      exact hAA_sub_H (x ^^^ y) (xor_lt_pow_two hx hy) hxy_AA
  let T : Nat → Bool := fun x => decide (x = a0)
  have hT_cnt : countRange T (2 ^ n) = 1 := by
    rw [countRange_eq_sumRangeNat]
    have hc : sumRangeNat (fun i => if T i then 1 else 0) (2 ^ n) =
              sumRangeNat (fun i => if i = a0 then 1 else 0) (2 ^ n) :=
      sumRangeNat_congr (fun i _ => by simp [T])
    rw [hc, sumRangeNat_delta ha0]
  refine ⟨H, hH_sg, by omega, T, by omega, ?_⟩
  intro a ha hAa
  refine ⟨a0, a ^^^ a0, ha0, xor_lt_pow_two ha ha0, by simp [T], ?_, ?_⟩
  · simp only [H, xor_cancel_right]; exact hAa
  · rw [Nat.xor_comm, xor_cancel_right]

/-! ## 2. Subspace Bit-Halving & Greedy Ruzsa Covering on `𝔽₂ⁿ` -/

/-- Intersecting a subgroup `H` with `{x : bit_j(x) = 0}` produces a subgroup `H' ⊆ H`
    with either `|H'| = |H|` or `2 |H'| = |H|`! -/
theorem subgroup_bit_halve (n j : Nat) (H : Nat → Bool) (hH : IsSubgroupF2 n H) :
    let H' : Nat → Bool := fun x => H x && !Nat.testBit x j
    IsSubgroupF2 n H' ∧
    (∀ x, x < 2 ^ n → H' x = true → H x = true) ∧
    (countRange H' (2 ^ n) = countRange H (2 ^ n) ∨
     2 * countRange H' (2 ^ n) = countRange H (2 ^ n)) ∧
    (∃ (C : Nat → Bool), countRange C (2 ^ n) ≤ 2 ∧
      ∀ h, h < 2 ^ n → H h = true →
        ∃ c h', c < 2 ^ n ∧ h' < 2 ^ n ∧ C c = true ∧ H' h' = true ∧ h = c ^^^ h') := by
  intro H'
  have hH'_sg : IsSubgroupF2 n H' := by
    constructor
    · simp only [H', hH.1, Nat.zero_testBit, Bool.not_false, Bool.and_self]
    · intro x y hx hy h1 h2
      simp only [H', Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
      refine ⟨hH.2 x y hx hy h1.1 h2.1, ?_⟩
      rw [Nat.testBit_xor, h1.2, h2.2]; rfl
  have hsub : ∀ x, x < 2 ^ n → H' x = true → H x = true := by
    intro x _ hx; simp only [H', Bool.and_eq_true] at hx; exact hx.1
  let H1 : Nat → Bool := fun x => H x && Nat.testBit x j
  have hpart : countRange H (2 ^ n) = countRange H' (2 ^ n) + countRange H1 (2 ^ n) := by
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, ← sumRangeNat_add]
    apply sumRangeNat_congr; intro x _
    cases hHx : H x <;> cases hbx : Nat.testBit x j <;> simp [H', H1, hHx, hbx]
  have h0lt : 0 < 2 ^ n := Nat.pow_pos (by omega)
  by_cases hex : ∃ u, u < 2 ^ n ∧ H1 u = true
  · rcases hex with ⟨u, hu, hH1u⟩
    simp only [H1, Bool.and_eq_true] at hH1u
    have hbij : countRange H1 (2 ^ n) = countRange H' (2 ^ n) := by
      rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
      exact sumRangeNat_eq_of_bij (n := 2 ^ n) _ _ (fun x => x ^^^ u) (fun x => x ^^^ u)
        (fun _ hx => xor_lt_pow_two hx hu) (fun _ hx => xor_lt_pow_two hx hu)
        (fun x _ => xor_cancel_right x u) (fun x _ => xor_cancel_right x u)
        (fun x hx => by
          have hiff : H1 x = true ↔ H' (x ^^^ u) = true := by
            simp only [H1, H', Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_xor, hH1u.2]
            constructor
            · rintro ⟨hHx, hbx⟩
              exact ⟨hH.2 x u hx hu hHx hH1u.1, by rw [hbx]; rfl⟩
            · rintro ⟨hHxu, hbxu⟩
              have hHx : H x = true := by
                have := hH.2 (x ^^^ u) u (xor_lt_pow_two hx hu) hu hHxu hH1u.1
                rw [xor_cancel_right] at this; exact this
              cases hbx : Nat.testBit x j
              · rw [hbx] at hbxu; cases hbxu
              · exact ⟨hHx, rfl⟩
          cases h1 : H1 x <;> cases h2 : H' (x ^^^ u)
          · rfl
          · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
          · exact absurd (hiff.mp h1) (by rw [h2]; decide)
          · rfl)
    let C : Nat → Bool := fun x => decide (x = 0 ∨ x = u)
    have hC_cnt : countRange C (2 ^ n) ≤ 2 := by
      rw [countRange_eq_sumRangeNat]
      have hle : sumRangeNat (fun i => if C i then 1 else 0) (2 ^ n) ≤
                 sumRangeNat (fun i => (if i = 0 then 1 else 0) + (if i = u then 1 else 0)) (2 ^ n) := by
        apply sumRangeNat_le; intro i _
        by_cases h0 : i = 0 <;> by_cases h1 : i = u <;> simp [C, h0, h1]
      rw [sumRangeNat_add, sumRangeNat_delta h0lt, sumRangeNat_delta hu] at hle; omega
    refine ⟨hH'_sg, hsub, Or.inr (by omega), C, hC_cnt, ?_⟩
    intro h hh hHh
    cases hbh : Nat.testBit h j
    · refine ⟨0, h, h0lt, hh, by simp [C], ?_, by simp⟩
      simp [H', hHh, hbh]
    · refine ⟨u, h ^^^ u, hu, xor_lt_pow_two hh hu, by simp [C], ?_, ?_⟩
      · simp only [H', Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_xor, hbh, hH1u.2]
        exact ⟨hH.2 h u hh hu hHh hH1u.1, rfl⟩
      · rw [Nat.xor_comm, xor_cancel_right]
  · have hH1_zero : countRange H1 (2 ^ n) = 0 := by
      by_cases hpos : 0 < countRange H1 (2 ^ n)
      · exact absurd (countRange_pos_iff.mp hpos) hex
      · omega
    let C : Nat → Bool := fun x => decide (x = 0)
    have hC_cnt : countRange C (2 ^ n) ≤ 2 := by
      rw [countRange_eq_sumRangeNat]
      have hc : sumRangeNat (fun i => if C i then 1 else 0) (2 ^ n) =
                sumRangeNat (fun i => if i = 0 then 1 else 0) (2 ^ n) :=
        sumRangeNat_congr (fun i _ => by simp [C])
      rw [hc, sumRangeNat_delta h0lt]; omega
    refine ⟨hH'_sg, hsub, Or.inl (by omega), C, hC_cnt, ?_⟩
    intro h hh hHh
    have hbh : Nat.testBit h j = false := by
      cases hb : Nat.testBit h j
      · rfl
      · exact absurd ⟨h, hh, by simp [H1, hHh, hb]⟩ hex
    refine ⟨0, h, h0lt, hh, by simp [C], by simp [H', hHh, hbh], by simp⟩

/-- **Subspace Halving Theorem (`subgroup_halve_to_bound`):**
    For ANY subgroup `H ≤ 𝔽₂ⁿ` and ANY target `m ≥ 1`, there exists `H' ≤ H` and `C` with
    `|H'| ≤ m`, `|H'| = |H| ∨ m < 2 |H'|`, `|C| * |H'| ≤ |H|`, and `H ⊆ C ⊕ H'`! -/
theorem subgroup_halve_to_bound (n m : Nat) (hm : 0 < m) (H : Nat → Bool) (hH : IsSubgroupF2 n H) :
    ∃ (H' C : Nat → Bool),
      IsSubgroupF2 n H' ∧
      countRange H' (2 ^ n) ≤ m ∧
      (countRange H' (2 ^ n) = countRange H (2 ^ n) ∨ m < 2 * countRange H' (2 ^ n)) ∧
      countRange C (2 ^ n) * countRange H' (2 ^ n) ≤ countRange H (2 ^ n) ∧
      ∀ h, h < 2 ^ n → H h = true →
        ∃ c h', c < 2 ^ n ∧ h' < 2 ^ n ∧ C c = true ∧ H' h' = true ∧ h = c ^^^ h' := by
  have h0lt : 0 < 2 ^ n := Nat.pow_pos (by omega)
  suffices hrev : ∀ r k, k + r = n → ∀ (K : Nat → Bool),
      IsSubgroupF2 n K →
      (∀ x, x < 2 ^ n → K x = true → ∀ j, j < k → Nat.testBit x j = false) →
      ∃ (H' C : Nat → Bool),
        IsSubgroupF2 n H' ∧
        countRange H' (2 ^ n) ≤ m ∧
        (countRange H' (2 ^ n) = countRange K (2 ^ n) ∨ m < 2 * countRange H' (2 ^ n)) ∧
        countRange C (2 ^ n) * countRange H' (2 ^ n) ≤ countRange K (2 ^ n) ∧
        ∀ h, h < 2 ^ n → K h = true →
          ∃ c h', c < 2 ^ n ∧ h' < 2 ^ n ∧ C c = true ∧ H' h' = true ∧ h = c ^^^ h' by
    exact hrev n 0 (Nat.zero_add n) H hH (fun _ _ _ j hj => by omega)
  intro r
  induction r with
  | zero =>
      intro k hk K hK hbits
      have hK_eq_0 : ∀ x, x < 2 ^ n → K x = true → x = 0 := by
        intro x hx hKx
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.zero_testBit]
        by_cases hj : j < n
        · exact hbits x hx hKx j (by omega)
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      have hK_le1 : countRange K (2 ^ n) ≤ 1 := by
        rw [countRange_eq_sumRangeNat]
        have hle : sumRangeNat (fun i => if K i then 1 else 0) (2 ^ n) ≤
                   sumRangeNat (fun i => if i = 0 then 1 else 0) (2 ^ n) := by
          apply sumRangeNat_le; intro i hi
          cases hKi : K i
          · simp
          · have h0 := hK_eq_0 i hi hKi; simp [h0]
        rw [sumRangeNat_delta h0lt] at hle; exact hle
      let C0 : Nat → Bool := fun x => decide (x = 0)
      have hC0 : countRange C0 (2 ^ n) = 1 := by
        rw [countRange_eq_sumRangeNat]
        have hc : sumRangeNat (fun i => if C0 i then 1 else 0) (2 ^ n) =
                  sumRangeNat (fun i => if i = 0 then 1 else 0) (2 ^ n) :=
          sumRangeNat_congr (fun i _ => by simp [C0])
        rw [hc, sumRangeNat_delta h0lt]
      refine ⟨K, C0, hK, by omega, Or.inl rfl, by rw [hC0, Nat.one_mul]; exact Nat.le_refl _, ?_⟩
      intro h hh hKh
      exact ⟨0, h, h0lt, hh, by simp [C0], hKh, by simp⟩
  | succ r' ih =>
      intro k hk K hK hbits
      by_cases hle : countRange K (2 ^ n) ≤ m
      · let C0 : Nat → Bool := fun x => decide (x = 0)
        have hC0 : countRange C0 (2 ^ n) = 1 := by
          rw [countRange_eq_sumRangeNat]
          have hc : sumRangeNat (fun i => if C0 i then 1 else 0) (2 ^ n) =
                    sumRangeNat (fun i => if i = 0 then 1 else 0) (2 ^ n) :=
            sumRangeNat_congr (fun i _ => by simp [C0])
          rw [hc, sumRangeNat_delta h0lt]
        refine ⟨K, C0, hK, hle, Or.inl rfl, by rw [hC0, Nat.one_mul]; exact Nat.le_refl _, ?_⟩
        intro h hh hKh
        exact ⟨0, h, h0lt, hh, by simp [C0], hKh, by simp⟩
      · let K1 : Nat → Bool := fun x => K x && !Nat.testBit x k
        have hhalve := subgroup_bit_halve n k K hK
        change IsSubgroupF2 n K1 ∧
          (∀ x, x < 2 ^ n → K1 x = true → K x = true) ∧
          (countRange K1 (2 ^ n) = countRange K (2 ^ n) ∨ 2 * countRange K1 (2 ^ n) = countRange K (2 ^ n)) ∧
          (∃ (C : Nat → Bool), countRange C (2 ^ n) ≤ 2 ∧
            ∀ h, h < 2 ^ n → K h = true →
              ∃ c h', c < 2 ^ n ∧ h' < 2 ^ n ∧ C c = true ∧ K1 h' = true ∧ h = c ^^^ h') at hhalve
        rcases hhalve with ⟨hK1_sg, hK1_sub, hK1_sz, C1, hC1_cnt, hC1_cov⟩
        have hbits1 : ∀ x, x < 2 ^ n → K1 x = true → ∀ j, j < k + 1 → Nat.testBit x j = false := by
          intro x hx hKx j hj
          simp only [K1, Bool.and_eq_true, Bool.not_eq_true'] at hKx
          by_cases hjk : j = k
          · subst hjk; exact hKx.2
          · exact hbits x hx hKx.1 j (by omega)
        obtain ⟨H', C2, hH'_sg, hH'_le, hH'_big, hC2_sz, hC2_cov⟩ := ih (k + 1) (by omega) K1 hK1_sg hbits1
        rcases hK1_sz with heq | hhalf
        · have hK_sub_K1 : ∀ x, x < 2 ^ n → K x = true → K1 x = true :=
            eq_of_imp_of_countRange_le hK1_sub (by omega)
          refine ⟨H', C2, hH'_sg, hH'_le, ?_, by omega, ?_⟩
          · rcases hH'_big with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr h2
          · intro h hh hKh; exact hC2_cov h hh (hK_sub_K1 h hh hKh)
        · let C := xorSumset n C1 C2
          have hC_le : countRange C (2 ^ n) ≤ countRange C1 (2 ^ n) * countRange C2 (2 ^ n) := by
            rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
            have hle1 : sumRangeNat (fun z => if C z then 1 else 0) (2 ^ n) ≤
                        sumRangeNat (fun z => sumRangeNat (fun c1 => if C1 c1 && C2 (c1 ^^^ z) then 1 else 0) (2 ^ n)) (2 ^ n) := by
              apply sumRangeNat_le; intro z _
              cases hCz : C z
              · simp
              · simp only [↓reduceIte]
                obtain ⟨c1, hc1, hC1c1, hC2⟩ := (xorSumset_true_iff n C1 C2 z).mp hCz
                have hmem := sumRangeNat_le_of_mem (f := fun c => if C1 c && C2 (c ^^^ z) then 1 else 0) hc1
                simp only [hC1c1, hC2, Bool.and_self, ↓reduceIte] at hmem; exact hmem
            rw [sumRangeNat_swap] at hle1
            have hrhs : sumRangeNat (fun c1 => sumRangeNat (fun z => if C1 c1 && C2 (c1 ^^^ z) then 1 else 0) (2 ^ n)) (2 ^ n) =
                        sumRangeNat (fun c1 => if C1 c1 then 1 else 0) (2 ^ n) * sumRangeNat (fun z => if C2 z then 1 else 0) (2 ^ n) := by
              have hinner : ∀ c1, c1 < 2 ^ n →
                  sumRangeNat (fun z => if C1 c1 && C2 (c1 ^^^ z) then 1 else 0) (2 ^ n) =
                  (if C1 c1 then 1 else 0) * sumRangeNat (fun z => if C2 z then 1 else 0) (2 ^ n) := by
                intro c1 hc1
                cases h1 : C1 c1
                · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
                  exact sumRangeNat_zero (2 ^ n)
                · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
                  have hsh := sumRangeNat_xor_shift hc1 (fun z => if C2 z then 1 else 0)
                  have hcm : sumRangeNat (fun z => if C2 (c1 ^^^ z) then 1 else 0) (2 ^ n) =
                             sumRangeNat (fun z => if C2 (z ^^^ c1) then 1 else 0) (2 ^ n) :=
                    sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
                  rw [hcm, hsh]
              rw [sumRangeNat_congr hinner, sumRangeNat_mul_right]
            omega
          have hC_sz : countRange C (2 ^ n) * countRange H' (2 ^ n) ≤ countRange K (2 ^ n) := by
            have h1 := Nat.mul_le_mul_right (countRange H' (2 ^ n)) hC_le
            have h2 : countRange C1 (2 ^ n) * countRange C2 (2 ^ n) * countRange H' (2 ^ n) =
                      countRange C1 (2 ^ n) * (countRange C2 (2 ^ n) * countRange H' (2 ^ n)) := Nat.mul_assoc _ _ _
            have h3 : countRange C1 (2 ^ n) * (countRange C2 (2 ^ n) * countRange H' (2 ^ n)) ≤
                      2 * countRange K1 (2 ^ n) := Nat.mul_le_mul hC1_cnt hC2_sz
            omega
          refine ⟨H', C, hH'_sg, hH'_le, ?_, hC_sz, ?_⟩
          · rcases hH'_big with h1 | h2
            · exact Or.inr (by omega)
            · exact Or.inr h2
          · intro h hh hKh
            obtain ⟨c1, k1, hc1, hk1, hC1c1, hK1k1, h_eq1⟩ := hC1_cov h hh hKh
            obtain ⟨c2, h', hc2, hh', hC2c2, hH'h', h_eq2⟩ := hC2_cov k1 hk1 hK1k1
            refine ⟨c1 ^^^ c2, h', xor_lt_pow_two hc1 hc2, hh', xorSumset_mem hc1 hC1c1 hC2c2, hH'h', ?_⟩
            rw [h_eq1, h_eq2, Nat.xor_assoc]

/-- **Greedy Ruzsa Covering Lemma on `𝔽₂ⁿ` (`ruzsa_covering_f2`):** -/
theorem ruzsa_covering_f2 (n : Nat) (A B : Nat → Bool) (hB : 0 < countRange B (2 ^ n)) :
    ∃ (T : Nat → Bool),
      (∀ t, t < 2 ^ n → T t = true → A t = true) ∧
      countRange T (2 ^ n) * countRange B (2 ^ n) ≤ countRange (xorSumset n A B) (2 ^ n) ∧
      ∀ a, a < 2 ^ n → A a = true →
        ∃ t b₁ b₂, t < 2 ^ n ∧ b₁ < 2 ^ n ∧ b₂ < 2 ^ n ∧
          T t = true ∧ B b₁ = true ∧ B b₂ = true ∧ a = t ^^^ b₁ ^^^ b₂ := by
  let N := 2 ^ n
  obtain ⟨b0, hb0, hBb0⟩ := countRange_pos_iff.mp hB
  suffices hgreedy : ∀ k, k ≤ N →
      ∃ (T : Nat → Bool),
        (∀ t, t < N → T t = true → t < k ∧ A t = true) ∧
        (∀ t₁ t₂ b₁ b₂, t₁ < N → t₂ < N → b₁ < N → b₂ < N →
          T t₁ = true → T t₂ = true → B b₁ = true → B b₂ = true →
          t₁ ^^^ b₁ = t₂ ^^^ b₂ → t₁ = t₂) ∧
        (∀ a, a < k → A a = true →
          ∃ t b₁ b₂, t < N ∧ b₁ < N ∧ b₂ < N ∧
            T t = true ∧ B b₁ = true ∧ B b₂ = true ∧ a = t ^^^ b₁ ^^^ b₂) by
    obtain ⟨T, hT_sub, hT_disj, hT_cov⟩ := hgreedy N (Nat.le_refl N)
    refine ⟨T, fun t ht hTt => (hT_sub t ht hTt).2, ?_, hT_cov⟩
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
    have hcount_eq :
        sumRangeNat (fun t => if T t then 1 else 0) N * sumRangeNat (fun b => if B b then 1 else 0) N =
        sumRangeNat (fun z => sumRangeNat (fun t => if T t && B (t ^^^ z) then 1 else 0) N) N := by
      rw [sumRangeNat_swap]
      have hinner : ∀ t, t < N →
          sumRangeNat (fun z => if T t && B (t ^^^ z) then 1 else 0) N =
          (if T t then 1 else 0) * sumRangeNat (fun b => if B b then 1 else 0) N := by
        intro t ht
        cases hTt : T t
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]; exact sumRangeNat_zero N
        · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
          have hsh := sumRangeNat_xor_shift ht (fun b => if B b then 1 else 0)
          have hcm : sumRangeNat (fun z => if B (t ^^^ z) then 1 else 0) N =
                     sumRangeNat (fun z => if B (z ^^^ t) then 1 else 0) N :=
            sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
          rw [hcm, hsh]
      rw [sumRangeNat_congr hinner, sumRangeNat_mul_right]
    rw [hcount_eq]
    apply sumRangeNat_le; intro z hz
    by_cases hex : ∃ t, t < N ∧ T t = true ∧ B (t ^^^ z) = true
    · rcases hex with ⟨t0, ht0, hTt0, hBt0⟩
      have hz_AB : xorSumset n A B z = true := by
        rw [xorSumset_true_iff]
        exact ⟨t0, ht0, (hT_sub t0 ht0 hTt0).2, hBt0⟩
      simp only [hz_AB, ↓reduceIte]
      have huniq : ∀ t, t < N → T t = true → B (t ^^^ z) = true → t = t0 := by
        intro t ht hTt hBt
        exact hT_disj t t0 (t ^^^ z) (t0 ^^^ z) ht ht0 (xor_lt_pow_two ht hz) (xor_lt_pow_two ht0 hz)
          hTt hTt0 hBt hBt0 (by rw [xor_cancel_left, xor_cancel_left])
      have hle1 : sumRangeNat (fun t => if T t && B (t ^^^ z) then 1 else 0) N ≤
                  sumRangeNat (fun t => if t = t0 then 1 else 0) N := by
        apply sumRangeNat_le; intro t ht
        cases h1 : T t <;> cases h2 : B (t ^^^ z)
        · simp
        · simp
        · simp
        · have heq := huniq t ht h1 h2; simp [heq]
      rw [sumRangeNat_delta ht0] at hle1; exact hle1
    · have h0 : sumRangeNat (fun t => if T t && B (t ^^^ z) then 1 else 0) N = 0 := by
        rw [sumRangeNat_congr (g := fun _ => 0) (fun t ht => by
          cases h1 : T t <;> cases h2 : B (t ^^^ z)
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨t, ht, h1, h2⟩ hex), sumRangeNat_zero]
      omega
  intro k hk
  induction k with
  | zero =>
      refine ⟨fun _ => false, ?_, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ _ _ _ _ _ _ h; cases h
      · intro _ ha; omega
  | succ m ih =>
      obtain ⟨T, hT_sub, hT_disj, hT_cov⟩ := ih (by omega)
      have hmN : m < N := by omega
      by_cases hAm : A m = true
      · by_cases hhit : ∃ t b₁ b₂, t < N ∧ b₁ < N ∧ b₂ < N ∧
            T t = true ∧ B b₁ = true ∧ B b₂ = true ∧ m = t ^^^ b₁ ^^^ b₂
        · refine ⟨T, fun t ht hTt => ⟨by have := (hT_sub t ht hTt).1; omega, (hT_sub t ht hTt).2⟩, hT_disj, ?_⟩
          intro a ha hAa
          by_cases ham : a = m
          · subst ham; exact hhit
          · exact hT_cov a (by omega) hAa
        · let T' : Nat → Bool := fun x => T x || decide (x = m)
          refine ⟨T', ?_, ?_, ?_⟩
          · intro t ht hTt
            simp only [T', Bool.or_eq_true, decide_eq_true_eq] at hTt
            rcases hTt with h1 | h2
            · exact ⟨by have := (hT_sub t ht h1).1; omega, (hT_sub t ht h1).2⟩
            · subst h2; exact ⟨Nat.lt_succ_self _, hAm⟩
          · intro t₁ t₂ b₁ b₂ ht₁ ht₂ hb₁ hb₂ h1 h2 hB1 hB2 heq
            simp only [T', Bool.or_eq_true, decide_eq_true_eq] at h1 h2
            rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
            · exact hT_disj t₁ t₂ b₁ b₂ ht₁ ht₂ hb₁ hb₂ h1a h2a hB1 hB2 heq
            · rw [h2b] at heq
              have hm_eq : m = t₁ ^^^ b₁ ^^^ b₂ := by
                have := congrArg (· ^^^ b₂) heq
                rw [xor_cancel_right] at this; exact this.symm
              exact absurd ⟨t₁, b₁, b₂, ht₁, hb₁, hb₂, h1a, hB1, hB2, hm_eq⟩ hhit
            · rw [h1b] at heq
              have hm_eq : m = t₂ ^^^ b₂ ^^^ b₁ := by
                have := congrArg (· ^^^ b₁) heq
                rw [xor_cancel_right] at this; exact this
              exact absurd ⟨t₂, b₂, b₁, ht₂, hb₂, hb₁, h2a, hB2, hB1, hm_eq⟩ hhit
            · rw [h1b, h2b]
          · intro a ha hAa
            by_cases ham : a = m
            · rw [ham]
              exact ⟨m, b0, b0, hmN, hb0, hb0, by simp [T'], hBb0, hBb0, by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
            · obtain ⟨t, b₁, b₂, ht, hb₁, hb₂, hTt, hB1, hB2, heq⟩ := hT_cov a (by omega) hAa
              exact ⟨t, b₁, b₂, ht, hb₁, hb₂, by simp [T', hTt], hB1, hB2, heq⟩
      · refine ⟨T, fun t ht hTt => ⟨by have := (hT_sub t ht hTt).1; omega, (hT_sub t ht hTt).2⟩, hT_disj, ?_⟩
        intro a ha hAa
        have hne : a ≠ m := by intro h; subst h; rw [hAa] at hAm; exact hAm rfl
        exact hT_cov a (by omega) hAa

/-! ## 3. Linearized KL Numerator `klLin`, Entropy Bounds & Subgroup Covering -/

/-- Pure-`Nat` entropy lower bound from maximum atom weight:
    `X.D * (L_M(X.D) - L_M(Wmax)) ≤ entNum M X`. -/
theorem entNum_ge_of_max_w (M : Nat) {N : Nat} (X : Dist N) (Wmax : Nat)
    (hmax : ∀ i, i < N → X.w i ≤ Wmax) :
    (X.D : Int) * ((log2Scaled M X.D : Int) - (log2Scaled M Wmax : Int)) ≤ entNum M X := by
  unfold entNum
  have hsum_le :
      sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N ≤
      (X.D : Int) * (log2Scaled M Wmax : Int) := by
    have h1 : sumRange (fun i => if 0 < X.w i then (X.w i : Int) * (log2Scaled M (X.w i) : Int) else 0) N ≤
              sumRange (fun i => (X.w i : Int) * (log2Scaled M Wmax : Int)) N := by
      apply sumRange_le; intro i hi
      by_cases hxi : 0 < X.w i
      · simp only [hxi, ↓reduceIte]
        have hlog := log2Scaled_mono (M := M) hxi (hmax i hi)
        exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg (X.w i))
      · have hz : X.w i = 0 := by omega
        simp [hz]
    rw [sumRange_mul_right, sumRange_ofNat, X.hsum] at h1
    exact h1
  rw [Int.mul_sub]
  omega

/-- Linearized KL divergence numerator (cleared by `P.D` only!):
    `klLin M P Q := ∑ P(i) L(P(i)) + P.D L(Q.D) - P.D L(P.D) - ∑ P(i) L(Q(i))`.
    Satisfies `klLin M P Q ≥ -2 * P.D` (from `klNum_nonneg`) AND exact zero-error convolution averaging! -/
def klLin (M : Nat) {N : Nat} (P Q : Dist N) : Int :=
  (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) +
  (P.D : Int) * (log2Scaled M Q.D : Int) -
  (P.D : Int) * (log2Scaled M P.D : Int) -
  (sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N : Int)

theorem klNum_le_klLin_add (M : Nat) {N : Nat} (P Q : Dist N)
    (habs : ∀ i, i < N → 0 < P.w i → 0 < Q.w i) :
    klNum M P Q ≤ klLin M P Q + (P.D : Int) := by
  unfold klNum klLin
  have hle :
      sumRange (fun i => if 0 < P.w i then (P.w i : Int) * ((log2Scaled M (P.w i * Q.D) : Int) - (log2Scaled M (Q.w i * P.D) : Int)) else 0) N ≤
      sumRange (fun i =>
        ((P.w i * log2Scaled M (P.w i) : Nat) : Int) +
        (P.w i : Int) * (log2Scaled M Q.D : Int) -
        (P.w i : Int) * (log2Scaled M P.D : Int) -
        ((P.w i * log2Scaled M (Q.w i) : Nat) : Int) +
        (P.w i : Int)) N := by
    apply sumRange_le; intro i hi
    by_cases hPi : 0 < P.w i
    · have hQi := habs i hi hPi
      have hup := log2Scaled_mul_upper (M := M) hPi Q.hD
      have hlo := log2Scaled_mul_lower (M := M) hQi P.hD
      simp only [hPi, ↓reduceIte, Int.natCast_mul]
      have hdiff : (log2Scaled M (P.w i * Q.D) : Int) - (log2Scaled M (Q.w i * P.D) : Int) ≤
                   (log2Scaled M (P.w i) : Int) + (log2Scaled M Q.D : Int) - (log2Scaled M P.D : Int) - (log2Scaled M (Q.w i) : Int) + 1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg (P.w i))
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one] at hm
      rw [Int.mul_sub]; exact hm
    · have hz : P.w i = 0 := by omega
      simp [hz]
  have hR :
      sumRange (fun i =>
        ((P.w i * log2Scaled M (P.w i) : Nat) : Int) +
        (P.w i : Int) * (log2Scaled M Q.D : Int) -
        (P.w i : Int) * (log2Scaled M P.D : Int) -
        ((P.w i * log2Scaled M (Q.w i) : Nat) : Int) +
        (P.w i : Int)) N =
      (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) +
      (P.D : Int) * (log2Scaled M Q.D : Int) -
      (P.D : Int) * (log2Scaled M P.D : Int) -
      (sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N : Int) + (P.D : Int) := by
    simp only [sumRange_add, sumRange_sub, sumRange_mul_right, sumRange_ofNat, P.hsum]
  rw [hR] at hle; exact hle

theorem klLin_nonneg (M : Nat) {N : Nat} (P Q : Dist N)
    (habs : ∀ i, i < N → 0 < P.w i → 0 < Q.w i) :
    -2 * (P.D : Int) ≤ klLin M P Q := by
  have h1 := klNum_nonneg M P Q habs
  have h2 := klNum_le_klLin_add M P Q habs
  omega

/-- Entropy upper bound from ANY reference distribution `Q` (`Q.w i > 0` on support of `P`):
    `entNum M P ≤ P.D * L_M(Q.D) - ∑ P(i) L_M(Q(i)) + 2 * P.D` (1 LINE from `klLin_nonneg`!). -/
theorem entNum_le_cross_ent (M : Nat) {N : Nat} (P Q : Dist N)
    (habs : ∀ i, i < N → 0 < P.w i → 0 < Q.w i) :
    entNum M P ≤ (P.D : Int) * (log2Scaled M Q.D : Int) -
                 (sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N : Int) + 2 * (P.D : Int) := by
  have hkl := klLin_nonneg M P Q habs
  unfold klLin at hkl
  have hent : entNum M P = (P.D : Int) * (log2Scaled M P.D : Int) -
                           (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) := by
    unfold entNum; congr 1; rw [← sumRange_ofNat]
    apply sumRange_congr; intro i _
    by_cases hp : 0 < P.w i
    · simp only [hp, ↓reduceIte, Int.natCast_mul]
    · have hz : P.w i = 0 := by omega
      simp [hz]
  omega

/-- Upper bound on entropy from support size: if `X.w i = 0` whenever `S i = false`,
    then `entNum M X ≤ X.D * log2Scaled M |S| + 2 * X.D`! -/
theorem entNum_le_log2Scaled_support (M : Nat) {N : Nat} (X : Dist N) (S : Nat → Bool)
    (hS : 0 < countRange S N) (hsupp : ∀ i, i < N → S i = false → X.w i = 0) :
    entNum M X ≤ (X.D : Int) * (log2Scaled M (countRange S N) : Int) + 2 * (X.D : Int) := by
  let U := Dist.unif N S hS
  have hce := entNum_le_cross_ent M X U (by
    intro i hi hxi
    simp only [U, Dist.unif]
    cases hSi : S i
    · exact absurd (hsupp i hi hSi) (Nat.ne_of_gt hxi)
    · simp)
  have hsum0 : sumRangeNat (fun i => X.w i * log2Scaled M (U.w i)) N = 0 := by
    rw [sumRangeNat_congr (g := fun _ => 0) (fun i hi => by
      by_cases hxi : 0 < X.w i
      · simp only [U, Dist.unif]
        cases hSi : S i
        · exact absurd (hsupp i hi hSi) (Nat.ne_of_gt hxi)
        · simp [log2Scaled_one]
      · have hz : X.w i = 0 := by omega
        simp [hz]), sumRangeNat_zero]
  rw [hsum0] at hce
  change entNum M X ≤ (X.D : Int) * (log2Scaled M (countRange S N) : Int) - 0 + 2 * (X.D : Int) at hce
  omega

/-- **Exact Ruzsa Covering from Subgroup Distance (`covering_from_subgroup_ruzsa_dist_f2`):** -/
theorem covering_from_subgroup_ruzsa_dist_f2 (M n K : Nat) (R_num : Int)
    (A H : Nat → Bool)
    (hA : 0 < countRange A (2 ^ n))
    (hH_sg : IsSubgroupF2 n H)
    (hK : countRange (xorSumset n A A) (2 ^ n) ≤ K * countRange A (2 ^ n))
    (hR : ruzsaNum M n (Dist.unif (2 ^ n) A hA)
            (Dist.unif (2 ^ n) H (countRange_pos_iff.mpr ⟨0, Nat.pow_pos (by omega), hH_sg.1⟩))
          ≤ R_num * (countRange A (2 ^ n) : Int) * (countRange H (2 ^ n) : Int)) :
    ∃ (H' T : Nat → Bool),
      IsSubgroupF2 n H' ∧
      countRange H' (2 ^ n) ≤ countRange A (2 ^ n) ∧
      (0 < countRange T (2 ^ n)) ∧
      (log2Scaled M (countRange T (2 ^ n)) : Int) ≤ (log2Scaled M (2 * K) : Int) + R_num + 6 ∧
      ∀ a, a < 2 ^ n → A a = true →
        ∃ t h', t < 2 ^ n ∧ h' < 2 ^ n ∧ T t = true ∧ H' h' = true ∧ a = t ^^^ h' := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  have hH : 0 < countRange H N := countRange_pos_iff.mpr ⟨0, hN, hH_sg.1⟩
  let UA := Dist.unif N A hA
  let UH := Dist.unif N H hH
  have hUAD : UA.D = countRange A N := rfl
  have hUHD : UH.D = countRange H N := rfl
  let w : Nat → Nat := fun x => (Dist.convF2 n UA UH).w x
  obtain ⟨x0, hx0, hw_max⟩ := exists_max_range w hN
  have hw_pos : 0 < w x0 := by
    apply Classical.byContradiction; intro h0
    have hzw : ∀ x, x < N → w x = 0 := fun x hx => by have := hw_max x hx; omega
    have hsum0 : sumRangeNat w N = 0 := by
      rw [sumRangeNat_congr (g := fun _ => 0) hzw, sumRangeNat_zero]
    have hsumD := (Dist.convF2 n UA UH).hsum
    have hposD := (Dist.convF2 n UA UH).hD
    change sumRangeNat w N = _ at hsumD
    omega
  let B : Nat → Bool := fun a => A a && H (a ^^^ x0)
  have hB_cnt : countRange B N = w x0 := by
    rw [countRange_eq_sumRangeNat]
    simp only [w, Dist.convF2, UA, UH, Dist.unif, B]
    apply sumRangeNat_congr; intro a _
    by_cases hAa : A a = true <;> by_cases hHx : H (a ^^^ x0) = true <;> simp [hAa, hHx]
  have hB_pos : 0 < countRange B N := by omega
  have hK_pos : 0 < K := by
    by_cases hk0 : K = 0
    · subst hk0; simp at hK
      have hAA_pos : 0 < countRange (xorSumset n A A) (2 ^ n) := by
        obtain ⟨a0, ha0, hAa0⟩ := countRange_pos_iff.mp hA
        exact countRange_pos_iff.mpr ⟨0, hN, by
          have := xorSumset_mem (A := A) (B := A) ha0 hAa0 hAa0; rw [Nat.xor_self] at this; exact this⟩
      omega
    · omega
  let a := countRange A N
  let h := countRange H N
  let cmax := w x0
  have ha_pos : 0 < a := hA
  have hh_pos : 0 < h := hH
  have hah_pos : (0 : Int) < (a : Int) * (h : Int) := Int.mul_pos (by omega) (by omega)
  have hconv_ge := entNum_ge_of_max_w M (Dist.convF2 n UA UH) cmax hw_max
  have hUA_ent : entNum M UA = (a : Int) * (log2Scaled M a : Int) := entNum_unif M N A hA
  have hUH_ent : entNum M UH = (h : Int) * (log2Scaled M h : Int) := entNum_unif M N H hH
  have hconv_D : (Dist.convF2 n UA UH).D = a * h := rfl
  have hR' : 2 * entNum M (Dist.convF2 n UA UH) - (h : Int) * ((a : Int) * (log2Scaled M a : Int)) -
             (a : Int) * ((h : Int) * (log2Scaled M h : Int)) ≤ R_num * (a : Int) * (h : Int) := by
    change ruzsaNum M n UA UH ≤ R_num * (a : Int) * (h : Int) at hR
    unfold ruzsaNum at hR
    rw [hUA_ent, hUH_ent, hUAD, hUHD] at hR; exact hR
  -- (1) L_M(a) + L_M(h) - 2 L_M(cmax) ≤ R_num
  have hlog_cmax : (log2Scaled M a : Int) + (log2Scaled M h : Int) - 2 * (log2Scaled M cmax : Int) ≤ R_num := by
    have hmul_lo := log2Scaled_mul_lower (M := M) ha_pos hh_pos
    rw [hconv_D, Int.natCast_mul] at hconv_ge
    have hcomb : (a : Int) * (h : Int) * ((log2Scaled M a : Int) + (log2Scaled M h : Int) - 2 * (log2Scaled M cmax : Int) - R_num) ≤ 0 := by
      have h1 : 2 * ((a : Int) * (h : Int) * ((log2Scaled M (a * h) : Int) - (log2Scaled M cmax : Int))) ≤
                2 * entNum M (Dist.convF2 n UA UH) := by omega
      have h2 : (h : Int) * ((a : Int) * (log2Scaled M a : Int)) = (a : Int) * (h : Int) * (log2Scaled M a : Int) := by ac_rfl
      have h3 : (a : Int) * ((h : Int) * (log2Scaled M h : Int)) = (a : Int) * (h : Int) * (log2Scaled M h : Int) := by ac_rfl
      have h4 : R_num * (a : Int) * (h : Int) = (a : Int) * (h : Int) * R_num := by ac_rfl
      have h5 : (a : Int) * (h : Int) * ((log2Scaled M a : Int) + (log2Scaled M h : Int)) ≤
                (a : Int) * (h : Int) * (log2Scaled M (a * h) : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hah_pos)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      rw [Int.mul_sub] at h1
      rw [Int.mul_add] at h5
      have h6 : 2 * ((a : Int) * (h : Int) * (log2Scaled M (a * h) : Int) - (a : Int) * (h : Int) * (log2Scaled M cmax : Int)) =
                2 * ((a : Int) * (h : Int) * (log2Scaled M (a * h) : Int)) - 2 * ((a : Int) * (h : Int) * (log2Scaled M cmax : Int)) := by omega
      have h7 : (a : Int) * (h : Int) * (2 * (log2Scaled M cmax : Int)) = 2 * ((a : Int) * (h : Int) * (log2Scaled M cmax : Int)) := by ac_rfl
      omega
    apply Classical.byContradiction; intro hgt
    have := Int.mul_pos hah_pos (by omega : 0 < (log2Scaled M a : Int) + (log2Scaled M h : Int) - 2 * (log2Scaled M cmax : Int) - R_num)
    omega
  -- (2) L_M(a) - L_M(h) ≤ R_num + 8 and L_M(h) - L_M(a) ≤ R_num + 8
  have hlog_ah : (log2Scaled M a : Int) - (log2Scaled M h : Int) ≤ R_num + 8 := by
    have hge := entNum_convF2_ge_left M n UA UH
    rw [hUA_ent, hUAD, hUHD] at hge
    have hcomb : (a : Int) * (h : Int) * ((log2Scaled M a : Int) - (log2Scaled M h : Int) - R_num - 8) ≤ 0 := by
      have h2 : (h : Int) * ((a : Int) * (log2Scaled M a : Int)) = (a : Int) * (h : Int) * (log2Scaled M a : Int) := by ac_rfl
      have h3 : (a : Int) * ((h : Int) * (log2Scaled M h : Int)) = (a : Int) * (h : Int) * (log2Scaled M h : Int) := by ac_rfl
      have h4 : R_num * (a : Int) * (h : Int) = (a : Int) * (h : Int) * R_num := by ac_rfl
      have h5 : 4 * (a : Int) * (h : Int) = 4 * ((a : Int) * (h : Int)) := by ac_rfl
      rw [h2, h3, h4] at hR'
      rw [h2, h5] at hge
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have h6 : (a : Int) * (h : Int) * 8 = 8 * ((a : Int) * (h : Int)) := by ac_rfl
      rw [h6]; omega
    apply Classical.byContradiction; intro hgt
    have := Int.mul_pos hah_pos (by omega : 0 < (log2Scaled M a : Int) - (log2Scaled M h : Int) - R_num - 8)
    omega
  have hlog_ha : (log2Scaled M h : Int) - (log2Scaled M a : Int) ≤ R_num + 8 := by
    have hge := entNum_convF2_ge_left M n UH UA
    rw [convF2_comm_entNum M n UH UA, hUH_ent, hUAD, hUHD] at hge
    have hcomb : (a : Int) * (h : Int) * ((log2Scaled M h : Int) - (log2Scaled M a : Int) - R_num - 8) ≤ 0 := by
      have h2 : (h : Int) * ((a : Int) * (log2Scaled M a : Int)) = (a : Int) * (h : Int) * (log2Scaled M a : Int) := by ac_rfl
      have h3 : (a : Int) * ((h : Int) * (log2Scaled M h : Int)) = (a : Int) * (h : Int) * (log2Scaled M h : Int) := by ac_rfl
      have h4 : R_num * (a : Int) * (h : Int) = (a : Int) * (h : Int) * R_num := by ac_rfl
      have h5 : 4 * (h : Int) * (a : Int) = 4 * ((a : Int) * (h : Int)) := by ac_rfl
      rw [h2, h3, h4] at hR'
      rw [h3, h5] at hge
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have h6 : (a : Int) * (h : Int) * 8 = 8 * ((a : Int) * (h : Int)) := by ac_rfl
      rw [h6]; omega
    apply Classical.byContradiction; intro hgt
    have := Int.mul_pos hah_pos (by omega : 0 < (log2Scaled M h : Int) - (log2Scaled M a : Int) - R_num - 8)
    omega
  obtain ⟨T0, hT0_sub, hT0_cnt, hT0_cov⟩ := ruzsa_covering_f2 n A B hB_pos
  have hAB_le_AA : countRange (xorSumset n A B) N ≤ countRange (xorSumset n A A) N := by
    apply countRange_mono; intro z _ hz
    obtain ⟨x, hx, hAx, hBx⟩ := (xorSumset_true_iff n A B z).mp hz
    simp only [B, Bool.and_eq_true] at hBx
    exact (xorSumset_true_iff n A A z).mpr ⟨x, hx, hAx, hBx.1⟩
  have hT0_cmax : countRange T0 N * cmax ≤ K * a := by
    change countRange T0 N * w x0 ≤ K * countRange A N
    rw [← hB_cnt]; exact Nat.le_trans hT0_cnt (Nat.le_trans hAB_le_AA hK)
  have hT0_pos : 0 < countRange T0 N := by
    obtain ⟨a0, ha0, hAa0⟩ := countRange_pos_iff.mp hA
    obtain ⟨t, _, _, ht, _, _, hTt, _, _, _⟩ := hT0_cov a0 ha0 hAa0
    exact countRange_pos_iff.mpr ⟨t, ht, hTt⟩
  have hT0_H_cov : ∀ x, x < N → A x = true →
      ∃ t u, t < N ∧ u < N ∧ T0 t = true ∧ H u = true ∧ x = t ^^^ u := by
    intro x hx hAx
    obtain ⟨t, b₁, b₂, ht, hb₁, hb₂, hTt, hB1, hB2, heq⟩ := hT0_cov x hx hAx
    simp only [B, Bool.and_eq_true] at hB1 hB2
    have hu_H : H (b₁ ^^^ b₂) = true := by
      have h1 := hH_sg.2 (b₁ ^^^ x0) (b₂ ^^^ x0) (xor_lt_pow_two hb₁ hx0) (xor_lt_pow_two hb₂ hx0) hB1.2 hB2.2
      have hsimp : (b₁ ^^^ x0) ^^^ (b₂ ^^^ x0) = b₁ ^^^ b₂ := by
        calc (b₁ ^^^ x0) ^^^ (b₂ ^^^ x0) = ((b₁ ^^^ x0) ^^^ x0) ^^^ b₂ := by rw [Nat.xor_comm b₂ x0, ← Nat.xor_assoc]
           _ = b₁ ^^^ b₂ := by rw [xor_cancel_right]
      rw [hsimp] at h1; exact h1
    exact ⟨t, b₁ ^^^ b₂, ht, xor_lt_pow_two hb₁ hb₂, hTt, hu_H, by rw [heq, Nat.xor_assoc]⟩
  by_cases hha : h ≤ a
  · refine ⟨H, T0, hH_sg, hha, hT0_pos, ?_, hT0_H_cov⟩
    have hmul_lo : log2Scaled M (countRange T0 N) + log2Scaled M cmax ≤ log2Scaled M (countRange T0 N * cmax) :=
      log2Scaled_mul_lower hT0_pos hw_pos
    have hmono : log2Scaled M (countRange T0 N * cmax) ≤ log2Scaled M (K * a) :=
      log2Scaled_mono (Nat.mul_pos hT0_pos hw_pos) hT0_cmax
    have hmul_hi : log2Scaled M (K * a) ≤ log2Scaled M K + log2Scaled M a + 1 :=
      log2Scaled_mul_upper hK_pos ha_pos
    have hK_le_2K : log2Scaled M K ≤ log2Scaled M (2 * K) :=
      log2Scaled_mono hK_pos (by omega : K ≤ 2 * K)
    change (log2Scaled M (countRange T0 N) : Int) ≤ (log2Scaled M (2 * K) : Int) + R_num + 6
    omega
  · obtain ⟨H', C, hH'_sg, hH'_le, hH'_big, hC_sz, hC_cov⟩ := subgroup_halve_to_bound n a ha_pos H hH_sg
    have hH'_big2 : a < 2 * countRange H' N := by
      rcases hH'_big with heq | hgt
      · change countRange H' N = h at heq; omega
      · exact hgt
    let T := xorSumset n T0 C
    have hT_cov : ∀ x, x < N → A x = true →
        ∃ t h', t < N ∧ h' < N ∧ T t = true ∧ H' h' = true ∧ x = t ^^^ h' := by
      intro x hx hAx
      obtain ⟨t0, u, ht0, hu, hT0t0, hHu, h1⟩ := hT0_H_cov x hx hAx
      obtain ⟨c, h', hc, hh', hCc, hH'h', h2⟩ := hC_cov u hu hHu
      exact ⟨t0 ^^^ c, h', xor_lt_pow_two ht0 hc, hh', xorSumset_mem ht0 hT0t0 hCc, hH'h', by rw [h1, h2, Nat.xor_assoc]⟩
    have hT_pos : 0 < countRange T N := by
      obtain ⟨a0, ha0, hAa0⟩ := countRange_pos_iff.mp hA
      obtain ⟨t, _, ht, _, hTt, _, _⟩ := hT_cov a0 ha0 hAa0
      exact countRange_pos_iff.mpr ⟨t, ht, hTt⟩
    have hT_le : countRange T N ≤ countRange T0 N * countRange C N := by
      rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
      have hle1 : sumRangeNat (fun z => if T z then 1 else 0) N ≤
                  sumRangeNat (fun z => sumRangeNat (fun t0 => if T0 t0 && C (t0 ^^^ z) then 1 else 0) N) N := by
        apply sumRangeNat_le; intro z _
        cases hTz : T z
        · simp
        · simp only [↓reduceIte]
          obtain ⟨t0, ht0, hT0t0, hC⟩ := (xorSumset_true_iff n T0 C z).mp hTz
          have hmem := sumRangeNat_le_of_mem (f := fun t => if T0 t && C (t ^^^ z) then 1 else 0) ht0
          simp only [hT0t0, hC, Bool.and_self, ↓reduceIte] at hmem; exact hmem
      rw [sumRangeNat_swap] at hle1
      have hrhs : sumRangeNat (fun t0 => sumRangeNat (fun z => if T0 t0 && C (t0 ^^^ z) then 1 else 0) N) N =
                  sumRangeNat (fun t0 => if T0 t0 then 1 else 0) N * sumRangeNat (fun z => if C z then 1 else 0) N := by
        have hinner : ∀ t0, t0 < N →
            sumRangeNat (fun z => if T0 t0 && C (t0 ^^^ z) then 1 else 0) N =
            (if T0 t0 then 1 else 0) * sumRangeNat (fun z => if C z then 1 else 0) N := by
          intro t0 ht0
          cases h1 : T0 t0
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]; exact sumRangeNat_zero N
          · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
            have hsh := sumRangeNat_xor_shift ht0 (fun z => if C z then 1 else 0)
            have hcm : sumRangeNat (fun z => if C (t0 ^^^ z) then 1 else 0) N =
                       sumRangeNat (fun z => if C (z ^^^ t0) then 1 else 0) N :=
              sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
            rw [hcm, hsh]
        rw [sumRangeNat_congr hinner, sumRangeNat_mul_right]
      omega
    have hT_cmax : countRange T N * cmax ≤ 2 * K * h := by
      have hH'_pos : 0 < countRange H' N := countRange_pos_iff.mpr ⟨0, hN, hH'_sg.1⟩
      have h1 : countRange T N * cmax * countRange H' N ≤ (K * a) * h := by
        calc countRange T N * cmax * countRange H' N
            ≤ (countRange T0 N * countRange C N) * cmax * countRange H' N :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT_le)
          _ = (countRange T0 N * cmax) * (countRange C N * countRange H' N) := by ac_rfl
          _ ≤ (K * a) * h := Nat.mul_le_mul hT0_cmax hC_sz
      have h2 : (K * a) * h ≤ (2 * K * h) * countRange H' N := by
        have : a ≤ 2 * countRange H' N := Nat.le_of_lt hH'_big2
        calc (K * a) * h = (K * h) * a := by ac_rfl
           _ ≤ (K * h) * (2 * countRange H' N) := Nat.mul_le_mul_left _ this
           _ = (2 * K * h) * countRange H' N := by ac_rfl
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hH'_pos
    refine ⟨H', T, hH'_sg, hH'_le, hT_pos, ?_, hT_cov⟩
    have hmul_lo : log2Scaled M (countRange T N) + log2Scaled M cmax ≤ log2Scaled M (countRange T N * cmax) :=
      log2Scaled_mul_lower hT_pos hw_pos
    have hmono : log2Scaled M (countRange T N * cmax) ≤ log2Scaled M (2 * K * h) :=
      log2Scaled_mono (Nat.mul_pos hT_pos hw_pos) hT_cmax
    have hmul_hi : log2Scaled M (2 * K * h) ≤ log2Scaled M (2 * K) + log2Scaled M h + 1 :=
      log2Scaled_mul_upper (by omega : 0 < 2 * K) hh_pos
    change (log2Scaled M (countRange T N) : Int) ≤ (log2Scaled M (2 * K) : Int) + R_num + 6
    omega

/-! ## 4. Zero-Sqrt Pinsker, Exact KL-Averaging & Gap-Threshold Stabilizer Extraction -/

theorem nat_bernoulli_add_pow (x y t : Nat) :
    x ^ t + t * x ^ (t - 1) * y ≤ (x + y) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          have h1 : (x + y) ^ (m + 2) = (x + y) ^ (m + 1) * (x + y) := Nat.pow_succ _ _
          rw [h1]
          have ih' : x ^ (m + 1) + (m + 1) * x ^ m * y ≤ (x + y) ^ (m + 1) := ih
          have h2 : (x ^ (m + 1) + (m + 1) * x ^ m * y) * (x + y) ≤ (x + y) ^ (m + 1) * (x + y) :=
            Nat.mul_le_mul_right (x + y) ih'
          have hexp : (x ^ (m + 1) + (m + 1) * x ^ m * y) * (x + y) =
              x ^ (m + 2) + (m + 2) * x ^ (m + 1) * y + (m + 1) * x ^ m * y * y := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have p1 : x ^ (m + 1) * x = x ^ (m + 2) := (Nat.pow_succ x (m + 1)).symm
            have p2 : (m + 1) * x ^ m * y * x = (m + 1) * x ^ (m + 1) * y := by
              have px : x ^ m * x = x ^ (m + 1) := (Nat.pow_succ x m).symm
              calc (m + 1) * x ^ m * y * x = (m + 1) * (x ^ m * x) * y := by ac_rfl
                 _ = (m + 1) * x ^ (m + 1) * y := by rw [px]
            have p3 : x ^ (m + 1) * y + (m + 1) * x ^ (m + 1) * y = (m + 2) * x ^ (m + 1) * y := by
              have hc : (m + 2) * x ^ (m + 1) = x ^ (m + 1) + (m + 1) * x ^ (m + 1) := by
                calc (m + 2) * x ^ (m + 1) = (1 + (m + 1)) * x ^ (m + 1) := by congr 1; omega
                   _ = x ^ (m + 1) + (m + 1) * x ^ (m + 1) := by rw [Nat.add_mul, Nat.one_mul]
              rw [hc, Nat.add_mul (x ^ (m + 1))]
            rw [p1, p2]
            calc x ^ (m + 2) + x ^ (m + 1) * y + ((m + 1) * x ^ (m + 1) * y + (m + 1) * x ^ m * y * y)
                = x ^ (m + 2) + (x ^ (m + 1) * y + (m + 1) * x ^ (m + 1) * y) + (m + 1) * x ^ m * y * y := by omega
              _ = x ^ (m + 2) + (m + 2) * x ^ (m + 1) * y + (m + 1) * x ^ m * y * y := by rw [p3]
          change x ^ (m + 2) + (m + 2) * x ^ (m + 1) * y ≤ (x + y) ^ (m + 1) * (x + y)
          omega

theorem kl_binary_pow_of_gap {D a b t : Nat} (hD : 0 < D) (ha : a ≤ D) (hb : b ≤ D)
    (ht : 0 < t) (hgap : 2 * D * D ≤ t * (if a ≥ b then a - b else b - a) * (if a ≥ b then a - b else b - a)) :
    2 ^ D * b ^ (a * t) * (D - b) ^ ((D - a) * t) ≤
    a ^ (a * t) * (D - a) ^ ((D - a) * t) := by
  let Δ := if a ≥ b then a - b else b - a
  have hΔ_le : Δ ≤ D := by
    by_cases h : a ≥ b <;> simp only [Δ, h, ↓reduceIte] <;> omega
  have hΔ2_lt : Δ * Δ < 2 * D * D := by
    have h1 : Δ * Δ ≤ D * D := Nat.mul_le_mul hΔ_le hΔ_le
    have h2 : 0 < D * D := Nat.mul_pos hD hD
    have h3 : 2 * D * D = 2 * (D * D) := Nat.mul_assoc 2 D D
    omega
  let x := 2 * D * D - Δ * Δ
  have hx_pos : 0 < x := by omega
  have hx_add : x + Δ * Δ = 2 * D * D := by omega
  have hbern := nat_bernoulli_add_pow x (Δ * Δ) t
  rw [hx_add] at hbern
  have h2x_le : 2 * x ^ t ≤ (2 * D * D) ^ t := by
    have ht1 : x ^ t = x ^ (t - 1) * x := by
      cases t with
      | zero => omega
      | succ k => simp [Nat.pow_succ]
    have hmul : x ≤ t * (Δ * Δ) := by
      have : t * (Δ * Δ) = t * Δ * Δ := (Nat.mul_assoc t Δ Δ).symm
      have hgap' : 2 * D * D ≤ t * Δ * Δ := hgap
      rw [this]; dsimp only [x]; omega
    have hstep2 : x ^ (t - 1) * x ≤ t * x ^ (t - 1) * (Δ * Δ) := by
      calc x ^ (t - 1) * x ≤ x ^ (t - 1) * (t * (Δ * Δ)) := Nat.mul_le_mul_left _ hmul
         _ = t * x ^ (t - 1) * (Δ * Δ) := by ac_rfl
    rw [← ht1] at hstep2; omega
  have hpin := pinsker_binary_nat_prod hD ha hb
  have hsq_eq : (if a ≥ b then a - b else b - a) ^ 2 = Δ * Δ := by
    change Δ ^ 2 = Δ * Δ; rw [Nat.pow_succ, Nat.pow_one]
  rw [hsq_eq] at hpin
  change (2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a)) ≤ x ^ D * (a ^ a * (D - a) ^ (D - a)) at hpin
  have hpin_t := Nat.pow_le_pow_left hpin t
  have hL : ((2 * D * D) ^ D * (b ^ a * (D - b) ^ (D - a))) ^ t =
            ((2 * D * D) ^ t) ^ D * b ^ (a * t) * (D - b) ^ ((D - a) * t) := by
    simp only [Nat.mul_pow, ← Nat.pow_mul]
    rw [Nat.mul_comm D t]; ac_rfl
  have hR : (x ^ D * (a ^ a * (D - a) ^ (D - a))) ^ t =
            (x ^ t) ^ D * a ^ (a * t) * (D - a) ^ ((D - a) * t) := by
    simp only [Nat.mul_pow, ← Nat.pow_mul]
    rw [Nat.mul_comm D t]; ac_rfl
  rw [hL, hR] at hpin_t
  have h2x_D : (2 * x ^ t) ^ D ≤ ((2 * D * D) ^ t) ^ D := Nat.pow_le_pow_left h2x_le D
  rw [Nat.mul_pow] at h2x_D
  have hchain : (x ^ t) ^ D * (2 ^ D * b ^ (a * t) * (D - b) ^ ((D - a) * t)) ≤
                (x ^ t) ^ D * (a ^ (a * t) * (D - a) ^ ((D - a) * t)) := by
    calc (x ^ t) ^ D * (2 ^ D * b ^ (a * t) * (D - b) ^ ((D - a) * t))
        = (2 ^ D * (x ^ t) ^ D) * b ^ (a * t) * (D - b) ^ ((D - a) * t) := by ac_rfl
      _ ≤ ((2 * D * D) ^ t) ^ D * b ^ (a * t) * (D - b) ^ ((D - a) * t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2x_D)
      _ ≤ (x ^ t) ^ D * a ^ (a * t) * (D - a) ^ ((D - a) * t) := hpin_t
      _ = (x ^ t) ^ D * (a ^ (a * t) * (D - a) ^ ((D - a) * t)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (Nat.pow_pos hx_pos))

/-- **Full-Distribution Pointwise Pinsker Inequality (`pinsker_pointwise_klLin`, Zero `Real`!):**
    For ANY `P, Q : Dist N` with `Q.D = P.D` (`P ≪ Q`), ANY `z < N`, and ANY `t > 0`:
    If `t * |P.w z - Q.w z|^2 ≥ 2 * P.D^2`, then `M * P.D ≤ t * klLin M P Q + t * P.D`!! -/
theorem pinsker_pointwise_klLin (M : Nat) {N : Nat} (P Q : Dist N) (hDQ : Q.D = P.D)
    (habs : ∀ i, i < N → 0 < P.w i → 0 < Q.w i)
    (z : Nat) (hz : z < N) (t : Nat) (ht : 0 < t)
    (hgap : 2 * P.D * P.D ≤ t * (if P.w z ≥ Q.w z then P.w z - Q.w z else Q.w z - P.w z) *
                                (if P.w z ≥ Q.w z then P.w z - Q.w z else Q.w z - P.w z)) :
    (M : Int) * (P.D : Int) ≤ (t : Int) * klLin M P Q + (t : Int) * (P.D : Int) := by
  let D := P.D
  let a := P.w z
  let b := Q.w z
  have ha_le : a ≤ D := Dist.w_le_D P hz
  have hb_le : b ≤ D := by
    have hq := Dist.w_le_D Q hz
    change b ≤ P.D; rw [← hDQ]; exact hq
  let w' : Nat → Nat := fun i => if i = z then 0 else P.w i
  let q' : Nat → Nat := fun i => if i = z then 0 else Q.w i
  have hw'_sum : sumRangeNat w' N = D - a := by
    have hsplit : sumRangeNat P.w N = sumRangeNat w' N + a := by
      have h1 : sumRangeNat P.w N = sumRangeNat (fun i => w' i + if i = z then P.w z else 0) N :=
        sumRangeNat_congr (fun i _ => by by_cases h : i = z <;> simp [w', h])
      rw [h1, sumRangeNat_add, sumRangeNat_delta hz]
    rw [P.hsum] at hsplit; omega
  have hq'_sum : sumRangeNat q' N = D - b := by
    have hsplit : sumRangeNat Q.w N = sumRangeNat q' N + b := by
      have h1 : sumRangeNat Q.w N = sumRangeNat (fun i => q' i + if i = z then Q.w z else 0) N :=
        sumRangeNat_congr (fun i _ => by by_cases h : i = z <;> simp [q', h])
      rw [h1, sumRangeNat_add, sumRangeNat_delta hz]
    rw [Q.hsum, hDQ] at hsplit; omega
  -- Extract factor at z from full products:
  have hprod_split : ∀ (f : Nat → Nat),
      prodRangeNat f N = f z * prodRangeNat (fun i => if i = z then 1 else f i) N := by
    intro f
    have hδ : ∀ m, m ≤ N →
        (z < m → prodRangeNat f m = f z * prodRangeNat (fun i => if i = z then 1 else f i) m) ∧
        (m ≤ z → prodRangeNat f m = prodRangeNat (fun i => if i = z then 1 else f i) m) := by
      intro m hm
      induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
          constructor
          · intro hlt; simp only [prodRangeNat]
            by_cases heq : k = z
            · subst heq; simp only [↓reduceIte, Nat.mul_one]
              rw [(ih (by omega)).2 (by omega), Nat.mul_comm]
            · simp only [heq, ↓reduceIte]
              rw [(ih (by omega)).1 (by omega), Nat.mul_assoc]
          · intro hle; simp only [prodRangeNat]
            have hn : k ≠ z := by omega
            simp only [hn, ↓reduceIte]; rw [(ih (by omega)).2 (by omega)]
    exact (hδ N (Nat.le_refl N)).1 hz
  have hbin := kl_binary_pow_of_gap P.hD ha_le hb_le ht hgap
  have hfull_prod :
      2 ^ D * (prodRangeNat (fun i => Q.w i ^ P.w i) N) ^ t ≤
      (prodRangeNat (fun i => P.w i ^ P.w i) N) ^ t := by
    let PQ' := prodRangeNat (fun i => if i = z then 1 else Q.w i ^ P.w i) N
    let PP' := prodRangeNat (fun i => if i = z then 1 else P.w i ^ P.w i) N
    rw [hprod_split (fun i => Q.w i ^ P.w i), hprod_split (fun i => P.w i ^ P.w i)]
    change 2 ^ D * (b ^ a * PQ') ^ t ≤ (a ^ a * PP') ^ t
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    by_cases hDa : D - a = 0
    · have hPi0_all : ∀ i, i < N → i ≠ z → P.w i = 0 := by
        intro i hi hiz
        have hle := sumRangeNat_le_of_mem (f := w') hi
        rw [hw'_sum, hDa] at hle; simp [w', hiz] at hle; exact hle
      have hPQ1 : PQ' = 1 := prodRangeNat_eq_one_of (fun i hi => by
        by_cases hiz : i = z
        · simp [hiz]
        · simp [hiz, hPi0_all i hi hiz])
      have hPP1 : PP' = 1 := prodRangeNat_eq_one_of (fun i hi => by
        by_cases hiz : i = z
        · simp [hiz]
        · simp [hiz, hPi0_all i hi hiz])
      rw [hPQ1, hPP1, Nat.one_pow, Nat.mul_one, Nat.mul_one]
      rw [hDa, Nat.zero_mul, Nat.pow_zero, Nat.mul_one, Nat.mul_one] at hbin
      exact hbin
    · have hDa_pos : 0 < D - a := by omega
      -- Since D - a > 0, there is some i ≠ z with P.w i > 0, hence Q.w i > 0, hence D - b > 0!
      have hDb_pos : 0 < D - b := by
        apply Classical.byContradiction; intro h0
        have hq0 : sumRangeNat q' N = 0 := by omega
        have hw0 : sumRangeNat w' N = 0 := by
          rw [sumRangeNat_congr (g := fun _ => 0) (fun i hi => by
            by_cases hiz : i = z
            · simp [w', hiz]
            · by_cases hPi : 0 < P.w i
              · have hQi := habs i hi hPi
                have hmem := sumRangeNat_le_of_mem (f := q') hi
                rw [hq0] at hmem; simp [q', hiz] at hmem; omega
              · simp [w', hiz]; omega), sumRangeNat_zero]
        omega
      -- Complement inequality via `gibbs_prod_le`!
      have hcomp : (D - a) ^ (D - a) * PQ' ≤ (D - b) ^ (D - a) * PP' := by
        let aa : Nat → Nat := fun i => q' i * (D - a)
        let bb : Nat → Nat := fun i => w' i * (D - b)
        have hgib := gibbs_prod_le w' aa bb N
          (fun i _ hwi => Nat.mul_pos hwi hDb_pos)
          (by
            dsimp only
            let b' := fun i => if 0 < w' i then bb i else 1
            let Qp := prodRangeNat b' N
            have hmul : (D - b) * sumRangeNat (fun i => w' i * (aa i * prodExcept b' N i)) N ≤
                        (D - b) * (sumRangeNat w' N * Qp) := by
              rw [← sumRangeNat_mul_left]
              have hle : sumRangeNat (fun i => (D - b) * (w' i * (aa i * prodExcept b' N i))) N ≤
                         sumRangeNat (fun i => q' i * ((D - a) * Qp)) N := by
                apply sumRangeNat_le; intro i hi
                by_cases hwi : 0 < w' i
                · have hpe : b' i * prodExcept b' N i = Qp := mul_prodExcept b' hi
                  have hbi : b' i = w' i * (D - b) := by simp only [b', bb, hwi, ↓reduceIte]
                  rw [hbi] at hpe
                  have heq : (D - b) * (w' i * (aa i * prodExcept b' N i)) = q' i * ((D - a) * Qp) := by
                    simp only [aa]
                    calc (D - b) * (w' i * (q' i * (D - a) * prodExcept b' N i))
                        = q' i * ((D - a) * (w' i * (D - b) * prodExcept b' N i)) := by ac_rfl
                      _ = q' i * ((D - a) * Qp) := by rw [hpe]
                  rw [heq]; exact Nat.le_refl _
                · have hz0 : w' i = 0 := by omega
                  simp [hz0]
              rw [sumRangeNat_mul_right, hq'_sum] at hle
              rw [hw'_sum]; exact hle
            exact Nat.le_of_mul_le_mul_left hmul hDb_pos)
        -- Split products `(q' i * (D - a))^{w' i}` and `(w' i * (D - b))^{w' i}`!
        have hsplit_c : ∀ (f : Nat → Nat) (c : Nat),
            prodRangeNat (fun i => (f i * c) ^ w' i) N = c ^ (sumRangeNat w' N) * prodRangeNat (fun i => f i ^ w' i) N := by
          intro f c
          have hgen : ∀ k, prodRangeNat (fun i => (f i * c) ^ w' i) k =
                           c ^ (sumRangeNat w' k) * prodRangeNat (fun i => f i ^ w' i) k := by
            intro k; induction k with
            | zero => simp [prodRangeNat, sumRangeNat]
            | succ r ihr =>
                simp only [prodRangeNat, sumRangeNat]
                rw [ihr, Nat.mul_pow, Nat.pow_add]; ac_rfl
          exact hgen N
        rw [hsplit_c q' (D - a), hsplit_c w' (D - b), hw'_sum] at hgib
        have h1 : prodRangeNat (fun i => q' i ^ w' i) N = PQ' :=
          prodRangeNat_congr (fun i _ => by by_cases h : i = z <;> simp [w', q', h])
        have h2 : prodRangeNat (fun i => w' i ^ w' i) N = PP' :=
          prodRangeNat_congr (fun i _ => by by_cases h : i = z <;> simp [w', h])
        rw [h1, h2] at hgib; exact hgib
      have hcomp_t : (D - a) ^ ((D - a) * t) * PQ' ^ t ≤ (D - b) ^ ((D - a) * t) * PP' ^ t := by
        have ht' := Nat.pow_le_pow_left hcomp t
        simp only [Nat.mul_pow, ← Nat.pow_mul] at ht'; exact ht'
      have hchain :
          (D - a) ^ ((D - a) * t) * (2 ^ D * (b ^ (a * t) * PQ' ^ t)) ≤
          (D - a) ^ ((D - a) * t) * (a ^ (a * t) * PP' ^ t) := by
        calc (D - a) ^ ((D - a) * t) * (2 ^ D * (b ^ (a * t) * PQ' ^ t))
            = (2 ^ D * b ^ (a * t)) * ((D - a) ^ ((D - a) * t) * PQ' ^ t) := by ac_rfl
          _ ≤ (2 ^ D * b ^ (a * t)) * ((D - b) ^ ((D - a) * t) * PP' ^ t) :=
              Nat.mul_le_mul_left _ hcomp_t
          _ = (2 ^ D * b ^ (a * t) * (D - b) ^ ((D - a) * t)) * PP' ^ t := by ac_rfl
          _ ≤ (a ^ (a * t) * (D - a) ^ ((D - a) * t)) * PP' ^ t := Nat.mul_le_mul_right _ hbin
          _ = (D - a) ^ ((D - a) * t) * (a ^ (a * t) * PP' ^ t) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos hDa_pos)
  -- Raise `hfull_prod` to power M and compare powers of 2!
  have hpowM :
      2 ^ (M * D) * prodRangeNat (fun i => (Q.w i ^ M) ^ (t * P.w i)) N ≤
      prodRangeNat (fun i => (P.w i ^ M) ^ (t * P.w i)) N := by
    have hm := Nat.pow_le_pow_left hfull_prod M
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D M] at hm
    have hprod_pow : ∀ (f : Nat → Nat),
        ((prodRangeNat (fun i => f i ^ P.w i) N) ^ t) ^ M =
        prodRangeNat (fun i => (f i ^ M) ^ (t * P.w i)) N := by
      intro f; rw [← Nat.pow_mul]
      have h1 : ∀ k, (prodRangeNat (fun i => f i ^ P.w i) k) ^ (t * M) =
                     prodRangeNat (fun i => (f i ^ M) ^ (t * P.w i)) k := by
        intro k; induction k with
        | zero => simp [prodRangeNat]
        | succ r ihr => simp only [prodRangeNat, Nat.mul_pow, ihr, ← Nat.pow_mul]; congr 2; ac_rfl
      exact h1 N
    rw [hprod_pow Q.w, hprod_pow P.w] at hm; exact hm
  have h2L : 2 ^ (M * D + t * sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N) ≤
             2 ^ (M * D) * prodRangeNat (fun i => (Q.w i ^ M) ^ (t * P.w i)) N := by
    rw [Nat.pow_add]; apply Nat.mul_le_mul_left
    have hsub : ∀ k, k ≤ N →
        2 ^ (t * sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) k) ≤
        prodRangeNat (fun i => (Q.w i ^ M) ^ (t * P.w i)) k := by
      intro k hk; induction k with
      | zero => simp [sumRangeNat, prodRangeNat]
      | succ r ihr =>
          simp only [sumRangeNat, prodRangeNat, Nat.mul_add, Nat.pow_add]
          apply Nat.mul_le_mul (ihr (by omega))
          by_cases hPr : 0 < P.w r
          · have hQr := habs r (by omega) hPr
            have h1 := Nat.pow_le_pow_left (pow_two_log2Scaled_le (M := M) hQr) (t * P.w r)
            rw [← Nat.pow_mul] at h1
            have heq : log2Scaled M (Q.w r) * (t * P.w r) = t * (P.w r * log2Scaled M (Q.w r)) := by ac_rfl
            rw [heq] at h1; exact h1
          · have hz' : P.w r = 0 := by omega
            simp [hz']
    exact hsub N (Nat.le_refl N)
  have h2R : prodRangeNat (fun i => (P.w i ^ M) ^ (t * P.w i)) N ≤
             2 ^ (t * sumRangeNat (fun i => P.w i * (log2Scaled M (P.w i) + 1)) N) := by
    have hsub : ∀ k,
        prodRangeNat (fun i => (P.w i ^ M) ^ (t * P.w i)) k ≤
        2 ^ (t * sumRangeNat (fun i => P.w i * (log2Scaled M (P.w i) + 1)) k) := by
      intro k; induction k with
      | zero => simp [sumRangeNat, prodRangeNat]
      | succ r ihr =>
          simp only [sumRangeNat, prodRangeNat]
          rw [Nat.mul_add, Nat.pow_add]
          apply Nat.mul_le_mul ihr
          have h1 := Nat.pow_le_pow_left (Nat.le_of_lt (lt_pow_two_log2Scaled_succ M (P.w r))) (t * P.w r)
          rw [← Nat.pow_mul 2] at h1
          have heq : (log2Scaled M (P.w r) + 1) * (t * P.w r) = t * (P.w r * (log2Scaled M (P.w r) + 1)) := by ac_rfl
          rw [heq] at h1; exact h1
    exact hsub N
  have hexp_le : M * D + t * sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N ≤
                 t * sumRangeNat (fun i => P.w i * (log2Scaled M (P.w i) + 1)) N := by
    have hchain := Nat.le_trans h2L (Nat.le_trans hpowM h2R)
    exact Nat.le_of_not_lt fun hgt =>
      Nat.not_le_of_gt (Nat.pow_lt_pow_right (by omega : 1 < 2) hgt) hchain
  have hRsum : sumRangeNat (fun i => P.w i * (log2Scaled M (P.w i) + 1)) N =
               sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N + D := by
    have h1 : sumRangeNat (fun i => P.w i * (log2Scaled M (P.w i) + 1)) N =
              sumRangeNat (fun i => P.w i * log2Scaled M (P.w i) + P.w i) N :=
      sumRangeNat_congr (fun i _ => by rw [Nat.mul_add, Nat.mul_one])
    rw [h1, sumRangeNat_add, P.hsum]
  rw [hRsum, Nat.mul_add] at hexp_le
  unfold klLin; rw [hDQ]
  have hcast : (M : Int) * (D : Int) + (t : Int) * (sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N : Int) ≤
               (t : Int) * (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) + (t : Int) * (D : Int) := by
    exact_mod_cast hexp_le
  rw [Int.mul_sub]
  have hcancel : (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) +
                 (D : Int) * (log2Scaled M D : Int) - (D : Int) * (log2Scaled M D : Int) =
                 (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) := by omega
  change (M : Int) * (D : Int) ≤
         (t : Int) * ((sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) +
           (D : Int) * (log2Scaled M D : Int) - (D : Int) * (log2Scaled M D : Int)) -
         (t : Int) * (sumRangeNat (fun i => P.w i * log2Scaled M (Q.w i)) N : Int) + (t : Int) * (D : Int)
  rw [hcancel]; omega

/-- **Exact Zero-Error KL-Averaging Identity (`klLin_avg_conv_eq_self_ruzsa`):**
    `∑_y X.w y * klLin M (shiftF2 n X y) (X ⊕ X) = entNum M (X ⊕ X) - X.D * entNum M X`! -/
theorem klLin_avg_conv_eq_self_ruzsa (M n : Nat) (X : Dist (2 ^ n)) :
    let N := 2 ^ n
    let Z := Dist.convF2 n X X
    sumRange (fun y =>
      if hy : y < N then (X.w y : Int) * klLin M (Dist.shiftF2 n X y hy) Z else 0) N =
    entNum M Z - (X.D : Int) * entNum M X := by
  intro N Z
  have hterm : ∀ y, y < N →
      (if hy : y < N then (X.w y : Int) * klLin M (Dist.shiftF2 n X y hy) Z else 0) =
      (X.w y : Int) * ((sumRangeNat (fun x => X.w x * log2Scaled M (X.w x)) N : Int) +
                       (X.D : Int) * (log2Scaled M Z.D : Int) -
                       (X.D : Int) * (log2Scaled M X.D : Int)) -
      (X.w y : Int) * (sumRangeNat (fun z => X.w (z ^^^ y) * log2Scaled M (Z.w z)) N : Int) := by
    intro y hy
    simp only [hy, ↓reduceDIte]
    unfold klLin
    have hSD : (Dist.shiftF2 n X y hy).D = X.D := rfl
    rw [hSD]
    have hsh : sumRangeNat (fun z => (Dist.shiftF2 n X y hy).w z * log2Scaled M ((Dist.shiftF2 n X y hy).w z)) N =
               sumRangeNat (fun x => X.w x * log2Scaled M (X.w x)) N :=
      sumRangeNat_xor_shift hy (fun x => X.w x * log2Scaled M (X.w x))
    rw [hsh, Int.mul_sub]
    rfl
  rw [sumRange_congr hterm, sumRange_sub, sumRange_mul_right, sumRange_ofNat, X.hsum]
  have hZsum :
      sumRange (fun y => (X.w y : Int) * (sumRangeNat (fun z => X.w (z ^^^ y) * log2Scaled M (Z.w z)) N : Int)) N =
      (sumRangeNat (fun z => Z.w z * log2Scaled M (Z.w z)) N : Int) := by
    have hnat : sumRangeNat (fun y => X.w y * sumRangeNat (fun z => X.w (z ^^^ y) * log2Scaled M (Z.w z)) N) N =
                sumRangeNat (fun z => Z.w z * log2Scaled M (Z.w z)) N := by
      have h1 : sumRangeNat (fun y => X.w y * sumRangeNat (fun z => X.w (z ^^^ y) * log2Scaled M (Z.w z)) N) N =
                sumRangeNat (fun y => sumRangeNat (fun z => X.w y * X.w (y ^^^ z) * log2Scaled M (Z.w z)) N) N := by
        apply sumRangeNat_congr; intro y _
        rw [← sumRangeNat_mul_left]
        apply sumRangeNat_congr; intro z _
        rw [Nat.xor_comm z y, Nat.mul_assoc]
      rw [h1, sumRangeNat_swap]
      apply sumRangeNat_congr; intro z _
      rw [sumRangeNat_mul_right]; rfl
    rw [← hnat, ← sumRange_ofNat]
    exact sumRange_congr (fun y _ => (Int.natCast_mul _ _).symm)
  rw [hZsum]
  have hent_eq : ∀ (P : Dist N), entNum M P =
      (P.D : Int) * (log2Scaled M P.D : Int) - (sumRangeNat (fun i => P.w i * log2Scaled M (P.w i)) N : Int) := by
    intro P; unfold entNum; congr 1; rw [← sumRange_ofNat]
    apply sumRange_congr; intro i _
    by_cases hp : 0 < P.w i
    · simp only [hp, ↓reduceIte, Int.natCast_mul]
    · have hz : P.w i = 0 := by omega
      simp [hz]
  rw [hent_eq Z, hent_eq X]
  have hZD : (Z.D : Int) = (X.D : Int) * (X.D : Int) := Int.natCast_mul X.D X.D
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub, hZD]
  have e1 : (X.D : Int) * ((X.D : Int) * (log2Scaled M Z.D : Int)) =
            (X.D : Int) * (X.D : Int) * (log2Scaled M Z.D : Int) := by ac_rfl
  rw [e1]; omega

/-- Helper: scale a distribution `X` by constant `c > 0` (`Dist.scale X c hc`). -/
def Dist.scale {N : Nat} (X : Dist N) (c : Nat) (hc : 0 < c) : Dist N where
  w := fun i => c * X.w i
  D := c * X.D
  hD := Nat.mul_pos hc X.hD
  hsum := by rw [sumRangeNat_mul_left, X.hsum]

theorem klLin_scale_left (M c : Nat) (hc : 0 < c) {N : Nat} (X Q : Dist N) :
    klLin M (Dist.scale X c hc) Q ≤ (c : Int) * klLin M X Q + (c : Int) * (X.D : Int) := by
  unfold klLin Dist.scale
  dsimp only
  have hS1 : sumRangeNat (fun i => c * X.w i * log2Scaled M (c * X.w i)) N ≤
             c * X.D * log2Scaled M c + c * sumRangeNat (fun i => X.w i * log2Scaled M (X.w i)) N + c * X.D := by
    have hle : sumRangeNat (fun i => c * X.w i * log2Scaled M (c * X.w i)) N ≤
               sumRangeNat (fun i => c * X.w i * (log2Scaled M c + log2Scaled M (X.w i) + 1)) N := by
      apply sumRangeNat_le; intro i _
      by_cases hxi : 0 < X.w i
      · exact Nat.mul_le_mul_left _ (log2Scaled_mul_upper hc hxi)
      · have hz : X.w i = 0 := by omega
        simp [hz]
    have hsplit : sumRangeNat (fun i => c * X.w i * (log2Scaled M c + log2Scaled M (X.w i) + 1)) N =
                  c * X.D * log2Scaled M c + c * sumRangeNat (fun i => X.w i * log2Scaled M (X.w i)) N + c * X.D := by
      have h1 : sumRangeNat (fun i => c * X.w i * (log2Scaled M c + log2Scaled M (X.w i) + 1)) N =
                sumRangeNat (fun i => (c * log2Scaled M c) * X.w i + c * (X.w i * log2Scaled M (X.w i)) + c * X.w i) N :=
        sumRangeNat_congr (fun i _ => by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          have a1 : c * X.w i * log2Scaled M c = c * log2Scaled M c * X.w i := by ac_rfl
          have a2 : c * X.w i * log2Scaled M (X.w i) = c * (X.w i * log2Scaled M (X.w i)) := by ac_rfl
          rw [a1, a2])
      rw [h1, sumRangeNat_add, sumRangeNat_add, sumRangeNat_mul_left, sumRangeNat_mul_left, sumRangeNat_mul_left, X.hsum]
      have e : c * log2Scaled M c * X.D = c * X.D * log2Scaled M c := by ac_rfl
      rw [e]
    omega
  have hS2 : sumRangeNat (fun i => c * X.w i * log2Scaled M (Q.w i)) N =
             c * sumRangeNat (fun i => X.w i * log2Scaled M (Q.w i)) N := by
    rw [← sumRangeNat_mul_left]
    exact sumRangeNat_congr (fun i _ => Nat.mul_assoc _ _ _)
  have hDlo := log2Scaled_mul_lower (M := M) hc X.hD
  rw [hS2, Int.natCast_mul, Int.natCast_mul]
  have hS1' : ((sumRangeNat (fun i => c * X.w i * log2Scaled M (c * X.w i)) N : Nat) : Int) ≤
              (c : Int) * (X.D : Int) * (log2Scaled M c : Int) +
              (c : Int) * (sumRangeNat (fun i => X.w i * log2Scaled M (X.w i)) N : Int) +
              (c : Int) * (X.D : Int) := by exact_mod_cast hS1
  have hmul2 : (c : Int) * (X.D : Int) * ((log2Scaled M c : Int) + (log2Scaled M X.D : Int)) ≤
               (c : Int) * (X.D : Int) * (log2Scaled M (c * X.D) : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg X.D))
  rw [Int.mul_add] at hmul2
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
  have e1 : (c : Int) * ((X.D : Int) * (log2Scaled M Q.D : Int)) = (c : Int) * (X.D : Int) * (log2Scaled M Q.D : Int) := by ac_rfl
  have e2 : (c : Int) * ((X.D : Int) * (log2Scaled M X.D : Int)) = (c : Int) * (X.D : Int) * (log2Scaled M X.D : Int) := by ac_rfl
  omega

/-- Helper: `(a / b)^k ≤ 2 ⟹ k * L_M(a) ≤ k * L_M(b) + M + k`. -/
theorem log2Scaled_ratio_le {M a b k : Nat} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hrat : a ^ k ≤ 2 * b ^ k) :
    k * log2Scaled M a ≤ k * log2Scaled M b + M + k := by
  have h1 : 2 ^ (k * log2Scaled M a) ≤ (a ^ M) ^ k := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (pow_two_log2Scaled_le ha) k
  have h2 : (a ^ M) ^ k ≤ 2 ^ M * (b ^ M) ^ k := by
    have hpow := Nat.pow_le_pow_left hrat M
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm M k]; exact hpow
  have h3 : (b ^ M) ^ k < 2 ^ ((log2Scaled M b + 1) * k) := by
    rw [Nat.pow_mul]
    have hlt := lt_pow_two_log2Scaled_succ M b
    have hpow : ∀ m, 0 < m → (b ^ M) ^ m < (2 ^ (log2Scaled M b + 1)) ^ m := by
      intro m hm; induction m with
      | zero => omega
      | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; simp; exact hlt
          · rw [Nat.pow_succ, Nat.pow_succ]
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ihr (by omega)) (Nat.pow_pos hb))
              (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
    exact hpow k hk
  have h4 : 2 ^ (k * log2Scaled M a) < 2 ^ (M + (log2Scaled M b + 1) * k) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by omega)))
  have hlt : k * log2Scaled M a < M + (log2Scaled M b + 1) * k :=
    Nat.lt_of_not_le fun hge => Nat.not_le_of_gt h4 (Nat.pow_le_pow_right (by omega) hge)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (log2Scaled M b) k] at hlt
  omega

/-- Shift invariance of `ruzsaNum` on `𝔽₂ⁿ`! -/
theorem ruzsaNum_shiftF2_left (M n a : Nat) (ha : a < 2 ^ n) (X Y : Dist (2 ^ n)) :
    ruzsaNum M n (Dist.shiftF2 n X a ha) Y = ruzsaNum M n X Y := by
  unfold ruzsaNum
  have hD : (Dist.shiftF2 n X a ha).D = X.D := rfl
  rw [hD, entNum_shiftF2 M n X a ha]
  have hconv : entNum M (Dist.convF2 n (Dist.shiftF2 n X a ha) Y) = entNum M (Dist.convF2 n X Y) := by
    have hshift : entNum M (Dist.convF2 n (Dist.shiftF2 n X a ha) Y) =
                  entNum M (Dist.shiftF2 n (Dist.convF2 n X Y) a ha) := by
      apply entNum_congr; intro z hz
      simp only [Dist.convF2, Dist.shiftF2]
      exact sumRangeNat_eq_of_bij (n := 2 ^ n) _ _ (fun x => x ^^^ a) (fun x => x ^^^ a)
        (fun _ hx => xor_lt_pow_two hx ha) (fun _ hx => xor_lt_pow_two hx ha)
        (fun x _ => xor_cancel_right x a) (fun x _ => xor_cancel_right x a)
        (fun x _ => by
          have hxor : (x ^^^ a) ^^^ (z ^^^ a) = x ^^^ z := by
            calc (x ^^^ a) ^^^ (z ^^^ a) = ((x ^^^ a) ^^^ a) ^^^ z := by rw [Nat.xor_comm z a, ← Nat.xor_assoc]
               _ = x ^^^ z := by rw [xor_cancel_right]
          rw [hxor])
    rw [hshift, entNum_shiftF2 M n (Dist.convF2 n X Y) a ha]
  rw [hconv]

/-- **Zero-Compactness Subgroup Extraction Theorem (`subgroup_from_small_self_dist_f2`):**
    For ANY `n : Nat`, let `L := 100 * (n + 1) * 2^n`, and suppose `M ≥ 4000 * L^3` and
    `ruzsaNum M n X X * (10000 * L^3) ≤ M * X.D * X.D`.
    Then there exists an EXACT subgroup `H ≤ 𝔽₂ⁿ` (`IsSubgroupF2 n H`) such that:
    `ruzsaNum M n X (Dist.unif (2^n) H hH) * 4 ≤ M * X.D * |H|` (`d_M[X; U_H] ≤ 1/8`)! -/
theorem subgroup_from_small_self_dist_f2 (M n : Nat) (X : Dist (2 ^ n))
    (hM : 4000 * (100 * (n + 1) * 2 ^ n) * (100 * (n + 1) * 2 ^ n) * (100 * (n + 1) * 2 ^ n) ≤ M)
    (hsmall : ruzsaNum M n X X * (10000 * (100 * (n + 1) * 2 ^ n) * (100 * (n + 1) * 2 ^ n) * (100 * (n + 1) * 2 ^ n))
              ≤ (M : Int) * (X.D : Int) * (X.D : Int)) :
    ∃ (H : Nat → Bool) (hH : IsSubgroupF2 n H),
      ruzsaNum M n X (Dist.unif (2 ^ n) H (countRange_pos_iff.mpr ⟨0, Nat.pow_pos (by omega), hH.1⟩)) * 4
      ≤ (M : Int) * (X.D : Int) * (countRange H (2 ^ n) : Int) := by
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by omega)
  let L := 100 * (n + 1) * N
  have hL_ge : 100 * N ≤ L := by
    calc 100 * N = 100 * 1 * N := by omega
       _ ≤ 100 * (n + 1) * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 100 (by omega))
  have hL_pos : 0 < L := by omega
  let Z := Dist.convF2 n X X
  -- Step 1: Pick y0 < N maximizing X.w y (so N * X.w y0 ≥ X.D)!
  obtain ⟨y0, hy0, hy0_max⟩ := exists_max_range X.w hN
  have hy0_ge : X.D ≤ N * X.w y0 := by
    rw [← X.hsum]
    have hle := sumRangeNat_le hy0_max
    rw [sumRangeNat_const] at hle; exact hle
  have hy0_pos : 0 < X.w y0 := by
    by_cases h0 : X.w y0 = 0
    · rw [h0, Nat.mul_zero] at hy0_ge; have := X.hD; omega
    · omega
  -- Step 2: Every heavy y (L * X.w y ≥ X.D) has pointwise close shifted weights to Z!
  have hheavy_close : ∀ y, y < N → X.D ≤ L * X.w y → ∀ z, z < N →
      (if X.D * X.w (y ^^^ z) ≥ Z.w z then X.D * X.w (y ^^^ z) - Z.w z else Z.w z - X.D * X.w (y ^^^ z)) * (10 * L) < X.D * X.D := by
    intro y hy hy_heavy z hz
    have hwy_pos : 0 < X.w y := by
      by_cases h0 : X.w y = 0
      · rw [h0, Nat.mul_zero] at hy_heavy; have := X.hD; omega
      · omega
    have havg := klLin_avg_conv_eq_self_ruzsa M n X
    have hterm_ge : ∀ u, u < N →
        -2 * (X.w u : Int) * (X.D : Int) ≤
        (if hu : u < N then (X.w u : Int) * klLin M (Dist.shiftF2 n X u hu) Z else 0) := by
      intro u hu
      simp only [hu, ↓reduceDIte]
      by_cases hwu : 0 < X.w u
      · have hkl := klLin_nonneg M (Dist.shiftF2 n X u hu) Z (by
          intro i _ hpos
          have hmem := sumRangeNat_le_of_mem (f := fun x => X.w x * X.w (x ^^^ i)) hu
          simp only [Dist.shiftF2] at hpos; rw [Nat.xor_comm] at hpos
          have hmul : 0 < X.w u * X.w (u ^^^ i) := Nat.mul_pos hwu hpos
          change 0 < sumRangeNat (fun x => X.w x * X.w (x ^^^ i)) N; omega)
        have hSD : (Dist.shiftF2 n X u hu).D = X.D := rfl
        rw [hSD] at hkl
        have hmul := Int.mul_le_mul_of_nonneg_left hkl (Int.natCast_nonneg (X.w u))
        have e1 : (X.w u : Int) * (-2 * (X.D : Int)) = -2 * (X.w u : Int) * (X.D : Int) := by ac_rfl
        omega
      · have hz0 : X.w u = 0 := by omega
        simp [hz0]
    have hy_kl_le :
        (X.w y : Int) * klLin M (Dist.shiftF2 n X y hy) Z ≤
        (entNum M Z - (X.D : Int) * entNum M X) + 2 * (X.D : Int) * (X.D : Int) := by
      let f : Nat → Int := fun u =>
        (if hu : u < N then (X.w u : Int) * klLin M (Dist.shiftF2 n X u hu) Z else 0) +
        2 * (X.w u : Int) * (X.D : Int)
      have hf_nn : ∀ u, u < N → 0 ≤ f u := fun u hu => by
        have htg := hterm_ge u hu
        have hneg : -2 * (X.w u : Int) * (X.D : Int) = -(2 * (X.w u : Int) * (X.D : Int)) := by
          have : (-2 : Int) = -(2 : Int) := rfl; rw [this, Int.neg_mul, Int.neg_mul]
        simp only [f]; rw [hneg] at htg; omega
      have hmem_le : f y ≤ sumRange f N := by
        have hδ : ∀ m, m ≤ N → (y < m → f y ≤ sumRange f m) ∧ (m ≤ y → 0 ≤ sumRange f m) := by
          intro m hm; induction m with
          | zero => exact ⟨fun h => by omega, fun _ => Int.le_refl 0⟩
          | succ k ih =>
              have hfk := hf_nn k (by omega)
              constructor
              · intro hlt; simp only [sumRange]
                by_cases heq : k = y
                · subst heq; have := (ih (by omega)).2 (by omega); omega
                · have := (ih (by omega)).1 (by omega); omega
              · intro hle; simp only [sumRange]
                have := (ih (by omega)).2 (by omega); omega
        exact (hδ N (Nat.le_refl N)).1 hy
      have hsum_f : sumRange f N = (entNum M Z - (X.D : Int) * entNum M X) + 2 * (X.D : Int) * (X.D : Int) := by
        simp only [f]; rw [sumRange_add, havg]
        have h2 : sumRange (fun u => 2 * (X.w u : Int) * (X.D : Int)) N = 2 * (X.D : Int) * (X.D : Int) := by
          have hc : sumRange (fun u => 2 * (X.w u : Int) * (X.D : Int)) N =
                    sumRange (fun u => (X.w u : Int) * (2 * (X.D : Int))) N :=
            sumRange_congr (fun u _ => by ac_rfl)
          rw [hc, sumRange_mul_right, sumRange_ofNat, X.hsum]; ac_rfl
        rw [h2]
      rw [hsum_f] at hmem_le
      simp only [f, hy, ↓reduceDIte] at hmem_le
      have hnn : (0 : Int) ≤ 2 * (X.w y : Int) * (X.D : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      omega
    -- Contradict if Δ * (10 * L) ≥ X.D^2 using `pinsker_pointwise_klLin` with `t = 200 * L * L`!
    apply Classical.byContradiction; intro hnot
    let Py := Dist.scale (Dist.shiftF2 n X y hy) X.D X.hD
    have hPyD : Py.D = Z.D := rfl
    have hcomm : X.w (z ^^^ y) = X.w (y ^^^ z) := by rw [Nat.xor_comm]
    let t := 200 * L * L
    have ht_pos : 0 < t := Nat.mul_pos (Nat.mul_pos (by omega) hL_pos) hL_pos
    have hgap_nat : 2 * Py.D * Py.D ≤
        t * (if Py.w z ≥ Z.w z then Py.w z - Z.w z else Z.w z - Py.w z) *
            (if Py.w z ≥ Z.w z then Py.w z - Z.w z else Z.w z - Py.w z) := by
      let Δ := if X.D * X.w (y ^^^ z) ≥ Z.w z then X.D * X.w (y ^^^ z) - Z.w z else Z.w z - X.D * X.w (y ^^^ z)
      have hΔ_ge : X.D * X.D ≤ Δ * (10 * L) := by
        change ¬ (Δ * (10 * L) < X.D * X.D) at hnot; omega
      have hsq := Nat.mul_le_mul hΔ_ge hΔ_ge
      have h2 := Nat.mul_le_mul_left 2 hsq
      have hLHS : 2 * ((X.D * X.D) * (X.D * X.D)) = 2 * Py.D * Py.D := by
        change 2 * ((X.D * X.D) * (X.D * X.D)) = 2 * (X.D * X.D) * (X.D * X.D); ac_rfl
      have hRHS : 2 * ((Δ * (10 * L)) * (Δ * (10 * L))) = t * Δ * Δ := by
        simp only [t]; have h200 : 200 = 2 * 10 * 10 := rfl; rw [h200]; ac_rfl
      have hΔ_eq : (if Py.w z ≥ Z.w z then Py.w z - Z.w z else Z.w z - Py.w z) = Δ := by
        simp only [Py, Dist.scale, Dist.shiftF2, Δ, hcomm]
      rw [hΔ_eq, ← hLHS, ← hRHS]; exact h2
    have hpin := pinsker_pointwise_klLin M Py Z hPyD.symm (by
      intro i _ hpos
      simp only [Py, Dist.scale, Dist.shiftF2] at hpos
      have hXi : 0 < X.w (i ^^^ y) := by
        by_cases h0 : X.w (i ^^^ y) = 0
        · rw [h0, Nat.mul_zero] at hpos; omega
        · omega
      rw [Nat.xor_comm] at hXi
      have hmem := sumRangeNat_le_of_mem (f := fun x => X.w x * X.w (x ^^^ i)) hy
      have hmul : 0 < X.w y * X.w (y ^^^ i) := Nat.mul_pos hwy_pos hXi
      change 0 < sumRangeNat (fun x => X.w x * X.w (x ^^^ i)) N; omega) z hz t ht_pos hgap_nat
    have hscale := klLin_scale_left M X.D X.hD (Dist.shiftF2 n X y hy) Z
    have hruz_eq : 2 * (entNum M Z - (X.D : Int) * entNum M X) = ruzsaNum M n X X := by
      unfold ruzsaNum; dsimp only [Z]; omega
    have hZD : (Z.D : Int) = (X.D : Int) * (X.D : Int) := Int.natCast_mul X.D X.D
    have hPyD' : (Py.D : Int) = (Z.D : Int) := by exact_mod_cast hPyD
    rw [hPyD'] at hpin
    -- Combine: M * Z.D ≤ t * (X.D * klLin + Z.D) + t * Z.D = t * X.D * klLin + 2 * t * Z.D!
    have hcomb1 : (M : Int) * (Z.D : Int) ≤
        (t : Int) * (X.D : Int) * klLin M (Dist.shiftF2 n X y hy) Z + 2 * (t : Int) * (Z.D : Int) := by
      have hSD : (Dist.shiftF2 n X y hy).D = X.D := rfl
      rw [hSD, ← hZD] at hscale
      have ht_sc := Int.mul_le_mul_of_nonneg_left hscale (Int.natCast_nonneg t)
      rw [Int.mul_add] at ht_sc
      have e1 : (t : Int) * ((X.D : Int) * klLin M (Dist.shiftF2 n X y hy) Z) =
                (t : Int) * (X.D : Int) * klLin M (Dist.shiftF2 n X y hy) Z := by ac_rfl
      have e2 : 2 * (t : Int) * (Z.D : Int) = 2 * ((t : Int) * (Z.D : Int)) := by ac_rfl
      dsimp only [Py] at hpin
      rw [e1] at ht_sc; rw [e2]; omega
    have hkl2 : 2 * ((X.w y : Int) * klLin M (Dist.shiftF2 n X y hy) Z) ≤
                ruzsaNum M n X X + 4 * (Z.D : Int) := by
      have e : 2 * (2 * (X.D : Int) * (X.D : Int)) = 4 * (Z.D : Int) := by rw [hZD]; ac_rfl
      have h2 := Int.mul_le_mul_of_nonneg_left hy_kl_le (by omega : (0 : Int) ≤ 2)
      rw [Int.mul_add, hruz_eq, e] at h2; exact h2
    have hwy_le : X.w y ≤ X.D := Dist.w_le_D X hy
    have h2wy : 2 * (X.w y : Int) * ((M : Int) * (Z.D : Int)) ≤
                (t : Int) * (X.D : Int) * ruzsaNum M n X X + 8 * ((t : Int) * (X.D : Int) * (Z.D : Int)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hcomb1 (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.natCast_nonneg (X.w y)))
      have hm2 := Int.mul_le_mul_of_nonneg_left hkl2 (Int.mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg X.D))
      rw [Int.mul_add] at hm1 hm2
      have e1 : 2 * (X.w y : Int) * ((t : Int) * (X.D : Int) * klLin M (Dist.shiftF2 n X y hy) Z) =
                (t : Int) * (X.D : Int) * (2 * ((X.w y : Int) * klLin M (Dist.shiftF2 n X y hy) Z)) := by ac_rfl
      have e2 : (t : Int) * (X.D : Int) * (4 * (Z.D : Int)) = 4 * ((t : Int) * (X.D : Int) * (Z.D : Int)) := by ac_rfl
      have e3 : 2 * (X.w y : Int) * (2 * (t : Int) * (Z.D : Int)) ≤ 4 * ((t : Int) * (X.D : Int) * (Z.D : Int)) := by
        have hle' : (X.w y : Int) ≤ (X.D : Int) := by exact_mod_cast hwy_le
        have hm := Int.mul_le_mul_of_nonneg_right hle'
          (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg Z.D)))
        have eL : 2 * (X.w y : Int) * (2 * (t : Int) * (Z.D : Int)) = (X.w y : Int) * (4 * ((t : Int) * (Z.D : Int))) := by
          have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
        have eR : (X.D : Int) * (4 * ((t : Int) * (Z.D : Int))) = 4 * ((t : Int) * (X.D : Int) * (Z.D : Int)) := by ac_rfl
        rw [eL, ← eR]; exact hm
      rw [e1] at hm1; rw [e2] at hm2; omega
    have hL_step : 2 * ((M : Int) * (X.D : Int) * (Z.D : Int)) ≤
        (L : Int) * ((t : Int) * (X.D : Int) * ruzsaNum M n X X) +
        (L : Int) * (8 * ((t : Int) * (X.D : Int) * (Z.D : Int))) := by
      have hhe : (X.D : Int) ≤ (L : Int) * (X.w y : Int) := by exact_mod_cast hy_heavy
      have h1 := Int.mul_le_mul_of_nonneg_right hhe
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg Z.D)))
      have eL : (X.D : Int) * (2 * ((M : Int) * (Z.D : Int))) = 2 * ((M : Int) * (X.D : Int) * (Z.D : Int)) := by ac_rfl
      have eR : (L : Int) * (X.w y : Int) * (2 * ((M : Int) * (Z.D : Int))) =
                (L : Int) * (2 * (X.w y : Int) * ((M : Int) * (Z.D : Int))) := by ac_rfl
      have h2 := Int.mul_le_mul_of_nonneg_left h2wy (Int.natCast_nonneg L)
      rw [Int.mul_add] at h2; rw [eL, eR] at h1; omega
    -- Multiply by 50: LHS = 100 M X.D Z.D, RHS ≤ M X.D Z.D + 20 M X.D Z.D = 21 M X.D Z.D! Contradiction!
    have hM_ge : 4000 * ((L : Int) * (L : Int) * (L : Int)) ≤ (M : Int) := by
      have : 4000 * L * L * L ≤ M := hM
      have hcast : ((4000 * L * L * L : Nat) : Int) ≤ (M : Int) := by exact_mod_cast this
      simp only [Int.natCast_mul] at hcast
      have e : 4000 * (L : Int) * (L : Int) * (L : Int) = 4000 * ((L : Int) * (L : Int) * (L : Int)) := by ac_rfl
      rw [← e]; exact hcast
    have hsm' : ruzsaNum M n X X * (10000 * ((L : Int) * (L : Int) * (L : Int))) ≤ (M : Int) * (Z.D : Int) := by
      have h1 : ruzsaNum M n X X * (10000 * (L : Int) * (L : Int) * (L : Int)) ≤ (M : Int) * (X.D : Int) * (X.D : Int) := hsmall
      have e1 : 10000 * (L : Int) * (L : Int) * (L : Int) = 10000 * ((L : Int) * (L : Int) * (L : Int)) := by ac_rfl
      have e2 : (M : Int) * (X.D : Int) * (X.D : Int) = (M : Int) * (Z.D : Int) := by rw [hZD]; ac_rfl
      rw [e1, e2] at h1; exact h1
    have h50 := Int.mul_le_mul_of_nonneg_left hL_step (by omega : (0 : Int) ≤ 50)
    rw [Int.mul_add] at h50
    have ht_cast : (t : Int) = 200 * (L : Int) * (L : Int) := by simp only [t, Int.natCast_mul]; rfl
    have hT1 : 50 * ((L : Int) * ((t : Int) * (X.D : Int) * ruzsaNum M n X X)) ≤ (M : Int) * (X.D : Int) * (Z.D : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_right hsm' (Int.natCast_nonneg X.D)
      have eL : 50 * ((L : Int) * ((t : Int) * (X.D : Int) * ruzsaNum M n X X)) =
                ruzsaNum M n X X * (10000 * ((L : Int) * (L : Int) * (L : Int))) * (X.D : Int) := by
        have h10k : (10000 : Int) = 50 * 200 := rfl; rw [ht_cast, h10k]; ac_rfl
      have eR : (M : Int) * (Z.D : Int) * (X.D : Int) = (M : Int) * (X.D : Int) * (Z.D : Int) := by ac_rfl
      rw [eL, ← eR]; exact hm
    have hT2 : 50 * ((L : Int) * (8 * ((t : Int) * (X.D : Int) * (Z.D : Int)))) ≤
               20 * ((M : Int) * (X.D : Int) * (Z.D : Int)) := by
      have hm := Int.mul_le_mul_of_nonneg_left hM_ge (by omega : (0 : Int) ≤ 20)
      have hm2 := Int.mul_le_mul_of_nonneg_right hm (Int.mul_nonneg (Int.natCast_nonneg X.D) (Int.natCast_nonneg Z.D))
      have eL : 50 * ((L : Int) * (8 * ((t : Int) * (X.D : Int) * (Z.D : Int)))) =
                20 * (4000 * ((L : Int) * (L : Int) * (L : Int))) * ((X.D : Int) * (Z.D : Int)) := by
        have hc : (50 : Int) * 8 * 200 = 20 * 4000 := rfl
        rw [ht_cast]
        calc 50 * ((L : Int) * (8 * (200 * (L : Int) * (L : Int) * (X.D : Int) * (Z.D : Int))))
            = (50 * 8 * 200) * ((L : Int) * (L : Int) * (L : Int)) * ((X.D : Int) * (Z.D : Int)) := by ac_rfl
          _ = (20 * 4000) * ((L : Int) * (L : Int) * (L : Int)) * ((X.D : Int) * (Z.D : Int)) := by rw [hc]
          _ = 20 * (4000 * ((L : Int) * (L : Int) * (L : Int))) * ((X.D : Int) * (Z.D : Int)) := by ac_rfl
      have eR : 20 * (M : Int) * ((X.D : Int) * (Z.D : Int)) = 20 * ((M : Int) * (X.D : Int) * (Z.D : Int)) := by ac_rfl
      rw [eL, ← eR]; exact hm2
    have hM_pos : (0 : Int) < (M : Int) := by
      have hL3 : (0 : Int) < (L : Int) * (L : Int) * (L : Int) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
      omega
    have hbig_pos : (0 : Int) < (M : Int) * (X.D : Int) * (Z.D : Int) :=
      Int.mul_pos (Int.mul_pos hM_pos (by have := X.hD; omega)) (by have := Z.hD; omega)
    omega
  -- Step 3: Shifted `Y := X ⊕ y0` and gap-threshold stabilizer `H := {h : X.w y0 ≤ 2 * Y.w h}`!
  let Y := Dist.shiftF2 n X y0 hy0
  have hYD : Y.D = X.D := rfl
  have hY0 : Y.w 0 = X.w y0 := by simp [Y, Dist.shiftF2]
  have hy0_heavy : X.D ≤ L * X.w y0 := Nat.le_trans hy0_ge (Nat.mul_le_mul_right _ (by omega : N ≤ L))
  have hY_stab : ∀ h, h < N → X.D ≤ L * Y.w h → ∀ z, z < N →
      (if Y.w (h ^^^ z) ≥ Y.w z then Y.w (h ^^^ z) - Y.w z else Y.w z - Y.w (h ^^^ z)) * (5 * L) < X.D := by
    intro h hh hh_heavy z hz
    have h1 := hheavy_close (y0 ^^^ h) (xor_lt_pow_two hy0 hh) (by
      have : X.w (y0 ^^^ h) = Y.w h := by simp [Y, Dist.shiftF2, Nat.xor_comm]
      rw [this]; exact hh_heavy) z hz
    have h2 := hheavy_close y0 hy0 hy0_heavy z hz
    have heq1 : X.w ((y0 ^^^ h) ^^^ z) = Y.w (h ^^^ z) := by
      simp only [Y, Dist.shiftF2]
      have hx : (y0 ^^^ h) ^^^ z = (h ^^^ z) ^^^ y0 := by
        rw [Nat.xor_comm y0 h, Nat.xor_assoc, Nat.xor_comm y0 z, ← Nat.xor_assoc]
      rw [hx]
    have heq2 : X.w (y0 ^^^ z) = Y.w z := by simp only [Y, Dist.shiftF2, Nat.xor_comm]
    rw [heq1] at h1; rw [heq2] at h2
    have htri : X.D * (if Y.w (h ^^^ z) ≥ Y.w z then Y.w (h ^^^ z) - Y.w z else Y.w z - Y.w (h ^^^ z)) * (10 * L) <
                2 * (X.D * X.D) := by
      have hd1 : X.D * (if Y.w (h ^^^ z) ≥ Y.w z then Y.w (h ^^^ z) - Y.w z else Y.w z - Y.w (h ^^^ z)) ≤
          (if X.D * Y.w (h ^^^ z) ≥ Z.w z then X.D * Y.w (h ^^^ z) - Z.w z else Z.w z - X.D * Y.w (h ^^^ z)) +
          (if X.D * Y.w z ≥ Z.w z then X.D * Y.w z - Z.w z else Z.w z - X.D * Y.w z) := by
        by_cases hA1 : Y.w (h ^^^ z) ≥ Y.w z
        · simp only [hA1, ↓reduceIte, Nat.mul_sub]
          have hle : X.D * Y.w z ≤ X.D * Y.w (h ^^^ z) := Nat.mul_le_mul_left _ hA1
          by_cases hB1 : X.D * Y.w (h ^^^ z) ≥ Z.w z <;> by_cases hB2 : X.D * Y.w z ≥ Z.w z <;>
            simp only [hB1, hB2, ↓reduceIte] <;> omega
        · simp only [hA1, ↓reduceIte, Nat.mul_sub]
          have hle : X.D * Y.w (h ^^^ z) ≤ X.D * Y.w z := Nat.mul_le_mul_left _ (by omega)
          by_cases hB1 : X.D * Y.w (h ^^^ z) ≥ Z.w z <;> by_cases hB2 : X.D * Y.w z ≥ Z.w z <;>
            simp only [hB1, hB2, ↓reduceIte] <;> omega
      have hm := Nat.mul_le_mul_right (10 * L) hd1
      rw [Nat.add_mul] at hm; omega
    have h2eq : X.D * (if Y.w (h ^^^ z) ≥ Y.w z then Y.w (h ^^^ z) - Y.w z else Y.w z - Y.w (h ^^^ z)) * (10 * L) =
                2 * (X.D * ((if Y.w (h ^^^ z) ≥ Y.w z then Y.w (h ^^^ z) - Y.w z else Y.w z - Y.w (h ^^^ z)) * (5 * L))) := by
      have h10 : 10 = 2 * 5 := rfl; rw [h10]; ac_rfl
    rw [h2eq] at htri
    exact Nat.lt_of_mul_lt_mul_left (by omega : X.D * ((if Y.w (h ^^^ z) ≥ Y.w z then Y.w (h ^^^ z) - Y.w z else Y.w z - Y.w (h ^^^ z)) * (5 * L)) < X.D * X.D)
  let H : Nat → Bool := fun h => decide (X.w y0 ≤ 2 * Y.w h)
  have hH_heavy : ∀ h, h < N → H h = true → X.D ≤ L * Y.w h := by
    intro h _ hHh
    simp only [H, decide_eq_true_eq] at hHh
    have h1 : 2 * X.D ≤ 2 * N * X.w y0 := by
      calc 2 * X.D ≤ 2 * (N * X.w y0) := Nat.mul_le_mul_left 2 hy0_ge
         _ = 2 * N * X.w y0 := by ac_rfl
    have h2 : 2 * N * X.w y0 ≤ 2 * (2 * N * Y.w h) := by
      calc 2 * N * X.w y0 ≤ 2 * N * (2 * Y.w h) := Nat.mul_le_mul_left _ hHh
         _ = 2 * (2 * N * Y.w h) := by ac_rfl
    have h4 : 2 * N * Y.w h ≤ L * Y.w h := Nat.mul_le_mul_right _ (by omega : 2 * N ≤ L)
    omega
  have hH_close : ∀ h, h < N → H h = true →
      (if Y.w h ≥ X.w y0 then Y.w h - X.w y0 else X.w y0 - Y.w h) * 500 < X.w y0 := by
    intro h hh hHh
    have hs := hY_stab h hh (hH_heavy h hh hHh) 0 hN
    rw [Nat.xor_zero, hY0] at hs
    have h1 : 500 * N ≤ 5 * L := by omega
    have h2 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) (Nat.lt_of_lt_of_le hs hy0_ge)
    have hre : N * ((if Y.w h ≥ X.w y0 then Y.w h - X.w y0 else X.w y0 - Y.w h) * 500) =
               (if Y.w h ≥ X.w y0 then Y.w h - X.w y0 else X.w y0 - Y.w h) * (500 * N) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left (by omega : N * ((if Y.w h ≥ X.w y0 then Y.w h - X.w y0 else X.w y0 - Y.w h) * 500) < N * X.w y0)
  have hH_sg : IsSubgroupF2 n H := by
    constructor
    · simp only [H, decide_eq_true_eq, hY0]; omega
    · intro h1 h2 hh1 hh2 hH1 hH2
      simp only [H, decide_eq_true_eq]
      have hc2 := hH_close h2 hh2 hH2
      have hs := hY_stab h1 hh1 (hH_heavy h1 hh1 hH1) h2 hh2
      have h1_lt : (if Y.w (h1 ^^^ h2) ≥ Y.w h2 then Y.w (h1 ^^^ h2) - Y.w h2 else Y.w h2 - Y.w (h1 ^^^ h2)) * 500 < X.w y0 := by
        have hle1 : 500 * N ≤ 5 * L := by omega
        have hlt1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle1) (Nat.lt_of_lt_of_le hs hy0_ge)
        have hre : N * ((if Y.w (h1 ^^^ h2) ≥ Y.w h2 then Y.w (h1 ^^^ h2) - Y.w h2 else Y.w h2 - Y.w (h1 ^^^ h2)) * 500) =
                   (if Y.w (h1 ^^^ h2) ≥ Y.w h2 then Y.w (h1 ^^^ h2) - Y.w h2 else Y.w h2 - Y.w (h1 ^^^ h2)) * (500 * N) := by ac_rfl
        exact Nat.lt_of_mul_lt_mul_left (by omega : N * ((if Y.w (h1 ^^^ h2) ≥ Y.w h2 then Y.w (h1 ^^^ h2) - Y.w h2 else Y.w h2 - Y.w (h1 ^^^ h2)) * 500) < N * X.w y0)
      by_cases c1 : Y.w h2 ≥ X.w y0 <;> by_cases c2 : Y.w (h1 ^^^ h2) ≥ Y.w h2 <;>
        simp only [c1, c2, ↓reduceIte] at hc2 h1_lt <;> omega
  have hnotH_light : ∀ z, z < N → H z = false → L * Y.w z < X.D := by
    intro z hz hHz
    apply Classical.byContradiction; intro hnot
    have hs := hY_stab z hz (by omega : X.D ≤ L * Y.w z) 0 hN
    rw [Nat.xor_zero, hY0] at hs
    have hlt500 : (if Y.w z ≥ X.w y0 then Y.w z - X.w y0 else X.w y0 - Y.w z) * 500 < X.w y0 := by
      have hle1 : 500 * N ≤ 5 * L := by omega
      have hlt1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle1) (Nat.lt_of_lt_of_le hs hy0_ge)
      have hre : N * ((if Y.w z ≥ X.w y0 then Y.w z - X.w y0 else X.w y0 - Y.w z) * 500) =
                 (if Y.w z ≥ X.w y0 then Y.w z - X.w y0 else X.w y0 - Y.w z) * (500 * N) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left (by omega : N * ((if Y.w z ≥ X.w y0 then Y.w z - X.w y0 else X.w y0 - Y.w z) * 500) < N * X.w y0)
    have hHtrue : H z = true := by
      simp only [H, decide_eq_true_eq]
      by_cases c : Y.w z ≥ X.w y0 <;> simp only [c, ↓reduceIte] at hlt500 <;> omega
    rw [hHtrue] at hHz; cases hHz
  -- Step 4: Bound `ruzsaNum M n X U_H * 4 ≤ M * X.D * |H|` via `entNum_ge_of_max_w` + 2-tier `Q` + `entNum_le_cross_ent`!
  have hH_pos : 0 < countRange H N := countRange_pos_iff.mpr ⟨0, hN, hH_sg.1⟩
  let h := countRange H N
  let UH := Dist.unif N H hH_pos
  have hUHD : UH.D = h := rfl
  refine ⟨H, hH_sg, ?_⟩
  rw [← ruzsaNum_shiftF2_left M n y0 hy0 X UH]
  change ruzsaNum M n Y UH * 4 ≤ (M : Int) * (X.D : Int) * (h : Int)
  -- (4a) Lower bound on `entNum M Y`:
  have h499 : 499 * h * X.w y0 ≤ 500 * X.D := by
    have hsumH : 499 * h * X.w y0 ≤ 500 * sumRangeNat (fun z => if H z then Y.w z else 0) N := by
      have h1 : 499 * h * X.w y0 = sumRangeNat (fun z => if H z then 499 * X.w y0 else 0) N := by
        have hc : sumRangeNat (fun z => if H z then 499 * X.w y0 else 0) N =
                  sumRangeNat (fun z => (if H z then 1 else 0) * (499 * X.w y0)) N :=
          sumRangeNat_congr (fun z _ => by cases H z <;> simp)
        rw [hc, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat]; change _ = h * (499 * X.w y0); ac_rfl
      rw [h1, ← sumRangeNat_mul_left]
      apply sumRangeNat_le; intro z hz
      cases hHz : H z
      · simp
      · simp only [↓reduceIte]
        have hc := hH_close z hz hHz
        by_cases c : Y.w z ≥ X.w y0 <;> simp only [c, ↓reduceIte] at hc <;> omega
    have hleD : sumRangeNat (fun z => if H z then Y.w z else 0) N ≤ X.D := by
      have hYsum : sumRangeNat Y.w N = X.D := Y.hsum
      rw [← hYsum]; apply sumRangeNat_le; intro z _; cases H z <;> simp
    have := Nat.mul_le_mul_left 500 hleD; omega
  have hY_ent_lo :
      32 * ((X.D : Int) * (log2Scaled M h : Int)) - (X.D : Int) * ((M : Int) + 64) ≤ 32 * entNum M Y := by
    have hmaxY : ∀ z, z < N → Y.w z ≤ X.w y0 := fun z hz => hy0_max (z ^^^ y0) (xor_lt_pow_two hz hy0)
    have hge := entNum_ge_of_max_w M Y (X.w y0) hmaxY
    rw [hYD] at hge
    have hrat : (500 : Nat) ^ 32 ≤ 2 * (499 : Nat) ^ 32 := by decide
    have hmul_le : 499 * (h * X.w y0) ≤ 500 * X.D := by
      have : 499 * (h * X.w y0) = 499 * h * X.w y0 := by ac_rfl
      omega
    have hpow32 : (h * X.w y0) ^ 32 ≤ 2 * X.D ^ 32 := by
      have h1 : 499 ^ 32 * (h * X.w y0) ^ 32 ≤ 500 ^ 32 * X.D ^ 32 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hmul_le 32
      have h2 : 500 ^ 32 * X.D ^ 32 ≤ (2 * 499 ^ 32) * X.D ^ 32 := Nat.mul_le_mul_right _ hrat
      have h3 : 499 ^ 32 * (h * X.w y0) ^ 32 ≤ 499 ^ 32 * (2 * X.D ^ 32) := by
        calc 499 ^ 32 * (h * X.w y0) ^ 32 ≤ 500 ^ 32 * X.D ^ 32 := h1
           _ ≤ (2 * 499 ^ 32) * X.D ^ 32 := h2
           _ = 499 ^ 32 * (2 * X.D ^ 32) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))
    have hlog_rat : 32 * log2Scaled M (h * X.w y0) ≤ 32 * log2Scaled M X.D + M + 32 :=
      log2Scaled_ratio_le (Nat.mul_pos hH_pos hy0_pos) X.hD (by omega : 0 < 32) hpow32
    have hlog_mul : log2Scaled M h + log2Scaled M (X.w y0) ≤ log2Scaled M (h * X.w y0) :=
      log2Scaled_mul_lower hH_pos hy0_pos
    have hdiff : (32 : Int) * (log2Scaled M h : Int) - ((M : Int) + 64) ≤
                 (32 : Int) * ((log2Scaled M X.D : Int) - (log2Scaled M (X.w y0) : Int)) := by omega
    have hmulX := Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg X.D)
    rw [Int.mul_sub] at hmulX
    have e1 : (X.D : Int) * (32 * (log2Scaled M h : Int)) = 32 * ((X.D : Int) * (log2Scaled M h : Int)) := by ac_rfl
    have e2 : (X.D : Int) * (32 * ((log2Scaled M X.D : Int) - (log2Scaled M (X.w y0) : Int))) =
              32 * ((X.D : Int) * ((log2Scaled M X.D : Int) - (log2Scaled M (X.w y0) : Int))) := by ac_rfl
    omega
  -- (4b) Upper bound on `entNum M (Y ⊕ U_H)` via 2-tier distribution `Q` + `entNum_le_cross_ent`!
  let W := Dist.convF2 n Y UH
  have hWD : W.D = X.D * h := rfl
  let Q : Dist N :=
    { w := fun z => if H z then 99 * N else h
      D := sumRangeNat (fun z => if H z then 99 * N else h) N
      hD := by
        have hmem := sumRangeNat_le_of_mem (f := fun z => if H z then 99 * N else h) hN
        simp only [hH_sg.1, ↓reduceIte] at hmem; omega
      hsum := rfl }
  have hQ_pos : ∀ z, z < N → 0 < Q.w z := fun z _ => by
    simp only [Q]; cases H z <;> simp <;> omega
  have hQ_D_le : Q.D ≤ 100 * N * h := by
    have h1 : Q.D = 99 * N * h + (N - h) * h := by
      have hsplit : sumRangeNat (fun z => if H z then 99 * N else h) N =
                    sumRangeNat (fun z => (if H z then 99 * N else 0) + (if H z then 0 else h)) N :=
        sumRangeNat_congr (fun z _ => by cases H z <;> simp)
      change sumRangeNat (fun z => if H z then 99 * N else h) N = _
      rw [hsplit, sumRangeNat_add]
      have hA1 : sumRangeNat (fun z => if H z then 99 * N else 0) N = 99 * N * h := by
        have hc : sumRangeNat (fun z => if H z then 99 * N else 0) N =
                  sumRangeNat (fun z => (if H z then 1 else 0) * (99 * N)) N :=
          sumRangeNat_congr (fun z _ => by cases H z <;> simp)
        rw [hc, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat]; change h * (99 * N) = _; ac_rfl
      have hA2 : sumRangeNat (fun z => if H z then 0 else h) N = (N - h) * h := by
        have htot : sumRangeNat (fun z => (if H z then h else 0) + (if H z then 0 else h)) N = N * h := by
          have hc : sumRangeNat (fun z => (if H z then h else 0) + (if H z then 0 else h)) N = sumRangeNat (fun _ => h) N :=
            sumRangeNat_congr (fun z _ => by cases H z <;> simp)
          rw [hc, sumRangeNat_const]
        have hHpart : sumRangeNat (fun z => if H z then h else 0) N = h * h := by
          have hc : sumRangeNat (fun z => if H z then h else 0) N = sumRangeNat (fun z => (if H z then 1 else 0) * h) N :=
            sumRangeNat_congr (fun z _ => by cases H z <;> simp)
          rw [hc, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat]
        rw [sumRangeNat_add, hHpart] at htot
        have hh_le_N : h ≤ N := countRange_le H N
        rw [Nat.sub_mul]; omega
      rw [hA1, hA2]
    have h2 : (N - h) * h ≤ N * h := Nat.mul_le_mul_right h (Nat.sub_le N h)
    have h100 : 99 * N * h + N * h = 100 * N * h := by
      have : 100 * N = 99 * N + N := by omega
      rw [this, Nat.add_mul]
    omega
  let E := sumRangeNat (fun z => if H z then 0 else Y.w z) N
  have hE_le : 100 * (n + 1) * E ≤ X.D := by
    have h1 : L * E ≤ N * X.D := by
      rw [← sumRangeNat_mul_left]
      have hle : sumRangeNat (fun z => L * (if H z then 0 else Y.w z)) N ≤ sumRangeNat (fun _ => X.D) N := by
        apply sumRangeNat_le; intro z hz
        cases hHz : H z
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_of_lt (hnotH_light z hz hHz)
        · simp
      rw [sumRangeNat_const] at hle; exact hle
    have hL_eq : L * E = N * (100 * (n + 1) * E) := by simp only [L]; ac_rfl
    rw [hL_eq] at h1
    exact Nat.le_of_mul_le_mul_left h1 hN
  have hW_out : sumRangeNat (fun z => if H z then 0 else W.w z) N = h * E := by
    simp only [W, Dist.convF2, UH, Dist.unif]
    have h1 : sumRangeNat (fun z => if H z then 0 else sumRangeNat (fun x => Y.w x * (if H (x ^^^ z) then 1 else 0)) N) N =
              sumRangeNat (fun z => sumRangeNat (fun x => if H z then 0 else Y.w x * (if H (x ^^^ z) then 1 else 0)) N) N := by
      apply sumRangeNat_congr; intro z _
      cases H z
      · simp
      · simp [sumRangeNat_zero]
    rw [h1, sumRangeNat_swap]
    have hinner : ∀ x, x < N →
        sumRangeNat (fun z => if H z then 0 else Y.w x * (if H (x ^^^ z) then 1 else 0)) N =
        h * (if H x then 0 else Y.w x) := by
      intro x hx
      cases hHx : H x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hc : sumRangeNat (fun z => if H z then 0 else Y.w x * (if H (x ^^^ z) then 1 else 0)) N =
                  sumRangeNat (fun z => (if H (x ^^^ z) then 1 else 0) * Y.w x) N := by
          apply sumRangeNat_congr; intro z hz
          cases hHz : H z
          · simp [Nat.mul_comm]
          · simp only [↓reduceIte]
            cases hHxz : H (x ^^^ z)
            · simp
            · have hcontr := hH_sg.2 (x ^^^ z) z (xor_lt_pow_two hx hz) hz hHxz hHz
              rw [xor_cancel_right] at hcontr; rw [hcontr] at hHx; cases hHx
        rw [hc, sumRangeNat_mul_right]
        have hsh := sumRangeNat_xor_shift hx (fun z => if H z then 1 else 0)
        have hcm : sumRangeNat (fun z => if H (x ^^^ z) then 1 else 0) N =
                   sumRangeNat (fun z => if H (z ^^^ x) then 1 else 0) N :=
          sumRangeNat_congr (fun z _ => by rw [Nat.xor_comm])
        rw [hcm, hsh, ← countRange_eq_sumRangeNat]
      · simp only [↓reduceIte, Nat.mul_zero]
        have hc : sumRangeNat (fun z => if H z then 0 else Y.w x * (if H (x ^^^ z) then 1 else 0)) N =
                  sumRangeNat (fun _ => 0) N := by
          apply sumRangeNat_congr; intro z hz
          cases hHz : H z
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hHxz : H (x ^^^ z)
            · simp
            · have hcontr := hH_sg.2 x (x ^^^ z) hx (xor_lt_pow_two hx hz) hHx hHxz
              rw [xor_cancel_left] at hcontr; rw [hcontr] at hHz; cases hHz
          · simp
        rw [hc, sumRangeNat_zero]
    rw [sumRangeNat_congr hinner, sumRangeNat_mul_left]
  have hW_in : sumRangeNat (fun z => if H z then W.w z else 0) N + h * E = W.D := by
    rw [← hW_out, ← sumRangeNat_add]
    have hc : sumRangeNat (fun z => (if H z then W.w z else 0) + (if H z then 0 else W.w z)) N = sumRangeNat W.w N :=
      sumRangeNat_congr (fun z _ => by cases H z <;> simp)
    rw [hc, W.hsum]
  have hW_ent_hi :
      entNum M W ≤ (W.D : Int) * (log2Scaled M Q.D : Int) -
                   ((W.D - h * E : Nat) : Int) * (log2Scaled M (99 * N) : Int) -
                   ((h * E : Nat) : Int) * (log2Scaled M h : Int) + 2 * (W.D : Int) := by
    have hce := entNum_le_cross_ent M W Q (fun z hz _ => hQ_pos z hz)
    have hnat : sumRangeNat (fun z => W.w z * log2Scaled M (Q.w z)) N =
                (W.D - h * E) * log2Scaled M (99 * N) + (h * E) * log2Scaled M h := by
      have hsp : sumRangeNat (fun z => W.w z * log2Scaled M (Q.w z)) N =
                 sumRangeNat (fun z => (if H z then W.w z else 0) * log2Scaled M (99 * N) +
                                       (if H z then 0 else W.w z) * log2Scaled M h) N :=
        sumRangeNat_congr (fun z _ => by simp only [Q]; cases H z <;> simp)
      rw [hsp, sumRangeNat_add, sumRangeNat_mul_right, sumRangeNat_mul_right, hW_out]
      have hin_eq : sumRangeNat (fun z => if H z then W.w z else 0) N = W.D - h * E := by omega
      rw [hin_eq]
    rw [hnat, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hce
    omega
  have hlog_Q1 : (32 : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M (99 * N) : Int)) ≤
                 32 * (log2Scaled M h : Int) + (M : Int) + 64 := by
    have hrat : (100 : Nat) ^ 32 ≤ 2 * (99 : Nat) ^ 32 := by decide
    have h99_le : 99 * Q.D ≤ 100 * (99 * N * h) := by
      have : 100 * (99 * N * h) = 99 * (100 * N * h) := by ac_rfl
      rw [this]; exact Nat.mul_le_mul_left 99 hQ_D_le
    have hpow32 : Q.D ^ 32 ≤ 2 * (99 * N * h) ^ 32 := by
      have h1 : 99 ^ 32 * Q.D ^ 32 ≤ 100 ^ 32 * (99 * N * h) ^ 32 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h99_le 32
      have h2 : 100 ^ 32 * (99 * N * h) ^ 32 ≤ (2 * 99 ^ 32) * (99 * N * h) ^ 32 := Nat.mul_le_mul_right _ hrat
      have h3 : 99 ^ 32 * Q.D ^ 32 ≤ 99 ^ 32 * (2 * (99 * N * h) ^ 32) := by
        calc 99 ^ 32 * Q.D ^ 32 ≤ 100 ^ 32 * (99 * N * h) ^ 32 := h1
           _ ≤ (2 * 99 ^ 32) * (99 * N * h) ^ 32 := h2
           _ = 99 ^ 32 * (2 * (99 * N * h) ^ 32) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))
    have hlr : 32 * log2Scaled M Q.D ≤ 32 * log2Scaled M (99 * N * h) + M + 32 :=
      log2Scaled_ratio_le Q.hD (Nat.mul_pos (by omega : 0 < 99 * N) hH_pos) (by omega : 0 < 32) hpow32
    have hmu : log2Scaled M (99 * N * h) ≤ log2Scaled M (99 * N) + log2Scaled M h + 1 :=
      log2Scaled_mul_upper (by omega : 0 < 99 * N) hH_pos
    omega
  have hlog_Q2 : (log2Scaled M Q.D : Int) - (log2Scaled M h : Int) ≤ ((n + 7 : Nat) : Int) * (M : Int) + 1 := by
    have h128 : 100 * N * h ≤ 2 ^ (n + 7) * h := by
      have h27 : 2 ^ (n + 7) = 128 * N := by
        rw [Nat.pow_add]
        have h27' : 2 ^ 7 = 128 := by decide
        rw [h27']; change N * 128 = 128 * N; ac_rfl
      rw [h27]; exact Nat.mul_le_mul_right h (Nat.mul_le_mul_right N (by omega))
    have hmo : log2Scaled M Q.D ≤ log2Scaled M (2 ^ (n + 7) * h) :=
      log2Scaled_mono Q.hD (Nat.le_trans hQ_D_le h128)
    have hmu : log2Scaled M (2 ^ (n + 7) * h) ≤ log2Scaled M (2 ^ (n + 7)) + log2Scaled M h + 1 :=
      log2Scaled_mul_upper (Nat.pow_pos (by omega) : 0 < 2 ^ (n + 7)) hH_pos
    rw [log2Scaled_pow_two M (n + 7)] at hmu
    have hcast : ((M * (n + 7) : Nat) : Int) = ((n + 7 : Nat) : Int) * (M : Int) := by
      rw [Int.natCast_mul, Int.mul_comm]
    omega
  have hE_le_XD : h * E ≤ W.D := by omega
  have hWD_split : ((W.D - h * E : Nat) : Int) + ((h * E : Nat) : Int) = (W.D : Int) := by
    rw [← Int.natCast_add, Nat.sub_add_cancel hE_le_XD]
  have hW_ent_32 :
      32 * entNum M W ≤
      32 * ((W.D : Int) * (log2Scaled M h : Int)) +
      (W.D : Int) * ((M : Int) + 64) +
      32 * ((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1) +
      64 * (W.D : Int) := by
    have hpart1 : 32 * (((W.D - h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M (99 * N) : Int))) ≤
                  ((W.D - h * E : Nat) : Int) * (32 * (log2Scaled M h : Int) + (M : Int) + 64) := by
      have hm := Int.mul_le_mul_of_nonneg_left hlog_Q1 (Int.natCast_nonneg (W.D - h * E))
      have eL : ((W.D - h * E : Nat) : Int) * (32 * ((log2Scaled M Q.D : Int) - (log2Scaled M (99 * N) : Int))) =
                32 * (((W.D - h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M (99 * N) : Int))) := by ac_rfl
      omega
    have hpart2 : 32 * (((h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M h : Int))) ≤
                  32 * ((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1) := by
      have hm := Int.mul_le_mul_of_nonneg_left hlog_Q2 (Int.mul_nonneg (by omega : (0 : Int) ≤ 32) (Int.natCast_nonneg (h * E)))
      have eL : 32 * ((h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M h : Int)) =
                32 * (((h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M h : Int))) := by ac_rfl
      omega
    have hre_hi :
        (W.D : Int) * (log2Scaled M Q.D : Int) -
        ((W.D - h * E : Nat) : Int) * (log2Scaled M (99 * N) : Int) -
        ((h * E : Nat) : Int) * (log2Scaled M h : Int) =
        ((W.D - h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M (99 * N) : Int)) +
        ((h * E : Nat) : Int) * ((log2Scaled M Q.D : Int) - (log2Scaled M h : Int)) := by
      rw [← hWD_split, Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [hre_hi] at hW_ent_hi
    have hsub_W : ((W.D - h * E : Nat) : Int) ≤ (W.D : Int) := by omega
    have hmono_M : ((W.D - h * E : Nat) : Int) * (32 * (log2Scaled M h : Int) + (M : Int) + 64) ≤
                   (W.D : Int) * (32 * (log2Scaled M h : Int) + (M : Int) + 64) :=
      Int.mul_le_mul_of_nonneg_right hsub_W (by omega)
    have hmono_M' : ((W.D - h * E : Nat) : Int) * (32 * (log2Scaled M h : Int) + (M : Int) + 64) ≤
                    32 * ((W.D : Int) * (log2Scaled M h : Int)) + (W.D : Int) * ((M : Int) + 64) := by
      have hR : (W.D : Int) * (32 * (log2Scaled M h : Int) + (M : Int) + 64) =
                32 * ((W.D : Int) * (log2Scaled M h : Int)) + (W.D : Int) * ((M : Int) + 64) := by
        rw [Int.mul_add, Int.mul_add, Int.mul_add]
        have e1 : (W.D : Int) * (32 * (log2Scaled M h : Int)) = 32 * ((W.D : Int) * (log2Scaled M h : Int)) := by ac_rfl
        omega
      rw [← hR]; exact hmono_M
    omega
  have hE_bound : 100 * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1)) ≤
                  (W.D : Int) * (7 * (M : Int) + 1) := by
    have h1 : 100 * (h * E) * (n + 7) ≤ 7 * W.D := by
      have h7 : n + 7 ≤ 7 * (n + 1) := by omega
      calc 100 * (h * E) * (n + 7) ≤ 100 * (h * E) * (7 * (n + 1)) := Nat.mul_le_mul_left _ h7
         _ = 7 * h * (100 * (n + 1) * E) := by ac_rfl
         _ ≤ 7 * h * X.D := Nat.mul_le_mul_left _ hE_le
         _ = 7 * W.D := by rw [hWD]; ac_rfl
    have h2 : 100 * (h * E) ≤ W.D := by
      calc 100 * (h * E) ≤ h * (100 * (n + 1) * E) := by
            have : 100 * (h * E) = h * (100 * 1 * E) := by ac_rfl
            rw [this]; exact Nat.mul_le_mul_left h (Nat.mul_le_mul_right E (Nat.mul_le_mul_left 100 (by omega)))
         _ ≤ h * X.D := Nat.mul_le_mul_left h hE_le
         _ = W.D := by rw [hWD]; ac_rfl
    have hc1 : 100 * ((h * E : Nat) : Int) * ((n + 7 : Nat) : Int) ≤ 7 * (W.D : Int) := by exact_mod_cast h1
    have hc2 : 100 * ((h * E : Nat) : Int) ≤ (W.D : Int) := by exact_mod_cast h2
    have hm1 := Int.mul_le_mul_of_nonneg_right hc1 (Int.natCast_nonneg M)
    have eL : 100 * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1)) =
              100 * ((h * E : Nat) : Int) * ((n + 7 : Nat) : Int) * (M : Int) + 100 * ((h * E : Nat) : Int) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
      have a : 100 * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int))) =
               100 * ((h * E : Nat) : Int) * ((n + 7 : Nat) : Int) * (M : Int) := by ac_rfl
      rw [a]
    have eR : (W.D : Int) * (7 * (M : Int) + 1) = 7 * (W.D : Int) * (M : Int) + (W.D : Int) := by
      rw [Int.mul_add, Int.mul_one]
      have a : (W.D : Int) * (7 * (M : Int)) = 7 * (W.D : Int) * (M : Int) := by ac_rfl
      rw [a]
    rw [eL, eR]; omega
  have hM_big : 32064 ≤ 52 * M := by
    have hL100 : 100 ≤ L := by omega
    have h4000 : 4000 * 100 * 100 * 100 ≤ M :=
      Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hL100) hL100) hL100) hM
    omega
  have hW_int : (W.D : Int) = (X.D : Int) * (h : Int) := Int.natCast_mul X.D h
  have h3200 : 3200 * ruzsaNum M n Y UH ≤ 800 * ((M : Int) * (W.D : Int)) := by
    have hUH_ent : entNum M UH = (h : Int) * (log2Scaled M h : Int) := entNum_unif M N H hH_pos
    have hruz_eq : ruzsaNum M n Y UH = 2 * entNum M W - (h : Int) * entNum M Y - (X.D : Int) * ((h : Int) * (log2Scaled M h : Int)) := by
      unfold ruzsaNum; rw [hYD, hUHD, hUH_ent]
    rw [hruz_eq]
    have h1 := Int.mul_le_mul_of_nonneg_left hW_ent_32 (by omega : (0 : Int) ≤ 200)
    have h2 := Int.mul_le_mul_of_nonneg_left hY_ent_lo (Int.mul_nonneg (by omega : (0 : Int) ≤ 100) (Int.natCast_nonneg h))
    have h3 := Int.mul_le_mul_of_nonneg_left hE_bound (by omega : (0 : Int) ≤ 64)
    have hM_big' : (32064 : Int) ≤ 52 * (M : Int) := by omega
    have h4 := Int.mul_le_mul_of_nonneg_right hM_big' (Int.natCast_nonneg W.D)
    have eW1 : 200 * (32 * entNum M W) = 6400 * entNum M W := by omega
    have eW2 : 200 * (32 * ((W.D : Int) * (log2Scaled M h : Int)) + (W.D : Int) * ((M : Int) + 64) +
                      32 * ((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1) + 64 * (W.D : Int)) =
               6400 * ((W.D : Int) * (log2Scaled M h : Int)) + 200 * ((M : Int) * (W.D : Int)) +
               25600 * (W.D : Int) + 64 * (100 * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1))) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have a1 : 200 * (32 * ((W.D : Int) * (log2Scaled M h : Int))) = 6400 * ((W.D : Int) * (log2Scaled M h : Int)) := by
        have : (6400 : Int) = 200 * 32 := rfl; rw [this]; ac_rfl
      have a2 : 200 * ((W.D : Int) * (M : Int)) = 200 * ((M : Int) * (W.D : Int)) := by ac_rfl
      have a3 : 200 * ((W.D : Int) * 64) + 200 * (64 * (W.D : Int)) = 25600 * (W.D : Int) := by
        have : (25600 : Int) = 200 * 64 + 200 * 64 := rfl
        have b1 : 200 * ((W.D : Int) * 64) = (200 * 64) * (W.D : Int) := by ac_rfl
        have b2 : 200 * (64 * (W.D : Int)) = (200 * 64) * (W.D : Int) := by ac_rfl
        rw [b1, b2, ← Int.add_mul, ← this]
      have a4 : 200 * (32 * ((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1)) =
                64 * (100 * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1))) := by
        have c1 : (200 : Int) * 32 = 64 * 100 := rfl
        calc 200 * (32 * ((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1))
            = (200 * 32) * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1)) := by ac_rfl
          _ = (64 * 100) * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1)) := by rw [c1]
          _ = 64 * (100 * (((h * E : Nat) : Int) * (((n + 7 : Nat) : Int) * (M : Int) + 1))) := by ac_rfl
      omega
    have eY1 : 100 * (h : Int) * (32 * entNum M Y) = 3200 * ((h : Int) * entNum M Y) := by
      have : (3200 : Int) = 100 * 32 := rfl; rw [this]; ac_rfl
    have eY2 : 100 * (h : Int) * (32 * ((X.D : Int) * (log2Scaled M h : Int)) - (X.D : Int) * ((M : Int) + 64)) =
               3200 * ((W.D : Int) * (log2Scaled M h : Int)) - 100 * ((M : Int) * (W.D : Int)) - 6400 * (W.D : Int) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      have b1 : 100 * (h : Int) * (32 * ((X.D : Int) * (log2Scaled M h : Int))) =
                3200 * ((W.D : Int) * (log2Scaled M h : Int)) := by
        have : (3200 : Int) = 100 * 32 := rfl; rw [this, hW_int]; ac_rfl
      have b2 : 100 * (h : Int) * ((X.D : Int) * (M : Int)) = 100 * ((M : Int) * (W.D : Int)) := by
        rw [hW_int]; ac_rfl
      have b3 : 100 * (h : Int) * ((X.D : Int) * 64) = 6400 * (W.D : Int) := by
        have : (6400 : Int) = 100 * 64 := rfl; rw [this, hW_int]; ac_rfl
      omega
    have e3 : 64 * ((W.D : Int) * (7 * (M : Int) + 1)) = 448 * ((M : Int) * (W.D : Int)) + 64 * (W.D : Int) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
      have b1 : 64 * ((W.D : Int) * (7 * (M : Int))) = 448 * ((M : Int) * (W.D : Int)) := by
        have : (448 : Int) = 64 * 7 := rfl; rw [this]; ac_rfl
      omega
    have e4 : 52 * (M : Int) * (W.D : Int) = 52 * ((M : Int) * (W.D : Int)) := by ac_rfl
    have eUH : 3200 * ((X.D : Int) * ((h : Int) * (log2Scaled M h : Int))) =
               3200 * ((W.D : Int) * (log2Scaled M h : Int)) := by rw [hW_int]; ac_rfl
    have eLHS : 3200 * (2 * entNum M W - (h : Int) * entNum M Y - (X.D : Int) * ((h : Int) * (log2Scaled M h : Int))) =
                6400 * entNum M W - 3200 * ((h : Int) * entNum M Y) - 3200 * ((W.D : Int) * (log2Scaled M h : Int)) := by
      rw [Int.mul_sub, Int.mul_sub, eUH]; omega
    omega
  have eR : 800 * ((M : Int) * (W.D : Int)) = 800 * ((M : Int) * (X.D : Int) * (h : Int)) := by rw [hW_int]; ac_rfl
  omega

end PFRFrontier

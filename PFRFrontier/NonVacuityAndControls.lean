import PFRFrontier.PFR_F2
import PFRFrontier.RegularBohrAndKelleyMeka
import PFRFrontier.KrachunPaleyChains
import PFRFrontier.SkewCornersAndSA4AP

/-!
# Non-Vacuity Witnesses and Adversarial Negative Controls (`NonVacuityAndControls.lean`)

Eight machine-checked controls verifying that EVERY hypothesis bundle across all four pillars
is non-vacuous and that weakening key structural hypotheses leads to genuine counterexamples:
1. `control_pillar1_pfr_nonvacuous_and_subgroup_sensitivity`
2. `control_pillar2_regular_bohr_and_km_spectral_positivity`
3. `control_pillar3_paley_antisymmetry_fails_at_5_and_krachun_witness`
4. `control_pillar3_krachun_chain_orientation_sensitivity`
5. `control_pillar4_skew_order_4_and_8_group_splitting`
6. `control_pillar4_skew_refutes_2x2_block_and_prime_law`
7. `control_pillar4_sa_r2_fpn_nonvacuous`
8. `control_pillar4_sa_r2_4ap_nonvacuous_tight_and_violation`
-/

namespace PFRFrontier

/-- **Control 1 (Pillar 1 — PFR Non-Vacuity & Subgroup Sensitivity):**
    (a) `A = {0, 1, 2, 3} ⊆ 𝔽₂³` satisfies the hypotheses of `pfr_f2_unconditional` with `K = 1`
        and is a genuine subgroup of `𝔽₂³`;
    (b) `B = {0, 1, 2} ⊆ 𝔽₂²` is NOT a subgroup (`1 ^^^ 2 = 3 ∉ B`). -/
theorem control_pillar1_pfr_nonvacuous_and_subgroup_sensitivity :
    let A : Nat → Bool := fun x => decide (x < 4)
    let B : Nat → Bool := fun x => decide (x < 3)
    0 < countRange A (2 ^ 3) ∧
    countRange (xorSumset 3 A A) (2 ^ 3) ≤ 1 * countRange A (2 ^ 3) ∧
    IsSubgroupF2 3 A ∧
    ¬ IsSubgroupF2 2 B := by
  intro A B
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    intro x y _ _ hAx hAy
    have hx4 : x < 4 := of_decide_eq_true hAx
    have hy4 : y < 4 := of_decide_eq_true hAy
    have hxor4 : x ^^^ y < 4 := by
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;> decide
    exact decide_eq_true hxor4
  · intro hB
    have h3 := hB.2 1 2 (by decide) (by decide) (by decide) (by decide)
    have hne : B (1 ^^^ 2) = false := by decide
    rw [hne] at h3; cases h3

/-- **Control 2 (Pillar 2 — Regular Bohr Non-Vacuity & Non-Triviality of Odd-`k` Spectral Positivity):**
    (a) On `ℤ/12ℤ`, `freqs = [1]`, `R = 8`, a regular Bohr set exists (`bourgain_regular_bohr_exists`);
    (b) For `f = 1_{0,1,3}` on `ℤ/7ℤ`, `∑ (autoCorrZ 7 f d)^3 = 33 > 0`, whereas an arbitrary
        signed function `g` with `g(0) = -1, g(x>0) = 0` has `∑ g(d)^3 = -1 < 0`
        (proving odd-power Kelley–Meka spectral positivity is genuinely specific to autocorrelations!). -/
theorem control_pillar2_regular_bohr_and_km_spectral_positivity :
    (∃ t, IsRegularBohr 12 [1] 8 t) ∧
    (let f : Nat → Int := fun x => if x = 0 ∨ x = 1 ∨ x = 3 then 1 else 0
     0 < sumRange (fun d => (autoCorrZ 7 f d) ^ 3) 7) ∧
    (let g : Nat → Int := fun d => if d = 0 then -1 else 0
     sumRange (fun d => (g d) ^ 3) 7 < 0) := by
  refine ⟨bourgain_regular_bohr_exists 12 (by decide) [1] 8 (by decide), by decide, by decide⟩

/-- **Control 3 (Pillar 3 — Why `p ≡ 3 (mod 4)` Is Essential & Concrete Krachun Witness):**
    (a) At `p = 5 ≡ 1 (mod 4)`, Paley anti-symmetry FAILS: both `1` and `5 - 1 = 4` are
        quadratic residues mod `5` (`1² ≡ 1`, `2² ≡ 4`);
    (b) Concrete single-prime Krachun glued set `cs = [⟨3, krachunChain3, 1⟩]` yields an explicit
        square-difference-free subset of `[0, 27)` of exact cardinality `6`. -/
theorem control_pillar3_paley_antisymmetry_fails_at_5_and_krachun_witness :
    (IsPrimeNat 5 ∧ (∃ x, x * x % 5 = 1 % 5) ∧ (∃ y, y * y % 5 = (5 - 1 % 5) % 5)) ∧
    (let cs : List PrimeBlockCfg := [⟨3, krachunChain3, 1⟩]
     let M := cfgsMod cs
     let N := M * cfgsRankBound cs
     let A : Nat → Bool := fun z => cfgsInCRT cs (z % M) && decide (z / M = cfgsTotalRank cs (z % M))
     N = 27 ∧ SquareDiffFree N A ∧ countRange A N = 6) := by
  refine ⟨⟨isPrimeNat_of_check 5 (by decide) (by decide), ⟨1, by decide⟩, ⟨2, by decide⟩⟩, ?_⟩
  have hv : ValidCfgs [⟨3, krachunChain3, 1⟩] :=
    ⟨isPrimeNat_of_check 3 (by decide) (by decide),
     checkPaleyChain_sound 3 krachunChain3 (by decide),
     by decide,
     (fun _ hc' => by cases hc'),
     trivial⟩
  have hgl := krachun_glued_set_square_diff_free [⟨3, krachunChain3, 1⟩] hv
  exact ⟨by decide, hgl.1, hgl.2⟩

/-- **Control 4 (Pillar 3 — Orientation Sensitivity of Krachun Paley Chains):**
    `krachunChain7 = [2, 1, 0]` IS a valid Paley chain mod `7`, whereas its reversal `[0, 1, 2]`
    is NOT (`1 - 0 = 1 = 1²` is a quadratic residue mod `7`!). -/
theorem control_pillar3_krachun_chain_orientation_sensitivity :
    IsPaleyChain 7 krachunChain7 ∧ ¬ IsPaleyChain 7 [0, 1, 2] := by
  refine ⟨checkPaleyChain_sound 7 krachunChain7 (by decide), ?_⟩
  intro hbad
  have hnq := hbad.2.2 0 1 (by decide) (by decide) 1 (by decide)
  exact hnq (by decide)

/-- **Control 5 (Pillar 4 — Order-4 and Order-8 Non-Isomorphic Abelian Group Splitting):**
    Skew-corner extremal size strictly separates non-isomorphic finite abelian groups of the
    SAME order: `sc(ℤ/4ℤ) = 4 < 6 = sc(𝔽₂²)` and `sc(ℤ/8ℤ) = 12 < 16 = sc(𝔽₂³)`. -/
theorem control_pillar4_skew_order_4_and_8_group_splitting :
    ((∀ S, IsSkewCornerFreeZ 4 S → skewCardZ 4 S ≤ 4) ∧
     (∃ S, IsSkewCornerFreeF2 2 S ∧ skewCardF2 2 S = 6)) ∧
    ((∀ S, IsSkewCornerFreeZ 8 S → skewCardZ 8 S ≤ 12) ∧
     (∃ S, IsSkewCornerFreeF2 3 S ∧ skewCardF2 3 S = 16)) :=
  ⟨⟨sc_Z4_eq.1, sc_F2_2_eq.2⟩, ⟨sc_Z6_Z7_Z8_phase_dip.2.2.1, sc_F2_3_eq.2⟩⟩

/-- **Control 6 (Pillar 4 — Skew-Corner Violation & Refutation of `sc(ℤ/pℤ) = p`):**
    (a) The `2 × 2` grid `S = {0, 1} × {0, 1} ⊆ ℤ/4ℤ × ℤ/4ℤ` violates `IsSkewCornerFreeZ 4 S`;
    (b) `sc(ℤ/11ℤ) = 15 > 11` refutes `∀ p prime, ∀ S, IsSkewCornerFreeZ p S → |S| ≤ p`. -/
theorem control_pillar4_skew_refutes_2x2_block_and_prime_law :
    (¬ IsSkewCornerFreeZ 4 (fun x y => decide (x < 2 ∧ y < 2))) ∧
    (¬ (∀ p, IsPrimeNat p → ∀ S, IsSkewCornerFreeZ p S → skewCardZ p S ≤ p)) := by
  constructor
  · intro hscf
    have hfls := hscf 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have ht : (fun x y => decide (x < 2 ∧ y < 2)) (addMod 4 0 1) 0 = true := by decide
    rw [ht] at hfls; cases hfls
  · intro hall
    obtain ⟨S11, hscf11, hcard11⟩ := sc_Z11_eq.2
    have hle := hall 11 (isPrimeNat_of_check 11 (by decide) (by decide)) S11 hscf11
    omega

/-- **Control 7 (Pillar 4B — Non-Vacuity of `IsSAR2_Fpn 5 1 1`):**
    The indicator `(y, z)` of the 4-AP-free set `{0, 1, 2} ⊆ ℤ/5ℤ` (`D = 1`) satisfies EVERY
    Sherali–Adams Round-2 axiom of `IsSAR2_Fpn 5 1 1 y z` with `∑ y = 3` (`13 * 3 = 39 ≤ 45 = 9 * 5`). -/
theorem control_pillar4_sa_r2_fpn_nonvacuous :
    ∃ (y : Nat → Int) (z : Nat → Nat → Int),
      IsSAR2_Fpn 5 1 1 y z ∧ sumRange y 5 = 3 := by
  let ind : Nat → Int := fun x => if x < 3 then 1 else 0
  let y : Nat → Int := ind
  let z : Nat → Nat → Int := fun x w => ind x * ind w
  have hind : ∀ x, ind x = 0 ∨ ind x = 1 := fun x => by
    simp only [ind]; split <;> omega
  have hap : ∀ w, w < 5 → sumRange (fun t => ind ((w + 1 + t) % 5)) 4 ≤ 3 := by
    intro w hw
    rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨y, z, ?_, by decide⟩
  exact
    { hp := by decide
      hn := by decide
      hD := by decide
      hdiag := fun x _ => by simp only [y, z]; rcases hind x with h | h <;> rw [h] <;> decide
      hsym := fun x w _ _ => Int.mul_comm _ _
      hnonneg := fun x w _ _ => by simp only [z]; rcases hind x with h1 | h1 <;> rcases hind w with h2 | h2 <;> rw [h1, h2] <;> decide
      hle_y := fun x w _ _ => by simp only [y, z]; rcases hind x with h1 | h1 <;> rcases hind w with h2 | h2 <;> rw [h1, h2] <;> decide
      hy_le := fun x _ => by simp only [y]; rcases hind x with h | h <;> rw [h] <;> decide
      hpair := fun x w _ _ => by simp only [y, z]; rcases hind x with h1 | h1 <;> rcases hind w with h2 | h2 <;> rw [h1, h2] <;> decide
      hlift_pos := fun q w v hq hw _ => by
        have hq0 : q = 0 := by omega
        subst hq0
        simp only [Nat.zero_mul, Nat.zero_add, y, z]
        rcases hind v with hv0 | hv1
        · rw [hv0]; simp [sumRange]
        · rw [hv1]
          have hc : sumRange (fun t => (1 : Int) * ind ((w + 1 + t) % 5)) 4 =
                    sumRange (fun t => ind ((w + 1 + t) % 5)) 4 :=
            sumRange_congr (fun _ _ => Int.one_mul _)
          rw [hc]; have := hap w hw; omega
      hlift_neg := fun q w v hq hw _ => by
        have hq0 : q = 0 := by omega
        subst hq0
        simp only [Nat.zero_mul, Nat.zero_add, y, z]
        rcases hind v with hv0 | hv1
        · rw [hv0]
          have hc : sumRange (fun t => ind ((w + 1 + t) % 5) - 0 * ind ((w + 1 + t) % 5)) 4 =
                    sumRange (fun t => ind ((w + 1 + t) % 5)) 4 :=
            sumRange_congr (fun _ _ => by rw [Int.zero_mul, Int.sub_zero])
          rw [hc]; have := hap w hw; omega
        · rw [hv1]
          have hc : sumRange (fun t => ind ((w + 1 + t) % 5) - 1 * ind ((w + 1 + t) % 5)) 4 =
                    sumRange (fun _ => (0 : Int)) 4 :=
            sumRange_congr (fun _ _ => by rw [Int.one_mul, Int.sub_self])
          rw [hc, sumRange_const]; omega }

/-- **Control 8 (Pillar 4B — Non-Vacuity, Sharpness & Violation Control of `IsSAR2_4AP 7 1`):**
    (a) Indicator of `{0, 1, 2, 4, 5} ⊆ [7]` satisfies `IsSAR2_4AP 7 1` and attains equality
        `∑ y = 5 = 5 * D`, proving `sa_r2_4ap_7_le_5` is sharp (`r_4(7) = SA_R2(7) = 5`);
    (b) Indicator of `{0, 1, 2, 3} ⊆ [7]` (a 4-AP!) VIOLATES `IsSAR2_4AP 7 1`. -/
theorem control_pillar4_sa_r2_4ap_nonvacuous_tight_and_violation :
    (∃ (y : Nat → Int) (z : Nat → Nat → Int), IsSAR2_4AP 7 1 y z ∧ sumRange y 7 = 5) ∧
    (let bad : Nat → Int := fun x => if x < 4 then 1 else 0
     ¬ IsSAR2_4AP 7 1 bad (fun x w => bad x * bad w)) := by
  constructor
  · let ind : Nat → Int := fun x => if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 then 1 else 0
    let y : Nat → Int := ind
    let z : Nat → Nat → Int := fun x w => ind x * ind w
    have hind : ∀ x, ind x = 0 ∨ ind x = 1 := fun x => by
      simp only [ind]; split <;> omega
    have hap : ∀ a d, 0 < d → a + 3 * d < 7 →
        ind a + ind (a + d) + ind (a + 2 * d) + ind (a + 3 * d) ≤ 3 := by
      intro a d hd ha
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> decide
      · have ha0 : a = 0 := by omega
        subst ha0; decide
    refine ⟨y, z, ?_, by decide⟩
    exact
      { hD := by decide
        hdiag := fun x _ => by simp only [y, z]; rcases hind x with h | h <;> rw [h] <;> decide
        hsym := fun x w _ _ => Int.mul_comm _ _
        hnonneg := fun x w _ _ => by simp only [z]; rcases hind x with h1 | h1 <;> rcases hind w with h2 | h2 <;> rw [h1, h2] <;> decide
        hle_y := fun x w _ _ => by simp only [y, z]; rcases hind x with h1 | h1 <;> rcases hind w with h2 | h2 <;> rw [h1, h2] <;> decide
        hy_le := fun x _ => by simp only [y]; rcases hind x with h | h <;> rw [h] <;> decide
        hpair := fun x w _ _ => by simp only [y, z]; rcases hind x with h1 | h1 <;> rcases hind w with h2 | h2 <;> rw [h1, h2] <;> decide
        hlift_pos := fun a d v hd ha _ => by
          simp only [y, z]; rcases hind v with hv0 | hv1
          · rw [hv0]; omega
          · rw [hv1]; have := hap a d hd ha; omega
        hlift_neg := fun a d v hd ha _ => by
          simp only [y, z]; rcases hind v with hv0 | hv1
          · rw [hv0]; have := hap a d hd ha; omega
          · rw [hv1]; omega }
  · intro bad hbad
    have hviol := hbad.hlift_pos 0 1 0 (by decide) (by decide) (by decide)
    have h4 : (1 : Int) * 1 + 1 * 1 + 1 * 1 + 1 * 1 ≤ 3 * 1 := hviol
    omega

end PFRFrontier

import Challenge
import PFRFrontier

/-!
# Palomar Verified Solution (`Solution.lean`)

Discharges all 14 `Challenge` specifications strictly from our zero-Mathlib `PFRFrontier` proofs.
-/

namespace Solution

open PFRFrontier

theorem solve_pfr_f2_unconditional : Challenge.PFR_F2_Unconditional :=
  fun n K A hA hK => pfr_f2_unconditional n K A hA hK

theorem solve_bourgain_regular_bohr : Challenge.BourgainRegularBohrExistence :=
  ⟨fun N hN freqs rad m hm hcov => bohr_pigeonhole_lower_bound N hN freqs rad m hm hcov,
   fun N hN freqs rad => bohr_doubling_bound N hN freqs rad,
   fun N hN freqs R hR => bourgain_regular_bohr_exists N hN freqs R hR⟩

theorem solve_regular_bohr_smoothing_and_3ap :
    Challenge.RegularBohrConvolutionSmoothingAnd3APTransfer :=
  ⟨fun N hN freqs R t h hreg hh => regular_bohr_convolution_smoothing N hN freqs R t h hreg hh,
   fun N hN freqs t h A => regular_bohr_3ap_density_transfer N hN freqs t h A⟩

theorem solve_kelley_meka_spectral_positivity_and_sifting :
    Challenge.KelleyMekaSpectralPositivityAndSifting :=
  ⟨fun N hN f m => kelley_meka_spectral_sos_identity N hN f m,
   fun N hN f k hk => kelley_meka_spectral_positivity_zmod N hN f k hk,
   fun N hN A B f => kelley_meka_sifting_zmod N hN A B f⟩

theorem solve_croot_sisask_zmod : Challenge.CrootSisaskAlmostPeriodicityZMod :=
  fun N hN A B S hA hS p k hp hk => croot_sisask_l2p_zmod N hN A B S hA hS p k hp hk

theorem solve_paley_antisymmetry_and_padic_block :
    Challenge.PaleyAntisymmetryAndPadicRankedBlock :=
  ⟨fun _ _ hp hp3 ha => paley_tournament_antisymmetry hp hp3 ha,
   fun p C hp hC e => ⟨padic_ranked_block_lemma hp hC e, padic_block_card p C hC e⟩⟩

theorem solve_krachun_crt_gluing : Challenge.KrachunMultiPrimeCRTGluing :=
  fun cs hv => krachun_glued_set_square_diff_free cs hv

theorem solve_krachun_breaks_ruzsa_three_quarters : Challenge.KrachunBreaksRuzsaThreeQuarters :=
  fun K => krachun_breaks_ruzsa_three_quarters_infinitely_often K

theorem solve_skew_corner_f2_potential_and_walsh :
    Challenge.SkewCornerF2PotentialAndWalshBound :=
  fun n S hscf =>
    ⟨skew_corner_f2_potential_bound n S hscf,
     (skew_corner_f2_walsh_bound n S hscf).1,
     (skew_corner_f2_walsh_bound n S hscf).2⟩

theorem solve_skew_corner_lower_families : Challenge.SkewCornerInfiniteLowerFamilies :=
  ⟨fun n hn => skew_corner_f2_lower_family n hn,
   fun m hm => skew_corner_z2m_lower_family m hm⟩

theorem solve_skew_corner_exact_splitting_dip_and_prime11 :
    Challenge.SkewCornerExactSplittingDipAndPrime11 :=
  ⟨sc_Z4_eq, sc_F2_2_eq, skew_vs_classical_corner_separation,
   sc_Z6_Z7_Z8_phase_dip.1, sc_Z6_Z7_Z8_phase_dip.2.1, sc_Z6_Z7_Z8_phase_dip.2.2,
   sc_F2_3_eq, sc_Z11_eq⟩

theorem solve_sa_r2_fpn_strict_improvement : Challenge.SAR2UniversalFpnStrictImprovement :=
  ⟨fun h => sa_r2_fpn_strict_improvement h,
   fun h => sa_r2_f5n_beats_three_quarters h⟩

theorem solve_sa_r2_exact_4ap_duals : Challenge.SAR2Exact4APDuals7To13 :=
  ⟨fun h => sa_r2_4ap_7_le_5 h,
   fun h => sa_r2_4ap_11_le_8 h,
   fun h => sa_r2_4ap_12_le_60_7 h,
   fun h => sa_r2_4ap_13_le_9 h⟩

theorem solve_sa_r2_all_N_4ap_subadditivity : Challenge.SAR2AllN4APSubadditivity :=
  fun h => sa_r2_4ap_all_N_subadditive h

end Solution

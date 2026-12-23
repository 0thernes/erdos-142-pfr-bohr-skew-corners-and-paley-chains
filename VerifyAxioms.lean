import PFRFrontier
import Solution

/-!
# Axiom Verification Audit (`VerifyAxioms.lean`)

Prints exact kernel axiom dependencies for EVERY headline theorem across all 4 pillars,
all 8 non-vacuity/negative controls, and all 14 Palomar `Solution` discharges.
Every dependency MUST lie strictly within `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- Pillar 1: Unconditional Polynomial Freiman–Ruzsa (Marton's Conjecture) over 𝔽₂ⁿ
#print axioms PFRFrontier.tau_almost_min_implies_small_dist
#print axioms PFRFrontier.tau_descent_terminates_f2
#print axioms PFRFrontier.pfr_f2_unconditional

-- Pillar 2: Bourgain Regular Bohr Sets, Kelley–Meka Spectral Positivity/Sifting, Croot–Sisask on ℤ/Nℤ
#print axioms PFRFrontier.bohr_pigeonhole_lower_bound
#print axioms PFRFrontier.bohr_doubling_bound
#print axioms PFRFrontier.vitali_covering_bound
#print axioms PFRFrontier.bourgain_regular_bohr_exists
#print axioms PFRFrontier.regular_bohr_convolution_smoothing
#print axioms PFRFrontier.regular_bohr_shift_density_transfer
#print axioms PFRFrontier.regular_bohr_3ap_density_transfer
#print axioms PFRFrontier.kelley_meka_spectral_sos_identity
#print axioms PFRFrontier.kelley_meka_spectral_positivity_zmod
#print axioms PFRFrontier.kelley_meka_sifting_zmod
#print axioms PFRFrontier.croot_sisask_l2p_zmod

-- Pillar 3: Krachun (Aug 2026) Multi-Prime Paley Chains Breaking Ruzsa's 3/4 Barrier
#print axioms PFRFrontier.fermat_little_theorem
#print axioms PFRFrontier.paley_tournament_antisymmetry
#print axioms PFRFrontier.padic_ranked_block_lemma
#print axioms PFRFrontier.padic_block_card
#print axioms PFRFrontier.krachun_glued_set_square_diff_free
#print axioms PFRFrontier.krachunCfgs_valid
#print axioms PFRFrontier.krachun_breaks_ruzsa_three_quarters_infinitely_often

-- Pillar 4A: Skew-Corner Theory (Walsh–Fourier Potential, Infinite Families, Exact Splittings & Prime-11)
#print axioms PFRFrontier.walsh_parseval
#print axioms PFRFrontier.skew_corner_f2_potential_bound
#print axioms PFRFrontier.skew_corner_f2_walsh_bound
#print axioms PFRFrontier.skew_corner_f2_lower_family
#print axioms PFRFrontier.skew_corner_z2m_lower_family
#print axioms PFRFrontier.cayley_indep_mul_clique_le_Z
#print axioms PFRFrontier.cayley_indep_mul_clique_le_F2
#print axioms PFRFrontier.sc_Z4_eq
#print axioms PFRFrontier.sc_F2_2_eq
#print axioms PFRFrontier.sc_Z5_eq
#print axioms PFRFrontier.skew_vs_classical_corner_separation
#print axioms PFRFrontier.sc_Z6_Z7_Z8_phase_dip
#print axioms PFRFrontier.sc_F2_3_eq
#print axioms PFRFrontier.sc_Z11_eq

-- Pillar 4B: 4-AP Sherali–Adams Round-2 Dual Bridge (Universal (ℤ/pℤ)ⁿ + Exact [7..13] + All-N)
#print axioms PFRFrontier.sa_r2_fpn_strict_improvement
#print axioms PFRFrontier.sa_r2_f5n_beats_three_quarters
#print axioms PFRFrontier.sa_r2_4ap_7_le_5
#print axioms PFRFrontier.sa_r2_4ap_11_le_8
#print axioms PFRFrontier.sa_r2_4ap_12_le_60_7
#print axioms PFRFrontier.sa_r2_4ap_13_le_9
#print axioms PFRFrontier.sa_r2_4ap_all_N_subadditive

-- Non-Vacuity Witnesses & Negative Controls (8 controls)
#print axioms PFRFrontier.control_pillar1_pfr_nonvacuous_and_subgroup_sensitivity
#print axioms PFRFrontier.control_pillar2_regular_bohr_and_km_spectral_positivity
#print axioms PFRFrontier.control_pillar3_paley_antisymmetry_fails_at_5_and_krachun_witness
#print axioms PFRFrontier.control_pillar3_krachun_chain_orientation_sensitivity
#print axioms PFRFrontier.control_pillar4_skew_order_4_and_8_group_splitting
#print axioms PFRFrontier.control_pillar4_skew_refutes_2x2_block_and_prime_law
#print axioms PFRFrontier.control_pillar4_sa_r2_fpn_nonvacuous
#print axioms PFRFrontier.control_pillar4_sa_r2_4ap_nonvacuous_tight_and_violation

-- Palomar Solution Discharges (14 targets)
#print axioms Solution.solve_pfr_f2_unconditional
#print axioms Solution.solve_bourgain_regular_bohr
#print axioms Solution.solve_regular_bohr_smoothing_and_3ap
#print axioms Solution.solve_kelley_meka_spectral_positivity_and_sifting
#print axioms Solution.solve_croot_sisask_zmod
#print axioms Solution.solve_paley_antisymmetry_and_padic_block
#print axioms Solution.solve_krachun_crt_gluing
#print axioms Solution.solve_krachun_breaks_ruzsa_three_quarters
#print axioms Solution.solve_skew_corner_f2_potential_and_walsh
#print axioms Solution.solve_skew_corner_lower_families
#print axioms Solution.solve_skew_corner_exact_splitting_dip_and_prime11
#print axioms Solution.solve_sa_r2_fpn_strict_improvement
#print axioms Solution.solve_sa_r2_exact_4ap_duals
#print axioms Solution.solve_sa_r2_all_N_4ap_subadditivity

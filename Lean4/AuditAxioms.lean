import FiniteFieldAffineStatsExact.MainTheorems

open FiniteFieldAffineStatsExact
open FiniteFieldAffineStatsExact.OrderedCommRing

-- Axiom audit for ALL 41 theorems of ARR-2026-12NAJK3WHW9HJVBS.
-- Expected: ONLY `[propext, Quot.sound]` or no axioms at all (ZERO `Classical.choice`, ZERO `sorryAx`).

#print axioms BExpr.norm_eval
#print axioms bexpr_nonneg_of_norm
#print axioms norm_evalR
#print axioms bexpr_nonneg_of_normR
#print axioms thm1_le_q_nonline_gap
#print axioms thm1_jp_monotone_in_u
#print axioms thm1_jp_at_sqrt_q_plus_1_identity
#print axioms thm1_baer_lt_inv_qs
#print axioms thm1_jp_cliff_all_q_ge_256
#print axioms thm1_jp_cliff_all_q_ge_25
#print axioms thm1_jp_cliff_all_q_ge_4
#print axioms thm1_q3_jp6_drop_beats_cliff
#print axioms thm1_bonf2_monotone_in_r
#print axioms thm1_case_M1_quadratic_identity
#print axioms thm1_case_M1_all_real_q_ge_9
#print axioms thm1_case_M2_coeff_u_pos
#print axioms thm1_case_M2_all_real_q_ge_16
#print axioms thm1_case_M3_all_real_q_ge_16
#print axioms thm1_small_prime_powers_4_to_13
#print axioms thm1_case_M2_r_on_lb
#print axioms thm1_case_M3_r_lb
#print axioms thm1_case_M3_exact_bonf2_identity
#print axioms thm2_bonf2_indicator
#print axioms thm2_removal_dominates_addition
#print axioms thm2_q3_stability_radius
#print axioms thm2_q_ge_4_stability_radius
#print axioms thm3_freiman_4_3_intersection_sizes
#print axioms thm3_sqrt_one_minus_x_le
#print axioms thm3_params_freiman_q4
#print axioms thm3_params_freiman_all_q3
#print axioms thm3_wrong_codimension_eliminated
#print axioms thm4_cq_lower_bound_identity
#print axioms thm4_subcase2a_pbad_lb
#print axioms thm4_subcase2a_beats_cq
#print axioms thm4_subcase2b_pz_beats_cq
#print axioms thm5_universal_theta_q2_crossover
#print axioms thm5_uniform_d2_certs_break_ceiling
#print axioms thm5_asymp_certs_break_ceiling
#print axioms thm5_asymp_certs_beat_prior
#print axioms thm1_theta_ratio_monotone
#print axioms thm1_M_prefactor_monotone

import FiniteFieldAffineStatsExact.MainTheorems

open FiniteFieldAffineStatsExact

-- Section 0: Bivariate ring reflection engine (2 theorems)
#print axioms BExpr.norm_eval
#print axioms bexpr_nonneg_of_norm

-- Section 1: Theorem 1 — Universal Ω(q^{-3/2}) non-line hyperplane cliff (13 theorems)
#print axioms thm1_le_q_nonline_gap
#print axioms thm1_jp_monotone_in_u
#print axioms thm1_jp_at_sqrt_q_plus_1_identity
#print axioms thm1_jp_cliff_all_q_ge_256
#print axioms thm1_jp_cliff_all_q_ge_25
#print axioms thm1_jp_cliff_all_q_ge_4
#print axioms thm1_case_M1_quadratic_identity
#print axioms thm1_case_M1_beats_cliff_ge_256
#print axioms thm1_case_M2_r_on_lb
#print axioms thm1_case_M3_r_lb
#print axioms thm1_case_M3_exact_bonf2_identity
#print axioms thm1_theta_ratio_monotone
#print axioms thm1_M_prefactor_monotone

-- Section 2: Theorem 2 — Exact local optimality & L^1 subspace stability (4 theorems)
#print axioms thm2_bonf2_indicator
#print axioms thm2_removal_dominates_addition
#print axioms thm2_q3_stability_radius
#print axioms thm2_q_ge_4_stability_radius

-- Section 3: Theorem 3 — Full-line Fourier rigidity & Freiman-4/3 engine (5 theorems)
#print axioms thm3_freiman_4_3_intersection_sizes
#print axioms thm3_sqrt_one_minus_x_le
#print axioms thm3_params_freiman_q4
#print axioms thm3_params_freiman_all_q3
#print axioms thm3_wrong_codimension_eliminated

-- Section 4: Theorem 4 — Exact λ*_q(d, 1) = c_q(d, 0) for q ≥ 320,000, d ≥ 2 (4 theorems)
#print axioms thm4_cq_lower_bound_identity
#print axioms thm4_subcase2a_pbad_lb
#print axioms thm4_subcase2a_beats_cq
#print axioms thm4_subcase2b_pz_beats_cq

-- Section 5: Theorem 5 — Universal Θ(q^{-2}) bound & 14 exact certificates (4 theorems)
#print axioms thm5_universal_theta_q2_crossover
#print axioms thm5_uniform_d2_certs_break_ceiling
#print axioms thm5_asymp_certs_break_ceiling
#print axioms thm5_asymp_certs_beat_c42

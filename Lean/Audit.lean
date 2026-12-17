import PeriodsTranscendenceAndOrbits

/-!
# Kernel Axiom Audit for `PeriodsTranscendenceAndOrbits`

Verifies that every theorem across all five stages of `PeriodsTranscendenceAndOrbits` depends
only on the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) — with zero
`sorryAx`, zero `native_decide`, and zero custom axioms.
-/

-- Stage 1: Relative Schanuel over 𝒫
#print axioms PeriodsTranscendenceAndOrbits.relative_schanuel_tuple_indep
#print axioms PeriodsTranscendenceAndOrbits.exp_of_periods_indep
#print axioms PeriodsTranscendenceAndOrbits.relative_schanuel_one_iff
#print axioms PeriodsTranscendenceAndOrbits.exp_one_transcendental_over_periods
#print axioms PeriodsTranscendenceAndOrbits.four_constants_indep_over_periods

-- Stage 2: Gamma Period Criterion & Exact Degree [F(Γ(a/b)) : F] = b
#print axioms PeriodsTranscendenceAndOrbits.fract_mul_mod_invariant
#print axioms PeriodsTranscendenceAndOrbits.single_gamma_profile_mul_int_iff
#print axioms PeriodsTranscendenceAndOrbits.single_gamma_min_denom_eq
#print axioms PeriodsTranscendenceAndOrbits.single_gamma_profile_not_integral
#print axioms PeriodsTranscendenceAndOrbits.single_gamma_power_profile_max
#print axioms PeriodsTranscendenceAndOrbits.gamma_product_nonneg_int_iff
#print axioms PeriodsTranscendenceAndOrbits.gamma_reduced_exact_degree_and_nonperiod
#print axioms PeriodsTranscendenceAndOrbits.gamma_reduced_power_volDim
#print axioms PeriodsTranscendenceAndOrbits.gamma_product_period_iff
#print axioms PeriodsTranscendenceAndOrbits.concrete_gamma_degrees
#print axioms PeriodsTranscendenceAndOrbits.gamma_third_cube_div_pi

-- Stage 3: Goncharov–Zagier MZV Direct Weight Grading & Volume Dimension
#print axioms PeriodsTranscendenceAndOrbits.torus_weight_sum_zero_implies_each_zero
#print axioms PeriodsTranscendenceAndOrbits.torus_weight_iSupIndep
#print axioms PeriodsTranscendenceAndOrbits.torus_poly_degree_truncation
#print axioms PeriodsTranscendenceAndOrbits.laurent_neg_power_elimination
#print axioms PeriodsTranscendenceAndOrbits.mzv_weight_direct
#print axioms PeriodsTranscendenceAndOrbits.mzv_volume_filtration_exact
#print axioms PeriodsTranscendenceAndOrbits.pure_weight_exact_volDim
#print axioms PeriodsTranscendenceAndOrbits.odd_zeta_exact_volDim
#print axioms PeriodsTranscendenceAndOrbits.inv_pi_not_ordinary_period

-- Stage 4: Uniform Period Decision & Effective Diophantine Measure
#print axioms PeriodsTranscendenceAndOrbits.effective_diophantine_zero_test
#print axioms PeriodsTranscendenceAndOrbits.period_ideal_membership_iff_zero_test
#print axioms PeriodsTranscendenceAndOrbits.period_ideal_exact_recovery
#print axioms PeriodsTranscendenceAndOrbits.distinct_periods_effective_gap

-- Stage 5: Effective Mordell–Lang & Polynomial-Time Fixed-Order Skolem
#print axioms PeriodsTranscendenceAndOrbits.vandermonde_exp_cancellation
#print axioms PeriodsTranscendenceAndOrbits.vandermonde_torsion_class_cancellation
#print axioms PeriodsTranscendenceAndOrbits.skolem_univariate_coset_dichotomy
#print axioms PeriodsTranscendenceAndOrbits.torsion_class_sum_eq_residue_poly
#print axioms PeriodsTranscendenceAndOrbits.skolem_complete_zero_set_decomposition
#print axioms PeriodsTranscendenceAndOrbits.skolem_zero_existence_iff
#print axioms PeriodsTranscendenceAndOrbits.skolem_simple_roots_bounded_isolated

import RequestProject

/-!
# Comprehensive Kernel Axiom Audit

Prints the exact kernel axiom dependencies of all 404 proved `lemma` and `theorem`
declarations across all eleven modules of `RequestProject`:

1. `SectionReview` (15 declarations)
2. `CoveringRoute` (68 declarations)
3. `DenseRegime` (47 declarations)
4. `SparseAndStops` (14 declarations)
5. `ThermodynamicLimit` (26 declarations)
6. `NonUniform` (9 declarations)
7. `AttainmentAndStaggered` (12 declarations)
8. `CorridorFunctional` (44 declarations)
9. `PointProcess` (84 declarations)
10. `PoissonThermodynamics` (52 declarations)
11. `UnconditionalTheorems` (33 declarations)

`scripts/verify.sh` asserts that all 404 declarations are checked and that every
declaration depends only on a subset of Lean's three standard axioms
`{propext, Classical.choice, Quot.sound}` (rejecting `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, and any custom axiom).
-/

-- 1. SectionReview (15)
#print axioms SectionReview.fcost_eq
#print axioms SectionReview.fcost_at_one
#print axioms SectionReview.fcost_ge_half
#print axioms SectionReview.fcost_zero_gt_half
#print axioms SectionReview.fcost_zero_inf_half
#print axioms SectionReview.fcost_one_at_min
#print axioms SectionReview.fcost_one_ge_min
#print axioms SectionReview.sparse_lower_le_upper
#print axioms SectionReview.sparse_remainder
#print axioms SectionReview.d1_smul
#print axioms SectionReview.tourLen_smul
#print axioms SectionReview.stopCount_smul
#print axioms SectionReview.solutionCost_smul
#print axioms SectionReview.coverage_smul
#print axioms SectionReview.mem_l1Ball

-- 2. CoveringRoute (68)
#print axioms CoveringRoute.d1_nonneg
#print axioms CoveringRoute.d1_self
#print axioms CoveringRoute.d1_comm
#print axioms CoveringRoute.d1_triangle
#print axioms CoveringRoute.d1_add_right
#print axioms CoveringRoute.d1_sub_right
#print axioms CoveringRoute.d1_le_rectDiam
#print axioms CoveringRoute.d1_le_two_mul_side
#print axioms CoveringRoute.clamp1D_mem
#print axioms CoveringRoute.clamp1D_eq_self
#print axioms CoveringRoute.abs_clamp1D_sub_le
#print axioms CoveringRoute.clampRect_mem
#print axioms CoveringRoute.clampRect_eq_self
#print axioms CoveringRoute.d1_clampRect_le
#print axioms CoveringRoute.tourLen_nonneg
#print axioms CoveringRoute.tourLen_map_le
#print axioms CoveringRoute.tourLen_map_eq
#print axioms CoveringRoute.tourLen_append_cons
#print axioms CoveringRoute.tourLen_snoc
#print axioms CoveringRoute.getLast?_snoc
#print axioms CoveringRoute.getLast?_cons_ne_nil
#print axioms CoveringRoute.isClosedTour_nil
#print axioms CoveringRoute.isClosedTour_singleton
#print axioms CoveringRoute.isClosedTour_map
#print axioms CoveringRoute.isClosedTour_splice
#print axioms CoveringRoute.mem_spliceTours
#print axioms CoveringRoute.tourLen_spliceTours_cons
#print axioms CoveringRoute.head?_insertAtFirst
#print axioms CoveringRoute.getLast?_insertAtFirst
#print axioms CoveringRoute.isClosedTour_insertAtFirst
#print axioms CoveringRoute.mem_insertAtFirst
#print axioms CoveringRoute.tourLen_insertAtFirst
#print axioms CoveringRoute.feasibleTSPTour_canonical
#print axioms CoveringRoute.tspSet_nonempty
#print axioms CoveringRoute.tspSet_bddBelow
#print axioms CoveringRoute.tspCost_nonneg
#print axioms CoveringRoute.tspCost_le_of_feasible
#print axioms CoveringRoute.tspCost_empty
#print axioms CoveringRoute.feasibleSolution_ownStop
#print axioms CoveringRoute.covSet_nonempty
#print axioms CoveringRoute.solutionCost_nonneg
#print axioms CoveringRoute.covSet_bddBelow
#print axioms CoveringRoute.covCost_nonneg
#print axioms CoveringRoute.covCost_le_of_feasible
#print axioms CoveringRoute.covCost_empty
#print axioms CoveringRoute.covCost_le_tspCost_add_stops
#print axioms CoveringRoute.feasibleSolution_clampRect
#print axioms CoveringRoute.covCost_restricted_eq
#print axioms CoveringRoute.covCost_translate
#print axioms CoveringRoute.lem_scaling
#print axioms CoveringRoute.lem_scaling_reduction
#print axioms CoveringRoute.tourLen_sorted_strip
#print axioms CoveringRoute.stripIdx_lt
#print axioms CoveringRoute.stripIdx_bounds
#print axioms CoveringRoute.tourLen_flatten_le
#print axioms CoveringRoute.sum_filter_length_eq
#print axioms CoveringRoute.tspCost_le_strip_bound
#print axioms CoveringRoute.covCost_mono
#print axioms CoveringRoute.covCost_union_le
#print axioms CoveringRoute.lem_insertion_smoothness
#print axioms CoveringRoute.lem_poisson_normalized_bound
#print axioms CoveringRoute.graftAt_head?
#print axioms CoveringRoute.graftAt_getLast?
#print axioms CoveringRoute.graftAt_props
#print axioms CoveringRoute.lem_partition_subadditivity
#print axioms CoveringRoute.lem_grid_subadditivity
#print axioms CoveringRoute.covCost_insert_le_add_local
#print axioms CoveringRoute.lem_local_replacement

-- 3. DenseRegime (47)
#print axioms DenseRegime.GExact_closed_form
#print axioms DenseRegime.gExact_zero
#print axioms DenseRegime.GExact_zero
#print axioms DenseRegime.GExact_one
#print axioms DenseRegime.gExact_one
#print axioms DenseRegime.etaStar_bounds
#print axioms DenseRegime.gExact_le_fcost
#print axioms DenseRegime.fcost_etaStar
#print axioms DenseRegime.csInf_fcost_eq_gExact
#print axioms DenseRegime.GExact_lt_gExact
#print axioms DenseRegime.continuous_gExact
#print axioms DenseRegime.continuous_GExact
#print axioms DenseRegime.gExact_le_one_add
#print axioms DenseRegime.l1BallAt_zero
#print axioms DenseRegime.volume_image_linearMap_prod
#print axioms DenseRegime.image_diamondShear_Icc
#print axioms DenseRegime.volume_l1Ball
#print axioms DenseRegime.volume_l1BallAt
#print axioms DenseRegime.measurableSet_l1BallAt
#print axioms DenseRegime.fRho_zero
#print axioms DenseRegime.fRho_nonneg
#print axioms DenseRegime.fRho_le_two_sq
#print axioms DenseRegime.axial_l1Ball_inter_subset
#print axioms DenseRegime.midpoint_l1Ball_subset_axial_inter
#print axioms DenseRegime.volume_reflX
#print axioms DenseRegime.volume_reflY
#print axioms DenseRegime.volume_swapXY
#print axioms DenseRegime.volume_inter_l1Ball_origin_ge
#print axioms DenseRegime.volume_diff_l1BallAt_le
#print axioms DenseRegime.chainIncrementSum_nonneg
#print axioms DenseRegime.volume_biUnion_l1BallAt_le
#print axioms DenseRegime.monotoneOn_fRho
#print axioms DenseRegime.fRho_le_tangent
#print axioms DenseRegime.concaveOn_fRho
#print axioms DenseRegime.sum_fRho_le_jensen
#print axioms DenseRegime.dense_pointwise_lower_bound
#print axioms DenseRegime.staggered_rectangle_covered
#print axioms DenseRegime.dense_upper_of_staggered_family
#print axioms DenseRegime.prop_dense
#print axioms DenseRegime.min_stops_area_lower_bound
#print axioms DenseRegime.min_stops_square_lower_bound
#print axioms DenseRegime.tourLen_ge_of_pairwise_separated
#print axioms DenseRegime.int_sub_abs_ge_one
#print axioms DenseRegime.int_odd_abs_ge_one
#print axioms DenseRegime.diamondLattice_pairwise_separated
#print axioms DenseRegime.diamondLattice_covers_plane
#print axioms DenseRegime.rem_lexmin_factor_two

-- 4. SparseAndStops (14)
#print axioms SparseAndStops.insertDemandDetours_props
#print axioms SparseAndStops.tspCost_le_tourLen_add_detours
#print axioms SparseAndStops.card_isolatedDemands_le_stops
#print axioms SparseAndStops.finite_sparse_sandwich
#print axioms SparseAndStops.prop_sparse_expansion
#print axioms SparseAndStops.prop_sparse_tendsto_zero
#print axioms SparseAndStops.prop_sparse_hump_of_gt_two
#print axioms SparseAndStops.prop_sparse_nonmonotone
#print axioms SparseAndStops.concaveOn_sampleNormCost
#print axioms SparseAndStops.concaveOn_pointwise_limit
#print axioms SparseAndStops.stopCount_diff_quotient_sandwich
#print axioms SparseAndStops.rem_stopcount_tendsto
#print axioms SparseAndStops.rem_stopcount_zero_price
#print axioms SparseAndStops.rem_stopcount_dense_upper

-- 5. ThermodynamicLimit (26)
#print axioms ThermodynamicLimit.covCost_ge_of_separated_demands
#print axioms ThermodynamicLimit.thetaDensity_pos
#print axioms ThermodynamicLimit.lem_positive_density
#print axioms ThermodynamicLimit.covCost_small_window_le
#print axioms ThermodynamicLimit.perimeter_strip_point_covered
#print axioms ThermodynamicLimit.tendsto_boundary_repair_gap_zero
#print axioms ThermodynamicLimit.lem_mean_thermodynamic_limit
#print axioms ThermodynamicLimit.tendsto_real_window_of_nat_monotone
#print axioms ThermodynamicLimit.lem_strong_intensity_scaling
#print axioms ThermodynamicLimit.continuousOn_H_of_stability
#print axioms ThermodynamicLimit.variable_radius_dilation
#print axioms ThermodynamicLimit.chernoff_poisson_exponent_ge_quarter
#print axioms ThermodynamicLimit.lem_variable_radius_ae
#print axioms ThermodynamicLimit.poisson_hasSum_mean
#print axioms ThermodynamicLimit.poisson_hasSum_factorial_two
#print axioms ThermodynamicLimit.poisson_hasSum_variance
#print axioms ThermodynamicLimit.poisson_tsum_abs_dev_le_sqrt
#print axioms ThermodynamicLimit.poisson_tsum_sqrt_dev_le_fourth_root
#print axioms ThermodynamicLimit.lem_mean_depoissonization
#print axioms ThermodynamicLimit.fourth_power_martingale_step_poly
#print axioms ThermodynamicLimit.martingale_fourth_moment_le
#print axioms ThermodynamicLimit.cell_miss_prob_le
#print axioms ThermodynamicLimit.prob_abs_gt_le_fourth_moment
#print axioms ThermodynamicLimit.summable_log_sq_div_sq
#print axioms ThermodynamicLimit.complete_convergence_implies_ae
#print axioms ThermodynamicLimit.thm_main

-- 6. NonUniform (9)
#print axioms NonUniform.continuousOn_localIntegrand
#print axioms NonUniform.uniformContinuousOn_localIntegrand
#print axioms NonUniform.exists_bound_localIntegrand
#print axioms NonUniform.riemann_good_cells_tendsto_integral
#print axioms NonUniform.exceptional_region_upper_bound
#print axioms NonUniform.nonuniform_coupling_pointwise
#print axioms NonUniform.countable_grid_pinch
#print axioms NonUniform.prob_abs_gt_le_L1
#print axioms NonUniform.thm_nonuniform

-- 7. AttainmentAndStaggered (12)
#print axioms AttainmentAndStaggered.d1_endpoints_le_tourLen
#print axioms AttainmentAndStaggered.sublist_tourLen_with_caps
#print axioms AttainmentAndStaggered.closed_sublist_tourLen_le
#print axioms AttainmentAndStaggered.isClosedTour_vecTour
#print axioms AttainmentAndStaggered.mem_vecTour
#print axioms AttainmentAndStaggered.continuous_tourLen_map_fin
#print axioms AttainmentAndStaggered.covCost_attained
#print axioms AttainmentAndStaggered.staggeredColY_sorted
#print axioms AttainmentAndStaggered.staggeredColY_bounds
#print axioms AttainmentAndStaggered.staggeredColY_length_le
#print axioms AttainmentAndStaggered.covCost_staggered_upper_bound
#print axioms AttainmentAndStaggered.lem_strong_multigrid_ae

-- 8. CorridorFunctional (44)
#print axioms CorridorFunctional.interiorDemand_subset_openRect
#print axioms CorridorFunctional.openRect_subset_closedRect
#print axioms CorridorFunctional.interiorDemand_mono
#print axioms CorridorFunctional.openRect_mono
#print axioms CorridorFunctional.mem_interiorDemand_iff_dist_outside_gt
#print axioms CorridorFunctional.stop_mem_openRect_of_covers_interiorDemand
#print axioms CorridorFunctional.clampRect_mem_rectBoundary_of_not_mem_openRect
#print axioms CorridorFunctional.paidStep_nonneg
#print axioms CorridorFunctional.paidStep_le_d1
#print axioms CorridorFunctional.paidTourLen_nonneg
#print axioms CorridorFunctional.paidTourLen_le_tourLen
#print axioms CorridorFunctional.paidTourLen_append_cons
#print axioms CorridorFunctional.paidTourLen_snoc
#print axioms CorridorFunctional.corridorSet_nonempty
#print axioms CorridorFunctional.corridorSolCost_nonneg
#print axioms CorridorFunctional.corridorSet_bddBelow
#print axioms CorridorFunctional.corridorCost_nonneg
#print axioms CorridorFunctional.corridorCost_le_of_feasible
#print axioms CorridorFunctional.corridorCost_eq_zero_of_narrow
#print axioms CorridorFunctional.corridorCost_le_covCost
#print axioms CorridorFunctional.ofReal_clamp1D_sub_eq_volume_inter
#print axioms CorridorFunctional.sum_abs_clamp1D_le
#print axioms CorridorFunctional.axisAlignCorridor_head?
#print axioms CorridorFunctional.axisAlignCorridor_getLast?
#print axioms CorridorFunctional.mem_axisAlignCorridor
#print axioms CorridorFunctional.sum_paidTourLen_clamp_axisAlign_le
#print axioms CorridorFunctional.corridorCost_superadditive
#print axioms CorridorFunctional.corridorCost_window_mono
#print axioms CorridorFunctional.perimCoord_bounds
#print axioms CorridorFunctional.perimPoint_perimCoord
#print axioms CorridorFunctional.d1_perimPoint_le
#print axioms CorridorFunctional.tourLen_sorted_perim_le
#print axioms CorridorFunctional.splitAtBoundary_aux
#print axioms CorridorFunctional.tourLen_reverse
#print axioms CorridorFunctional.tourLen_append_at_same
#print axioms CorridorFunctional.fuseLoopsAt_props
#print axioms CorridorFunctional.pairAtZ_props
#print axioms CorridorFunctional.filter_three_partition_sum
#print axioms CorridorFunctional.eliminateBoundaryVertices_props
#print axioms CorridorFunctional.closed_touching_boundary_to_anchored
#print axioms CorridorFunctional.repair_corridorRoute
#print axioms CorridorFunctional.exists_perimeter_strip_tour
#print axioms CorridorFunctional.covCost_le_corridorCost_repair
#print axioms CorridorFunctional.exists_boundaryFunctionalSpec

-- 9. PointProcess (84)
#print axioms PointProcess.covCost_zero_zero_eq_tspCost
#print axioms PointProcess.covCost_anti_radius
#print axioms PointProcess.symBox_eq_closedRect
#print axioms PointProcess.isCompact_symBox
#print axioms PointProcess.covCost_le_iff_exists_vecTour_on_symBox
#print axioms PointProcess.lowerSemicontinuous_covCost_vec
#print axioms PointProcess.measurable_covCost_vec
#print axioms PointProcess.measurable_tspCost_vec
#print axioms PointProcess.distToBoundary_nonneg
#print axioms PointProcess.distToBoundary_eq_zero_of_mem_rectBoundary
#print axioms PointProcess.distToBoundary_le_add_d1
#print axioms PointProcess.nearestBd_mem_and_d1
#print axioms PointProcess.continuous_corridorStepDist
#print axioms PointProcess.corridorStepDist_self
#print axioms PointProcess.corridorStepDist_comm
#print axioms PointProcess.corridorStepDist_triangle
#print axioms PointProcess.corridorStepDist_le_paidStep
#print axioms PointProcess.corridorTourDist_le_paidTourLen
#print axioms PointProcess.corridorTourDist_snoc
#print axioms PointProcess.corridorStepDist_endpoints_le
#print axioms PointProcess.sublist_corridorTourDist_with_caps
#print axioms PointProcess.closed_sublist_corridorTourDist_le
#print axioms PointProcess.realizeCorridorList_props
#print axioms PointProcess.continuous_corridorTourDist_map_fin
#print axioms PointProcess.corridorSquareCost_le_iff_exists_vecTour
#print axioms PointProcess.lowerSemicontinuous_corridorSquareCost_vec
#print axioms PointProcess.measurable_corridorSquareCost_vec
#print axioms PointProcess.closedSquare_eq_prod
#print axioms PointProcess.measurableSet_closedSquare
#print axioms PointProcess.volume_closedSquare
#print axioms PointProcess.isProbabilityMeasure_uniformSquareMeasure
#print axioms PointProcess.ae_mem_closedSquare_uniformSquareMeasure
#print axioms PointProcess.ae_all_mem_closedSquare_pi
#print axioms PointProcess.map_affine_uniformSquareMeasure
#print axioms PointProcess.map_translate_uniformSquareMeasure
#print axioms PointProcess.isProbabilityMeasure_densityMeasure
#print axioms PointProcess.canonicalIID_props
#print axioms PointProcess.iid_prefix_map_eq_pi
#print axioms PointProcess.integrable_of_ae_Icc
#print axioms PointProcess.admissibleFinsetFn_insert
#print axioms PointProcess.measurable_union_vec
#print axioms PointProcess.integrable_binomExp_fn
#print axioms PointProcess.integrable_binomJoint_fn
#print axioms PointProcess.binomExp_nonneg_and_bound
#print axioms PointProcess.summable_poisson_binomExp
#print axioms PointProcess.binomExp_succ
#print axioms PointProcess.integral_binomJointExp_left
#print axioms PointProcess.binomJointExp_comm
#print axioms PointProcess.integral_binomJointExp_right
#print axioms PointProcess.binom_binary_split
#print axioms PointProcess.poissonPMFReal_mul_choose
#print axioms PointProcess.tsum_antidiagonal_eq_tsum_tsum
#print axioms PointProcess.poisson_binary_split
#print axioms PointProcess.poisson_superposition
#print axioms PointProcess.poisson_binary_subadditive
#print axioms PointProcess.poisson_binary_superadditive
#print axioms PointProcess.isProbabilityMeasure_normRestrict
#print axioms PointProcess.ae_mem_normRestrict
#print axioms PointProcess.normRestrict_union_eq_convex
#print axioms PointProcess.regionPoisson_binary_subadditive
#print axioms PointProcess.regionPoisson_binary_superadditive
#print axioms PointProcess.ae_mem_or_zero_regionProb
#print axioms PointProcess.regionRate_eq_zero_of_not_pos
#print axioms PointProcess.integrable_multiProd_inner
#print axioms PointProcess.hasSum_prod_mul_of_nonneg
#print axioms PointProcess.hasSum_prod_poissonPMFReal
#print axioms PointProcess.hasSum_prod_poissonPMFReal_fintype
#print axioms PointProcess.hasSum_coord_mul_prod_poissonPMFReal
#print axioms PointProcess.summable_multiProdExp
#print axioms PointProcess.admissibleMultiFn_biUnion
#print axioms PointProcess.multiProdExp_sum_cells
#print axioms PointProcess.toReal_tsum_tsum_ofReal
#print axioms PointProcess.tsum_comm_of_nonneg
#print axioms PointProcess.admissibleFinsetFn_union_right
#print axioms PointProcess.regionPoissonExp_peel_union
#print axioms PointProcess.regionPoissonExp_eq_multiProdExp
#print axioms PointProcess.multiProdExp_le_add_const
#print axioms PointProcess.regionPoisson_subadditive_M
#print axioms PointProcess.regionPoisson_superadditive_M
#print axioms PointProcess.clampedCovCost_eq_covCost
#print axioms PointProcess.admissible_clampedCovCost
#print axioms PointProcess.admissible_corridorSquareCost
#print axioms PointProcess.admissible_hitOpenSquareFn
#print axioms PointProcess.volume_inter_closedSquare_eq_zero_of_disjoint_open

-- 10. PoissonThermodynamics (52)
#print axioms PoissonThermodynamics.probReal_add_compl
#print axioms PoissonThermodynamics.pi_map_coord_eq
#print axioms PoissonThermodynamics.binomExp_covCost_eq_clamped
#print axioms PoissonThermodynamics.poissonExp_covCost_eq_clamped
#print axioms PoissonThermodynamics.binomExp_covCost_translate
#print axioms PoissonThermodynamics.poissonExp_covCost_translate
#print axioms PoissonThermodynamics.corridorSquareCost_translate
#print axioms PoissonThermodynamics.binomExp_covCost_scale
#print axioms PoissonThermodynamics.poissonExp_covCost_scale
#print axioms PoissonThermodynamics.poissonExp_intensity_dilation
#print axioms PoissonThermodynamics.regionPoissonExp_subsquare_eq
#print axioms PoissonThermodynamics.regionPoissonExp_unit_subsquare_clampedCovCost
#print axioms PoissonThermodynamics.poisson_hasSum_pow
#print axioms PoissonThermodynamics.poisson_hasSum_succ_mul_pow
#print axioms PoissonThermodynamics.PhiPoisson_nonneg
#print axioms PoissonThermodynamics.PhiPoisson_div_sq_le
#print axioms PoissonThermodynamics.PhiPoisson_grid_tiling_sharp
#print axioms PoissonThermodynamics.PhiPoisson_grid_tiling
#print axioms PoissonThermodynamics.PhiPoisson_dyadic
#print axioms PoissonThermodynamics.poissonExp_hitCentralOpenSquare
#print axioms PoissonThermodynamics.PhiPoisson_lower_bound
#print axioms PoissonThermodynamics.tendsto_PhiPoisson_div_sq
#print axioms PoissonThermodynamics.muTherm_pos
#print axioms PoissonThermodynamics.phiKappa_pos
#print axioms PoissonThermodynamics.tendsto_PhiCorridor_div_sq
#print axioms PoissonThermodynamics.tendsto_PhiTSP_div_sq
#print axioms PoissonThermodynamics.beta1TSP_pos
#print axioms PoissonThermodynamics.tendsto_poissonExp_intensity_div_sq
#print axioms PoissonThermodynamics.intensity_increment_H
#print axioms PoissonThermodynamics.continuousOn_phiKappa
#print axioms PoissonThermodynamics.shellEquiv_lt_sq_iff
#print axioms PoissonThermodynamics.unitCellCloud_subset_closedSquare
#print axioms PoissonThermodynamics.unitCellCloud_translate_zero
#print axioms PoissonThermodynamics.windowPoissonCloud_mono
#print axioms PoissonThermodynamics.windowPoissonCloud_nat_eq
#print axioms PoissonThermodynamics.map_splitFinAdd_pi
#print axioms PoissonThermodynamics.map_unzip_cellMeasure_pi
#print axioms PoissonThermodynamics.integral_cellMeasure_pi_eq_multiProdExp
#print axioms PoissonThermodynamics.lem_strong_concrete
#print axioms PoissonThermodynamics.chainIncrementSum_le_snoc
#print axioms PoissonThermodynamics.chainIncrementSum_le_jensen_tourLen
#print axioms PoissonThermodynamics.deterministic_dense_ballUnion_le_covCost
#print axioms PoissonThermodynamics.binomExp_ballUnion_ge
#print axioms PoissonThermodynamics.prop_dense_unconditional
#print axioms PoissonThermodynamics.isOpen_isoCoordSet
#print axioms PoissonThermodynamics.sum_isoCoordSet_le_card_isolatedDemands
#print axioms PoissonThermodynamics.integral_sum_isoCoordSet_ge
#print axioms PoissonThermodynamics.phiKappa_sparse_bounds
#print axioms PoissonThermodynamics.prop_sparse_expansion_unconditional
#print axioms PoissonThermodynamics.prop_sparse_tendsto_zero_unconditional
#print axioms PoissonThermodynamics.prop_sparse_hump_unconditional
#print axioms PoissonThermodynamics.prop_sparse_nonmonotone_unconditional

-- 11. UnconditionalTheorems (33)
#print axioms UnconditionalTheorems.sqrt_add_le
#print axioms UnconditionalTheorems.sq_integral_le_integral_sq
#print axioms UnconditionalTheorems.pow_four_integral_le_integral_pow_four
#print axioms UnconditionalTheorems.abs_integral_pow_four_le
#print axioms UnconditionalTheorems.binomExp_eq_integral_canonicalIID
#print axioms UnconditionalTheorems.abs_clampedCovCost_prefix_sub_le
#print axioms UnconditionalTheorems.integrable_canonical_range
#print axioms UnconditionalTheorems.abs_binomExp_sub_le_clamped
#print axioms UnconditionalTheorems.abs_binomExp_sub_le_norm
#print axioms UnconditionalTheorems.iid_prefix_rescale_map
#print axioms UnconditionalTheorems.binomExp_scaled_mean_tendsto
#print axioms UnconditionalTheorems.cornerSquare_props
#print axioms UnconditionalTheorems.single_increment_fourth_moment_le
#print axioms UnconditionalTheorems.binom_fourth_moment_le
#print axioms UnconditionalTheorems.thm_main_unconditional
#print axioms UnconditionalTheorems.thm_main_canonical_nonvacuous
#print axioms UnconditionalTheorems.concaveOn_phiKappa
#print axioms UnconditionalTheorems.rem_stopcount_unconditional
#print axioms UnconditionalTheorems.measurableSet_halfOpenSquare
#print axioms UnconditionalTheorems.halfOpenSquare_subset_closedSquare
#print axioms UnconditionalTheorems.volume_halfOpenSquare
#print axioms UnconditionalTheorems.volume_closedSquare_diff_halfOpenSquare
#print axioms UnconditionalTheorems.dyadic_halfOpen_disjoint
#print axioms UnconditionalTheorems.dyadic_closedSquare_subset
#print axioms UnconditionalTheorems.mem_dyadic_halfOpen_of_mem_halfOpen
#print axioms UnconditionalTheorems.dyadic_child_subset
#print axioms UnconditionalTheorems.exists_good_dyadic_cells
#print axioms UnconditionalTheorems.poissonExp_hom_cell_L1_tendsto
#print axioms UnconditionalTheorems.regionPoissonExp_good_cell_L1_le
#print axioms UnconditionalTheorems.regionPoissonExp_exc_le
#print axioms UnconditionalTheorems.poissonExp_nonuniform_L1_tendsto
#print axioms UnconditionalTheorems.thm_nonuniform_unconditional
#print axioms UnconditionalTheorems.thm_nonuniform_canonical_nonvacuous

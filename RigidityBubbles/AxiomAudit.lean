module

import RigidityBubbles
import Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Transitive dependencies of the public results

The release checker compares the reports below with the checked-in list
of fully qualified library names. The independent statement and solution
use a separate namespace. Check all constants exported by those modules
directly, including generated structure constructors and projections.
-/

run_cmd do
  let env ← Lean.getEnv
  for mod in [`RigidityBubbles.ChallengeStatement.Statement, `Solution] do
    let some i := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "No declarations found in {mod}"
    for name in names do
      for dep in ← Lean.collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} of {name}"
    Lean.logInfo m!"Checked {names.size} declarations in {mod}."

-- The fifteen numbered results
#print axioms RigidityBubbles.global_rigidity_holds
#print axioms RigidityBubbles.exact_variational_threshold_holds
#print axioms RigidityBubbles.preliminary_global_rigidity
#print axioms RigidityBubbles.pohozaev_identity
#print axioms RigidityBubbles.minkowski_identities
#print axioms RigidityBubbles.exterior_area
#print axioms RigidityBubbles.crowdy_wegmann_univalent
#print axioms RigidityBubbles.large_weber_solution
#print axioms RigidityBubbles.perimeter_capacity_estimate
#print axioms RigidityBubbles.one_le_capacity
#print axioms RigidityBubbles.perimeter_hardy
#print axioms RigidityBubbles.hardy_bergman_estimate
#print axioms RigidityBubbles.perimeter_capacity_log
#print axioms RigidityBubbles.disk_minimiser
#print axioms RigidityBubbles.ellipse_lowers_energy

-- Challenge transfer
#print axioms RigidityBubbles.ChallengeStatement.globalRigidity_iff
#print axioms RigidityBubbles.ChallengeStatement.exactVariationalThreshold_iff
#print axioms RigidityBubbles.ChallengeStatement.rigidity_bubbles_main

-- The twenty-one definitions in the library formulation
#print axioms RigidityBubbles.JordanInterior
#print axioms RigidityBubbles.JordanInterior.exterior
#print axioms RigidityBubbles.JordanInterior.normal
#print axioms RigidityBubbles.planarArea
#print axioms RigidityBubbles.BubbleSolution
#print axioms RigidityBubbles.energyScale
#print axioms RigidityBubbles.shiftedLogKernel
#print axioms RigidityBubbles.supportedProbabilities
#print axioms RigidityBubbles.measureLogEnergy
#print axioms RigidityBubbles.logEnergy
#print axioms RigidityBubbles.logCapacity
#print axioms RigidityBubbles.planarDivergence
#print axioms RigidityBubbles.PerimeterTestField
#print axioms RigidityBubbles.deGiorgiPerimeter
#print axioms RigidityBubbles.bubbleFunctional
#print axioms RigidityBubbles.IsCircle
#print axioms RigidityBubbles.GlobalRigidity
#print axioms RigidityBubbles.ConvexAdmissible
#print axioms RigidityBubbles.unitClosedDisk
#print axioms RigidityBubbles.UniqueDiskMinimiser
#print axioms RigidityBubbles.ExactVariationalThreshold

-- Boundary geometry and nonvacuity
#print axioms RigidityBubbles.planarDot
#print axioms RigidityBubbles.boundaryIntegral
#print axioms RigidityBubbles.boundaryFluxIntegral
#print axioms RigidityBubbles.unitCircleCurve
#print axioms RigidityBubbles.unitCircleDomain
#print axioms RigidityBubbles.circular_solution_exists
#print axioms RigidityBubbles.unit_disk_admissible
#print axioms RigidityBubbles.JordanInterior.area_le_length_sq
#print axioms RigidityBubbles.JordanInterior.circle_of_area_equality

-- Exterior maps and boundary values
#print axioms RigidityBubbles.RectifiableJordanBoundary
#print axioms RigidityBubbles.FilledRectifiableJordanSet
#print axioms RigidityBubbles.exteriorDisk
#print axioms RigidityBubbles.ExteriorMap
#print axioms RigidityBubbles.exteriorMap_exists
#print axioms RigidityBubbles.ExteriorMap.closedBall_of_coeff_zero
#print axioms RigidityBubbles.exteriorCoefficientFunction
#print axioms RigidityBubbles.conformal_jordan_extension
#print axioms RigidityBubbles.exterior_jordan_extension
#print axioms RigidityBubbles.exterior_boundary_velocity
#print axioms RigidityBubbles.exterior_perimeter_eq_boundary_speed

-- Hardy and Bergman quantities
#print axioms RigidityBubbles.unitDisk
#print axioms RigidityBubbles.radialMean
#print axioms RigidityBubbles.hardyPower
#print axioms RigidityBubbles.hardyH1
#print axioms RigidityBubbles.hardyH2Sq
#print axioms RigidityBubbles.bergmanA2Sq
#print axioms RigidityBubbles.MemHardyH1
#print axioms RigidityBubbles.MemBergmanA2
#print axioms RigidityBubbles.quadraticQuotient
#print axioms RigidityBubbles.radialMeanReal
#print axioms RigidityBubbles.hardyPowerReal
#print axioms RigidityBubbles.hardyNormReal
#print axioms RigidityBubbles.MemHardyReal
#print axioms RigidityBubbles.DiskSeries
#print axioms RigidityBubbles.diskTaylorCoeff
#print axioms RigidityBubbles.addConstantCoeff
#print axioms RigidityBubbles.coeffSqSum
#print axioms RigidityBubbles.weightedCoeffSqSum
#print axioms RigidityBubbles.diskConvolution
#print axioms RigidityBubbles.convolutionDegreeMass
#print axioms RigidityBubbles.hardyPowerReal_nat

-- Boundary energy and the strict gap
#print axioms RigidityBubbles.rigidityAngleMean
#print axioms RigidityBubbles.rigidityRadialPoint
#print axioms RigidityBubbles.RigidityExteriorTrace
#print axioms RigidityBubbles.PositiveExteriorGradient
#print axioms RigidityBubbles.rigidityBoundarySpeed
#print axioms RigidityBubbles.RigidityArcCoordinate
#print axioms RigidityBubbles.rigidityBoundaryPhase
#print axioms RigidityBubbles.rigidityPhaseSlope
#print axioms RigidityBubbles.rigiditySquaredSpeedGap
#print axioms RigidityBubbles.rigidityLaurentGapTerm
#print axioms RigidityBubbles.rigidityConvolutionGapTerm
#print axioms RigidityBubbles.rigidityGapMajorant
#print axioms RigidityBubbles.rigidity_exterior_trace_exists
#print axioms RigidityBubbles.rigidity_arc_coordinate_exists
#print axioms RigidityBubbles.rigidity_pullback_potential
#print axioms RigidityBubbles.rigidity_pullback_normal_derivative
#print axioms RigidityBubbles.rigidity_boundary_energy
#print axioms RigidityBubbles.rigidity_square_root_series
#print axioms RigidityBubbles.rigidity_perimeter_parseval
#print axioms RigidityBubbles.rigidity_weighted_parseval
#print axioms RigidityBubbles.rigidity_gap_positive
#print axioms RigidityBubbles.rigidity_gap_laurent_sum
#print axioms RigidityBubbles.rigidity_gap_majorant_sum
#print axioms RigidityBubbles.weber_gt_three_of_perimeter_bound

-- Crowdy–Wegmann branches
#print axioms RigidityBubbles.crowdyWegmannMap
#print axioms RigidityBubbles.branchArea
#print axioms RigidityBubbles.branchWeber
#print axioms RigidityBubbles.normalisedBranchMap
#print axioms RigidityBubbles.branchChebyshevU
#print axioms RigidityBubbles.branchD
#print axioms RigidityBubbles.branchMaximum
#print axioms RigidityBubbles.branchThreshold
#print axioms RigidityBubbles.crowdyWegmann_hasDerivAt_factor
#print axioms RigidityBubbles.branchMaximum_le_three
#print axioms RigidityBubbles.branch_test_lt_threshold
#print axioms RigidityBubbles.branchWeber_zero
#print axioms RigidityBubbles.branchWeber_test_lt
#print axioms RigidityBubbles.branchWeber_cover
#print axioms RigidityBubbles.cw_normalised_area
#print axioms RigidityBubbles.cw_jump
#print axioms RigidityBubbles.cw_branch_solution
#print axioms RigidityBubbles.cw_not_circle

-- Admissibility, energy and elliptic competitors
#print axioms RigidityBubbles.JordanAreaAdmissible
#print axioms RigidityBubbles.ConvexAdmissible.toJordanAreaAdmissible
#print axioms RigidityBubbles.logEnergy_finite_of_capacity
#print axioms RigidityBubbles.bubbleFunctional_eq_real_of_finite
#print axioms RigidityBubbles.bubbleFunctional_unitClosedDisk
#print axioms RigidityBubbles.perimeter_add
#print axioms RigidityBubbles.ellipse
#print axioms RigidityBubbles.ellipse_admissible
#print axioms RigidityBubbles.ellipseExteriorMap
#print axioms RigidityBubbles.logCapacity_ellipse

-- Additional results on geometry and translation
#print axioms RigidityBubbles.translatedCircleDomain
#print axioms RigidityBubbles.translated_circular_solution_exists
#print axioms RigidityBubbles.translated_unit_disk_admissible
#print axioms RigidityBubbles.JordanInterior.interior_eq_ball_of_circle
#print axioms RigidityBubbles.BubbleSolution.radius_eq_one
#print axioms RigidityBubbles.BubbleSolution.isCircle_iff_unit_sphere
#print axioms RigidityBubbles.energyScale_add
#print axioms RigidityBubbles.shiftedLogKernel_add
#print axioms RigidityBubbles.supportedProbabilities_add
#print axioms RigidityBubbles.measureLogEnergy_add
#print axioms RigidityBubbles.logEnergy_add
#print axioms RigidityBubbles.logCapacity_add
#print axioms RigidityBubbles.planarArea_add
#print axioms RigidityBubbles.ConvexAdmissible.add
#print axioms RigidityBubbles.bubbleFunctional_add
#print axioms RigidityBubbles.hausdorffMeasure_complex_arc
#print axioms RigidityBubbles.exterior_boundary_hausdorffMeasure
#print axioms RigidityBubbles.exterior_perimeter_eq_hausdorffMeasure
#print axioms RigidityBubbles.FilledRectifiableJordanSet.add_right
#print axioms RigidityBubbles.FilledRectifiableJordanSet.deGiorgiPerimeter_eq_hausdorffMeasure
#print axioms RigidityBubbles.FilledRectifiableJordanSet.deGiorgiPerimeter_lt_top

-- Finite energy for sets of positive area
#print axioms RigidityBubbles.shiftedLogKernel_area_bound
#print axioms RigidityBubbles.area_probability_finite_energy
#print axioms RigidityBubbles.logEnergy_lt_top_of_volume_pos

-- Arc length and Hausdorff measure
#print axioms RigidityBubbles.JordanInterior.hausdorffMeasure_curve_Icc
#print axioms RigidityBubbles.JordanInterior.hausdorffMeasure_curve_Ico
#print axioms RigidityBubbles.JordanInterior.curve_image_Ico_eq_frontier
#print axioms RigidityBubbles.JordanInterior.arclength_map_eq_hausdorffMeasure
#print axioms RigidityBubbles.JordanInterior.hausdorffMeasure_frontier_eq_length

-- Signed logarithmic energy
#print axioms RigidityBubbles.shiftedLogKernel_measurable
#print axioms RigidityBubbles.shiftedLogPairIntegral_eq_prod
#print axioms RigidityBubbles.logKernelPositive
#print axioms RigidityBubbles.logKernelNegative
#print axioms RigidityBubbles.logKernelPositive_measurable
#print axioms RigidityBubbles.logKernelNegative_measurable
#print axioms RigidityBubbles.shiftedLogKernel_add_negative
#print axioms RigidityBubbles.logKernelNegative_integral_le
#print axioms RigidityBubbles.measureLogEnergy_eq_signed
#print axioms RigidityBubbles.logEnergy_lower_bound

-- Intermediate statements in the paper correspondence
#print axioms RigidityBubbles.pohozaev_harmonic_disk_partial_bound
#print axioms RigidityBubbles.BubbleSolution.pohozaev_remainder_partial_decay
#print axioms RigidityBubbles.pohozaevComplexPartial
#print axioms RigidityBubbles.pohozaevStress
#print axioms RigidityBubbles.rigidity_arc_speed_mean
#print axioms RigidityBubbles.rigidity_reciprocal_derivative_interior
#print axioms RigidityBubbles.rigidity_logarithm_exists
#print axioms RigidityBubbles.rigidity_phase_curvature
#print axioms RigidityBubbles.rigidity_phase_jump
#print axioms RigidityBubbles.rigidity_gap_term_eq_convolution
#print axioms RigidityBubbles.rigidity_gap_term_le
#print axioms RigidityBubbles.CWRegular
#print axioms RigidityBubbles.cwBeta_energy
#print axioms RigidityBubbles.cw_weber_formula
#print axioms RigidityBubbles.cw_potential
#print axioms RigidityBubbles.cw_solution_of_jump
#print axioms RigidityBubbles.crowdyWegmannMap_zero
#print axioms RigidityBubbles.branchD_one
#print axioms RigidityBubbles.branchD_hasDerivAt_one
#print axioms RigidityBubbles.branchMaximum_strict
#print axioms RigidityBubbles.branchThreshold_bounds
#print axioms RigidityBubbles.crowdyWegmann_sub_eq_collision_numerator
#print axioms RigidityBubbles.branch_collision_numerator_on_circle
#print axioms RigidityBubbles.branch_pinch_equation_of_circle_collision
#print axioms RigidityBubbles.branch_circle_collision_of_pinch_equation
#print axioms RigidityBubbles.branch_pinch_expression_strictAnti
#print axioms RigidityBubbles.branchThreshold_pinch_equation
#print axioms RigidityBubbles.branchMaximum_attained_interior
#print axioms RigidityBubbles.branchD_trig_mul
#print axioms RigidityBubbles.branchD_stationary_sq
#print axioms RigidityBubbles.branch_test_polynomial_pos
#print axioms RigidityBubbles.branchWeber_test_sq
#print axioms RigidityBubbles.branchWeber_on_interval
#print axioms RigidityBubbles.exterior_hardy_of_boundary_variation
#print axioms RigidityBubbles.exterior_tangent_L1_limit
#print axioms RigidityBubbles.exists_normalized_disk_square_root
#print axioms RigidityBubbles.quadraticQuotient_eq_neg_product_onDisk
#print axioms RigidityBubbles.logCapacityDefect_deriv_pos
#print axioms RigidityBubbles.log_capacity_scalar_bound
#print axioms RigidityBubbles.BubbleSolution.harmonicAt_exterior
#print axioms RigidityBubbles.BubbleSolution.log_remainder_bounded_at_infinity
#print axioms RigidityBubbles.JordanInterior.greenInterior_eq
#print axioms RigidityBubbles.JordanInterior.green_positive_orientation
#print axioms RigidityBubbles.measureLogEnergy_eq_top_of_atom
#print axioms RigidityBubbles.normalisedBranchMap_cwRegular
#print axioms RigidityBubbles.cwBeta_laurent
#print axioms RigidityBubbles.cwExteriorMap
#print axioms RigidityBubbles.CWRegular.angle_deriv
#print axioms RigidityBubbles.CWRegular.normal_approach
#print axioms RigidityBubbles.cw_omitted_filled
#print axioms RigidityBubbles.CWRegular.tangent_deriv
#print axioms RigidityBubbles.exteriorLevel_integral_divergence_eq_flux
#print axioms RigidityBubbles.exterior_integral_divergence_eq_boundary_flux
#print axioms RigidityBubbles.hardyH2Sq_eq_coeffSqSum
#print axioms RigidityBubbles.bergmanA2Sq_eq_weightedCoeffSqSum
#print axioms RigidityBubbles.weightedCoeffSqSum_convolution_le
#print axioms RigidityBubbles.weightedCoeffSqSum_convolution_eq_geometric
#print axioms RigidityBubbles.burbea_product_le
#print axioms RigidityBubbles.burbea_product_eq
#print axioms RigidityBubbles.memHardyH1_deriv_of_boundedVariation
#print axioms RigidityBubbles.exterior_reciprocal_factor
#print axioms RigidityBubbles.deGiorgiPerimeter_ellipse
#print axioms RigidityBubbles.ellipse_perimeter_expansion
#print axioms RigidityBubbles.log_cosh_expansion
#print axioms RigidityBubbles.ellipse_energy_expansion
#print axioms RigidityBubbles.deriv_logCapacityDefect_eq
#print axioms RigidityBubbles.logCapacity_unit_disk
#print axioms RigidityBubbles.deGiorgiPerimeter_unit_disk
#print axioms RigidityBubbles.riemann_mapping
#print axioms RigidityBubbles.exists_disk_bijOn_positive_deriv
#print axioms RigidityBubbles.exists_analytic_exterior_regular_part
#print axioms RigidityBubbles.diskSeries_tail_two
#print axioms RigidityBubbles.exteriorMap_laurent_tail_bound
#print axioms RigidityBubbles.exists_disk_taylor_tail
#print axioms RigidityBubbles.jordan_curve_periodic_two_regions
#print axioms RigidityBubbles.jordan_periodic_component_frontier
#print axioms RigidityBubbles.JordanAreaAdmissible.toFilledRectifiableJordanSet
#print axioms RigidityBubbles.JordanInterior.filled_rectifiable_closure
#print axioms RigidityBubbles.simplyConnected_of_bounded_connected_complement_grid
#print axioms RigidityBubbles.Winding.regular_simple_loop_normal_crosscut
#print axioms RigidityBubbles.Green.curveArea_eq_jordanInterior_area
#print axioms RigidityBubbles.JordanInterior.minkowski_area_identity
#print axioms RigidityBubbles.shiftedLogPairIntegral_comparison
#print axioms RigidityBubbles.logEnergy_eq_of_constant_shiftedPotential
#print axioms RigidityBubbles.measureLogEnergy_restrict_scale
#print axioms RigidityBubbles.supportedProbabilities_isCompact
#print axioms RigidityBubbles.logEnergy_iInter_of_isCompact
#print axioms RigidityBubbles.exteriorMap_logEnergy
#print axioms RigidityBubbles.exteriorMap_gronwall_area
#print axioms RigidityBubbles.rigidity_tangent_disk_gradient_trace
#print axioms RigidityBubbles.rigidity_tangent_disk_gradient_positive
#print axioms RigidityBubbles.BubbleSolution.pohozaev_offset_partial_trace

-- The paper's intermediate steps, Section 2
#print axioms RigidityBubbles.BubbleSolution.pohozaev_offset_stress_limit
#print axioms RigidityBubbles.BubbleSolution.pohozaev_partial_far_field
#print axioms RigidityBubbles.JordanInterior.pohozaev_offset_flux_limit
#print axioms RigidityBubbles.JordanInterior.pohozaev_primitive_sub_pole
#print axioms RigidityBubbles.mul_partial_sq_eq_star_pohozaevField
#print axioms RigidityBubbles.pohozaevField
#print axioms RigidityBubbles.vectorDivergence
#print axioms RigidityBubbles.pohozaev_field_divergence_eq_zero
#print axioms RigidityBubbles.pohozaev_field_divergence
#print axioms RigidityBubbles.BubbleSolution.pohozaev_field_divergence_eq_zero
#print axioms RigidityBubbles.pohozaev_field_normal_flux
#print axioms RigidityBubbles.BubbleSolution.pohozaev_flux
#print axioms RigidityBubbles.BubbleSolution.far_field_derivatives
#print axioms RigidityBubbles.BubbleSolution.two_pi_lt_length
#print axioms RigidityBubbles.JordanInterior.isCircle_of_constant_curvature
#print axioms RigidityBubbles.BubbleSolution.isCircle_of_weber_eq_zero

-- The paper's intermediate steps, Section 3
#print axioms RigidityBubbles.RigidityExteriorTrace.G_zero
#print axioms RigidityBubbles.RigidityLogarithm.lambda_log_speed
#print axioms RigidityBubbles.RigidityLogarithm.second_derivative_curve
#print axioms RigidityBubbles.RigidityLogarithm.second_derivative_tendsto
#print axioms RigidityBubbles.fourierLambda_re_series
#print axioms RigidityBubbles.rigidity_curvature_parametrisation
#print axioms RigidityBubbles.harmonic_removable_singularity
#print axioms RigidityBubbles.fourierLambda
#print axioms RigidityBubbles.fourierLambda_angleMode
#print axioms RigidityBubbles.rigidity_summable_degree
#print axioms RigidityBubbles.RigidityLogarithm
#print axioms RigidityBubbles.rigidity_logarithm_data
#print axioms RigidityBubbles.rigidity_curvature_formula
#print axioms RigidityBubbles.rigidity_jump_conformal
#print axioms RigidityBubbles.rigidity_speed_eq_square
#print axioms RigidityBubbles.rigidity_gap_eq_zero_iff_const
#print axioms RigidityBubbles.rigidity_gap_eq_zero_iff_circle

-- The paper's intermediate steps, Section 4
#print axioms RigidityBubbles.branchD_quadratic_pos
#print axioms RigidityBubbles.crowdyWegmann_circle_collision_at_threshold
#print axioms RigidityBubbles.crowdyWegmann_cwRegular
#print axioms RigidityBubbles.argument_principle
#print axioms RigidityBubbles.no_zeros_of_integral_logDeriv_eq_zero
#print axioms RigidityBubbles.existsUnique_zero_of_integral_logDeriv_eq
#print axioms RigidityBubbles.jordan_curve_bounded_unbounded
#print axioms RigidityBubbles.exterior_univalent_of_boundary
#print axioms RigidityBubbles.closed_exterior_injOn_of_boundary
#print axioms RigidityBubbles.branchThreshold_le
#print axioms RigidityBubbles.branchThreshold_ge
#print axioms RigidityBubbles.crowdyWegmannMap_ne_zero_of_lt_threshold
#print axioms RigidityBubbles.crowdyWegmann_bijOn_unbounded_component
#print axioms RigidityBubbles.crowdyWegmann_injOn_closed_exterior
#print axioms RigidityBubbles.crowdyWegmannExteriorMap
#print axioms RigidityBubbles.crowdyWegmann_area
#print axioms RigidityBubbles.branchArea_pos
#print axioms RigidityBubbles.branchWeber_pos
#print axioms RigidityBubbles.branchD_trig
#print axioms RigidityBubbles.branchD_stationary
#print axioms RigidityBubbles.branchWeber_continuousAt
#print axioms RigidityBubbles.branchWeber_eq_sq
#print axioms RigidityBubbles.branchWeberSq_analyticAt
#print axioms RigidityBubbles.branchWeberSq_hasDerivAt

-- The paper's intermediate steps, Section 5
#print axioms RigidityBubbles.bubbleFunctional_unit_disk
#print axioms RigidityBubbles.logCapacityCubic_pos

-- Additional declarations cited by the blueprint
#print axioms RigidityBubbles.crowdyWegmann_circle_inj_of_lt_threshold
#print axioms RigidityBubbles.rigidity_boundary_parseval
#print axioms RigidityBubbles.rigidity_filled_area

-- Proposition 2.1, sharpness, branch expansion, uniqueness and the Euler derivation
#print axioms RigidityBubbles.BubbleSolution.normal_flux
#print axioms RigidityBubbles.BubbleSolution.normal_flux_sq_integrable
#print axioms RigidityBubbles.BubbleSolution.total_curvature
#print axioms RigidityBubbles.BubbleSolution.integrated_jump
#print axioms RigidityBubbles.BubbleSolution.pressure_formula
#print axioms RigidityBubbles.BubbleSolution.second_flux
#print axioms RigidityBubbles.BubbleSolution.flux_cauchy_schwarz
#print axioms RigidityBubbles.preliminary_gap_factorisation
#print axioms RigidityBubbles.branchSlope
#print axioms RigidityBubbles.branchWeber_expansion
#print axioms RigidityBubbles.branchWeber_two_expansion
#print axioms RigidityBubbles.branchSlope_pos
#print axioms RigidityBubbles.branchSlope_neg
#print axioms RigidityBubbles.branchWeber_initially_increases
#print axioms RigidityBubbles.branchWeber_initially_decreases
#print axioms RigidityBubbles.branchThreshold_two
#print axioms RigidityBubbles.noncircular_solutions_near_three
#print axioms RigidityBubbles.noncircular_solution_weber_near_three
#print axioms RigidityBubbles.noncircular_weber_isGLB
#print axioms RigidityBubbles.exteriorMap_unique
#print axioms RigidityBubbles.planarGradient
#print axioms RigidityBubbles.planarCurl
#print axioms RigidityBubbles.skewGradient
#print axioms RigidityBubbles.StationaryBubbleFlow
#print axioms RigidityBubbles.HollowVortexSolution
#print axioms RigidityBubbles.StationaryBubbleFlow.conj_velocity_hasDerivAt
#print axioms RigidityBubbles.StationaryBubbleFlow.pullback_velocity
#print axioms RigidityBubbles.StationaryBubbleFlow.exists_stream_function
#print axioms RigidityBubbles.StationaryBubbleFlow.bernoulli
#print axioms RigidityBubbles.StationaryBubbleFlow.jump_law
#print axioms RigidityBubbles.StationaryBubbleFlow.toHollowVortex
#print axioms RigidityBubbles.JordanInterior.scale
#print axioms RigidityBubbles.HollowVortexSolution.nondimensionalise
#print axioms RigidityBubbles.StationaryBubbleFlow.toBubbleSolution

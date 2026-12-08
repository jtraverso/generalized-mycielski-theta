module

public import all OptimalRank
public import all AngleIteration
public import all AngleMap
public import all ScalarOrder
public import all TransformRates
public import all LayerRecurrence
public import all AngleOptimal
public import all AngleSaturation
public import all AngleAdvance
public import all RealThree
public import all ScalarDomain
public import all ExponentialTransform
public import all WeakDualKernel
public import all WeakTransform
public import all WeakLift
public import all WeakDualWeight
public import all ExponentialRate
public import all WeakCompression
public import all AngleAsymptotic
public import all ExponentialLower
public import all WeakParameter
public import all WeakDualSeparation
public import all ExponentialGeometry
public import all ExponentialWitness
public import all Angle
public import all SevenAngle
public import all Anchor
public import all ScalarBlocks
public import all SDPOptimum
public import all ConeBlocks
public import all InputThree
public import all StrictGrowth
public import all Universal
public import all EdgeBound
public import all Duality
public import all ThetaThree
public import all Optimality
public import all Attainment
public import all KernelCompression
public import LovaszTheta.Duality
public import all SpectralPair
public import all Coordinates
public import all Compression
public import all Lift
public import all Coloring
public import all ThreeLayers
public import all GeneralUnique

@[expose] public section

#print axioms MycielskiTheta.weight_sum_eq_one
#print axioms MycielskiTheta.compress_strict
#print axioms MycielskiTheta.compress_weak
#print axioms MycielskiTheta.compress_apex

#print axioms MycielskiTheta.BWitness.lift
#print axioms MycielskiTheta.BRel.generalizedGraph
#print axioms GeneralizedMycielski.ThreeLayers.radical_iff_sextic
#print axioms GeneralizedMycielski.ThreeLayers.sextic_strictMono
#print axioms GeneralizedMycielski.ThreeLayers.unique_admissible_root
#print axioms GeneralizedMycielski.ThreeLayers.three_layer_scalar_certificate

#print axioms MycielskiTheta.exists_monotone_cone_factor
#print axioms MycielskiTheta.SignedAmplitudes.unit_lift
#print axioms MycielskiTheta.SignedAmplitudes.strict_edge_lift
#print axioms MycielskiTheta.SignedAmplitudes.weak_edge_lift

#print axioms GeneralizedMycielski.ThreeLayerPolynomial.radical_iff_polynomial
#print axioms GeneralizedMycielski.ThreeLayerPolynomial.exists_admissible_root

#print axioms GeneralizedMycielski.ThreeLayerPolynomial.admissible_root_unique
#print axioms GeneralizedMycielski.ThreeLayerPolynomial.existsUnique_admissible_sextic

#print axioms LovaszTheta.exists_dual_certificate
#print axioms LovaszTheta.exists_theta_maximizer
#print axioms MycielskiTheta.three_layer_coordinates

#print axioms MycielskiTheta.SaturatedThree.bounds_feasible

#print axioms MycielskiTheta.threeLayerSaturated

#print axioms MycielskiTheta.GraphPair.feasibleThree

#print axioms MycielskiTheta.exists_theta_kernel

#print axioms MycielskiTheta.theta_strict_vectors

#print axioms MycielskiTheta.theta_le_of_strict_vectors

#print axioms MycielskiTheta.two_le_theta_compl_of_edge

#print axioms MycielskiTheta.theta_three_eq_of_root

#print axioms MycielskiTheta.theta_three_increment

#print axioms MycielskiTheta.ConeBlocks.toConeColor

#print axioms MycielskiTheta.ConeBlocks.target_lt_base

#print axioms MycielskiTheta.cone_theta_mono

#print axioms MycielskiTheta.cone_theta_congr

#print axioms MycielskiTheta.exists_monotone_theta_transform

#print axioms MycielskiTheta.theta_compl_lt_cone

#print axioms MycielskiTheta.theta_three_at_three

#print axioms MycielskiTheta.theta_three_K3

#print axioms MycielskiTheta.cone_sdp_optimum

#print axioms MycielskiTheta.theta_three_at_two

#print axioms MycielskiTheta.theta_three_K2

#print axioms MycielskiTheta.scalarPath_iff_blocks

#print axioms MycielskiTheta.cone_scalar_optimum

#print axioms MycielskiTheta.ConeBlocks.reduce_second

#print axioms MycielskiTheta.theta_at_two_all_heights

#print axioms MycielskiTheta.clamp_circle_link

#print axioms MycielskiTheta.weakSlope_greatest

#print axioms MycielskiTheta.WeakGraphPair.toScalar

#print axioms MycielskiTheta.theta_at_two_increment_asymptotic

#print axioms MycielskiTheta.ScalarConePath.liftWeak

#print axioms MycielskiTheta.theta_exponential_rate

#print axioms MycielskiTheta.exists_weak_kernel

#print axioms MycielskiTheta.weak_cone_scalar_optimum

#print axioms MycielskiTheta.theta_eq_coneTransform

#print axioms MycielskiTheta.vectorChromatic_eq_coneTransform

#print axioms MycielskiTheta.vectorChromatic_isLeast

#print axioms MycielskiTheta.real_scalar_optimum

#print axioms MycielskiTheta.coneTransform_exponential_rate

#print axioms MycielskiTheta.coneTransform_three_of_root

#print axioms MycielskiTheta.coneTransform_strict

#print axioms MycielskiTheta.exists_saturated_path

#print axioms MycielskiTheta.exists_optimal_signed

#print axioms MycielskiTheta.SaturatedPath.recurrence

#print axioms MycielskiTheta.SaturatedPath.first_recurrence

#print axioms MycielskiTheta.vectorChromatic_isLeast_vectors

#print axioms MycielskiTheta.coneTransform_at_two

#print axioms MycielskiTheta.coneTransform_at_two_asymptotic

#print axioms MycielskiTheta.exists_optimal_saturated

#print axioms MycielskiTheta.exists_optimal_recurrence

#print axioms MycielskiTheta.furthestAmplitude_greatest

#print axioms MycielskiTheta.coneTransform_monotoneOn

#print axioms MycielskiTheta.optimal_color_add_coordinate

#print axioms MycielskiTheta.SignedAmplitudes.rank_one_blocks

#print axioms MycielskiTheta.scalar_path_iff_greedy

#print axioms MycielskiTheta.weak_optimal_add_coordinate

#print axioms MycielskiTheta.exists_rank_one_optimum

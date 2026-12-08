module

public import OptimalRank
import all OptimalRank
public import AngleIteration
import all AngleIteration
public import AngleMap
import all AngleMap
public import ScalarOrder
import all ScalarOrder
public import TransformRates
import all TransformRates
public import LayerRecurrence
import all LayerRecurrence
public import AngleOptimal
import all AngleOptimal
public import AngleSaturation
import all AngleSaturation
public import AngleAdvance
import all AngleAdvance
public import RealThree
import all RealThree
public import ScalarDomain
import all ScalarDomain
public import ExponentialTransform
import all ExponentialTransform
public import WeakDualKernel
import all WeakDualKernel
public import WeakTransform
import all WeakTransform
public import WeakLift
import all WeakLift
public import WeakDualWeight
import all WeakDualWeight
public import ExponentialRate
import all ExponentialRate
public import WeakCompression
import all WeakCompression
public import AngleAsymptotic
import all AngleAsymptotic
public import ExponentialLower
import all ExponentialLower
public import WeakParameter
import all WeakParameter
public import WeakDualSeparation
import all WeakDualSeparation
public import ExponentialGeometry
import all ExponentialGeometry
public import ExponentialWitness
import all ExponentialWitness
public import Angle
import all Angle
public import SevenAngle
import all SevenAngle
public import Anchor
import all Anchor
public import ScalarBlocks
import all ScalarBlocks
public import SDPOptimum
import all SDPOptimum
public import ConeBlocks
import all ConeBlocks
public import InputThree
import all InputThree
public import StrictGrowth
import all StrictGrowth
public import Universal
import all Universal
public import EdgeBound
import all EdgeBound
public import Duality
import all Duality
public import ThetaThree
import all ThetaThree
public import Optimality
import all Optimality
public import Attainment
import all Attainment
public import KernelCompression
import all KernelCompression
public import ThetaSDP.StrongDuality
public import ThetaSDP.Bounds
public import SpectralPair
import all SpectralPair
public import Coordinates
import all Coordinates
public import Compression
import all Compression
public import Lift
import all Lift
public import Coloring
import all Coloring
public import ThreeLayers
import all ThreeLayers
public import GeneralUnique
import all GeneralUnique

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

#print axioms ThetaSDP.exists_dual_certificate
#print axioms ThetaSDP.exists_theta_maximizer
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

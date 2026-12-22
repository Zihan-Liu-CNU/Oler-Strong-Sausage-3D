module

import Packing

/-! Print types and dependencies of the main intermediate results. -/
#check Liu.A.uniform_oler
#check Liu.Checks.local_coverage
#check Liu.Checks.all_radii_enclosed
#check Liu.B.global_12_7
#check Liu.B.strong_sausage_of_local_data
#print axioms Liu.A.uniform_oler
#print axioms Liu.A.angle_ratio
#print axioms Liu.Checks.I.atan_sound
#print axioms Liu.Checks.I.acos_sound
#print axioms Liu.Checks.I.cosine_sound
#print axioms Liu.Checks.local_table
#print axioms Liu.B.b_bounds
#print axioms Liu.B.threshold_unique
#print axioms Liu.B.Cert.checked
#print axioms Liu.B.global_12_7
#print axioms Liu.B.strong_sausage_of_local_data

#check Liu.Link.scalar
#check Liu.Link.marked
#check Liu.Link.common_weight
#check Liu.Link.linear_max
#check Liu.Link.parallel_lower
#check Liu.Link.all_positive
#check Liu.Link.from_prior
#print Liu.Link.NewEstimates
#print axioms Liu.Link.scalar
#print axioms Liu.Link.local_signs
#print axioms Liu.Link.marked
#print axioms Liu.Link.common_weight
#print axioms Liu.Link.deep_ball
#print axioms Liu.Link.linear_max
#print axioms Liu.Link.parallel_lower
#print axioms Liu.Link.all_positive
#print axioms Liu.Link.from_prior

#check Liu.Fold.linear
#print Liu.Fold.Family
#print Liu.Fold.Scheme
#print Liu.Fold.Fine
#print Liu.Fold.Boundary
#print Liu.Fold.Diagram
#print Liu.Link.LocalFlux
#check Liu.Link.sausage
#check Liu.Link.threshold_by_card
#check Liu.Link.three_radii
#check Liu.Link.BM.compact_sum
#check Liu.Link.Cells.two_layers
#print axioms Liu.Fold.reflect_count
#print axioms Liu.Fold.Diagram.shadow
#print axioms Liu.Fold.hats
#print axioms Liu.Fold.hat_diff
#print axioms Liu.Fold.Boundary.reserve
#print axioms Liu.Fold.Mark.cancel
#print axioms Liu.Fold.Ledger.balance
#print axioms Liu.Fold.Fine.cancellation
#print axioms Liu.Fold.Scheme.identity
#print axioms Liu.Fold.linear
#print axioms Liu.Link.steiner
#print axioms Liu.Link.Tube.segment_bound
#print axioms Liu.Link.up_to_three
#print axioms Liu.Link.three_radii
#print axioms Liu.Link.BM.compact_sum
#print axioms Liu.Link.brunn
#print axioms Liu.Link.admissible_bound
#print axioms Liu.Link.diameter_bound
#print axioms Liu.Link.Cells.volume_cell
#print axioms Liu.Link.Cells.surface_bound
#print axioms Liu.Link.Cells.Shell.bound
#print axioms Liu.Link.Cells.two_layers
#print axioms Liu.Link.exterior_sum
#print axioms Liu.Link.Sector.distribution
#print axioms Liu.Link.Sector.confined
#print axioms Liu.Link.Sector.deep_score
#print axioms Liu.Link.proper_core
#print axioms Liu.Link.built
#print axioms Liu.Link.threshold_by_card
#print axioms Liu.Link.sausage

#check Liu.Fold.Reflected.simultaneous
#check Liu.Link.Flux.ratio
#check Liu.Link.Flux.short_edge
#check Liu.Link.Flux.retained_volume
#check Liu.Link.Depth.depth_ball
#check Liu.Link.Flux.gained_volume
#print axioms Liu.Fold.Reflected.simultaneous
#print axioms Liu.Fold.Boundary.relocated
#print axioms Liu.Link.Sector.interior_score
#print axioms Liu.Link.Flux.positive
#print axioms Liu.Link.Flux.unit_bounds
#print axioms Liu.Link.Flux.slope
#print axioms Liu.Link.Flux.end_negative
#print axioms Liu.Link.Flux.ratio
#print axioms Liu.Link.Flux.short_edge
#print axioms Liu.Link.Flux.retained_volume
#print axioms Liu.Link.Depth.depth_ball
#print axioms Liu.Link.Flux.gained_volume

#check Liu.Link.Flux.exposed_integral
#check Liu.Link.Flux.depth_integral
#check Liu.Link.Flux.exterior_eq
#check Liu.Link.Loss.debit_bound
#check Liu.Link.Loss.charge_le
#print Liu.Link.Flux.Q
#print Liu.Link.Sector.angularScore
#print Liu.Link.Loss.charge
#check Liu.Link.Flux.formula_7_3
#check Liu.Link.Flux.formula_7_2
#check Liu.Link.Flux.formula_at_threshold
#print Liu.Link.Flux.AngularPayment
#print Liu.Link.AngularFlux
#check Liu.Link.sausage_of_angular
#print axioms Liu.Link.Flux.exposed_integral
#print axioms Liu.Link.Flux.depth_integral
#print axioms Liu.Link.Flux.exterior_eq
#print axioms Liu.Link.Flux.sky_eq
#print axioms Liu.Link.Sector.one_give
#print axioms Liu.Link.Sector.split_score
#print axioms Liu.Link.Loss.debit_bound
#print axioms Liu.Link.Loss.charge_le
#print axioms Liu.Link.Flux.formula_7_3
#print axioms Liu.Link.Flux.formula_7_2
#print axioms Liu.Link.Flux.formula_at_threshold
#print axioms Liu.Link.AngularFlux.localFlux
#print axioms Liu.Link.sausage_of_angular

/-  Upstream lemmas used directly and new geometric results. -/
#check Oler.lemma61
#print axioms Oler.lemma61
#check Kepler.Geom.volume_ball_affGt
#print axioms Kepler.Geom.volume_ball_affGt
#check Oler.Power.marked_agree
#print axioms Oler.Power.marked_agree
#print Liu.Fold.Flat.Construction
#print Liu.Fold.Flat.LocalWindows
#print Liu.Link.Flux.BoundaryFlux
#print Liu.Link.Caps.Variation
#print Liu.Link.Caps.Exterior
#print Liu.Link.Flux.Components
#print Liu.Link.Flux.Enlargements
#print Liu.Link.Graph.Lenses
#check Liu.Fold.Flat.uniform
#print axioms Liu.Fold.Flat.uniform
#check Liu.Fold.Flat.lemma41
#print axioms Liu.Fold.Flat.lemma41
#check Liu.Fold.Flat.Charts.exceptional
#print axioms Liu.Fold.Flat.Charts.exceptional
#check Liu.Fold.Flat.Charts.convex_graph
#print axioms Liu.Fold.Flat.Charts.convex_graph
#check Liu.Fold.Flat.Charts.compare
#print axioms Liu.Fold.Flat.Charts.compare
#check Liu.Fold.Flat.Charts.gap_le
#print axioms Liu.Fold.Flat.Charts.gap_le
#check Liu.Fold.Flat.total_gap
#print axioms Liu.Fold.Flat.total_gap
#check Liu.Fold.Flat.family
#print axioms Liu.Fold.Flat.family
#check Liu.Fold.Flat.linear
#print axioms Liu.Fold.Flat.linear
#check Liu.Fold.Raw.transport
#print axioms Liu.Fold.Raw.transport
#check Liu.Fold.Raw.variation
#print axioms Liu.Fold.Raw.variation
#check Liu.Fold.Raw.support
#print axioms Liu.Fold.Raw.support
#check Liu.Fold.Raw.hat_bound
#print axioms Liu.Fold.Raw.hat_bound
#check Liu.Link.Flux.Polar.lune_lower
#print axioms Liu.Link.Flux.Polar.lune_lower
#check Liu.Link.Flux.Polar.lune_area
#print axioms Liu.Link.Flux.Polar.lune_area
#check Liu.Link.Flux.Polar.polar_three
#print axioms Liu.Link.Flux.Polar.polar_three
#check Liu.Link.Flux.Polar.two_components
#print axioms Liu.Link.Flux.Polar.two_components
#check Liu.Link.Caps.lemma81_sum
#print axioms Liu.Link.Caps.lemma81_sum
#check Liu.Link.Caps.sine_comparison
#print axioms Liu.Link.Caps.sine_comparison
#check Liu.Link.Caps.lemma101
#print axioms Liu.Link.Caps.lemma101
#check Liu.Link.Flux.circle_null
#print axioms Liu.Link.Flux.circle_null
#check Liu.Link.Flux.complement_area
#print axioms Liu.Link.Flux.complement_area
#check Liu.Link.Flux.sublevel_sky
#print axioms Liu.Link.Flux.sublevel_sky
#check Liu.Link.Flux.polar_payment
#print axioms Liu.Link.Flux.polar_payment
#check Liu.Link.Flux.level_split
#print axioms Liu.Link.Flux.level_split
#check Liu.Link.Flux.formula_8_5
#print axioms Liu.Link.Flux.formula_8_5
#check Liu.Link.Flux.component_bound
#print axioms Liu.Link.Flux.component_bound
#check Liu.Link.Flux.exterior_bounds
#print axioms Liu.Link.Flux.exterior_bounds
#check Liu.Link.Flux.single_identity
#print axioms Liu.Link.Flux.single_identity
#check Liu.Link.Flux.single_gain
#print axioms Liu.Link.Flux.single_gain
#check Liu.Link.Flux.cap_measure
#print axioms Liu.Link.Flux.cap_measure
#check Liu.Link.Flux.Components.estimate
#print axioms Liu.Link.Flux.Components.estimate
#check Liu.Link.Flux.full_payment
#print axioms Liu.Link.Flux.full_payment
#check Liu.Link.Flux.simple_payment
#print axioms Liu.Link.Flux.simple_payment
#check Liu.Link.Flux.enlarged_payment
#print axioms Liu.Link.Flux.enlarged_payment
#check Liu.Link.Flux.spherical_divergence
#print axioms Liu.Link.Flux.spherical_divergence
#check Liu.Link.Flux.interface
#print axioms Liu.Link.Flux.interface
#check Liu.Link.Flux.divH
#print axioms Liu.Link.Flux.divH
#check Liu.Link.Flux.divF
#print axioms Liu.Link.Flux.divF
#check Liu.Link.Flux.arc_cost
#print axioms Liu.Link.Flux.arc_cost
#check Liu.Link.Flux.divF_positive_ae
#print axioms Liu.Link.Flux.divF_positive_ae
#check Liu.Link.Graph.length_sum
#print axioms Liu.Link.Graph.length_sum
#check Liu.Link.Graph.scalar
#print axioms Liu.Link.Graph.scalar
#check Liu.Link.Graph.separation
#print axioms Liu.Link.Graph.separation
#check Liu.Link.Graph.two_bound
#print axioms Liu.Link.Graph.two_bound
#check Liu.Link.Graph.degree
#print axioms Liu.Link.Graph.degree
#check Liu.Link.Graph.disjoint_arcs
#print axioms Liu.Link.Graph.disjoint_arcs
#check Liu.Link.Graph.no_three_far
#print axioms Liu.Link.Graph.no_three_far
#check Liu.Link.Graph.total_weight
#print axioms Liu.Link.Graph.total_weight
#check Liu.Link.Graph.area_9_1
#print axioms Liu.Link.Graph.area_9_1
#check Liu.Fold.Relocation.marginal
#print axioms Liu.Fold.Relocation.marginal
#check Liu.Fold.Relocation.dominated
#print axioms Liu.Fold.Relocation.dominated
#check Liu.Fold.Relocation.support
#print axioms Liu.Fold.Relocation.support
#check Liu.Fold.Relocation.atom_mass
#print axioms Liu.Fold.Relocation.atom_mass
#check Liu.Fold.Reflected.relocated_all
#print axioms Liu.Fold.Reflected.relocated_all

#check Liu.Link.LensArea.scale_disk
#print axioms Liu.Link.LensArea.scale_disk

#check Liu.Link.LensArea.slice_integral
#print axioms Liu.Link.LensArea.slice_integral

#check Liu.Link.LensArea.sector_area
#print axioms Liu.Link.LensArea.sector_area

#check Liu.Link.LensArea.triangle_area
#print axioms Liu.Link.LensArea.triangle_area

#check Liu.Link.LensArea.make_frame
#print axioms Liu.Link.LensArea.make_frame

#check Liu.Link.LensArea.Frame.parseval
#print axioms Liu.Link.LensArea.Frame.parseval

#check Liu.Link.LensArea.Frame.half_area
#print axioms Liu.Link.LensArea.Frame.half_area

#check Liu.Link.LensArea.lens
#print axioms Liu.Link.LensArea.lens

#check Liu.Link.LensArea.cutoff_lt
#print axioms Liu.Link.LensArea.cutoff_lt

#check Liu.Link.LensArea.left_endpoint
#print axioms Liu.Link.LensArea.left_endpoint

#check Liu.Link.LensArea.right_endpoint
#print axioms Liu.Link.LensArea.right_endpoint

#check Liu.Link.LensArea.model_deriv
#print axioms Liu.Link.LensArea.model_deriv

#check Liu.Link.LensArea.slope_mono
#print axioms Liu.Link.LensArea.slope_mono

#check Liu.Link.LensArea.chord
#print axioms Liu.Link.LensArea.chord

#check Liu.Link.LensArea.secant
#print axioms Liu.Link.LensArea.secant

#check Liu.Link.LensArea.scalar_bound
#print axioms Liu.Link.LensArea.scalar_bound

#check Liu.Link.Graph.lenses
#print axioms Liu.Link.Graph.lenses

#check Liu.Link.Graph.area_from_edges
#print axioms Liu.Link.Graph.area_from_edges

#check Liu.Link.Graph.small_edges
#print axioms Liu.Link.Graph.small_edges

#check Liu.Link.Graph.area_complete_graph
#print axioms Liu.Link.Graph.area_complete_graph

#check Liu.Link.Flux.disk_open_cover
#print axioms Liu.Link.Flux.disk_open_cover

#check Liu.Link.Flux.finite_net
#print axioms Liu.Link.Flux.finite_net

#check Liu.Link.Flux.closest_approach
#print axioms Liu.Link.Flux.closest_approach

#check Liu.Link.Flux.deep_net
#print axioms Liu.Link.Flux.deep_net

#check Liu.Link.Flux.disk_preconnected
#print axioms Liu.Link.Flux.disk_preconnected

#check Liu.Link.Flux.pieces_cover
#print axioms Liu.Link.Flux.pieces_cover

#check Liu.Link.Flux.pieces_base
#print axioms Liu.Link.Flux.pieces_base

#check Liu.Link.Flux.radius_lt_quarter
#print axioms Liu.Link.Flux.radius_lt_quarter

#check Liu.Link.Flux.Singletons.count
#print axioms Liu.Link.Flux.Singletons.count

#check Liu.Link.Flux.DirectAnalysis.components
#print axioms Liu.Link.Flux.DirectAnalysis.components

#check Liu.Link.Flux.short_arc
#print axioms Liu.Link.Flux.short_arc

#check Liu.Link.Flux.bridge_data
#print axioms Liu.Link.Flux.bridge_data

#check Liu.Link.Flux.same_quarter
#print axioms Liu.Link.Flux.same_quarter

#check Liu.Link.Flux.joined_bridged
#print axioms Liu.Link.Flux.joined_bridged

#check Liu.Link.Flux.Bridged.at_most_two
#print axioms Liu.Link.Flux.Bridged.at_most_two

#check Liu.Link.Flux.augmented_net
#print axioms Liu.Link.Flux.augmented_net

#check Liu.Link.Flux.direct_zero
#print axioms Liu.Link.Flux.direct_zero

#check Liu.Link.Flux.direct_deep
#print axioms Liu.Link.Flux.direct_deep

#check Liu.Link.Flux.pair_angle
#print axioms Liu.Link.Flux.pair_angle

#check Liu.Link.Flux.Bridged.polar_bound
#print axioms Liu.Link.Flux.Bridged.polar_bound

#check Liu.Link.Flux.MultiInputs.pay
#print axioms Liu.Link.Flux.MultiInputs.pay

#check Liu.Link.ArcTube.end_area
#print axioms Liu.Link.ArcTube.end_area

#check Liu.Link.ArcTube.band_area
#print axioms Liu.Link.ArcTube.band_area

#check Liu.Link.ArcTube.Axis.projection
#print axioms Liu.Link.ArcTube.Axis.projection

#check Liu.Link.ArcTube.Axis.sample
#print axioms Liu.Link.ArcTube.Axis.sample

#check Liu.Link.ArcTube.combined
#print axioms Liu.Link.ArcTube.combined

#check Liu.Link.ArcTube.extension
#print axioms Liu.Link.ArcTube.extension

#check Liu.Link.ArcTube.short_bound
#print axioms Liu.Link.ArcTube.short_bound

#check Liu.Link.ArcTube.wide
#print axioms Liu.Link.ArcTube.wide

#check Liu.Link.ArcTube.sample_all
#print axioms Liu.Link.ArcTube.sample_all

#check Liu.Link.ArcTube.pair_areas
#print axioms Liu.Link.ArcTube.pair_areas

#check Liu.Link.Two.coeff
#print axioms Liu.Link.Two.coeff

#check Liu.Link.Two.pair_scalar
#print axioms Liu.Link.Two.pair_scalar

#check Liu.Link.Two.sum_area
#print axioms Liu.Link.Two.sum_area

#check Liu.Link.Two.sum_weight
#print axioms Liu.Link.Two.sum_weight

#check Liu.Link.Two.sum_cost
#print axioms Liu.Link.Two.sum_cost

#check Liu.Link.Two.block_size
#print axioms Liu.Link.Two.block_size

#check Liu.Link.Two.block_area
#print axioms Liu.Link.Two.block_area

#check Liu.Link.Two.pair_cost
#print axioms Liu.Link.Two.pair_cost

#check Liu.Link.Two.paid
#print axioms Liu.Link.Two.paid

#check Liu.Link.Layers.moments
#print axioms Liu.Link.Layers.moments

#check Liu.Link.Layers.kernel_integrable
#print axioms Liu.Link.Layers.kernel_integrable

#check Liu.Link.Layers.layer_cake
#print axioms Liu.Link.Layers.layer_cake

#check Liu.Link.Layers.below_eq
#print axioms Liu.Link.Layers.below_eq

#check Liu.Link.Layers.exact_score
#print axioms Liu.Link.Layers.exact_score

#check Liu.Link.Layers.formula_10_3
#print axioms Liu.Link.Layers.formula_10_3

#check Liu.Link.Layers.compare
#print axioms Liu.Link.Layers.compare

#check Liu.Link.Layers.collection
#print axioms Liu.Link.Layers.collection

#check Liu.Link.Layers.formula_10_4
#print axioms Liu.Link.Layers.formula_10_4

#check Liu.Link.Layers.two_flux
#print axioms Liu.Link.Layers.two_flux

#check Liu.Link.Layers.one_flux
#print axioms Liu.Link.Layers.one_flux

#check Liu.Link.Layers.residual_scale
#print axioms Liu.Link.Layers.residual_scale

#check Liu.Link.Layers.circle_scale
#print axioms Liu.Link.Layers.circle_scale

#check Liu.Link.Layers.debit_scale
#print axioms Liu.Link.Layers.debit_scale

#check Liu.Link.Layers.endpoint_min
#print axioms Liu.Link.Layers.endpoint_min

#check Liu.Link.Layers.formula_10_5
#print axioms Liu.Link.Layers.formula_10_5

#check Liu.Link.Layers.formula_11_5
#print axioms Liu.Link.Layers.formula_11_5

#check Liu.Link.Layers.advance
#print axioms Liu.Link.Layers.advance

#check Liu.Link.Layers.growth
#print axioms Liu.Link.Layers.growth

#check Liu.Link.Layers.eroded
#print axioms Liu.Link.Layers.eroded

#check Liu.Link.Layers.grow_bounds
#print axioms Liu.Link.Layers.grow_bounds

#check Liu.Link.Layers.circle_sum
#print axioms Liu.Link.Layers.circle_sum

#check Liu.Link.Layers.grow_sum
#print axioms Liu.Link.Layers.grow_sum

#check Liu.Link.Layers.groups
#print axioms Liu.Link.Layers.groups

#check Liu.Link.Layers.formula_10_6
#print axioms Liu.Link.Layers.formula_10_6

#check Liu.Link.Layers.formula_11_3
#print axioms Liu.Link.Layers.formula_11_3

#check Liu.Link.Layers.gain_eq
#print axioms Liu.Link.Layers.gain_eq

#check Liu.Link.Layers.ordinary
#print axioms Liu.Link.Layers.ordinary

#check Liu.Link.Layers.split_test
#print axioms Liu.Link.Layers.split_test

#check Liu.Link.Layers.Certificate.area
#print axioms Liu.Link.Layers.Certificate.area

#check Liu.Link.Layers.block_bound
#print axioms Liu.Link.Layers.block_bound

#check Liu.Link.Layers.LightTest.multi
#print axioms Liu.Link.Layers.LightTest.multi

#check Liu.Link.Layers.HeavyTest.pay
#print axioms Liu.Link.Layers.HeavyTest.pay

#check Liu.Link.Layers.debit_closed
#print axioms Liu.Link.Layers.debit_closed

#check Liu.Link.Layers.correction_closed
#print axioms Liu.Link.Layers.correction_closed

#check Liu.Link.heavy_card
#print axioms Liu.Link.heavy_card

#check Liu.Link.CaseInputs.angular
#print axioms Liu.Link.CaseInputs.angular

#check Liu.Link.sausage_of_cases
#print axioms Liu.Link.sausage_of_cases

#check Liu.Link.SiteCriterion.cases
#print axioms Liu.Link.SiteCriterion.cases

#check Liu.Link.SiteCriterion.angular
#print axioms Liu.Link.SiteCriterion.angular

#check Liu.Link.sausage_of_sites
#print axioms Liu.Link.sausage_of_sites
#print Liu.Link.SiteCriterion
#print Liu.Link.Layers.LightTest
#print Liu.Link.Layers.HeavyTest
#print Liu.Link.Flux.DirectInputs
#print Liu.Link.Layers.ConnectedTest
#print Liu.Link.Layers.TwoTest
#print Liu.Link.Layers.SplitTest
#print Liu.Link.Layers.Ordinary
#print Liu.Link.Layers.Certificate
#print Liu.Link.Layers.Comparison
#print Liu.Link.Layers.IsoData
#print Liu.Link.Layers.SmallData

#check Liu.Link.Flux.boost_ball
#print axioms Liu.Link.Flux.boost_ball

#check Liu.Link.Flux.depth_le_boost
#print axioms Liu.Link.Flux.depth_le_boost

#check Liu.Link.Flux.boosted_volume
#print axioms Liu.Link.Flux.boosted_volume

#check Liu.Link.Flux.boosted_integral
#print axioms Liu.Link.Flux.boosted_integral

#check Liu.Link.Layers.ball_of_projection
#print axioms Liu.Link.Layers.ball_of_projection

#check Liu.Link.Layers.full_gain
#print axioms Liu.Link.Layers.full_gain

#check Liu.Link.Layers.gain_alternative
#print axioms Liu.Link.Layers.gain_alternative

#check Liu.Link.Layers.boosted_heavy
#print axioms Liu.Link.Layers.boosted_heavy
#print Liu.Link.Flux.boost
#print Liu.Link.Sector.bonus


#check Liu.Fold.Chamber.Piece.positive_charge
#print axioms Liu.Fold.Chamber.Piece.positive_charge

#check Liu.Fold.Chamber.Piece.radius
#print axioms Liu.Fold.Chamber.Piece.radius

#check Liu.Fold.Chamber.Piece.raw_sum
#print axioms Liu.Fold.Chamber.Piece.raw_sum

#check Liu.Fold.Chamber.Piece.total
#print axioms Liu.Fold.Chamber.Piece.total

#check Liu.Fold.Chamber.Piece.mass_nonnegative
#print axioms Liu.Fold.Chamber.Piece.mass_nonnegative

#check Liu.Fold.Chamber.Piece.term_eval
#print axioms Liu.Fold.Chamber.Piece.term_eval

#check Liu.Fold.Chamber.Piece.term_zero
#print axioms Liu.Fold.Chamber.Piece.term_zero

#check Liu.Fold.Chamber.Piece.change
#print axioms Liu.Fold.Chamber.Piece.change

#check Liu.Fold.Chamber.System.moved_le
#print axioms Liu.Fold.Chamber.System.moved_le

#check Liu.Fold.Chamber.System.decompose
#print axioms Liu.Fold.Chamber.System.decompose

#check Liu.Fold.Chamber.System.keeps_contact
#print axioms Liu.Fold.Chamber.System.keeps_contact

#check Liu.Fold.Chamber.System.balance
#print axioms Liu.Fold.Chamber.System.balance

#check Liu.Fold.Chamber.System.simultaneous
#print axioms Liu.Fold.Chamber.System.simultaneous

#check Liu.Fold.Chamber.Model.no_critical
#print axioms Liu.Fold.Chamber.Model.no_critical

#check Liu.Fold.Chamber.Model.center
#print axioms Liu.Fold.Chamber.Model.center

#check Liu.Fold.Chamber.Model.alpha_eq
#print axioms Liu.Fold.Chamber.Model.alpha_eq

#check Liu.Fold.Chamber.Model.off_vertices
#print axioms Liu.Fold.Chamber.Model.off_vertices

#check Liu.Fold.Chamber.Model.mass_eq
#print axioms Liu.Fold.Chamber.Model.mass_eq

#check Liu.Fold.Chamber.Model.mass_nn
#print axioms Liu.Fold.Chamber.Model.mass_nn

#check Liu.Link.HullGraph.at_most_two
#print axioms Liu.Link.HullGraph.at_most_two

#check Liu.Link.HullGraph.Frame.maximal
#print axioms Liu.Link.HullGraph.Frame.maximal

#check Liu.Link.HullGraph.Frame.two_faces
#print axioms Liu.Link.HullGraph.Frame.two_faces

#check Liu.Link.HullGraph.Frame.mid_degree
#print axioms Liu.Link.HullGraph.Frame.mid_degree

#check Liu.Link.HullGraph.Frame.refined_count
#print axioms Liu.Link.HullGraph.Frame.refined_count

#check Liu.Link.HullGraph.Frame.count
#print axioms Liu.Link.HullGraph.Frame.count

#check Liu.Link.HullGraph.Frame.crowded
#print axioms Liu.Link.HullGraph.Frame.crowded

#check Liu.Link.HullGraph.to_frame
#print axioms Liu.Link.HullGraph.to_frame

#check Liu.Link.HullGraph.edges_3k
#print axioms Liu.Link.HullGraph.edges_3k

#check Liu.Link.Triangle.det_min
#print axioms Liu.Link.Triangle.det_min

#check Liu.Link.Triangle.lower_angle
#print axioms Liu.Link.Triangle.lower_angle

#check Liu.Link.Triangle.solid
#print axioms Liu.Link.Triangle.solid

#check Liu.Link.Triangle.volume_lower
#print axioms Liu.Link.Triangle.volume_lower

#check Liu.Link.Triangle.upper_pair
#print axioms Liu.Link.Triangle.upper_pair

#check Liu.Link.Triangle.full_lower
#print axioms Liu.Link.Triangle.full_lower

#check Liu.Link.Triangle.crowded_lower
#print axioms Liu.Link.Triangle.crowded_lower

#check Liu.Link.Triangle.disjoint
#print axioms Liu.Link.Triangle.disjoint

#check Liu.Link.Triangle.union_eq
#print axioms Liu.Link.Triangle.union_eq

#check Liu.Link.Triangle.union_lower
#print axioms Liu.Link.Triangle.union_lower

#check Liu.Link.Triangle.NorthCover.refined
#print axioms Liu.Link.Triangle.NorthCover.refined

#check Liu.Link.Layers.band_bound
#print axioms Liu.Link.Layers.band_bound

#check Liu.Link.Layers.area_cont
#print axioms Liu.Link.Layers.area_cont

#check Liu.Link.Layers.from_variation
#print axioms Liu.Link.Layers.from_variation

#check Liu.Link.Layers.separate_near
#print axioms Liu.Link.Layers.separate_near

#check Liu.Link.Layers.area_split_near
#print axioms Liu.Link.Layers.area_split_near

#check Liu.Link.Layers.ConnectedVariation.derivative
#print axioms Liu.Link.Layers.ConnectedVariation.derivative

#check Liu.Link.Layers.ConnectedVariation.iso
#print axioms Liu.Link.Layers.ConnectedVariation.iso

#check Liu.Link.Layers.ParallelLaw.direct
#print axioms Liu.Link.Layers.ParallelLaw.direct

#check Liu.Link.Layers.first_stop
#print axioms Liu.Link.Layers.first_stop

#check Liu.Link.Layers.ParallelLaw.compare
#print axioms Liu.Link.Layers.ParallelLaw.compare

#check Liu.Link.Layers.ParallelLaw.small
#print axioms Liu.Link.Layers.ParallelLaw.small

#check Liu.Link.Layers.ParallelLaw.ordinary
#print axioms Liu.Link.Layers.ParallelLaw.ordinary

#check Liu.Link.Layers.count_edges
#print axioms Liu.Link.Layers.count_edges

#check Liu.Link.Layers.truncation
#print axioms Liu.Link.Layers.truncation

#check Liu.Link.from_flux_and_north
#print axioms Liu.Link.from_flux_and_north

#check Liu.Checks.jcoef_nn
#print axioms Liu.Checks.jcoef_nn

#check Liu.Checks.factors
#print axioms Liu.Checks.factors

#check Liu.Checks.bound_mono
#print axioms Liu.Checks.bound_mono

#check Liu.Checks.read_payment
#print axioms Liu.Checks.read_payment

#check Liu.Checks.group_exists
#print axioms Liu.Checks.group_exists

#check Liu.Checks.H.safeGain
#print axioms Liu.Checks.H.safeGain

#check Liu.Checks.angles_ok
#print axioms Liu.Checks.angles_ok

#check Liu.Checks.iso_ok
#print axioms Liu.Checks.iso_ok

#check Liu.Checks.Group.ends
#print axioms Liu.Checks.Group.ends

#check Liu.Checks.Group.large
#print axioms Liu.Checks.Group.large

#check Liu.Checks.Group.pair
#print axioms Liu.Checks.Group.pair

#check Liu.Checks.Group.leaf
#print axioms Liu.Checks.Group.leaf

#check Liu.Checks.Group.run
#print axioms Liu.Checks.Group.run

#check Liu.Checks.job_table
#print axioms Liu.Checks.job_table

#check Liu.Checks.Group.low
#print axioms Liu.Checks.Group.low

#check Liu.Checks.Group.heavyJob
#print axioms Liu.Checks.Group.heavyJob

#check Liu.Checks.Group.splitJob
#print axioms Liu.Checks.Group.splitJob

#check Liu.Link.Layers.LightShape.test
#print axioms Liu.Link.Layers.LightShape.test

#check Liu.Link.Layers.HeavyShape.test
#print axioms Liu.Link.Layers.HeavyShape.test

#check Liu.Link.GeometricCriterion.sites
#print axioms Liu.Link.GeometricCriterion.sites

#check Liu.Link.sausage_of_geometry
#print axioms Liu.Link.sausage_of_geometry

#check Liu.Link.sausage_of_boundary
#print axioms Liu.Link.sausage_of_boundary

#check Liu.Link.Results.boundary
#print axioms Liu.Link.Results.boundary

#check Kepler.Geom.volume_solid_triangle
#print axioms Kepler.Geom.volume_solid_triangle

#check Kepler.Text.coplanar_delta_y
#print axioms Kepler.Text.coplanar_delta_y

#check Kepler.Text.Local.QuadDirect.dihV_eq_dihY
#print axioms Kepler.Text.Local.QuadDirect.dihV_eq_dihY

#check Kepler.Nli.Engines.LpCompact.solY_eq_two_arctan_eulerA
#print axioms Kepler.Nli.Engines.LpCompact.solY_eq_two_arctan_eulerA
#print Liu.Fold.Chamber.Piece
#print Liu.Fold.Chamber.Model
#print Liu.Fold.Chamber.System
#print Liu.Link.Layers.ParallelLaw
#print Liu.Link.Layers.ConnectedVariation
#print Liu.Link.FluxData
#print Liu.Link.CriticalFlux
#print Liu.Link.Triangle.NorthCover
#print Liu.Link.NorthCriterion
#print Liu.Link.BoundaryCriterion

#check Liu.Link.Triangle.gram_sum
#print axioms Liu.Link.Triangle.gram_sum

#check Liu.Link.Triangle.proj_sum
#print axioms Liu.Link.Triangle.proj_sum

#check Liu.Link.Triangle.ray_height
#print axioms Liu.Link.Triangle.ray_height

#check Liu.Link.Triangle.screen_low
#print axioms Liu.Link.Triangle.screen_low

#check Liu.Link.Triangle.union_subset_screen
#print axioms Liu.Link.Triangle.union_subset_screen

#check Liu.Link.Triangle.north_open
#print axioms Liu.Link.Triangle.north_open

#check Liu.Link.Triangle.north_in
#print axioms Liu.Link.Triangle.north_in

#check Liu.Link.Triangle.crown_convex
#print axioms Liu.Link.Triangle.crown_convex

#check Liu.Link.Triangle.crown_subset
#print axioms Liu.Link.Triangle.crown_subset

#check Liu.Link.Triangle.north_lower
#print axioms Liu.Link.Triangle.north_lower

#check Liu.Link.Triangle.north_complement
#print axioms Liu.Link.Triangle.north_complement

#check Liu.Link.Triangle.exterior_area
#print axioms Liu.Link.Triangle.exterior_area

#check Liu.Link.Triangle.cost_sq
#print axioms Liu.Link.Triangle.cost_sq

#check Liu.Link.Triangle.smaller_side
#print axioms Liu.Link.Triangle.smaller_side

#check Liu.Link.Triangle.cover_of_rim
#print axioms Liu.Link.Triangle.cover_of_rim

#check Liu.Link.Triangle.criterion
#print axioms Liu.Link.Triangle.criterion

#check Liu.Link.Results.rim
#print axioms Liu.Link.Results.rim
#print Liu.Link.Triangle.screen
#print Liu.Link.Triangle.north
#print Liu.Link.Triangle.Rim
#print Liu.Link.Triangle.ShortRim
#print Liu.Link.Triangle.ArcIso
#print Liu.Link.Triangle.FiveArcs
#check Liu.Link.ArcTube.compare
#print axioms Liu.Link.ArcTube.compare
#check Liu.Link.ArcTube.arc_iso
#print axioms Liu.Link.ArcTube.arc_iso
#check Liu.Link.Seam.frontier_jump
#print axioms Liu.Link.Seam.frontier_jump
#check Liu.Link.Seam.paint_jump
#print axioms Liu.Link.Seam.paint_jump
#check Liu.Link.HullGraph.Frame.cancel
#print axioms Liu.Link.HullGraph.Frame.cancel
#check Liu.Link.HullGraph.Frame.budget
#print axioms Liu.Link.HullGraph.Frame.budget
#check Liu.Link.HullGraph.Frame.partner
#print axioms Liu.Link.HullGraph.Frame.partner
#check Liu.Link.HullGraph.Frame.split_holes
#print axioms Liu.Link.HullGraph.Frame.split_holes
#check Liu.Link.HullGraph.Frame.tri_trace
#print axioms Liu.Link.HullGraph.Frame.tri_trace
#check Liu.Link.Seam.tri_cell
#print axioms Liu.Link.Seam.tri_cell
#check Liu.Link.Seam.ink_value
#print axioms Liu.Link.Seam.ink_value
#check Liu.Link.Seam.fan_data
#print axioms Liu.Link.Seam.fan_data
#check Liu.Link.Seam.decompose
#print axioms Liu.Link.Seam.decompose
#check Liu.Link.Seam.rim
#print axioms Liu.Link.Seam.rim
#check Liu.Link.Seam.minor_width
#print axioms Liu.Link.Seam.minor_width
#check Liu.Link.Seam.minor_ink
#print axioms Liu.Link.Seam.minor_ink
#check Liu.Link.Seam.degree_bound
#print axioms Liu.Link.Seam.degree_bound
#check Liu.Link.Seam.refined
#print axioms Liu.Link.Seam.refined
#check Liu.Link.Seam.north_criterion
#print axioms Liu.Link.Seam.north_criterion
#check Liu.Link.Results.arcs
#print axioms Liu.Link.Results.arcs
#check Liu.Link.Results.seams
#print axioms Liu.Link.Results.seams
#check Liu.Link.Meridian.strip_area
#print axioms Liu.Link.Meridian.strip_area
#check Liu.Link.Meridian.tie_null
#print axioms Liu.Link.Meridian.tie_null
#check Liu.Link.Meridian.width_cont
#print axioms Liu.Link.Meridian.width_cont
#check Liu.Link.Meridian.sandwich
#print axioms Liu.Link.Meridian.sandwich
#check Liu.Link.Meridian.derivative
#print axioms Liu.Link.Meridian.derivative
#check Liu.Link.Meridian.smooth
#print axioms Liu.Link.Meridian.smooth
#check Liu.Link.Meridian.convex_mass
#print axioms Liu.Link.Meridian.convex_mass
#check Liu.Link.Meridian.chord
#print axioms Liu.Link.Meridian.chord
#check Liu.Link.Meridian.lower_identity
#print axioms Liu.Link.Meridian.lower_identity
#check Liu.Link.Meridian.lower_flux
#print axioms Liu.Link.Meridian.lower_flux
#check Liu.Link.Meridian.upper_shift
#print axioms Liu.Link.Meridian.upper_shift
#check Liu.Link.Meridian.both_fluxes
#print axioms Liu.Link.Meridian.both_fluxes
#check Liu.Link.UpperAtR.critical
#print axioms Liu.Link.UpperAtR.critical
#print Liu.Link.Bending
#print Liu.Link.UpperAtR
#check Liu.Link.Results.single_level
#print axioms Liu.Link.Results.single_level
#check Liu.Link.Transport.distribution
#print axioms Liu.Link.Transport.distribution
#check Liu.Link.Transport.transfer
#print axioms Liu.Link.Transport.transfer
#check Liu.Link.Transport.chord_length
#print axioms Liu.Link.Transport.chord_length
#check Liu.Link.Transport.travel
#print axioms Liu.Link.Transport.travel
#check Liu.Link.Transport.blocking
#print axioms Liu.Link.Transport.blocking
#check Liu.Link.Transport.landed
#print axioms Liu.Link.Transport.landed
#check Liu.Link.Transport.belt_bound
#print axioms Liu.Link.Transport.belt_bound
#check Liu.Link.Transport.cost_bound
#print axioms Liu.Link.Transport.cost_bound
#check Liu.Link.Transport.disk_subset
#print axioms Liu.Link.Transport.disk_subset
#check Liu.Link.Transport.gate_cost
#print axioms Liu.Link.Transport.gate_cost
#check Liu.Link.Transport.paid
#print axioms Liu.Link.Transport.paid
#check Liu.Link.Transport.toll_limit
#print axioms Liu.Link.Transport.toll_limit
#check Liu.Link.Transport.skin_bound
#print axioms Liu.Link.Transport.skin_bound
#check Liu.Link.Transport.limit_bound
#print axioms Liu.Link.Transport.limit_bound
#check Liu.Link.Transport.lower_P
#print axioms Liu.Link.Transport.lower_P
#check Liu.Link.Transport.high
#print axioms Liu.Link.Transport.high
#check Liu.Link.Transport.upper_at_R
#print axioms Liu.Link.Transport.upper_at_R
#check Liu.Link.Transport.critical
#print axioms Liu.Link.Transport.critical
#check Liu.Link.Results.variation
#print axioms Liu.Link.Results.variation
#check Liu.Fold.Chamber.center_exists
#print axioms Liu.Fold.Chamber.center_exists
#check Liu.Fold.Chamber.Wall.strict
#print axioms Liu.Fold.Chamber.Wall.strict
#check Liu.Fold.Chamber.Wall.pin
#print axioms Liu.Fold.Chamber.Wall.pin
#check Liu.Fold.Chamber.Wall.unique
#print axioms Liu.Fold.Chamber.Wall.unique
#check Liu.Fold.Chamber.Wall.avoids_mesh
#print axioms Liu.Fold.Chamber.Wall.avoids_mesh
#check Liu.Fold.Chamber.mesh_free
#print axioms Liu.Fold.Chamber.mesh_free
#check Liu.Fold.Chamber.radial_room
#print axioms Liu.Fold.Chamber.radial_room
#check Liu.Fold.Chamber.finite_rooms
#print axioms Liu.Fold.Chamber.finite_rooms
#check Liu.Fold.Chamber.partition
#print axioms Liu.Fold.Chamber.partition
#check Liu.Fold.Chamber.bulk_split
#print axioms Liu.Fold.Chamber.bulk_split
#check Liu.Fold.Chamber.patch_sum
#print axioms Liu.Fold.Chamber.patch_sum
#check Liu.Fold.Chamber.one_zero
#print axioms Liu.Fold.Chamber.one_zero
#check Liu.Fold.Chamber.mesh_split
#print axioms Liu.Fold.Chamber.mesh_split
#check Liu.Fold.Chamber.localized
#print axioms Liu.Fold.Chamber.localized
#check Liu.Link.Symmetrize.invariant
#print axioms Liu.Link.Symmetrize.invariant
#check Liu.Link.Symmetrize.family_compact
#print axioms Liu.Link.Symmetrize.family_compact
#check Liu.Link.Symmetrize.extreme
#print axioms Liu.Link.Symmetrize.extreme
#check Liu.Link.Symmetrize.sorted_lip
#print axioms Liu.Link.Symmetrize.sorted_lip
#check Liu.Link.Symmetrize.polar_equiv
#print axioms Liu.Link.Symmetrize.polar_equiv
#check Liu.Link.Symmetrize.surface_positive
#print axioms Liu.Link.Symmetrize.surface_positive
#check Liu.Link.Symmetrize.ordered
#print axioms Liu.Link.Symmetrize.ordered
#check Liu.Link.Symmetrize.transfer
#print axioms Liu.Link.Symmetrize.transfer
#check Liu.Link.Symmetrize.squeeze
#print axioms Liu.Link.Symmetrize.squeeze
#check Liu.Link.Symmetrize.angular_step
#print axioms Liu.Link.Symmetrize.angular_step
#check Liu.Link.Symmetrize.separated
#print axioms Liu.Link.Symmetrize.separated
#check Liu.Link.Symmetrize.expansion
#print axioms Liu.Link.Symmetrize.expansion
#check Liu.Link.Symmetrize.isoperimetry
#print axioms Liu.Link.Symmetrize.isoperimetry
#check Liu.Link.arc_isoperimetric
#print axioms Liu.Link.arc_isoperimetric
#check Liu.Link.refined_bound
#print axioms Liu.Link.refined_bound
#check Liu.Link.north_verified
#print axioms Liu.Link.north_verified
#check Liu.Link.boundary_verified
#print axioms Liu.Link.boundary_verified
#check Liu.Link.parallel_of_bending
#print axioms Liu.Link.parallel_of_bending

#print Liu.Link.Layers.Isoperimetry
#check Liu.Link.Results.bending
#print axioms Liu.Link.Results.bending
#check Liu.Fold.Chamber.angular_piece
#print axioms Liu.Fold.Chamber.angular_piece
#check Liu.Fold.Chamber.ray_equiv
#print axioms Liu.Fold.Chamber.ray_equiv
#check Liu.Fold.Chamber.one_restrict
#print axioms Liu.Fold.Chamber.one_restrict
#check Liu.Fold.Chamber.piece_volume
#print axioms Liu.Fold.Chamber.piece_volume
#check Liu.Fold.Chamber.piece_score
#print axioms Liu.Fold.Chamber.piece_score
#check Liu.Fold.Chamber.subpatch_eval
#print axioms Liu.Fold.Chamber.subpatch_eval
#check Liu.Fold.Chamber.subpatch_zero
#print axioms Liu.Fold.Chamber.subpatch_zero
#check Liu.Fold.Chamber.subpatch_split
#print axioms Liu.Fold.Chamber.subpatch_split
#check Liu.Fold.Chamber.subpatch_radius
#print axioms Liu.Fold.Chamber.subpatch_radius
#check Liu.Fold.Chamber.radial_identity
#print axioms Liu.Fold.Chamber.radial_identity

#check Liu.Link.Bend.euler
#print axioms Liu.Link.Bend.euler

#check Liu.Link.Bend.area
#print axioms Liu.Link.Bend.area

#check Liu.Link.Bend.Axes.slice
#print axioms Liu.Link.Bend.Axes.slice

#check Liu.Link.Bend.fan_sum
#print axioms Liu.Link.Bend.fan_sum

#check Liu.Link.Bend.edge_jet
#print axioms Liu.Link.Bend.edge_jet

#check Liu.Link.Bend.finite_exc
#print axioms Liu.Link.Bend.finite_exc

#check Liu.Link.Bend.bending
#print axioms Liu.Link.Bend.bending

#check Liu.Link.parallel_law
#print axioms Liu.Link.parallel_law

#check Liu.Link.Results.theoremB
#print axioms Liu.Link.Results.theoremB

#check Liu.Link.Results.paperB
#print axioms Liu.Link.Results.paperB

#check Liu.Link.prior_B
#print axioms Liu.Link.prior_B

#print Liu.Link.TheoremB

#check Liu.Fold.Chamber.trace
#print axioms Liu.Fold.Chamber.trace

#check Liu.Fold.Chamber.Model.no_extra
#print axioms Liu.Fold.Chamber.Model.no_extra

#check Liu.Fold.Chamber.Model.labels
#print axioms Liu.Fold.Chamber.Model.labels

#check Liu.Fold.Chamber.Model.tile
#print axioms Liu.Fold.Chamber.Model.tile

#check Liu.Fold.Chamber.Model.solid_sum
#print axioms Liu.Fold.Chamber.Model.solid_sum

#check Liu.Fold.Chamber.Model.dihedral_sum
#print axioms Liu.Fold.Chamber.Model.dihedral_sum

#check Liu.Fold.Chamber.missing_gap
#print axioms Liu.Fold.Chamber.missing_gap

#check Liu.Fold.Chamber.dense_four
#print axioms Liu.Fold.Chamber.dense_four

#check Liu.Fold.Chamber.DenseFour.key
#print axioms Liu.Fold.Chamber.DenseFour.key

#check Liu.Fold.Chamber.Tet.exists_idx
#print axioms Liu.Fold.Chamber.Tet.exists_idx

#check Liu.Fold.Chamber.Tet.mass
#print axioms Liu.Fold.Chamber.Tet.mass

#check Liu.Fold.Chamber.Tet.mass_nn
#print axioms Liu.Fold.Chamber.Tet.mass_nn

#check Liu.Fold.Chamber.Tet.balance
#print axioms Liu.Fold.Chamber.Tet.balance

#check Liu.Fold.Chamber.Model.geometric_mass
#print axioms Liu.Fold.Chamber.Model.geometric_mass

#check Liu.Fold.Chamber.Model.large_nn
#print axioms Liu.Fold.Chamber.Model.large_nn

#check Liu.Fold.Chamber.site_mass
#print axioms Liu.Fold.Chamber.site_mass

#check Liu.Fold.Chamber.Two.pair_ratio
#print axioms Liu.Fold.Chamber.Two.pair_ratio

#check Liu.Fold.Chamber.pair_mass
#print axioms Liu.Fold.Chamber.pair_mass

#check Liu.Fold.Chamber.Model.sector_nonnegative
#print axioms Liu.Fold.Chamber.Model.sector_nonnegative

#check Liu.Fold.Chamber.Model.actual_nonnegative
#print axioms Liu.Fold.Chamber.Model.actual_nonnegative

#check Liu.Fold.Chamber.room_closed
#print axioms Liu.Fold.Chamber.room_closed

#check Liu.Fold.Chamber.room_disjoint
#print axioms Liu.Fold.Chamber.room_disjoint

#check Liu.Fold.Chamber.proportional
#print axioms Liu.Fold.Chamber.proportional

#check Liu.Fold.Chamber.Split.allocation
#print axioms Liu.Fold.Chamber.Split.allocation

#check Liu.Fold.Chamber.Split.skin_fraction
#print axioms Liu.Fold.Chamber.Split.skin_fraction

#check Liu.Fold.Chamber.Split.radius
#print axioms Liu.Fold.Chamber.Split.radius

#check Liu.Fold.Chamber.Split.total
#print axioms Liu.Fold.Chamber.Split.total

#check Liu.Fold.Chamber.Split.bound
#print axioms Liu.Fold.Chamber.Split.bound

#check Liu.Fold.Chamber.Split.keeps_contact
#print axioms Liu.Fold.Chamber.Split.keeps_contact

#check Liu.Fold.Chamber.Split.simultaneous
#print axioms Liu.Fold.Chamber.Split.simultaneous

#check Liu.Fold.Chamber.Split.fragment_zero
#print axioms Liu.Fold.Chamber.Split.fragment_zero

#check Liu.Fold.Chamber.Split.residual_zero
#print axioms Liu.Fold.Chamber.Split.residual_zero

#check Liu.Fold.Chamber.Split.change
#print axioms Liu.Fold.Chamber.Split.change

#check Liu.Fold.Chamber.Split.balance
#print axioms Liu.Fold.Chamber.Split.balance

#check Liu.Fold.Chamber.Split.all_rooms
#print axioms Liu.Fold.Chamber.Split.all_rooms

#check Liu.Fold.Chamber.Split.residual_local
#print axioms Liu.Fold.Chamber.Split.residual_local

#check Liu.Fold.Chamber.Split.geometric_local
#print axioms Liu.Fold.Chamber.Split.geometric_local

#check Liu.Fold.Chamber.Split.mark_balance
#print axioms Liu.Fold.Chamber.Split.mark_balance

#check Liu.Fold.Chamber.Split.finite_balance
#print axioms Liu.Fold.Chamber.Split.finite_balance

#print Liu.Fold.Chamber.Split.FiniteBalance
#print Liu.Fold.Chamber.modelRooms

open Liu.Fold.Chamber.Split in
#check window_family
#print Liu.Fold.Chamber.Split.Atlas.Rim
#print Liu.Fold.Chamber.Split.Atlas.Comparison
#print Liu.Fold.Chamber.Split.GeometricEstimates
#check Liu.Fold.Chamber.Split.selected_variation
#print axioms Liu.Fold.Chamber.Split.selected_variation
#check Liu.Fold.Chamber.Split.selected_agree
#print axioms Liu.Fold.Chamber.Split.selected_agree
#check Liu.Fold.Chamber.Split.weighted_variation
#print axioms Liu.Fold.Chamber.Split.weighted_variation
#check Liu.Fold.Chamber.Split.fine_agree
#print axioms Liu.Fold.Chamber.Split.fine_agree
#check Liu.Fold.Chamber.Split.fine_balance
#print axioms Liu.Fold.Chamber.Split.fine_balance
#check Liu.Fold.Chamber.Split.measure_balance
#print axioms Liu.Fold.Chamber.Split.measure_balance
#check Liu.Fold.Chamber.Split.fine_integral
#print axioms Liu.Fold.Chamber.Split.fine_integral
#check Liu.Fold.Chamber.Split.fold_volume
#print axioms Liu.Fold.Chamber.Split.fold_volume
#check Liu.Fold.Chamber.Split.folded_reserve
#print axioms Liu.Fold.Chamber.Split.folded_reserve
#check Liu.Fold.Chamber.Split.reflected_balance
#print axioms Liu.Fold.Chamber.Split.reflected_balance
#check Liu.Fold.Chamber.Split.half_window
#print axioms Liu.Fold.Chamber.Split.half_window
#check Liu.Fold.Chamber.Split.Window.integral
#print axioms Liu.Fold.Chamber.Split.Window.integral
#check Liu.Fold.Chamber.Split.grid_scale
#print axioms Liu.Fold.Chamber.Split.grid_scale
#check Liu.Fold.Chamber.Split.grid_balance
#print axioms Liu.Fold.Chamber.Split.grid_balance
#check Liu.Fold.Chamber.Split.atlas_exists
#print axioms Liu.Fold.Chamber.Split.atlas_exists
#check Liu.Fold.Chamber.Split.Atlas.balance
#print axioms Liu.Fold.Chamber.Split.Atlas.balance
#check Liu.Fold.Chamber.Split.Atlas.ledger
#print axioms Liu.Fold.Chamber.Split.Atlas.ledger
#check Liu.Fold.Chamber.Split.Atlas.finish
#print axioms Liu.Fold.Chamber.Split.Atlas.finish
#check Liu.Fold.Chamber.Split.window_family
#print axioms Liu.Fold.Chamber.Split.window_family
#check Liu.Fold.Chamber.Split.construction
#print axioms Liu.Fold.Chamber.Split.construction
#check Liu.Fold.Chamber.Split.linear
#print axioms Liu.Fold.Chamber.Split.linear
#check Liu.Fold.Chamber.Split.budget_contact
#print axioms Liu.Fold.Chamber.Split.budget_contact
#check Liu.Fold.Chamber.Split.standard_contact
#print axioms Liu.Fold.Chamber.Split.standard_contact
#check Liu.Fold.Chamber.Split.Atlas.low_boundary
#print axioms Liu.Fold.Chamber.Split.Atlas.low_boundary
#check Liu.Fold.Chamber.Split.Atlas.low_contact
#print axioms Liu.Fold.Chamber.Split.Atlas.low_contact

#print Liu.Fold.Rim.Matching
#print Liu.Fold.Rim.Clean
#print Liu.Fold.Rim.Defect
#check Liu.Fold.Rim.planar
#print axioms Liu.Fold.Rim.planar
#check Liu.Fold.Rim.depth_bounds
#print axioms Liu.Fold.Rim.depth_bounds
#check Liu.Fold.Rim.lift
#print axioms Liu.Fold.Rim.lift
#check Liu.Fold.Rim.LocalView.sep
#print axioms Liu.Fold.Rim.LocalView.sep
#check Liu.Fold.Rim.project_bound
#print axioms Liu.Fold.Rim.project_bound
#check Liu.Fold.Rim.cover
#print axioms Liu.Fold.Rim.cover
#check Liu.Fold.Rim.tile_bound
#print axioms Liu.Fold.Rim.tile_bound
#check Liu.Fold.Rim.total
#print axioms Liu.Fold.Rim.total
#check Liu.Fold.Rim.build
#print axioms Liu.Fold.Rim.build
#check Liu.Fold.Rim.coherent
#print axioms Liu.Fold.Rim.coherent
#check Liu.Fold.Rim.away
#print axioms Liu.Fold.Rim.away
#check Liu.Fold.Rim.sum_flux
#print axioms Liu.Fold.Rim.sum_flux
#check Liu.Fold.Rim.system
#print axioms Liu.Fold.Rim.system
#check Liu.Fold.Rim.linear
#print axioms Liu.Fold.Rim.linear
#check Liu.Fold.Rim.stable
#print axioms Liu.Fold.Rim.stable
#check Liu.Fold.Rim.no_switch
#print axioms Liu.Fold.Rim.no_switch
#check Liu.Fold.Rim.original
#print axioms Liu.Fold.Rim.original
#check Liu.Fold.Rim.interior_equal
#print axioms Liu.Fold.Rim.interior_equal
#check Liu.Fold.Rim.unique_partner
#print axioms Liu.Fold.Rim.unique_partner
#check Liu.Fold.Rim.matched
#print axioms Liu.Fold.Rim.matched
#check Liu.Fold.Rim.actual_agree
#print axioms Liu.Fold.Rim.actual_agree
#check Liu.Fold.Rim.kappa_bound
#print axioms Liu.Fold.Rim.kappa_bound
#check Liu.Fold.Rim.all_contact
#print axioms Liu.Fold.Rim.all_contact
#check Liu.Fold.Rim.obstruction
#print axioms Liu.Fold.Rim.obstruction

#check Liu.Fold.Align.construct
#print axioms Liu.Fold.Align.construct
#check Liu.Fold.Align.gathered
#print axioms Liu.Fold.Align.gathered
#check Liu.Fold.Align.subtract
#print axioms Liu.Fold.Align.subtract
#check Liu.Fold.Align.selected_move
#print axioms Liu.Fold.Align.selected_move
#check Liu.Fold.Align.deep_zero
#print axioms Liu.Fold.Align.deep_zero
#check Liu.Fold.Align.physical_eval
#print axioms Liu.Fold.Align.physical_eval
#check Liu.Fold.Align.cost
#print axioms Liu.Fold.Align.cost
#check Liu.Fold.Align.flat_zero
#print axioms Liu.Fold.Align.flat_zero
#check Liu.Fold.Align.finite_failure
#print axioms Liu.Fold.Align.finite_failure
#check Liu.Fold.Align.zero_limit
#print axioms Liu.Fold.Align.zero_limit
#check Liu.Fold.Align.limit_failure
#print axioms Liu.Fold.Align.limit_failure
#check Liu.Fold.Align.filled
#print axioms Liu.Fold.Align.filled
#check Liu.Fold.Align.robust
#print axioms Liu.Fold.Align.robust
#check Liu.Fold.Align.blocked
#print axioms Liu.Fold.Align.blocked
#check Liu.Fold.Align.tangent_block
#print axioms Liu.Fold.Align.tangent_block
#check Liu.Fold.Align.three
#print axioms Liu.Fold.Align.three
#check Liu.Fold.Align.Exact.cases
#print axioms Liu.Fold.Align.Exact.cases
#check Liu.Fold.Align.linear
#print axioms Liu.Fold.Align.linear
#check Liu.Fold.Align.hull_volume
#print axioms Liu.Fold.Align.hull_volume
#check Liu.Fold.Align.Movement.solid
#print axioms Liu.Fold.Align.Movement.solid
#check Liu.Fold.Align.Movement.dihedral
#print axioms Liu.Fold.Align.Movement.dihedral
#check Liu.Fold.Align.Track.coef
#print axioms Liu.Fold.Align.Track.coef
#check Liu.Fold.Align.Track.mass
#print axioms Liu.Fold.Align.Track.mass
#check Liu.Fold.Align.Track.tagged
#print axioms Liu.Fold.Align.Track.tagged
#check Liu.Fold.Align.Rooms.weight
#print axioms Liu.Fold.Align.Rooms.weight
#check Liu.Fold.Align.Plan.test
#print axioms Liu.Fold.Align.Plan.test
#check Liu.Fold.Align.room_local
#print axioms Liu.Fold.Align.room_local
#check Liu.Fold.Align.from_rooms
#print axioms Liu.Fold.Align.from_rooms

#check Liu.Fold.Align.thin
#print axioms Liu.Fold.Align.thin
#check Liu.Fold.Align.radial
#print axioms Liu.Fold.Align.radial
#check Liu.Fold.Align.ball_stays
#print axioms Liu.Fold.Align.ball_stays
#check Liu.Fold.Align.slice_ball
#print axioms Liu.Fold.Align.slice_ball
#check Liu.Fold.Align.Cuts.cones
#print axioms Liu.Fold.Align.Cuts.cones
#check Liu.Fold.Align.label_closure
#print axioms Liu.Fold.Align.label_closure
#check Liu.Fold.Align.Tiled.no_edge
#print axioms Liu.Fold.Align.Tiled.no_edge
#check Liu.Fold.Align.Tiled.no_cell
#print axioms Liu.Fold.Align.Tiled.no_cell
#check Liu.Fold.Align.Cuts.coef
#print axioms Liu.Fold.Align.Cuts.coef
#check Liu.Fold.Align.Tiled.sky_sum
#print axioms Liu.Fold.Align.Tiled.sky_sum
#check Liu.Fold.Align.Tiled.rest
#print axioms Liu.Fold.Align.Tiled.rest
#check Liu.Fold.Align.abs_budget
#print axioms Liu.Fold.Align.abs_budget
#check Liu.Fold.Align.build_track
#print axioms Liu.Fold.Align.build_track
#check Liu.Fold.Align.rate_control
#print axioms Liu.Fold.Align.rate_control
#check Liu.Fold.Align.min_law
#print axioms Liu.Fold.Align.min_law
#check Liu.Fold.Align.from_tilings
#print axioms Liu.Fold.Align.from_tilings
#check Liu.Fold.Align.Charted.preserves
#print axioms Liu.Fold.Align.Charted.preserves
#check Liu.Fold.Align.Lined.inside
#print axioms Liu.Fold.Align.Lined.inside
#check Liu.Fold.Align.CellTest.nearby
#print axioms Liu.Fold.Align.CellTest.nearby
#check Liu.Fold.Align.StaticCover.star
#print axioms Liu.Fold.Align.StaticCover.star
#check Liu.Fold.Align.from_static
#print axioms Liu.Fold.Align.from_static
#check Liu.Fold.Align.RegularBlock.radius
#print axioms Liu.Fold.Align.RegularBlock.radius
#check Liu.Fold.Align.RegularBlock.test
#print axioms Liu.Fold.Align.RegularBlock.test
#check Liu.Fold.Align.regularCover.static
#print axioms Liu.Fold.Align.regularCover.static
#check Liu.Fold.Align.from_regular
#print axioms Liu.Fold.Align.from_regular
#check Liu.Fold.Align.Annular.count
#print axioms Liu.Fold.Align.Annular.count
#check Liu.Fold.Align.Annular.no_isolated
#print axioms Liu.Fold.Align.Annular.no_isolated
#check Liu.Fold.Align.shell_restriction
#print axioms Liu.Fold.Align.shell_restriction
#check Liu.Fold.Align.shell_length
#print axioms Liu.Fold.Align.shell_length
#check Liu.Fold.Align.finite_shells
#print axioms Liu.Fold.Align.finite_shells
#check Liu.Fold.Align.Exact.profiles
#print axioms Liu.Fold.Align.Exact.profiles
#check Liu.Fold.Align.from_profiles
#print axioms Liu.Fold.Align.from_profiles
#check Liu.Fold.Align.circular_gap
#print axioms Liu.Fold.Align.circular_gap
#check Liu.Fold.Align.common_four
#print axioms Liu.Fold.Align.common_four
#check Liu.Fold.Align.Twelve.sparse
#print axioms Liu.Fold.Align.Twelve.sparse
#check Liu.Fold.Align.surrounds
#print axioms Liu.Fold.Align.surrounds
#check Liu.Fold.Align.Surrounds.inside
#print axioms Liu.Fold.Align.Surrounds.inside
#check Liu.Fold.Align.Supports.triple
#print axioms Liu.Fold.Align.Supports.triple
#check Liu.Fold.Align.Surrounds.ray
#print axioms Liu.Fold.Align.Surrounds.ray
#check Liu.Fold.Align.nearest_scale
#print axioms Liu.Fold.Align.nearest_scale
#check Liu.Fold.Align.RegularBlock.nearest
#print axioms Liu.Fold.Align.RegularBlock.nearest
#check Liu.Fold.Align.tetra_of_contacts
#print axioms Liu.Fold.Align.tetra_of_contacts
#check Liu.Fold.Align.FillTriples.cover
#print axioms Liu.Fold.Align.FillTriples.cover
#check Liu.Fold.Align.mirror_set
#print axioms Liu.Fold.Align.mirror_set
#check Liu.Fold.Align.octa_of_mirror
#print axioms Liu.Fold.Align.octa_of_mirror
#check Liu.Fold.Align.MirrorPair.fill
#print axioms Liu.Fold.Align.MirrorPair.fill
#check Liu.Fold.Align.MirrorLaw.regular
#print axioms Liu.Fold.Align.MirrorLaw.regular
#check Liu.Fold.Align.from_shells
#print axioms Liu.Fold.Align.from_shells
#check Liu.Fold.Align.missing_triple
#print axioms Liu.Fold.Align.missing_triple

#check Liu.Fold.Align.plane_weights
#print axioms Liu.Fold.Align.plane_weights
#check Liu.Fold.Align.split_four
#print axioms Liu.Fold.Align.split_four
#check Liu.Fold.Align.shared_opposite
#print axioms Liu.Fold.Align.shared_opposite
#check Liu.Fold.Align.shared_square
#print axioms Liu.Fold.Align.shared_square
#check Liu.Fold.Align.frame_dot
#print axioms Liu.Fold.Align.frame_dot
#check Liu.Fold.Align.square_support
#print axioms Liu.Fold.Align.square_support
#check Liu.Fold.Align.LongPair.mirror
#print axioms Liu.Fold.Align.LongPair.mirror
#check Liu.Fold.Align.DiagonalLaw.mirror
#print axioms Liu.Fold.Align.DiagonalLaw.mirror
#check Liu.Fold.Align.from_diagonals
#print axioms Liu.Fold.Align.from_diagonals
#check Liu.Fold.Align.bad_diagonal
#print axioms Liu.Fold.Align.bad_diagonal
#check Liu.Fold.Align.Stratum.azimuth_gap
#print axioms Liu.Fold.Align.Stratum.azimuth_gap
#check Liu.Fold.Align.Stratum.Cone.chord
#print axioms Liu.Fold.Align.Stratum.Cone.chord
#check Liu.Fold.Align.Stratum.Admissible.total
#print axioms Liu.Fold.Align.Stratum.Admissible.total
#check Liu.Fold.Align.Stratum.Admissible.tri
#print axioms Liu.Fold.Align.Stratum.Admissible.tri
#check Liu.Fold.Align.Stratum.Hex.stack
#print axioms Liu.Fold.Align.Stratum.Hex.stack
#check Liu.Fold.Align.Stratum.Stack.edges
#print axioms Liu.Fold.Align.Stratum.Stack.edges
#check Liu.Fold.Align.Stratum.Stack.agree
#print axioms Liu.Fold.Align.Stratum.Stack.agree
#check Liu.Fold.Align.Stratum.Seed.excludes
#print axioms Liu.Fold.Align.Stratum.Seed.excludes
#check Liu.Fold.Align.Stratum.Patch.step
#print axioms Liu.Fold.Align.Stratum.Patch.step
#check Liu.Fold.Align.Stratum.Patch.mixed
#print axioms Liu.Fold.Align.Stratum.Patch.mixed
#check Liu.Fold.Align.Stratum.Patch.diagonal
#print axioms Liu.Fold.Align.Stratum.Patch.diagonal
#check Liu.Fold.Align.Stratum.Disk.start
#print axioms Liu.Fold.Align.Stratum.Disk.start
#check Liu.Fold.Align.Stratum.Thick.reach
#print axioms Liu.Fold.Align.Stratum.Thick.reach
#check Liu.Fold.Align.Stratum.six_hex
#print axioms Liu.Fold.Align.Stratum.six_hex
#check Liu.Fold.Align.Stratum.seed_of_six
#print axioms Liu.Fold.Align.Stratum.seed_of_six
#check Liu.Fold.Rim.near_six
#print axioms Liu.Fold.Rim.near_six
#check Liu.Fold.Rim.planar_gap
#print axioms Liu.Fold.Rim.planar_gap
#check Liu.Fold.Rim.strict_six
#print axioms Liu.Fold.Rim.strict_six
#check Liu.Fold.Rim.local_six
#print axioms Liu.Fold.Rim.local_six
#check Liu.Fold.Rim.six_lift
#print axioms Liu.Fold.Rim.six_lift
#check Liu.Fold.Align.HasDisk.diagonal
#print axioms Liu.Fold.Align.HasDisk.diagonal
#check Liu.Fold.Align.HasDisk.regular
#print axioms Liu.Fold.Align.HasDisk.regular
#check Liu.Fold.Align.remove_one
#print axioms Liu.Fold.Align.remove_one
#check Liu.Fold.Align.descending
#print axioms Liu.Fold.Align.descending
#check Liu.Fold.Align.skip_copy
#print axioms Liu.Fold.Align.skip_copy
#check Liu.Fold.Align.drop_step
#print axioms Liu.Fold.Align.drop_step
#check Liu.Fold.Align.shallow_exists
#print axioms Liu.Fold.Align.shallow_exists
#check Liu.Fold.Align.wall_small
#print axioms Liu.Fold.Align.wall_small
#check Liu.Fold.Align.wall_six
#print axioms Liu.Fold.Align.wall_six
#check Liu.Fold.Align.wall_low
#print axioms Liu.Fold.Align.wall_low
#check Liu.Fold.Align.trace_layer
#print axioms Liu.Fold.Align.trace_layer
#check Liu.Fold.Align.layer_witness
#print axioms Liu.Fold.Align.layer_witness
#check Liu.Fold.Align.Listing.mark
#print axioms Liu.Fold.Align.Listing.mark
#check Liu.Fold.Align.six_limit
#print axioms Liu.Fold.Align.six_limit
#check Liu.Fold.Align.SixAt.seed
#print axioms Liu.Fold.Align.SixAt.seed
#check Liu.Fold.Align.disk_limit
#print axioms Liu.Fold.Align.disk_limit
#check Liu.Fold.Align.sampled_disk
#print axioms Liu.Fold.Align.sampled_disk
#check Liu.Fold.Align.marked_sequence
#print axioms Liu.Fold.Align.marked_sequence
#check Liu.Fold.Align.layer_estimate
#print axioms Liu.Fold.Align.layer_estimate
#check Liu.Link.prior_A
#print axioms Liu.Link.prior_A
#check Liu.Link.prior_AB
#print axioms Liu.Link.prior_AB

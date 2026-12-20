import DefinableGradient
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
set_option pp.proofs true

-- 1.1 (thm:finite-union)
#check @DefinableGradient.euclidean_original
#print axioms DefinableGradient.euclidean_original
example : DefinableGradient.EuclideanIncidenceStatement := DefinableGradient.euclidean_original
#print DefinableGradient.EuclideanIncidenceStatement

-- 1.2 (cor:locally-definable)
#check @DefinableGradient.local_incidence_original
#print axioms DefinableGradient.local_incidence_original
example : DefinableGradient.LocalIncidenceStatement := DefinableGradient.local_incidence_original
#print DefinableGradient.LocalIncidenceStatement

-- 1.3 (nri:unified)
#check @DefinableGradient.ambient_original
#print axioms DefinableGradient.ambient_original
example : DefinableGradient.AmbientIncidenceStatement := DefinableGradient.ambient_original
#print DefinableGradient.AmbientIncidenceStatement

-- 2.5 (lem:at-origin)
#check @DefinableGradient.decay_at_endpoint
#print axioms DefinableGradient.decay_at_endpoint

-- 2.11 (lem:weight)
#check @DefinableGradient.Weight.weighted_speed_original
#print axioms DefinableGradient.Weight.weighted_speed_original

-- 2.14 (lem:pieces)
#check @DefinableGradient.Blocks.counting_constant_pieces
#print axioms DefinableGradient.Blocks.counting_constant_pieces

-- 2.22 (nri:block)
#check @DefinableGradient.block_original
#print axioms DefinableGradient.block_original
example : DefinableGradient.BlockAssertionStatement := DefinableGradient.block_original
#print DefinableGradient.BlockAssertionStatement

-- 2.23 (cor:block-partition)
#check @DefinableGradient.Blocks.block_partition
#print axioms DefinableGradient.Blocks.block_partition

-- 2.24 (lem:tail-chain)
#check @DefinableGradient.Blocks.incidence_on_tail
#print axioms DefinableGradient.Blocks.incidence_on_tail

-- 2.25 (cor:point-block)
#check @DefinableGradient.point_reference_original
#print axioms DefinableGradient.point_reference_original
example : DefinableGradient.PointReferenceStatement := DefinableGradient.point_reference_original
#print DefinableGradient.PointReferenceStatement

-- 2.26 (lem:rank-two-reference)
#check @DefinableGradient.Fourth.rank_two_reference
#print axioms DefinableGradient.Fourth.rank_two_reference

-- 2.27 (lem:maximal)
#check @DefinableGradient.Time.maximal_extension
#print axioms DefinableGradient.Time.maximal_extension

-- 2.29 (lem:recurrence)
#check @DefinableGradient.Time.recurrence
#print axioms DefinableGradient.Time.recurrence

-- 2.30 (lem:complete)
#check @DefinableGradient.Boundary.avoidance_original
#print axioms DefinableGradient.Boundary.avoidance_original
example : DefinableGradient.AvoidanceStatement := DefinableGradient.Boundary.avoidance_original
#print DefinableGradient.AvoidanceStatement

-- 2.31 (lem:compact-filter)
#check @DefinableGradient.Time.compact_filter
#print axioms DefinableGradient.Time.compact_filter

-- 2.32 (lem:observation)
#check @DefinableGradient.Time.observation_limit
#print axioms DefinableGradient.Time.observation_limit

-- 2.33 (lem:block-limit)
#check @DefinableGradient.Time.block_limit
#print axioms DefinableGradient.Time.block_limit

-- 2.35 (lem:graph-extension)
#check @DefinableGradient.Extension.graph_extension
#print axioms DefinableGradient.Extension.graph_extension

-- 2.36 (lem:graph-arc)
#check @DefinableGradient.graph_arc_original
#print axioms DefinableGradient.graph_arc_original
example : DefinableGradient.GraphArcStatement := DefinableGradient.graph_arc_original
#print DefinableGradient.GraphArcStatement

-- 2.37 (pre:cover)
#check @DefinableGradient.graph_cover_original
#print axioms DefinableGradient.graph_cover_original
example : DefinableGradient.GraphCoverStatement := DefinableGradient.graph_cover_original
#print DefinableGradient.GraphCoverStatement

-- 2.38 (lem:scalar-contact)
#check @DefinableGradient.scalar_contact
#print axioms DefinableGradient.scalar_contact

-- 2.39 (lem:scalar-crossing)
#check @DefinableGradient.ScalarCounts.scalar_crossing_original
#print axioms DefinableGradient.ScalarCounts.scalar_crossing_original
example : DefinableGradient.ScalarCrossingStatement := DefinableGradient.ScalarCounts.scalar_crossing_original
#print DefinableGradient.ScalarCrossingStatement

-- 2.42 (lem:direction-scale)
#check @DefinableGradient.Time.direction_scale
#print axioms DefinableGradient.Time.direction_scale

-- 2.43 (lem:graph-lower)
#check @DefinableGradient.graph_lower_original
#print axioms DefinableGradient.graph_lower_original
example : DefinableGradient.GraphLowerStatement := DefinableGradient.graph_lower_original
#print DefinableGradient.GraphLowerStatement

-- 2.44 (lem:minimal-graph)
#check @DefinableGradient.minimal_graph_original
#print axioms DefinableGradient.minimal_graph_original
example : DefinableGradient.MinimalGraphStatement := DefinableGradient.minimal_graph_original
#print DefinableGradient.MinimalGraphStatement

-- 2.45 (nri:s2:inverse)
#check @DefinableGradient.NormalChart.chart_inverse_original
#print axioms DefinableGradient.NormalChart.chart_inverse_original
example : DefinableGradient.NormalChart.InverseStatement := DefinableGradient.NormalChart.chart_inverse_original
#print DefinableGradient.NormalChart.InverseStatement

-- 2.46 (nri:s2:frame)
#check @DefinableGradient.NormalChart.metric_frame_original
#print axioms DefinableGradient.NormalChart.metric_frame_original
example : DefinableGradient.NormalChart.FrameStatement := DefinableGradient.NormalChart.metric_frame_original
#print DefinableGradient.NormalChart.FrameStatement

-- 2.47 (nri:s2:chart)
#check @DefinableGradient.NormalChart.chart_transfer_original
#print axioms DefinableGradient.NormalChart.chart_transfer_original
example : DefinableGradient.NormalChart.TransferStatement := DefinableGradient.NormalChart.chart_transfer_original
#print DefinableGradient.NormalChart.TransferStatement

-- 2.48 (cor:start)
#check @DefinableGradient.start_original
#print axioms DefinableGradient.start_original
example : DefinableGradient.StartStatement := DefinableGradient.start_original
#print DefinableGradient.StartStatement

-- 2.49 (lem:rotate)
#check @DefinableGradient.Rotation.rotate
#print axioms DefinableGradient.Rotation.rotate

-- 2.52 (nri:s2:blocks)
#check @DefinableGradient.rank_reduction_original
#print axioms DefinableGradient.rank_reduction_original
example : DefinableGradient.RankReductionStatement := DefinableGradient.rank_reduction_original
#print DefinableGradient.RankReductionStatement

-- 2.53 (nri:s2:diff)
#check @DefinableGradient.Unary.differentiation_original
#print axioms DefinableGradient.Unary.differentiation_original
example : DefinableGradient.DifferentiationStatement := DefinableGradient.Unary.differentiation_original
#print DefinableGradient.DifferentiationStatement

-- 2.54 (nri:s2:unary)
#check @DefinableGradient.Unary.unary_original
#print axioms DefinableGradient.Unary.unary_original
example : DefinableGradient.UnaryStatement := DefinableGradient.Unary.unary_original
#print DefinableGradient.UnaryStatement

-- 2.55 (nri:s2:quadratic)
#check @DefinableGradient.Barrier.quadratic_original
#print axioms DefinableGradient.Barrier.quadratic_original
example : DefinableGradient.Barrier.QuadraticStatement := DefinableGradient.Barrier.quadratic_original
#print DefinableGradient.Barrier.QuadraticStatement

-- 2.56 (nri:s2:angular)
#check @DefinableGradient.Barrier.angular_original
#print axioms DefinableGradient.Barrier.angular_original
example : DefinableGradient.Barrier.AngularStatement := DefinableGradient.Barrier.angular_original
#print DefinableGradient.Barrier.AngularStatement

-- 2.57 (nri:s2:criterion)
#check @DefinableGradient.Time.connected_zero_set
#print axioms DefinableGradient.Time.connected_zero_set

-- 2.58 (nri:s2:barrier)
#check @DefinableGradient.Barrier.barrier_original
#print axioms DefinableGradient.Barrier.barrier_original
example : DefinableGradient.Barrier.BarrierStatement := DefinableGradient.Barrier.barrier_original
#print DefinableGradient.Barrier.BarrierStatement

-- 2.59 (nri:s2:noreturn)
#check @DefinableGradient.Barrier.no_return_original
#print axioms DefinableGradient.Barrier.no_return_original
example : DefinableGradient.Barrier.NoReturnStatement := DefinableGradient.Barrier.no_return_original
#print DefinableGradient.Barrier.NoReturnStatement

-- 3.2 (lem:access)
#check @DefinableGradient.accessed_width
#print axioms DefinableGradient.accessed_width

-- 3.5 (lem:family)
#check @DefinableGradient.family_restriction_and_convergence
#print axioms DefinableGradient.family_restriction_and_convergence

-- 3.6 (lem:width-restriction)
#check @DefinableGradient.NormalChart.width_restriction_original
#print axioms DefinableGradient.NormalChart.width_restriction_original
example : DefinableGradient.NormalChart.WidthRestrictionStatement := DefinableGradient.NormalChart.width_restriction_original
#print DefinableGradient.NormalChart.WidthRestrictionStatement

-- 3.8 (lem:clearance)
#check @DefinableGradient.NormalChart.clearance_original
#print axioms DefinableGradient.NormalChart.clearance_original
example : DefinableGradient.NormalChart.PersistenceStatement := DefinableGradient.NormalChart.clearance_original
#print DefinableGradient.NormalChart.PersistenceStatement

-- 3.10 (lem:rows)
#check @DefinableGradient.NormalChart.differential_rows_original
#print axioms DefinableGradient.NormalChart.differential_rows_original
example : DefinableGradient.NormalChart.DifferentialRowsStatement := DefinableGradient.NormalChart.differential_rows_original
#print DefinableGradient.NormalChart.DifferentialRowsStatement

-- 3.11 (nri:freezing)
#check @DefinableGradient.NormalChart.freezing_original
#print axioms DefinableGradient.NormalChart.freezing_original
example : DefinableGradient.NormalChart.FreezingStatement := DefinableGradient.NormalChart.freezing_original
#print DefinableGradient.NormalChart.FreezingStatement

-- 3.13 (nri:glorder:dual)
#check @DefinableGradient.NormalChart.change_base_original
#print axioms DefinableGradient.NormalChart.change_base_original
example : DefinableGradient.NormalChart.ChangeBaseStatement := DefinableGradient.NormalChart.change_base_original
#print DefinableGradient.NormalChart.ChangeBaseStatement

-- 3.15 (lem:disk-jet)
#check @DefinableGradient.NormalChart.disk_jet_original
#print axioms DefinableGradient.NormalChart.disk_jet_original
example : DefinableGradient.NormalChart.DiskJetStatement := DefinableGradient.NormalChart.disk_jet_original
#print DefinableGradient.NormalChart.DiskJetStatement

-- 3.16 (lem:disk-metric)
#check @DefinableGradient.NormalChart.disk_metric_original
#print axioms DefinableGradient.NormalChart.disk_metric_original
example : DefinableGradient.NormalChart.DiskMetricStatement := DefinableGradient.NormalChart.disk_metric_original
#print DefinableGradient.NormalChart.DiskMetricStatement

-- 3.17 (lem:disk-rows)
#check @DefinableGradient.NormalChart.disk_rows_original
#print axioms DefinableGradient.NormalChart.disk_rows_original
example : DefinableGradient.NormalChart.DiskRowsStatement := DefinableGradient.NormalChart.disk_rows_original
#print DefinableGradient.NormalChart.DiskRowsStatement

-- 3.19 (lem:minimum)
#check @DefinableGradient.Minimum.selection_on_compact_sublevel
#print axioms DefinableGradient.Minimum.selection_on_compact_sublevel

-- 3.21 (lem:level-choice)
#check @DefinableGradient.Levels.level_choice_original
#print axioms DefinableGradient.Levels.level_choice_original
example : DefinableGradient.Levels.LevelChoiceStatement := DefinableGradient.Levels.level_choice_original
#print DefinableGradient.Levels.LevelChoiceStatement

-- 3.23 (lem:level-chain)
#check @DefinableGradient.Levels.level_chain_original
#print axioms DefinableGradient.Levels.level_chain_original
example : DefinableGradient.Levels.LevelChainStatement := DefinableGradient.Levels.level_chain_original
#print DefinableGradient.Levels.LevelChainStatement

-- 3.24 (lem:band-cells)
#check @DefinableGradient.Levels.band_cells_original
#print axioms DefinableGradient.Levels.band_cells_original
example : DefinableGradient.Levels.BandCellsStatement := DefinableGradient.Levels.band_cells_original
#print DefinableGradient.Levels.BandCellsStatement

-- 3.25 (lem:bands)
#check @DefinableGradient.Levels.bands_original
#print axioms DefinableGradient.Levels.bands_original
example : DefinableGradient.Levels.BandsStatement := DefinableGradient.Levels.bands_original
#print DefinableGradient.Levels.BandsStatement

-- 3.28 (lem:work-square)
#check @DefinableGradient.Levels.work_square_original
#print axioms DefinableGradient.Levels.work_square_original
example : DefinableGradient.Levels.WorkSquareStatement := DefinableGradient.Levels.work_square_original
#print DefinableGradient.Levels.WorkSquareStatement

-- 3.29 (lem:work-primitive)
#check @DefinableGradient.Levels.work_primitive_original
#print axioms DefinableGradient.Levels.work_primitive_original
example : DefinableGradient.Levels.WorkPrimitiveStatement := DefinableGradient.Levels.work_primitive_original
#print DefinableGradient.Levels.WorkPrimitiveStatement

-- 3.30 (nri:tilted:strict)
#check @DefinableGradient.Levels.strict_original
#print axioms DefinableGradient.Levels.strict_original
example : DefinableGradient.Levels.StrictStatement := DefinableGradient.Levels.strict_original
#print DefinableGradient.Levels.StrictStatement

-- 3.32 (nri:tilted:order)
#check @DefinableGradient.Levels.work_order_original
#print axioms DefinableGradient.Levels.work_order_original
example : DefinableGradient.Levels.WorkOrderStatement := DefinableGradient.Levels.work_order_original
#print DefinableGradient.Levels.WorkOrderStatement

-- 3.33 (lem:s3-lift)
#check @DefinableGradient.Visits.vertical_original
#print axioms DefinableGradient.Visits.vertical_original
example : DefinableGradient.Visits.VerticalStatement := DefinableGradient.Visits.vertical_original
#print DefinableGradient.Visits.VerticalStatement

-- 3.35 (nri:r3:good)
#check @DefinableGradient.NormalChart.finite_exceptional_original
#print axioms DefinableGradient.NormalChart.finite_exceptional_original
example : DefinableGradient.NormalChart.FiniteExceptionalStatement := DefinableGradient.NormalChart.finite_exceptional_original
#print DefinableGradient.NormalChart.FiniteExceptionalStatement

-- 3.36 (lem:s3-grid)
#check @DefinableGradient.Grid.local_to_diameter
#print axioms DefinableGradient.Grid.local_to_diameter

-- 3.37 (nri:debit)
#check @DefinableGradient.Visits.cost_original
#print axioms DefinableGradient.Visits.cost_original
example : DefinableGradient.Visits.CostStatement := DefinableGradient.Visits.cost_original
#print DefinableGradient.Visits.CostStatement

-- 3.39 (lem:s3-visits)
#check @DefinableGradient.Visits.transfer
#print axioms DefinableGradient.Visits.transfer
example : DefinableGradient.Visits.TransferStatement := DefinableGradient.Visits.transfer
#print DefinableGradient.Visits.TransferStatement

-- 3.40 (nri:glorder:toll)
#check @DefinableGradient.Visits.toll_original
#print axioms DefinableGradient.Visits.toll_original
example : DefinableGradient.Visits.TollStatement := DefinableGradient.Visits.toll_original
#print DefinableGradient.Visits.TollStatement

-- 3.41 (lem:s3-work)
#check @DefinableGradient.Visits.work_original
#print axioms DefinableGradient.Visits.work_original
example : DefinableGradient.Visits.WorkStatement := DefinableGradient.Visits.work_original
#print DefinableGradient.Visits.WorkStatement

-- 3.42 (nri:fi:boundary)
#check @DefinableGradient.Visits.boundary_original
#print axioms DefinableGradient.Visits.boundary_original
example : DefinableGradient.Visits.BoundaryStatement := DefinableGradient.Visits.boundary_original
#print DefinableGradient.Visits.BoundaryStatement

-- 4.2 (lem:exterior-visits)
#check @DefinableGradient.Excursions.visits_original
#print axioms DefinableGradient.Excursions.visits_original
example : DefinableGradient.Excursions.VisitsStatement := DefinableGradient.Excursions.visits_original
#print DefinableGradient.Excursions.VisitsStatement

-- 4.3 (lem:exterior)
#check @DefinableGradient.Excursions.exterior_original
#print axioms DefinableGradient.Excursions.exterior_original
example : DefinableGradient.Excursions.ExteriorStatement := DefinableGradient.Excursions.exterior_original
#print DefinableGradient.Excursions.ExteriorStatement

-- 4.4 (lem:polar-type)
#check @DefinableGradient.Excursions.polar_tests_original
#print axioms DefinableGradient.Excursions.polar_tests_original
example : DefinableGradient.Excursions.PolarTestsStatement := DefinableGradient.Excursions.polar_tests_original
#print DefinableGradient.Excursions.PolarTestsStatement

-- 4.5 (nri:glorder:transfer)
#check @DefinableGradient.Excursions.transfer_original
#print axioms DefinableGradient.Excursions.transfer_original
example : DefinableGradient.Excursions.TransferStatement := DefinableGradient.Excursions.transfer_original
#print DefinableGradient.Excursions.TransferStatement

-- 4.7 (lem:sphere-field)
#check @DefinableGradient.Polar.comparison_original
#print axioms DefinableGradient.Polar.comparison_original
example : DefinableGradient.Polar.ComparisonStatement := DefinableGradient.Polar.comparison_original
#print DefinableGradient.Polar.ComparisonStatement

-- 4.8 (nri:polar)
#check @DefinableGradient.Polar.order_original
#print axioms DefinableGradient.Polar.order_original
example : DefinableGradient.Polar.OrderStatement := DefinableGradient.Polar.order_original
#print DefinableGradient.Polar.OrderStatement

-- 4.9 (lem:annulus-transfer)
#check @DefinableGradient.Lift.annulus_original
#print axioms DefinableGradient.Lift.annulus_original
example : DefinableGradient.Lift.AnnulusStatement := DefinableGradient.Lift.annulus_original
#print DefinableGradient.Lift.AnnulusStatement

-- 4.11 (nri:pk:lift)
#check @DefinableGradient.Lift.lift_original
#print axioms DefinableGradient.Lift.lift_original
example : DefinableGradient.Lift.LiftStatement := DefinableGradient.Lift.lift_original
#print DefinableGradient.Lift.LiftStatement

-- 4.12 (nri:rows)
#check @DefinableGradient.Lift.rows_original
#print axioms DefinableGradient.Lift.rows_original
example : DefinableGradient.Lift.RowsStatement := DefinableGradient.Lift.rows_original
#print DefinableGradient.Lift.RowsStatement

-- 5.2 (lem:cap-components)
#check @DefinableGradient.Bands.components_original
#print axioms DefinableGradient.Bands.components_original
example : DefinableGradient.Bands.ComponentsStatement := DefinableGradient.Bands.components_original
#print DefinableGradient.Bands.ComponentsStatement

-- 5.3 (lem:cap-extension)
#check @DefinableGradient.Cap.cap_extension_original
#print axioms DefinableGradient.Cap.cap_extension_original
example : DefinableGradient.Cap.CapExtensionStatement := DefinableGradient.Cap.cap_extension_original
#print DefinableGradient.Cap.CapExtensionStatement

-- 5.4 (lem:cap-atlas)
#check @DefinableGradient.Bands.cap_atlas_original
#print axioms DefinableGradient.Bands.cap_atlas_original
example : DefinableGradient.Bands.CapAtlasStatement := DefinableGradient.Bands.cap_atlas_original
#print DefinableGradient.Bands.CapAtlasStatement

-- 5.6 (lem:cap-limits)
#check @DefinableGradient.Bands.recover_band_original
#print axioms DefinableGradient.Bands.recover_band_original
example : DefinableGradient.Bands.RecoveryStatement := DefinableGradient.Bands.recover_band_original
#print DefinableGradient.Bands.RecoveryStatement

-- 5.8 (lem:cap-controls)
#check @DefinableGradient.Bands.controls_original
#print axioms DefinableGradient.Bands.controls_original
example : DefinableGradient.Bands.ControlsStatement := DefinableGradient.Bands.controls_original
#print DefinableGradient.Bands.ControlsStatement

-- 5.10 (lem:cap-tests)
#check @DefinableGradient.Bands.decisions_original
#print axioms DefinableGradient.Bands.decisions_original
example : DefinableGradient.Bands.DecisionsStatement := DefinableGradient.Bands.decisions_original
#print DefinableGradient.Bands.DecisionsStatement

-- 5.12 (lem:cap-square)
#check @DefinableGradient.Bands.square_original
#print axioms DefinableGradient.Bands.square_original
example : DefinableGradient.Bands.SquareStatement := DefinableGradient.Bands.square_original
#print DefinableGradient.Bands.SquareStatement

-- 5.13 (nri:cap:sign)
#check @DefinableGradient.Bands.downward_original
#print axioms DefinableGradient.Bands.downward_original
example : DefinableGradient.Bands.DownwardStatement := DefinableGradient.Bands.downward_original
#print DefinableGradient.Bands.DownwardStatement

-- 5.14 (nri:speed)
#check @DefinableGradient.Bands.speed_original
#print axioms DefinableGradient.Bands.speed_original
example : DefinableGradient.Bands.SpeedStatement := DefinableGradient.Bands.speed_original
#print DefinableGradient.Bands.SpeedStatement

-- 5.15 (nri:cap:end)
#check @DefinableGradient.Bands.passage_original
#print axioms DefinableGradient.Bands.passage_original
example : DefinableGradient.Bands.PassageStatement := DefinableGradient.Bands.passage_original
#print DefinableGradient.Bands.PassageStatement

-- 5.16 (lem:cap-hessian)
#check @DefinableGradient.Cap.cap_hessian_original
#print axioms DefinableGradient.Cap.cap_hessian_original
example : DefinableGradient.Cap.CapHessianStatement := DefinableGradient.Cap.cap_hessian_original
#print DefinableGradient.Cap.CapHessianStatement

-- 5.18 (nri:detect)
#check @DefinableGradient.Bands.detection_original
#print axioms DefinableGradient.Bands.detection_original
example : DefinableGradient.Bands.DetectionStatement := DefinableGradient.Bands.detection_original
#print DefinableGradient.Bands.DetectionStatement

-- 5.19 (nri:separator)
#check @DefinableGradient.Bands.separation_original
#print axioms DefinableGradient.Bands.separation_original
example : DefinableGradient.Bands.SeparationStatement := DefinableGradient.Bands.separation_original
#print DefinableGradient.Bands.SeparationStatement

-- 6.1 (lem:return-legs)
#check @DefinableGradient.Return.return_legs_original
#print axioms DefinableGradient.Return.return_legs_original
example : DefinableGradient.Return.ReturnLegsStatement := DefinableGradient.Return.return_legs_original
#print DefinableGradient.Return.ReturnLegsStatement

-- 6.2 (nri:legs)
#check @DefinableGradient.Return.both_legs_original
#print axioms DefinableGradient.Return.both_legs_original
example : DefinableGradient.Return.BothLegsStatement := DefinableGradient.Return.both_legs_original
#print DefinableGradient.Return.BothLegsStatement

-- 6.3 (nri:centralmeasure)
#check @DefinableGradient.Return.central_measure_original
#print axioms DefinableGradient.Return.central_measure_original
example : DefinableGradient.Return.CentralMeasureStatement := DefinableGradient.Return.central_measure_original
#print DefinableGradient.Return.CentralMeasureStatement

-- 6.4 (nri:central)
#check @DefinableGradient.Return.central_original
#print axioms DefinableGradient.Return.central_original
example : DefinableGradient.Return.CentralStatement := DefinableGradient.Return.central_original
#print DefinableGradient.Return.CentralStatement

-- 6.5 (lem:return-work)
#check @DefinableGradient.Return.return_work_original
#print axioms DefinableGradient.Return.return_work_original
example : DefinableGradient.Return.ReturnWorkStatement := DefinableGradient.Return.return_work_original
#print DefinableGradient.Return.ReturnWorkStatement

-- 6.6 (nri:height)
#check @DefinableGradient.Return.height_original
#print axioms DefinableGradient.Return.height_original
example : DefinableGradient.Return.HeightStatement := DefinableGradient.Return.height_original
#print DefinableGradient.Return.HeightStatement

-- 6.7 (lem:return-cuts)
#check @DefinableGradient.Return.return_cuts_original
#print axioms DefinableGradient.Return.return_cuts_original
example : DefinableGradient.Return.ReturnCutsStatement := DefinableGradient.Return.return_cuts_original
#print DefinableGradient.Return.ReturnCutsStatement

-- 6.8 (prop:return)
#check @DefinableGradient.Polar.Exclusion.exclusion_original
#print axioms DefinableGradient.Polar.Exclusion.exclusion_original
example : DefinableGradient.Polar.ExclusionStatement := DefinableGradient.Polar.Exclusion.exclusion_original
#print DefinableGradient.Polar.ExclusionStatement

-- 7.1 (lem:open-limit)
#check @DefinableGradient.open_limit_original
#print axioms DefinableGradient.open_limit_original
example : DefinableGradient.OpenLimitStatement := DefinableGradient.open_limit_original
#print DefinableGradient.OpenLimitStatement

-- 7.2 (lem:open-cluster)
#check @DefinableGradient.open_cluster_original
#print axioms DefinableGradient.open_cluster_original
example : DefinableGradient.OpenClusterStatement := DefinableGradient.open_cluster_original
#print DefinableGradient.OpenClusterStatement

-- 7.3 (nri:annular)
#check @DefinableGradient.annular_original
#print axioms DefinableGradient.annular_original
example : DefinableGradient.AnnularIncidenceStatement := DefinableGradient.annular_original
#print DefinableGradient.AnnularIncidenceStatement

-- 7.4 (lem:exterior-decay)
#check @DefinableGradient.exterior_decay_original
#print axioms DefinableGradient.exterior_decay_original
example : DefinableGradient.ExteriorDecayStatement := DefinableGradient.exterior_decay_original
#print DefinableGradient.ExteriorDecayStatement

-- 8.2 (nri:clocks)
#check @DefinableGradient.Observations.clocks_original
#print axioms DefinableGradient.Observations.clocks_original
example : DefinableGradient.Observations.ClocksStatement := DefinableGradient.Observations.clocks_original
#print DefinableGradient.Observations.ClocksStatement

-- 8.4 (lem:obs-pieces)
#check @DefinableGradient.Observations.observation_pieces_original
#print axioms DefinableGradient.Observations.observation_pieces_original
example : DefinableGradient.Observations.ObservationPiecesStatement := DefinableGradient.Observations.observation_pieces_original
#print DefinableGradient.Observations.ObservationPiecesStatement

-- 8.5 (nri:variation)
#check @DefinableGradient.Observations.variation_original
#print axioms DefinableGradient.Observations.variation_original
example : DefinableGradient.Observations.VariationStatement := DefinableGradient.Observations.variation_original
#print DefinableGradient.Observations.VariationStatement

-- 8.6 (cor:obs-blocks)
#check @DefinableGradient.Observations.block_variation_original
#print axioms DefinableGradient.Observations.block_variation_original
example : DefinableGradient.Observations.BlockVariationStatement := DefinableGradient.Observations.block_variation_original
#print DefinableGradient.Observations.BlockVariationStatement

-- 8.7 (nri:unit-tangent)
#check @DefinableGradient.Observations.tangents_original
#print axioms DefinableGradient.Observations.tangents_original
example : DefinableGradient.Observations.TangentsStatement := DefinableGradient.Observations.tangents_original
#print DefinableGradient.Observations.TangentsStatement

-- 8.8 (nri:allwidths)
#check @DefinableGradient.Observations.all_widths_original
#print axioms DefinableGradient.Observations.all_widths_original
example : DefinableGradient.Observations.AllWidthsStatement := DefinableGradient.Observations.all_widths_original
#print DefinableGradient.Observations.AllWidthsStatement

-- 9.1 (prop:smooth-crossings)
#check @DefinableGradient.Examples.smooth_crossings_original
#print axioms DefinableGradient.Examples.smooth_crossings_original
example : DefinableGradient.Examples.SmoothCrossingsStatement := DefinableGradient.Examples.smooth_crossings_original
#print DefinableGradient.Examples.SmoothCrossingsStatement

-- 9.3 (lem:shear)
#check @DefinableGradient.Shear.shear_original
#print axioms DefinableGradient.Shear.shear_original

-- 9.4 (nri:holderexample)
#check @DefinableGradient.Examples.holder_projection_original
#print axioms DefinableGradient.Examples.holder_projection_original
example : DefinableGradient.Examples.HolderExampleStatement := DefinableGradient.Examples.holder_projection_original
#print DefinableGradient.Examples.HolderExampleStatement

-- 9.5 (prop:flat-shear)
#check @DefinableGradient.Examples.flat_shear_original
#print axioms DefinableGradient.Examples.flat_shear_original
example : DefinableGradient.Examples.FlatShearStatement := DefinableGradient.Examples.flat_shear_original
#print DefinableGradient.Examples.FlatShearStatement

-- 9.6 (prop:metric)
#check @DefinableGradient.Examples.escape_original
#print axioms DefinableGradient.Examples.escape_original
example : DefinableGradient.Examples.EscapeMetricStatement := DefinableGradient.Examples.escape_original
#print DefinableGradient.Examples.EscapeMetricStatement

set_option pp.all true
#check @DefinableGradient.euclidean_original
#check @DefinableGradient.local_incidence_original
#check @DefinableGradient.ambient_original
#check @DefinableGradient.decay_at_endpoint
#check @DefinableGradient.Weight.weighted_speed_original
#check @DefinableGradient.Blocks.counting_constant_pieces
#check @DefinableGradient.block_original
#check @DefinableGradient.Blocks.block_partition
#check @DefinableGradient.Blocks.incidence_on_tail
#check @DefinableGradient.point_reference_original
#check @DefinableGradient.Fourth.rank_two_reference
#check @DefinableGradient.Time.maximal_extension
#check @DefinableGradient.Time.recurrence
#check @DefinableGradient.Boundary.avoidance_original
#check @DefinableGradient.Time.compact_filter
#check @DefinableGradient.Time.observation_limit
#check @DefinableGradient.Time.block_limit
#check @DefinableGradient.Extension.graph_extension
#check @DefinableGradient.graph_arc_original
#check @DefinableGradient.graph_cover_original
#check @DefinableGradient.scalar_contact
#check @DefinableGradient.ScalarCounts.scalar_crossing_original
#check @DefinableGradient.Time.direction_scale
#check @DefinableGradient.graph_lower_original
#check @DefinableGradient.minimal_graph_original
#check @DefinableGradient.NormalChart.chart_inverse_original
#check @DefinableGradient.NormalChart.metric_frame_original
#check @DefinableGradient.NormalChart.chart_transfer_original
#check @DefinableGradient.start_original
#check @DefinableGradient.Rotation.rotate
#check @DefinableGradient.rank_reduction_original
#check @DefinableGradient.Unary.differentiation_original
#check @DefinableGradient.Unary.unary_original
#check @DefinableGradient.Barrier.quadratic_original
#check @DefinableGradient.Barrier.angular_original
#check @DefinableGradient.Time.connected_zero_set
#check @DefinableGradient.Barrier.barrier_original
#check @DefinableGradient.Barrier.no_return_original
#check @DefinableGradient.accessed_width
#check @DefinableGradient.family_restriction_and_convergence
#check @DefinableGradient.NormalChart.width_restriction_original
#check @DefinableGradient.NormalChart.clearance_original
#check @DefinableGradient.NormalChart.differential_rows_original
#check @DefinableGradient.NormalChart.freezing_original
#check @DefinableGradient.NormalChart.change_base_original
#check @DefinableGradient.NormalChart.disk_jet_original
#check @DefinableGradient.NormalChart.disk_metric_original
#check @DefinableGradient.NormalChart.disk_rows_original
#check @DefinableGradient.Minimum.selection_on_compact_sublevel
#check @DefinableGradient.Levels.level_choice_original
#check @DefinableGradient.Levels.level_chain_original
#check @DefinableGradient.Levels.band_cells_original
#check @DefinableGradient.Levels.bands_original
#check @DefinableGradient.Levels.work_square_original
#check @DefinableGradient.Levels.work_primitive_original
#check @DefinableGradient.Levels.strict_original
#check @DefinableGradient.Levels.work_order_original
#check @DefinableGradient.Visits.vertical_original
#check @DefinableGradient.NormalChart.finite_exceptional_original
#check @DefinableGradient.Grid.local_to_diameter
#check @DefinableGradient.Visits.cost_original
#check @DefinableGradient.Visits.transfer
#check @DefinableGradient.Visits.toll_original
#check @DefinableGradient.Visits.work_original
#check @DefinableGradient.Visits.boundary_original
#check @DefinableGradient.Excursions.visits_original
#check @DefinableGradient.Excursions.exterior_original
#check @DefinableGradient.Excursions.polar_tests_original
#check @DefinableGradient.Excursions.transfer_original
#check @DefinableGradient.Polar.comparison_original
#check @DefinableGradient.Polar.order_original
#check @DefinableGradient.Lift.annulus_original
#check @DefinableGradient.Lift.lift_original
#check @DefinableGradient.Lift.rows_original
#check @DefinableGradient.Bands.components_original
#check @DefinableGradient.Cap.cap_extension_original
#check @DefinableGradient.Bands.cap_atlas_original
#check @DefinableGradient.Bands.recover_band_original
#check @DefinableGradient.Bands.controls_original
#check @DefinableGradient.Bands.decisions_original
#check @DefinableGradient.Bands.square_original
#check @DefinableGradient.Bands.downward_original
#check @DefinableGradient.Bands.speed_original
#check @DefinableGradient.Bands.passage_original
#check @DefinableGradient.Cap.cap_hessian_original
#check @DefinableGradient.Bands.detection_original
#check @DefinableGradient.Bands.separation_original
#check @DefinableGradient.Return.return_legs_original
#check @DefinableGradient.Return.both_legs_original
#check @DefinableGradient.Return.central_measure_original
#check @DefinableGradient.Return.central_original
#check @DefinableGradient.Return.return_work_original
#check @DefinableGradient.Return.height_original
#check @DefinableGradient.Return.return_cuts_original
#check @DefinableGradient.Polar.Exclusion.exclusion_original
#check @DefinableGradient.open_limit_original
#check @DefinableGradient.open_cluster_original
#check @DefinableGradient.annular_original
#check @DefinableGradient.exterior_decay_original
#check @DefinableGradient.Observations.clocks_original
#check @DefinableGradient.Observations.observation_pieces_original
#check @DefinableGradient.Observations.variation_original
#check @DefinableGradient.Observations.block_variation_original
#check @DefinableGradient.Observations.tangents_original
#check @DefinableGradient.Observations.all_widths_original
#check @DefinableGradient.Examples.smooth_crossings_original
#check @DefinableGradient.Shear.shear_original
#check @DefinableGradient.Examples.holder_projection_original
#check @DefinableGradient.Examples.flat_shear_original
#check @DefinableGradient.Examples.escape_original
#print DefinableGradient.EuclideanIncidenceStatement
#print DefinableGradient.LocalIncidenceStatement
#print DefinableGradient.AmbientIncidenceStatement
#print DefinableGradient.BlockAssertionStatement
#print DefinableGradient.PointReferenceStatement
#print DefinableGradient.AvoidanceStatement
#print DefinableGradient.GraphArcStatement
#print DefinableGradient.GraphCoverStatement
#print DefinableGradient.ScalarCrossingStatement
#print DefinableGradient.GraphLowerStatement
#print DefinableGradient.MinimalGraphStatement
#print DefinableGradient.NormalChart.InverseStatement
#print DefinableGradient.NormalChart.FrameStatement
#print DefinableGradient.NormalChart.TransferStatement
#print DefinableGradient.StartStatement
#print DefinableGradient.RankReductionStatement
#print DefinableGradient.DifferentiationStatement
#print DefinableGradient.UnaryStatement
#print DefinableGradient.Barrier.QuadraticStatement
#print DefinableGradient.Barrier.AngularStatement
#print DefinableGradient.Barrier.BarrierStatement
#print DefinableGradient.Barrier.NoReturnStatement
#print DefinableGradient.NormalChart.WidthRestrictionStatement
#print DefinableGradient.NormalChart.PersistenceStatement
#print DefinableGradient.NormalChart.DifferentialRowsStatement
#print DefinableGradient.NormalChart.FreezingStatement
#print DefinableGradient.NormalChart.ChangeBaseStatement
#print DefinableGradient.NormalChart.DiskJetStatement
#print DefinableGradient.NormalChart.DiskMetricStatement
#print DefinableGradient.NormalChart.DiskRowsStatement
#print DefinableGradient.Levels.LevelChoiceStatement
#print DefinableGradient.Levels.LevelChainStatement
#print DefinableGradient.Levels.BandCellsStatement
#print DefinableGradient.Levels.BandsStatement
#print DefinableGradient.Levels.WorkSquareStatement
#print DefinableGradient.Levels.WorkPrimitiveStatement
#print DefinableGradient.Levels.StrictStatement
#print DefinableGradient.Levels.WorkOrderStatement
#print DefinableGradient.Visits.VerticalStatement
#print DefinableGradient.NormalChart.FiniteExceptionalStatement
#print DefinableGradient.Visits.CostStatement
#print DefinableGradient.Visits.TransferStatement
#print DefinableGradient.Visits.TollStatement
#print DefinableGradient.Visits.WorkStatement
#print DefinableGradient.Visits.BoundaryStatement
#print DefinableGradient.Excursions.VisitsStatement
#print DefinableGradient.Excursions.ExteriorStatement
#print DefinableGradient.Excursions.PolarTestsStatement
#print DefinableGradient.Excursions.TransferStatement
#print DefinableGradient.Polar.ComparisonStatement
#print DefinableGradient.Polar.OrderStatement
#print DefinableGradient.Lift.AnnulusStatement
#print DefinableGradient.Lift.LiftStatement
#print DefinableGradient.Lift.RowsStatement
#print DefinableGradient.Bands.ComponentsStatement
#print DefinableGradient.Cap.CapExtensionStatement
#print DefinableGradient.Bands.CapAtlasStatement
#print DefinableGradient.Bands.RecoveryStatement
#print DefinableGradient.Bands.ControlsStatement
#print DefinableGradient.Bands.DecisionsStatement
#print DefinableGradient.Bands.SquareStatement
#print DefinableGradient.Bands.DownwardStatement
#print DefinableGradient.Bands.SpeedStatement
#print DefinableGradient.Bands.PassageStatement
#print DefinableGradient.Cap.CapHessianStatement
#print DefinableGradient.Bands.DetectionStatement
#print DefinableGradient.Bands.SeparationStatement
#print DefinableGradient.Return.ReturnLegsStatement
#print DefinableGradient.Return.BothLegsStatement
#print DefinableGradient.Return.CentralMeasureStatement
#print DefinableGradient.Return.CentralStatement
#print DefinableGradient.Return.ReturnWorkStatement
#print DefinableGradient.Return.HeightStatement
#print DefinableGradient.Return.ReturnCutsStatement
#print DefinableGradient.Polar.ExclusionStatement
#print DefinableGradient.OpenLimitStatement
#print DefinableGradient.OpenClusterStatement
#print DefinableGradient.AnnularIncidenceStatement
#print DefinableGradient.ExteriorDecayStatement
#print DefinableGradient.Observations.ClocksStatement
#print DefinableGradient.Observations.ObservationPiecesStatement
#print DefinableGradient.Observations.VariationStatement
#print DefinableGradient.Observations.BlockVariationStatement
#print DefinableGradient.Observations.TangentsStatement
#print DefinableGradient.Observations.AllWidthsStatement
#print DefinableGradient.Examples.SmoothCrossingsStatement
#print DefinableGradient.Examples.HolderExampleStatement
#print DefinableGradient.Examples.FlatShearStatement
#print DefinableGradient.Examples.EscapeMetricStatement

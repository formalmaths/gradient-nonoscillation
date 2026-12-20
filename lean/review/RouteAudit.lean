import DefinableGradient
import Lean

/- Read-only inspection of checked constants. This file adds no declarations.
   Extract the project-local constants in the types and bodies of named
   results and their auxiliaries. The public axiom audit is separate. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut queue := #[`DefinableGradient.euclidean_original,
    `DefinableGradient.local_incidence_original,
    `DefinableGradient.ambient_original,
    `DefinableGradient.decay_at_endpoint,
    `DefinableGradient.Weight.weighted_speed_original,
    `DefinableGradient.Blocks.counting_constant_pieces,
    `DefinableGradient.block_original,
    `DefinableGradient.Blocks.block_partition,
    `DefinableGradient.Blocks.incidence_on_tail,
    `DefinableGradient.point_reference_original,
    `DefinableGradient.Fourth.rank_two_reference,
    `DefinableGradient.Time.maximal_extension,
    `DefinableGradient.Time.recurrence,
    `DefinableGradient.Boundary.avoidance_original,
    `DefinableGradient.Time.compact_filter,
    `DefinableGradient.Time.observation_limit,
    `DefinableGradient.Time.block_limit,
    `DefinableGradient.Extension.graph_extension,
    `DefinableGradient.graph_arc_original,
    `DefinableGradient.graph_cover_original,
    `DefinableGradient.scalar_contact,
    `DefinableGradient.ScalarCounts.scalar_crossing_original,
    `DefinableGradient.Time.direction_scale,
    `DefinableGradient.graph_lower_original,
    `DefinableGradient.minimal_graph_original,
    `DefinableGradient.NormalChart.chart_inverse_original,
    `DefinableGradient.NormalChart.metric_frame_original,
    `DefinableGradient.NormalChart.chart_transfer_original,
    `DefinableGradient.start_original,
    `DefinableGradient.Rotation.rotate,
    `DefinableGradient.rank_reduction_original,
    `DefinableGradient.Unary.differentiation_original,
    `DefinableGradient.Unary.unary_original,
    `DefinableGradient.Barrier.quadratic_original,
    `DefinableGradient.Barrier.angular_original,
    `DefinableGradient.Time.connected_zero_set,
    `DefinableGradient.Barrier.barrier_original,
    `DefinableGradient.Barrier.no_return_original,
    `DefinableGradient.accessed_width,
    `DefinableGradient.family_restriction_and_convergence,
    `DefinableGradient.NormalChart.width_restriction_original,
    `DefinableGradient.NormalChart.clearance_original,
    `DefinableGradient.NormalChart.differential_rows_original,
    `DefinableGradient.NormalChart.freezing_original,
    `DefinableGradient.NormalChart.change_base_original,
    `DefinableGradient.NormalChart.disk_jet_original,
    `DefinableGradient.NormalChart.disk_metric_original,
    `DefinableGradient.NormalChart.disk_rows_original,
    `DefinableGradient.Minimum.selection_on_compact_sublevel,
    `DefinableGradient.Levels.level_choice_original,
    `DefinableGradient.Levels.level_chain_original,
    `DefinableGradient.Levels.band_cells_original,
    `DefinableGradient.Levels.bands_original,
    `DefinableGradient.Levels.work_square_original,
    `DefinableGradient.Levels.work_primitive_original,
    `DefinableGradient.Levels.strict_original,
    `DefinableGradient.Levels.work_order_original,
    `DefinableGradient.Visits.vertical_original,
    `DefinableGradient.NormalChart.finite_exceptional_original,
    `DefinableGradient.Grid.local_to_diameter,
    `DefinableGradient.Visits.cost_original,
    `DefinableGradient.Visits.transfer,
    `DefinableGradient.Visits.toll_original,
    `DefinableGradient.Visits.work_original,
    `DefinableGradient.Visits.boundary_original,
    `DefinableGradient.Excursions.visits_original,
    `DefinableGradient.Excursions.exterior_original,
    `DefinableGradient.Excursions.polar_tests_original,
    `DefinableGradient.Excursions.transfer_original,
    `DefinableGradient.Polar.comparison_original,
    `DefinableGradient.Polar.order_original,
    `DefinableGradient.Lift.annulus_original,
    `DefinableGradient.Lift.lift_original,
    `DefinableGradient.Lift.rows_original,
    `DefinableGradient.Bands.components_original,
    `DefinableGradient.Cap.cap_extension_original,
    `DefinableGradient.Bands.cap_atlas_original,
    `DefinableGradient.Bands.recover_band_original,
    `DefinableGradient.Bands.controls_original,
    `DefinableGradient.Bands.decisions_original,
    `DefinableGradient.Bands.square_original,
    `DefinableGradient.Bands.downward_original,
    `DefinableGradient.Bands.speed_original,
    `DefinableGradient.Bands.passage_original,
    `DefinableGradient.Cap.cap_hessian_original,
    `DefinableGradient.Bands.detection_original,
    `DefinableGradient.Bands.separation_original,
    `DefinableGradient.Return.return_legs_original,
    `DefinableGradient.Return.both_legs_original,
    `DefinableGradient.Return.central_measure_original,
    `DefinableGradient.Return.central_original,
    `DefinableGradient.Return.return_work_original,
    `DefinableGradient.Return.height_original,
    `DefinableGradient.Return.return_cuts_original,
    `DefinableGradient.Polar.Exclusion.exclusion_original,
    `DefinableGradient.open_limit_original,
    `DefinableGradient.open_cluster_original,
    `DefinableGradient.annular_original,
    `DefinableGradient.exterior_decay_original,
    `DefinableGradient.Observations.clocks_original,
    `DefinableGradient.Observations.observation_pieces_original,
    `DefinableGradient.Observations.variation_original,
    `DefinableGradient.Observations.block_variation_original,
    `DefinableGradient.Observations.tangents_original,
    `DefinableGradient.Observations.all_widths_original,
    `DefinableGradient.Examples.smooth_crossings_original,
    `DefinableGradient.Shear.shear_original,
    `DefinableGradient.Examples.holder_projection_original,
    `DefinableGradient.Examples.flat_shear_original,
    `DefinableGradient.Examples.escape_original,
    `DefinableGradient.minimal_of_sign_graphs,
    `DefinableGradient.start_of_sign_graphs,
    `DefinableGradient.block_without_graph_cover,
    `DefinableGradient.main_without_graph_cover]
  let mut seen : NameSet := {}
  for _ in [:4096] do
    let mut news := #[]
    for c in queue do
      unless seen.contains c do
        seen := seen.insert c
        let some info := env.checked.get.find? c | throwError "missing {c}"
        let mut d := info.type.getUsedConstants
        match info with
        | .defnInfo v => d := d ++ v.value.getUsedConstants
        | .thmInfo v => d := d ++ v.value.getUsedConstants
        | .opaqueInfo v => d := d ++ v.value.getUsedConstants
        | .inductInfo v => d := d ++ v.ctors.toArray
        | _ => pure ()
        let mut deps : NameSet := {}
        for n in d do
          if n.getRoot == `DefinableGradient ||
              (n.getRoot == `_private && n.toString.contains "DefinableGradient") then
            deps := deps.insert n
            news := news.push n
        IO.println ("node " ++ (toJson (c.toString :: deps.toList.map Name.toString)).compress)
    queue := news
    if queue.isEmpty then break
  unless queue.isEmpty do throwError "incomplete inspection"

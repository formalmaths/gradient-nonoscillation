import DefinableGradient
import Lean

/- Read-only inspection of checked constants. This file adds no declarations.
   Extract the project-local constants in the types and bodies of named
   results and their auxiliaries. The public axiom audit is separate. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut queue := #[`DefinableGradient.KP.tight_pieces,
    `DefinableGradient.graph_cover_original,
    `DefinableGradient.KP.Standard.arcs,
    `DefinableGradient.KP.graph_pieces,
    `DefinableGradient.KP.FullArc.graphK,
    `DefinableGradient.KP.application,
    `DefinableGradient.KP.before,
    `DefinableGradient.KP.FullArc,
    `DefinableGradient.KP.FullArc.short,
    `DefinableGradient.KP.before_append,
    `DefinableGradient.KP.FullArc.inherit,
    `DefinableGradient.KP.Standard.graph_arc,
    `DefinableGradient.KP.axes_near,
    `DefinableGradient.KP.axes_isometries,
    `DefinableGradient.KP.axes_bound,
    `DefinableGradient.KP.region,
    `DefinableGradient.KP.mem_region,
    `DefinableGradient.KP.Band.base_def,
    `DefinableGradient.KP.lower_def,
    `DefinableGradient.KP.upper_def,
    `DefinableGradient.KP.proposition14_zero,
    `DefinableGradient.KP.Height,
    `DefinableGradient.KP.Band,
    `DefinableGradient.KP.Standard,
    `DefinableGradient.KP.LRegular,
    `DefinableGradient.KP.QuasiConvex,
    `DefinableGradient.KP.Lemma11,
    `DefinableGradient.KP.Embedded,
    `DefinableGradient.KP.Stratifies,
    `DefinableGradient.KP.fiber,
    `DefinableGradient.KP.Proposition14,
    `DefinableGradient.KP.clamp_graph,
    `DefinableGradient.KP.clamp_max,
    `DefinableGradient.KP.clamp_min,
    `DefinableGradient.KP.clamp_full,
    `DefinableGradient.KP.clamp_above,
    `DefinableGradient.KP.clamp_below,
    `DefinableGradient.KP.clamp_between,
    `DefinableGradient.KP.coincide,
    `DefinableGradient.KP.base_dense,
    `DefinableGradient.KP.sheet_height,
    `DefinableGradient.KP.lift_controlled,
    `DefinableGradient.KP.Exact,
    `DefinableGradient.KP.union_def,
    `DefinableGradient.KP.standard_point,
    `DefinableGradient.KP.exact_finite,
    `DefinableGradient.KP.Piece,
    `DefinableGradient.KP.Height.enlarge,
    `DefinableGradient.KP.Band.enlarge,
    `DefinableGradient.KP.Standard.enlarge,
    `DefinableGradient.KP.Height.prefix,
    `DefinableGradient.KP.Standard.stack,
    `DefinableGradient.KP.drop_of_no_patch,
    `DefinableGradient.KP.induction_exact,
    `DefinableGradient.KP.optional_height,
    `DefinableGradient.KP.dense_open_band,
    `DefinableGradient.KP.dense_piece_rotate,
    `DefinableGradient.KP.interior_dense,
    `DefinableGradient.KP.Piece.rotate,
    `DefinableGradient.KP.interval_band,
    `DefinableGradient.KP.rotate_band_eq,
    `DefinableGradient.KP.Piece.band_lift,
    `DefinableGradient.KP.Height.of_open_local,
    `DefinableGradient.KP.Height.restrict,
    `DefinableGradient.KP.Height.rotate,
    `DefinableGradient.KP.height_lipschitz,
    `DefinableGradient.KP.lift_norm_sq,
    `DefinableGradient.KP.lift_constant,
    `DefinableGradient.KP.lift_lipschitz,
    `DefinableGradient.KP.length_of_lipschitz,
    `DefinableGradient.KP.block_axes,
    `DefinableGradient.KP.Piece.section,
    `DefinableGradient.KP.line_interval_band,
    `DefinableGradient.KP.interval_piece,
    `DefinableGradient.KP.line_dense,
    `DefinableGradient.KP.meet_sections,
    `DefinableGradient.KP.remove_patches,
    `DefinableGradient.KP.proposition14_needed,
    `DefinableGradient.KP.patch_bound,
    `DefinableGradient.KP.append_def,
    `DefinableGradient.KP.height_def,
    `DefinableGradient.KP.slope,
    `DefinableGradient.KP.Band.lift,
    `DefinableGradient.KP.interval_def,
    `DefinableGradient.KP.Standard.path,
    `DefinableGradient.KP.Standard.whitney,
    `DefinableGradient.KP.mem_cylinder_union,
    `DefinableGradient.KP.singleton_no_cylinders,
    `DefinableGradient.KP.rotated_singleton_no_cylinders,
    `DefinableGradient.KP.singleton_cell,
    `DefinableGradient.KP.forced_piece,
    `DefinableGradient.KP.sheet,
    `DefinableGradient.KP.controlled,
    `DefinableGradient.KP.sheet_def,
    `DefinableGradient.KP.controlled_def,
    `DefinableGradient.KP.sheet_image,
    `DefinableGradient.KP.select_exact,
    `DefinableGradient.KP.dimension_insert_zero,
    `DefinableGradient.KP.Band.patch,
    `DefinableGradient.KP.Standard.patch,
    `DefinableGradient.KP.fiber_zero,
    `DefinableGradient.KP.select_cells,
    `DefinableGradient.KP.thin_sheets,
    `DefinableGradient.KP.axis_sheets,
    `DefinableGradient.KP.sheets,
    `DefinableGradient.KP.hasFDerivWithinAt_of_eqOn_tangentCone,
    `DefinableGradient.KP.height_iff_tangent]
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

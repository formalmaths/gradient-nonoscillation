import DefinableGradient

#print DefinableGradient.Levels.BandsStatement
#print DefinableGradient.Levels.Bands
#print DefinableGradient.Levels.Chain
#print DefinableGradient.Levels.Pieces
#print DefinableGradient.Levels.Profile
#check @DefinableGradient.Levels.EnergyBands.at_fixed
#print axioms DefinableGradient.Levels.EnergyBands.at_fixed
#check @DefinableGradient.Levels.EnergyBands.reparametrized
#print axioms DefinableGradient.Levels.EnergyBands.reparametrized
#check @DefinableGradient.Levels.EnergyBands.coordinate
#print axioms DefinableGradient.Levels.EnergyBands.coordinate
#check @DefinableGradient.Levels.EnergyBands.coordinate_order
#print axioms DefinableGradient.Levels.EnergyBands.coordinate_order
#check @DefinableGradient.Levels.EnergyBands.band_cover
#print axioms DefinableGradient.Levels.EnergyBands.band_cover
#check @DefinableGradient.Levels.EnergyBands.trace_row
#print axioms DefinableGradient.Levels.EnergyBands.trace_row
#check @DefinableGradient.Levels.EnergyBands.triple_regular
#print axioms DefinableGradient.Levels.EnergyBands.triple_regular
#check @DefinableGradient.Levels.EnergyBands.zero_slices
#print axioms DefinableGradient.Levels.EnergyBands.zero_slices
#check @DefinableGradient.Levels.EnergyBands.coordinate_derivative
#print axioms DefinableGradient.Levels.EnergyBands.coordinate_derivative
#check @DefinableGradient.Levels.EnergyBands.data_def
#print axioms DefinableGradient.Levels.EnergyBands.data_def
#check @DefinableGradient.Levels.EnergyBands.slice_map
#print axioms DefinableGradient.Levels.EnergyBands.slice_map
#check @DefinableGradient.Levels.EnergyBands.horizontal
#print axioms DefinableGradient.Levels.EnergyBands.horizontal
#check @DefinableGradient.Levels.EnergyBands.exceptional
#print axioms DefinableGradient.Levels.EnergyBands.exceptional
#check @DefinableGradient.Levels.EnergyBands.invertible_real
#print axioms DefinableGradient.Levels.EnergyBands.invertible_real
#check @DefinableGradient.Levels.EnergyBands.implicit_height
#print axioms DefinableGradient.Levels.EnergyBands.implicit_height
#check @DefinableGradient.Levels.EnergyBands.height
#print axioms DefinableGradient.Levels.EnergyBands.height
#check @DefinableGradient.Levels.EnergyBands.span
#print axioms DefinableGradient.Levels.EnergyBands.span
#check @DefinableGradient.Levels.EnergyBands.increasing
#print axioms DefinableGradient.Levels.EnergyBands.increasing
#check @DefinableGradient.Levels.EnergyBands.span_bound
#print axioms DefinableGradient.Levels.EnergyBands.span_bound
#check @DefinableGradient.Levels.EnergyBands.unit_domain
#print axioms DefinableGradient.Levels.EnergyBands.unit_domain
#check @DefinableGradient.Levels.EnergyBands.inverse_def
#print axioms DefinableGradient.Levels.EnergyBands.inverse_def
#check @DefinableGradient.Levels.EnergyBands.graph_iff
#print axioms DefinableGradient.Levels.EnergyBands.graph_iff
#check @DefinableGradient.Levels.EnergyBands.base_projection
#print axioms DefinableGradient.Levels.EnergyBands.base_projection
#check @DefinableGradient.Levels.EnergyBands.signed_def
#print axioms DefinableGradient.Levels.EnergyBands.signed_def
#check @DefinableGradient.Levels.EnergyBands.signed_maps
#print axioms DefinableGradient.Levels.EnergyBands.signed_maps
#check @DefinableGradient.Levels.bands_original
#print axioms DefinableGradient.Levels.bands_original
#check @DefinableGradient.Levels.EnergyBands.parameter
#print axioms DefinableGradient.Levels.EnergyBands.parameter
#check @DefinableGradient.Levels.EnergyBands.parameter_def
#print axioms DefinableGradient.Levels.EnergyBands.parameter_def
#check @DefinableGradient.Levels.EnergyBands.domain
#print axioms DefinableGradient.Levels.EnergyBands.domain
#check @DefinableGradient.Levels.EnergyBands.size
#print axioms DefinableGradient.Levels.EnergyBands.size
#check @DefinableGradient.Levels.EnergyBands.data
#print axioms DefinableGradient.Levels.EnergyBands.data
#check @DefinableGradient.Levels.EnergyBands.initial
#print axioms DefinableGradient.Levels.EnergyBands.initial
#check @DefinableGradient.Levels.EnergyBands.initial_bound
#print axioms DefinableGradient.Levels.EnergyBands.initial_bound
#check @DefinableGradient.Levels.EnergyBands.product_chain
#print axioms DefinableGradient.Levels.EnergyBands.product_chain
#check @DefinableGradient.Levels.EnergyBands.profile_data
#print axioms DefinableGradient.Levels.EnergyBands.profile_data
#check @DefinableGradient.Levels.EnergyBands.speed
#print axioms DefinableGradient.Levels.EnergyBands.speed
#check @DefinableGradient.Levels.EnergyBands.interval_range
#print axioms DefinableGradient.Levels.EnergyBands.interval_range
#check @DefinableGradient.Levels.EnergyBands.height_range
#print axioms DefinableGradient.Levels.EnergyBands.height_range
#check @DefinableGradient.Levels.EnergyBands.solve
#print axioms DefinableGradient.Levels.EnergyBands.solve
#check @DefinableGradient.Levels.EnergyBands.vertical
#print axioms DefinableGradient.Levels.EnergyBands.vertical
#check @DefinableGradient.Levels.EnergyBands.energy_def
#print axioms DefinableGradient.Levels.EnergyBands.energy_def
#check @DefinableGradient.Levels.EnergyBands.band_unit
#print axioms DefinableGradient.Levels.EnergyBands.band_unit
example : DefinableGradient.Levels.BandsStatement := DefinableGradient.Levels.bands_original
set_option pp.all true
#check @DefinableGradient.Levels.EnergyBands.at_fixed
#check @DefinableGradient.Levels.EnergyBands.reparametrized
#check @DefinableGradient.Levels.EnergyBands.coordinate
#check @DefinableGradient.Levels.EnergyBands.coordinate_order
#check @DefinableGradient.Levels.EnergyBands.band_cover
#check @DefinableGradient.Levels.EnergyBands.trace_row
#check @DefinableGradient.Levels.EnergyBands.triple_regular
#check @DefinableGradient.Levels.EnergyBands.zero_slices
#check @DefinableGradient.Levels.EnergyBands.coordinate_derivative
#check @DefinableGradient.Levels.EnergyBands.data_def
#check @DefinableGradient.Levels.EnergyBands.slice_map
#check @DefinableGradient.Levels.EnergyBands.horizontal
#check @DefinableGradient.Levels.EnergyBands.exceptional
#check @DefinableGradient.Levels.EnergyBands.invertible_real
#check @DefinableGradient.Levels.EnergyBands.implicit_height
#check @DefinableGradient.Levels.EnergyBands.height
#check @DefinableGradient.Levels.EnergyBands.span
#check @DefinableGradient.Levels.EnergyBands.increasing
#check @DefinableGradient.Levels.EnergyBands.span_bound
#check @DefinableGradient.Levels.EnergyBands.unit_domain
#check @DefinableGradient.Levels.EnergyBands.inverse_def
#check @DefinableGradient.Levels.EnergyBands.graph_iff
#check @DefinableGradient.Levels.EnergyBands.base_projection
#check @DefinableGradient.Levels.EnergyBands.signed_def
#check @DefinableGradient.Levels.EnergyBands.signed_maps
#check @DefinableGradient.Levels.bands_original
#check @DefinableGradient.Levels.EnergyBands.parameter
#check @DefinableGradient.Levels.EnergyBands.parameter_def
#check @DefinableGradient.Levels.EnergyBands.domain
#check @DefinableGradient.Levels.EnergyBands.size
#check @DefinableGradient.Levels.EnergyBands.data
#check @DefinableGradient.Levels.EnergyBands.initial
#check @DefinableGradient.Levels.EnergyBands.initial_bound
#check @DefinableGradient.Levels.EnergyBands.product_chain
#check @DefinableGradient.Levels.EnergyBands.profile_data
#check @DefinableGradient.Levels.EnergyBands.speed
#check @DefinableGradient.Levels.EnergyBands.interval_range
#check @DefinableGradient.Levels.EnergyBands.height_range
#check @DefinableGradient.Levels.EnergyBands.solve
#check @DefinableGradient.Levels.EnergyBands.vertical
#check @DefinableGradient.Levels.EnergyBands.energy_def
#check @DefinableGradient.Levels.EnergyBands.band_unit
#print DefinableGradient.Levels.BandsStatement
#print DefinableGradient.Levels.Bands
#print DefinableGradient.Levels.Chain
#print DefinableGradient.Levels.Pieces
#print DefinableGradient.Levels.Profile

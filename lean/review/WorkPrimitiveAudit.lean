import DefinableGradient

#print DefinableGradient.Levels.WorkPrimitiveStatement
#print DefinableGradient.Levels.Uniform
#print DefinableGradient.Levels.Density
#print DefinableGradient.Levels.primitive
#check @DefinableGradient.Levels.WorkPrimitive.mesh_close
#print axioms DefinableGradient.Levels.WorkPrimitive.mesh_close
#check @DefinableGradient.Levels.WorkPrimitive.cauchy
#print axioms DefinableGradient.Levels.WorkPrimitive.cauchy
#check @DefinableGradient.Levels.WorkPrimitive.oscillation
#print axioms DefinableGradient.Levels.WorkPrimitive.oscillation
#check @DefinableGradient.Levels.WorkPrimitive.cell
#print axioms DefinableGradient.Levels.WorkPrimitive.cell
#check @DefinableGradient.Levels.WorkPrimitive.complete
#print axioms DefinableGradient.Levels.WorkPrimitive.complete
#check @DefinableGradient.Levels.WorkPrimitive.components_uniform
#print axioms DefinableGradient.Levels.WorkPrimitive.components_uniform
#check @DefinableGradient.Levels.WorkPrimitive.component_interval
#print axioms DefinableGradient.Levels.WorkPrimitive.component_interval
#check @DefinableGradient.Levels.WorkPrimitive.cutoff
#print axioms DefinableGradient.Levels.WorkPrimitive.cutoff
#check @DefinableGradient.Levels.WorkPrimitive.continuous
#print axioms DefinableGradient.Levels.WorkPrimitive.continuous
#check @DefinableGradient.Levels.WorkPrimitive.interval_data
#print axioms DefinableGradient.Levels.WorkPrimitive.interval_data
#check @DefinableGradient.Levels.WorkPrimitive.vertical_bound
#print axioms DefinableGradient.Levels.WorkPrimitive.vertical_bound
#check @DefinableGradient.Levels.WorkPrimitive.endpoints
#print axioms DefinableGradient.Levels.WorkPrimitive.endpoints
#check @DefinableGradient.Levels.WorkPrimitive.common_interval
#print axioms DefinableGradient.Levels.WorkPrimitive.common_interval
#check @DefinableGradient.Levels.WorkPrimitive.extend_open_bound
#print axioms DefinableGradient.Levels.WorkPrimitive.extend_open_bound
#check @DefinableGradient.Levels.WorkPrimitive.packed_density
#print axioms DefinableGradient.Levels.WorkPrimitive.packed_density
#check @DefinableGradient.Levels.WorkPrimitive.moving_family
#print axioms DefinableGradient.Levels.WorkPrimitive.moving_family
#check @DefinableGradient.Levels.WorkPrimitive.integrable
#print axioms DefinableGradient.Levels.WorkPrimitive.integrable
#check @DefinableGradient.Levels.WorkPrimitive.increments
#print axioms DefinableGradient.Levels.WorkPrimitive.increments
#check @DefinableGradient.Levels.WorkPrimitive.segment_variation
#print axioms DefinableGradient.Levels.WorkPrimitive.segment_variation
#check @DefinableGradient.Levels.WorkPrimitive.interval_variation
#print axioms DefinableGradient.Levels.WorkPrimitive.interval_variation
#check @DefinableGradient.Levels.WorkPrimitive.long_interval
#print axioms DefinableGradient.Levels.WorkPrimitive.long_interval
#check @DefinableGradient.Levels.WorkPrimitive.limit
#print axioms DefinableGradient.Levels.WorkPrimitive.limit
#check @DefinableGradient.Levels.WorkPrimitive.superlevels
#print axioms DefinableGradient.Levels.WorkPrimitive.superlevels
#check @DefinableGradient.Levels.WorkPrimitive.mass_upper
#print axioms DefinableGradient.Levels.WorkPrimitive.mass_upper
#check @DefinableGradient.Levels.WorkPrimitive.mid
#print axioms DefinableGradient.Levels.WorkPrimitive.mid
#check @DefinableGradient.Levels.WorkPrimitive.mesh
#print axioms DefinableGradient.Levels.WorkPrimitive.mesh
#check @DefinableGradient.Levels.WorkPrimitive.midpoint
#print axioms DefinableGradient.Levels.WorkPrimitive.midpoint
#check @DefinableGradient.Levels.WorkPrimitive.approx
#print axioms DefinableGradient.Levels.WorkPrimitive.approx
#check @DefinableGradient.Levels.work_primitive_original
#print axioms DefinableGradient.Levels.work_primitive_original
#check @DefinableGradient.Levels.WorkPrimitive.horizontal_continuous
#print axioms DefinableGradient.Levels.WorkPrimitive.horizontal_continuous
#check @DefinableGradient.Levels.WorkPrimitive.payment
#print axioms DefinableGradient.Levels.WorkPrimitive.payment
#check @DefinableGradient.Levels.WorkPrimitive.restricted
#print axioms DefinableGradient.Levels.WorkPrimitive.restricted
#check @DefinableGradient.Levels.WorkPrimitive.rows
#print axioms DefinableGradient.Levels.WorkPrimitive.rows
#check @DefinableGradient.Levels.WorkPrimitive.scalar_cauchy
#print axioms DefinableGradient.Levels.WorkPrimitive.scalar_cauchy
#check @DefinableGradient.Levels.WorkPrimitive.samples
#print axioms DefinableGradient.Levels.WorkPrimitive.samples
#check @DefinableGradient.Levels.WorkPrimitive.strip
#print axioms DefinableGradient.Levels.WorkPrimitive.strip
#check @DefinableGradient.Levels.WorkPrimitive.sum_components
#print axioms DefinableGradient.Levels.WorkPrimitive.sum_components
#check @DefinableGradient.Levels.WorkPrimitive.graph_family
#print axioms DefinableGradient.Levels.WorkPrimitive.graph_family
#check @DefinableGradient.Levels.WorkPrimitive.finite_uniform
#print axioms DefinableGradient.Levels.WorkPrimitive.finite_uniform
#check @DefinableGradient.Levels.WorkPrimitive.variation
#print axioms DefinableGradient.Levels.WorkPrimitive.variation
#check @DefinableGradient.Levels.WorkPrimitive.derivative_test
#print axioms DefinableGradient.Levels.WorkPrimitive.derivative_test
#check @DefinableGradient.Levels.WorkPrimitive.weight_def
#print axioms DefinableGradient.Levels.WorkPrimitive.weight_def
example : DefinableGradient.Levels.WorkPrimitiveStatement := DefinableGradient.Levels.work_primitive_original
set_option pp.all true
#check @DefinableGradient.Levels.WorkPrimitive.mesh_close
#check @DefinableGradient.Levels.WorkPrimitive.cauchy
#check @DefinableGradient.Levels.WorkPrimitive.oscillation
#check @DefinableGradient.Levels.WorkPrimitive.cell
#check @DefinableGradient.Levels.WorkPrimitive.complete
#check @DefinableGradient.Levels.WorkPrimitive.components_uniform
#check @DefinableGradient.Levels.WorkPrimitive.component_interval
#check @DefinableGradient.Levels.WorkPrimitive.cutoff
#check @DefinableGradient.Levels.WorkPrimitive.continuous
#check @DefinableGradient.Levels.WorkPrimitive.interval_data
#check @DefinableGradient.Levels.WorkPrimitive.vertical_bound
#check @DefinableGradient.Levels.WorkPrimitive.endpoints
#check @DefinableGradient.Levels.WorkPrimitive.common_interval
#check @DefinableGradient.Levels.WorkPrimitive.extend_open_bound
#check @DefinableGradient.Levels.WorkPrimitive.packed_density
#check @DefinableGradient.Levels.WorkPrimitive.moving_family
#check @DefinableGradient.Levels.WorkPrimitive.integrable
#check @DefinableGradient.Levels.WorkPrimitive.increments
#check @DefinableGradient.Levels.WorkPrimitive.segment_variation
#check @DefinableGradient.Levels.WorkPrimitive.interval_variation
#check @DefinableGradient.Levels.WorkPrimitive.long_interval
#check @DefinableGradient.Levels.WorkPrimitive.limit
#check @DefinableGradient.Levels.WorkPrimitive.superlevels
#check @DefinableGradient.Levels.WorkPrimitive.mass_upper
#check @DefinableGradient.Levels.WorkPrimitive.mid
#check @DefinableGradient.Levels.WorkPrimitive.mesh
#check @DefinableGradient.Levels.WorkPrimitive.midpoint
#check @DefinableGradient.Levels.WorkPrimitive.approx
#check @DefinableGradient.Levels.work_primitive_original
#check @DefinableGradient.Levels.WorkPrimitive.horizontal_continuous
#check @DefinableGradient.Levels.WorkPrimitive.payment
#check @DefinableGradient.Levels.WorkPrimitive.restricted
#check @DefinableGradient.Levels.WorkPrimitive.rows
#check @DefinableGradient.Levels.WorkPrimitive.scalar_cauchy
#check @DefinableGradient.Levels.WorkPrimitive.samples
#check @DefinableGradient.Levels.WorkPrimitive.strip
#check @DefinableGradient.Levels.WorkPrimitive.sum_components
#check @DefinableGradient.Levels.WorkPrimitive.graph_family
#check @DefinableGradient.Levels.WorkPrimitive.finite_uniform
#check @DefinableGradient.Levels.WorkPrimitive.variation
#check @DefinableGradient.Levels.WorkPrimitive.derivative_test
#check @DefinableGradient.Levels.WorkPrimitive.weight_def
#print DefinableGradient.Levels.WorkPrimitiveStatement
#print DefinableGradient.Levels.Uniform
#print DefinableGradient.Levels.Density
#print DefinableGradient.Levels.primitive

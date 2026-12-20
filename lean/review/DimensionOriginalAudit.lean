import DefinableGradient

#print DefinableGradient.FrontierDimensionStatement
#print DefinableGradient.AvoidanceStatement
#check @DefinableGradient.Boundary.same_indicator
#print axioms DefinableGradient.Boundary.same_indicator
#check @DefinableGradient.Boundary.avoidance_original
#print axioms DefinableGradient.Boundary.avoidance_original
#check @DefinableGradient.Boundary.full_in_cover
#print axioms DefinableGradient.Boundary.full_in_cover
#check @DefinableGradient.Boundary.frontier_thin
#print axioms DefinableGradient.Boundary.frontier_thin
#check @DefinableGradient.Boundary.dimension_original
#print axioms DefinableGradient.Boundary.dimension_original
#check @DefinableGradient.Boundary.interval_cover
#print axioms DefinableGradient.Boundary.interval_cover
#check @DefinableGradient.Boundary.interval_test
#print axioms DefinableGradient.Boundary.interval_test
example : DefinableGradient.FrontierDimensionStatement := DefinableGradient.Boundary.dimension_original
example : DefinableGradient.AvoidanceStatement := DefinableGradient.Boundary.avoidance_original
set_option pp.all true
#check @DefinableGradient.Boundary.same_indicator
#check @DefinableGradient.Boundary.avoidance_original
#check @DefinableGradient.Boundary.full_in_cover
#check @DefinableGradient.Boundary.frontier_thin
#check @DefinableGradient.Boundary.dimension_original
#check @DefinableGradient.Boundary.interval_cover
#check @DefinableGradient.Boundary.interval_test
#print DefinableGradient.FrontierDimensionStatement
#print DefinableGradient.AvoidanceStatement

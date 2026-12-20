import DefinableGradient

#print DefinableGradient.Lift.LiftStatement
#print DefinableGradient.Lift.Jet
#print DefinableGradient.Lift.Cover
#check @DefinableGradient.Lift.Sample.projection_column
#print axioms DefinableGradient.Lift.Sample.projection_column
#check @DefinableGradient.Lift.Sample.projection_smooth
#print axioms DefinableGradient.Lift.Sample.projection_smooth
#check @DefinableGradient.Lift.Sample.projection_def
#print axioms DefinableGradient.Lift.Sample.projection_def
#check @DefinableGradient.Lift.lift_original
#print axioms DefinableGradient.Lift.lift_original
#check @DefinableGradient.Lift.Sample.lifted_product
#print axioms DefinableGradient.Lift.Sample.lifted_product
example : DefinableGradient.Lift.LiftStatement := DefinableGradient.Lift.lift_original
set_option pp.all true
#check @DefinableGradient.Lift.Sample.projection_column
#check @DefinableGradient.Lift.Sample.projection_smooth
#check @DefinableGradient.Lift.Sample.projection_def
#check @DefinableGradient.Lift.lift_original
#check @DefinableGradient.Lift.Sample.lifted_product
#print DefinableGradient.Lift.LiftStatement
#print DefinableGradient.Lift.Jet
#print DefinableGradient.Lift.Cover

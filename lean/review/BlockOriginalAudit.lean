import DefinableGradient

#print DefinableGradient.BlockAssertionStatement
#print DefinableGradient.PointReferenceStatement
#print DefinableGradient.OpenLimitStatement
#check @DefinableGradient.block_original
#print axioms DefinableGradient.block_original
#check @DefinableGradient.point_reference_original
#print axioms DefinableGradient.point_reference_original
#check @DefinableGradient.open_limit_original
#print axioms DefinableGradient.open_limit_original
example : DefinableGradient.BlockAssertionStatement := DefinableGradient.block_original
example : DefinableGradient.PointReferenceStatement := DefinableGradient.point_reference_original
example : DefinableGradient.OpenLimitStatement := DefinableGradient.open_limit_original
set_option pp.all true
#check @DefinableGradient.block_original
#check @DefinableGradient.point_reference_original
#check @DefinableGradient.open_limit_original
#print DefinableGradient.BlockAssertionStatement
#print DefinableGradient.PointReferenceStatement
#print DefinableGradient.OpenLimitStatement

import DefinableGradient

#print DefinableGradient.Return.ReturnCutsStatement
#check @DefinableGradient.Return.Cut.retained_def
#print axioms DefinableGradient.Return.Cut.retained_def
#check @DefinableGradient.Return.Cut.between
#print axioms DefinableGradient.Return.Cut.between
#check @DefinableGradient.Return.return_cuts_original
#print axioms DefinableGradient.Return.return_cuts_original
#check @DefinableGradient.Return.Cut.stack
#print axioms DefinableGradient.Return.Cut.stack
#check @DefinableGradient.Return.Cut.strips
#print axioms DefinableGradient.Return.Cut.strips
#check @DefinableGradient.Return.Cut.limits
#print axioms DefinableGradient.Return.Cut.limits
example : DefinableGradient.Return.ReturnCutsStatement := DefinableGradient.Return.return_cuts_original
set_option pp.all true
#check @DefinableGradient.Return.Cut.retained_def
#check @DefinableGradient.Return.Cut.between
#check @DefinableGradient.Return.return_cuts_original
#check @DefinableGradient.Return.Cut.stack
#check @DefinableGradient.Return.Cut.strips
#check @DefinableGradient.Return.Cut.limits
#print DefinableGradient.Return.ReturnCutsStatement

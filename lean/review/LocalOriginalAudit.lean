import DefinableGradient
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 10000000

#print DefinableGradient.LocalIncidenceStatement
#check @DefinableGradient.local_image_closure_original
#print axioms DefinableGradient.local_image_closure_original
#check @DefinableGradient.local_incidence_original
#print axioms DefinableGradient.local_incidence_original
example : DefinableGradient.LocalIncidenceStatement := DefinableGradient.local_incidence_original
set_option pp.all true
#check @DefinableGradient.local_image_closure_original
#check @DefinableGradient.local_incidence_original
#print DefinableGradient.LocalIncidenceStatement

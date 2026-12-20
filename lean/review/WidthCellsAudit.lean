import DefinableGradient

#print DefinableGradient.NormalChart.WidthRestrictionStatement
#check @DefinableGradient.NormalChart.Normal.select_cell
#print axioms DefinableGradient.NormalChart.Normal.select_cell
#check @DefinableGradient.NormalChart.Normal.open_trace
#print axioms DefinableGradient.NormalChart.Normal.open_trace
#check @DefinableGradient.NormalChart.Normal.width_cell
#print axioms DefinableGradient.NormalChart.Normal.width_cell
#check @DefinableGradient.NormalChart.width_restriction_original
#print axioms DefinableGradient.NormalChart.width_restriction_original
example : DefinableGradient.NormalChart.WidthRestrictionStatement := DefinableGradient.NormalChart.width_restriction_original
set_option pp.all true
#check @DefinableGradient.NormalChart.Normal.select_cell
#check @DefinableGradient.NormalChart.Normal.open_trace
#check @DefinableGradient.NormalChart.Normal.width_cell
#check @DefinableGradient.NormalChart.width_restriction_original
#print DefinableGradient.NormalChart.WidthRestrictionStatement

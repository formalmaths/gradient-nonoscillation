import DefinableGradient
open DefinableGradient DefinableGradient.NormalChart
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 10000000
#print FrameData
#print FrameStatement
#print Time.IsTimeFilter
#print Time.HasLimit
#print CompleteOpenType
#print MetricValues
#print AnnularBound
#check @frame_restriction
#check @rank_of_graph_frame
#check @Polar.canonicalField
#check @BlockRanks.ReducedChart.data
#check @block_of_five
#check @main_of_five
#check @metric_frame
#check @rank_of_minimal
#check @block_without_frame
#check @main_without_frame
#print axioms metric_frame
#print axioms rank_of_minimal
#print axioms block_without_frame
#print axioms main_without_frame
#print GraphCoverStatement
#print ScalarCounts.SignGraphsStatement
#print Polar.OrderStatement
#print Polar.ExclusionStatement
#print AnnularIncidenceStatement
#print AmbientIncidenceStatement
#print EuclideanIncidenceStatement
#print LocalIncidenceStatement
#check @width_origin
#print ScalarCounts.SignGraphs
#print BlockRanks.ReducedChart
#print Excursions.Data
#print Polar.Field
#print rank_of_minimal
#print block_without_frame
#print main_without_frame
set_option pp.all true
set_option pp.explicit true
#check @metric_frame
#check @rank_of_minimal
#check @block_without_frame
#check @main_without_frame
#check @FrameData.mk
#print FrameStatement

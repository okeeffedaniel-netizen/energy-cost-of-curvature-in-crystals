import CrystalLean.Theorem10

/- Inspect the exact proposition, both forms of the conclusion, the
holonomy definitions, and the principal internal steps of the proof.
This file introduces no theorem or hypothesis. -/
open CrystalLean.Classification
open CrystalLean.Classification.Polytope
open CrystalLean.Classification.ModelUnfolding
set_option pp.universes false

#check theorem_10_1
#print axioms theorem_10_1
#check theorem_10_1_explicit
#print axioms theorem_10_1_explicit
#check three_families_at
#print axioms three_families_at

#print E
#print FiniteHull
#print Compatible
#print CommonFrameAt
#print regularBoundary
#print skeleton
#print Edge
#print OrientedFrame
#print Triad
#print frameVectors
#print tangentMatrix
#print CrystalLean.Faithfulness.G3
#print SmoothArc
#print PiecewiseSmooth
#print ChartTransport
#print InCharts
#print unfoldProduct
#print FoldChart.transport
#print Listed
#print Model
#print BoxGraph.brick
#print SimplexModelHull.region
#print PrismModelHull.region

#check FiniteHull.regular_iff
#check FoldChart.intrinsic_ball
#print axioms FoldChart.intrinsic_ball
#check FoldChart.transition_local
#check FiniteHull.unique_transport
#check FiniteHull.join_regular
#check RidgeWalk.realize_smooth
#check ChartTransport.g3_iff
#check common_frame_iff
#check compatible_iff_facets
#check FiniteHull.edgeFans
#check Frames.measured_edges
#check VertexSection.triangle_count
#check exists_angle_transform
#check CrystalLean.Census.weighted_triangle
#check VertexSection.weighted_polygon
#check VertexSection.vertex_bound
#check Ordered.valence
#check Ordered.sharp_five
#check Frames.classify
#check Listed.paths
#print theorem_10_1


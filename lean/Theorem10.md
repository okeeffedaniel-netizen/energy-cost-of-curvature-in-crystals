# Theorem 10.1 | Three families

**Lean verification note**  
Daniel O’Keeffe, *The Full 3D Theory*, version 2 of 28 December 2026  
[Manuscript statement](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/blob/a560b8fc7a1be0819d691e816b35324fe4971347/sections/part2.tex#L115-L117) · [Common-frame definition](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/blob/a560b8fc7a1be0819d691e816b35324fe4971347/sections/intro.tex#L33-L37)

## What Lean checks

For every convex polytope with nonempty interior in Euclidean four-space, compatibility holds if and only if the polytope is similar to one of the three stated models.

```lean
theorem theorem_10_1 (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Compatible P ↔ Listed P
```

The namespace is `CrystalLean.Classification.Polytope`. The file `CrystalLean/Theorem10.lean` also proves `theorem_10_1_explicit`, which spells out the regions. The similarities take the form $x\mapsto o+Q(sx)$, with $s>0$ and $Q$ orthogonal, including orientation-reversing maps.

| Model | Defining conditions |
| --- | --- |
| Box | Each of the four coordinates lies between zero and an independently chosen positive length. |
| Right simplex | All four coordinates are nonnegative and sum to at most one. |
| Disphenoid prism | The first three coordinates satisfy $\lvert y\rvert\le x\le\min(z,1-z)$. The last lies in $[0,L]$ for any $L>0$. |

The theorem has exactly two hypotheses. A finite convex hull need not be simple. No graph, list of facets, classification of vertices, spherical covering, deficit bound or compatible choice of frames is supplied as a hypothesis.

## Matching the geometric statement

The regular boundary is the frontier with the vertices and closed edges removed. At a regular base point choose an incident facet to identify the tangent plane. Choose a single orthonormal tangent frame whose three vectors followed by the outward normal have determinant one. Every piecewise smooth loop based there must have holonomy in the determinant-one signed permutation group in this same frame.

The formalisation uses the paper’s flat unfolding description of parallel transport. Each regular point has an intrinsic ball isometric to a ball in a three-dimensional tangent space. For the intrinsic distance, the infimum runs over continuous paths on the full boundary, including paths leaving the chart. Chart transitions are locally affine isometries. Parallel vectors are constant in a flat chart. The linear parts of changes of chart give transport across a subdivision. Lean proves existence and uniqueness, so the choice of subdivision cannot change the loop test.

Each finite ridge walk is realised by a path of smooth pieces. The ridge graph is connected, so the common-frame property at one regular base point implies the corresponding property at all regular base points. Conversely, coherent facet triads give a common frame even for arbitrary continuous chart loops. There is no separate formal comparison with a general smooth-manifold construction of the Levi-Civita connection.

## How the proof closes the earlier gaps

The proof constructs the circuits of facets around edges. At a vertex it uses the weighted angle argument below in place of the branched covering of Lemma 8.6. The covering and its area identity remain separate claims in the full manuscript.

### 1. Cut transversely to an edge

Project displacements from one endpoint orthogonally off the edge direction. A linear form exposing the edge vanishes on that direction and is positive on all other vertex displacements. Normalise the nonzero projections to level one of this form. Their convex hull is a polygon. Its sides correspond bijectively to the incident facets. The opening of each facet is the angle at zero between the endpoints of its side.

Join the origin to the sides of the $m$-gon to form $m$ lateral triangles. At each polygon vertex the two lateral angles together strictly exceed the planar corner. Equality in the angular triangle inequality would require a straight corner or the ray to the origin to lie in the span of the side directions. Exposure rules out the first case. The level one condition rules out the second. The sum of the openings is therefore strictly less than $m\pi-(m-2)\pi=2\pi$.

Each opening is positive. Following the sides in cyclic order gives a sequence of actual unfolding maps with matching transverse rays. The product gives the rotation law for the angular deficit. In a compatible frame this yields the six combinations of squared axis length and deficit below.

### 2. Count triangles by height

At a vertex with $n$ outgoing edges, cut the tangent cone by a positive level plane. The resulting vertices represent the outgoing rays. Each incident facet gives a polygon with $m$ vertices, hence $m-2$ triangles when triangulated from one vertex. Write $N$ for the total number of triangles.

Choose a linear height separating the normalised rays, with no zero relative heights on their transverse polygons. At a ray other than the highest and lowest, there are directions of both higher and lower height. Walking around its transverse polygon, the relative height changes sign at least twice. These changes give two distinct incident facets straddling the ray’s height. In a polygon only the vertices other than the highest and lowest can contribute. Summing by rays and by polygons gives $2(n-2)\le N$.

### 3. Give each corner an exact weight

Put $\alpha=\arccos(1/\sqrt3)$. Since $\alpha/\pi$ is irrational, there exists a rational-linear map $L:\mathbb R\to\mathbb R$ with $L(\pi)=180$ and $L(\alpha)=52$. The value 52 is chosen exactly. It does not approximate the angle in degrees. We apply $L$ only to **equalities of sums** and prove the transformed inequalities separately.

For a projected angle $\theta$ at a primitive cubic axis of squared length $a$, assign $L(\theta)/w(a)$, with $w(1)=9$, $w(2)=6$, $w(3)=8$. At a ray with deficit $\beta$ the sum is $L(2\pi-\beta)/w(a)$.

| Squared length | Deficit | Sum at the ray |
| ---: | ---: | ---: |
| 1 | π/2 | 30 |
| 1 | π | 20 |
| 1 | 3π/2 | 10 |
| 2 | π | 30 |
| 3 | 2π/3 | 30 |
| 3 | 4π/3 | 15 |

Thus the sum over rays is at most $30n$.

For three independent axes $u,v,w$ in a common facet, put $(a,b,c)=(u\cdot u,v\cdot v,w\cdot w)$ and $(x,y,z)=(u\cdot v,u\cdot w,v\cdot w)$. At the first ray the projected cosine is

$$
\cos\theta_u=\frac{az-xy}{\sqrt{(ab-x^2)(ac-y^2)}}.
$$

Cyclic permutation gives the other two cosines. The numerator signs and the squares of the cosines determine the transformed values exactly. Lean checks all 240 ordered Gram signatures of independent triples from the 26 nonzero ternary axes. For every triple,

$$
\frac{L(\theta_u)}{w(a)}+\frac{L(\theta_v)}{w(b)}+
\frac{L(\theta_w)}{w(c)}\ge25.
$$

Triangulation splits each polygon corner into a sum of angles after projection to the perpendicular plane of its ray. This preserves the transformed sum by linearity. The same total can thus be counted over triangles or over rays, giving

$$
25(2n-4)\le25N\le30n.
$$

**It follows that $n\le5$.** Full dimension gives the lower bound of four.

### 4. Determine the equality case

If $n=5$, all inequalities are equalities and $N=6$. Every ray attains 30. Every triangle attains 25. The six equality signatures are the permutations of two types, with squared lengths $(1,1,3)$ and $(1,3,3)$. The transformed angles in each triangle sum to 210 before division by the weights. No ray of squared length 2 remains. For any two distinct rays on one polygon, start the triangulation at the first ray so one of the triangles tests the pair. The scaled inner product is zero for two rays of squared length 1 and one for every other pair.

If $a_1$ rays have squared length one, counting the unweighted transformed sum gives $270a_1+240(5-a_1)=6\cdot210$, so $a_1=2$. The other three rays have squared length three. The products give exactly $\alpha$ and $\arccos(1/3)$ on the mixed and equatorial pairs. The support pattern is a triangular bipyramid.

### 5. Pass from vertices to the whole hull

The four-ray case uses the exact Gram census. The face and propagation arguments then rule out five-edge vertices globally. A simple vertex of type b forces the right simplex. In its absence, a vertex of type c forces the disphenoid prism. The remaining type a vertices give the orthogonal box. Connectivity and the convex hull of the actual vertices give equality of sets in each case.

Conversely, each model has coherent facet triads. The argument carries these triads through all allowed similarities and proves the common-frame property for the resulting boundary.

## Where to check the proof

This folder contains the source, verification commands and logs. These are the main entry points.

| File | What to inspect |
| --- | --- |
| `CrystalLean/Theorem10.lean` | The exact equivalence, arbitrary base point and explicit model regions |
| `CrystalLean/RegularIntrinsic.lean` and `CrystalLean/RegularUnique.lean` | Local intrinsic isometry and uniqueness of transport |
| `CrystalLean/EdgeCircuits.lean` | Transverse circuits and strict deficit bounds |
| `CrystalLean/SweepCount.lean` | Height count |
| `CrystalLean/WeightedTriangle.lean` and `CrystalLean/WeightedPolygon.lean` | Sharp bound for a triangle and the passage to a whole polygon |
| `CrystalLean/VertexWeights.lean` and `CrystalLean/PathClassification.lean` | Valence, equality case and classification |
| `evidence/Theorem10.txt` | Lean’s output for the definitions, main statements and axiom lists |
| `evidence/Trace10.txt` | Project dependencies reached by the proof-term inspection |
| `evidence/angles.txt` | Independent rational-arithmetic check of the finite calculation |

The clean build and Lean kernel replay passed for the root and every project module. The project-wide audit found no other axioms. The proof-term inspection reaches 1,888 project constants in 119 modules. It confirms the use of the edge construction, the weighted triangle estimate and the vertex bound. The earlier conditional classification and spherical covering data are absent from this dependency trace. The axiom list for the final theorem is `propext`, `Classical.choice` and `Quot.sound`.

This note concerns Theorem 10.1. The full statements of Theorems A, B and C remain open in this Lean project.

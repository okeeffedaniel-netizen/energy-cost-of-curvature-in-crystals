# The Full 3D Theory: formal proofs in Lean 4

[![Lean proof](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/actions/workflows/lean.yml/badge.svg)](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/actions/workflows/lean.yml)

**Theorem 10.1, the classification of the four-dimensional shapes, is formally verified in Lean 4.** Take a four-dimensional convex polytope and the closed loops on its boundary that avoid its vertices and edges. One orientation of the cubic lattice comes back to itself around all of them exactly when the polytope is, up to similarity, a box, one right simplex or a prism over one disphenoid. Lean checks both directions. Proposition 11.1 is checked too: among these shapes the regular four-cube, and only it, holds the most volume for its area. Together they are part (v) of Theorem A.

So far 17 of the paper's 304 statements are fully checked. **Theorems A, B and C as a whole are not.** “Open” below means that no formal proof has been written yet. It does not mean that the proof in the paper is wrong.

- **Paper:** Daniel O'Keeffe, *The Full 3D Theory: the energy cost of curvature in two- and three-dimensional crystals*, second version of 28 December 2026 ([PDF](../The_Full_3D_Theory.pdf), [doi:10.5281/zenodo.25718421](https://doi.org/10.5281/zenodo.25718421))
- **Every statement and its status:** [Coverage.csv](Coverage.csv)
- **How the proof of Theorem 10.1 works:** [Theorem10.md](Theorem10.md)
- **Automatic check:** GitHub rebuilds these files from scratch whenever they change ([results](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/actions/workflows/lean.yml))
- **How the files were made:** ChatGPT (OpenAI) wrote them. Claude (Anthropic) compared the wording of the fully checked statements with the paper. No human specialist has reviewed them.

## What is checked

A successful kernel check establishes the stated Lean implications, including their hypotheses. It cannot establish that they say what the paper says. That needs human review, and the status labels are judgements against the paper's source.

| Status | Count | Scope |
| --- | ---: | --- |
| Checked | 17 | 2.1–2.3, 8.5, 10.1, 10.3–10.5, 11.1, 13.1, 22.1, 22.2, 22.4, 25.1, 48.1, 48.4 and 49.1. Statements 8.5, 10.3 and 10.4 are steps inside the proof of Theorem 10.1 and have no Lean theorem of their own number. Lemma 49.1 assumes GM, the sharp Gaussian minorants, as the paper does. |
| Checked with a convention | 1 | Lemma 3.4, with the precise representative explained below |
| Partial | 31 | Proved components, or implications that need further inputs |
| Open | 255 | No corresponding proof in this project |
| Context | 37 | Definitions, examples and remarks |
| Total | 341 | 338 numbered environments and the three main theorems |

The project has 254 proof files. It adds no axioms and has no admitted proofs and no native decision oracles; only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` are used. The finite searches use `decide +kernel`. Some entries share a proof, and the number of Lean declarations does not measure the proportion of the paper that is proved.

## Theorem A(v) and Proposition 11.1

**Checked.** In [VolumeRatios.lean](CrystalLean/VolumeRatios.lean) the theorem `CrystalLean.Classification.Polytope.theorem_A_v_explicit` displays the three coordinate sets, the normalization of the surface measure and the full equality case. Its inputs are a finite convex hull in Euclidean four-space and nonempty interior. The equivalence uses the flat boundary transport described below. The ratio bound uses no particle assumptions.

| Shape | Four-volume | Boundary three-area | Largest ratio |
| --- | --- | --- | --- |
| Box | Product of the sides | Twice the sum of the four triple products | 1/16 exactly for equal sides |
| Right simplex | 1/24 | 1 | 1/24 |
| Disphenoid prism | L/12 | 1/6 + √2 L | (3/2)^(1/3)/(16√2) at L = 1/(2√2) only |

The measure on the boundary is Mathlib’s diameter-based three-dimensional Hausdorff measure multiplied by π/6. [CubeExact.lean](CrystalLean/CubeExact.lean) proves that this agrees with volume on Euclidean three-space. [FacetArea.lean](CrystalLean/FacetArea.lean) shows why adding areas of closed faces gives the area of the frontier. Two distinct support planes with a common point meet in dimension at most two, and the corresponding overlap has zero three-area. The simplex and prism calculations use explicit isometries on the faces. The simplex volume proof works in every finite dimension.

[VolumeFloor.lean](CrystalLean/VolumeFloor.lean) derives the thresholds of §11 and proves that there is exactly one feasible similarity class precisely when the floor is A^(4/3)/16. At that value all selected bodies are congruent to the cube of side (A/8)^(1/3). Below it there are at least two shapes of different ratios. The general criterion in [SimilarAdmissible.lean](CrystalLean/SimilarAdmissible.lean) uses positive finite boundary measure. Both properties are derived here for every listed model and its images.

See the [formal statements and hypotheses](evidence/Theorem11.txt) and [dependency inspection](evidence/Trace11.txt). The latter checks that A(v) uses the measured ratios and classification and is independent of the indicated conditional particle results.

## Theorem 10.1: three families

**Checked in both directions.** In the namespace `CrystalLean.Classification.Polytope`, [Theorem10.lean](CrystalLean/Theorem10.lean) proves

```lean
theorem theorem_10_1 (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Compatible P ↔ Listed P
```

See the [proof note](Theorem10.md), [Lean output](evidence/Theorem10.txt) and [dependency inspection](evidence/Trace10.txt). The statement `theorem_10_1_explicit` expands all three model regions. The proof addresses every finite convex hull with interior in four dimensions. The two hypotheses are exactly the standing polytope assumptions.

* **Regular boundary.** `Compatible` fixes a single regular base point and one oriented orthonormal frame before quantifying over piecewise smooth loops. The frame and outward normal have determinant +1. The permitted tangent matrices are the determinant-one signed permutations. [RegularIntrinsic](CrystalLean/RegularIntrinsic.lean) proves local isometries of intrinsic balls with plane balls, using all boundary paths to define distance. [RegularUnique](CrystalLean/RegularUnique.lean) proves independence from the chart subdivision. Transport uses the paper’s Euclidean unfolding description. A separate development of the general Levi-Civita connection is outside this proof.
* **Meridians.** [EdgeCircuits](CrystalLean/EdgeCircuits.lean) constructs transverse polygons and bijections between their sides and incident facets. A pyramid comparison gives strict angular perimeter below a full turn. The resulting cycle and deficit bounds supply every input to the edge-axis calculation.
* **Vertex classification.** [SweepCount](CrystalLean/SweepCount.lean) and [VertexWeights](CrystalLean/VertexWeights.lean) give a direct proof of the valence limit. A height argument gives at least 2n−4 triangles. Counting transformed angles with exact weights gives 25(2n−4) ≤ 30n. Equality gives the five-ray types and inner products. The four-ray case uses the exact Gram census. This proof bypasses Lemma 8.6. The covering theorem and its area formula have separate partial entries.
* **Global classification and converse.** [DirectStars](CrystalLean/DirectStars.lean) and [PathClassification](CrystalLean/PathClassification.lean) apply the global argument below to the actual exposed graph. Every similarity of a listed model preserves a consistent family of triads. The converse proves the loop property even for continuous loops.

The earlier `classification_from_links` is retained as an alternative conditional reduction. [Trace10.lean](Trace10.lean) checks that the actual proof of `theorem_10_1` uses the new vertex and edge results and has no dependency on this reduction or the spherical link and fibre assumptions. The separate Python calculation reproduces the finite inequality by enumerating the independent cubic triples with exact rational arithmetic.

### Propagation in the classification proof

| Step | Checked argument |
| --- | --- |
| Two-faces | Each polygon has three or four vertices. Four right angles force a rectangle. Irrationality of the special angle resolves the triangle possibilities. The angle cosines give the labels, equal legs and exact side ratio. |
| 1 | Local AC and CC corners force the two triangles and all nine cross distances. The five resulting displacements are independent, contradicting dimension four. |
| 2 | A type b vertex forces a component of five vertices. Connectedness exhausts the graph. The four legs give an orthogonal basis of equal lengths and identify the right simplex. |
| 3 | In the absence of b, a type c vertex gives a disphenoid. The rectangles give one common translation of all four vertices. The two hulls together give the stated prism with positive height. |
| 4 | With only type a, each rectangle transports one edge direction across another. Flipping axes produces every corner and exhausts all vertices. The hull is a box with four positive side lengths. |

## Lemma 10.5 and the opening of Section 11

* **Lemma 10.5.** In [TwoFaces.lean](CrystalLean/TwoFaces.lean), `CrystalLean.Classification.Polytope.lemma_10_5` handles every exposed two-dimensional face of a compatible finite hull with interior. [FaceExhaustion.lean](CrystalLean/FaceExhaustion.lean) establishes equality with the entire triangle or rectangle. [FaceLabels.lean](CrystalLean/FaceLabels.lean) identifies the graph labels with actual edge deficits. The triangular alternative gives the three angle lists, and in the last case the deficit and side-length statements. See the [statement as Lean prints it](evidence/Lemma10_5.txt).
* **Opening sentence of Section 11.** In [ConvexArea.lean](CrystalLean/ConvexArea.lean), `CrystalLean.Shell.convex_similar_admissible_iff` proves the volume-floor criterion for compact convex bodies with nonempty interior and prescribed positive area.

## Shells and normals

* `Shell.normals` proves Lemma 13.1. Hausdorff convergence and convergent boundary points and unit support normals give a boundary point with a unit support normal in the limit.
* `Shell.lemma22_4` proves joint attainment in Lemma 22.4 for every nonempty admissible class. `Shell.threshold_minimum` supplies existence at and below the cube threshold. The proof uses a coarse diameter estimate for compactness.
* The sharper constant in Lemma 22.3 has a conditional reduction in this build.

## The other results

The following declaration names are relative to `CrystalLean`.

* **Lemma 2.1.** `PlanarRotations.faithfulness` and `Faithfulness.faithfulness_three` use real special orthogonal matrices. The planar representation is identified with the unit circle. In dimension three the quartic tensor is represented as a multilinear form. `Comparison.from_tensor` gives its Euclidean components.
* **Lemma 2.2.** `PlanarRotations.comparison` and `Comparison.comparison_three` prove the two inequalities with explicit constants. In the plane the constants are 12/π and 6. In space they are 1/π and 3. The three-dimensional proof matches dominant matrix entries to a proper signed permutation when the quartic loss is small.
* **Lemma 2.3.** `Comparison.cubic_triangle` proves angle subadditivity via an extremising vector. `Comparison.connecting_three`, `Comparison.gap_three`, `PlanarRotations.connecting` and `PlanarRotations.conjugate_gap` give connecting rotations, sharp group gaps and the distance statement for all conjugates.
* **Lemma 3.4.** `Jumps.Segment` encodes the finite interval restriction by weak differentiation against compactly supported smooth functions, a countable ordered family of norm-summable masses, integrability and almost-everywhere membership in the tensor orbit. `Jumps.representation` and `Jumps.recover` derive the representative and its traces. `Spatial.pure_jump_path` and `PlanarAction.pure_jump_path` give convergence over the directed set of finite subsets, transport of the endpoints, and the two angle bounds for every choice of shortest connecting rotations. Accumulating or dense sets of jump times are allowed.
* **Lemma 22.1.** `LatticeRotations.triangular_reference` and `LatticeRotations.cubic_reference` use the same Euclidean lattices for covolume, explicit shells, gaps and the rotation criteria. The unit covolume is a statement about the measure of a fundamental domain.
* **Lemma 22.2.** `Covolume.tri_pressure`, `Covolume.fcc_pressure`, `Covolume.tri_stationary` and `Covolume.fcc_stationary` treat the infinite lattice sums for s above the dimension. The proofs justify differentiation using local summable bounds and symmetries of the full lattice.
* **Theorem 25.1.** `EuclideanProbe.unit_ball` and `EuclideanProbe.flat_minimum` use actual Euclidean balls and Lebesgue volume. Coincident points have infinite energy. Equality is characterised by the six signed vectors of an orthonormal basis, and the normalised minimum is attained at every positive radius.

### Part VII

* **Lemma 48.1.** `Gaussian.Profile.lemma48_1` gives the tensor identity under summability and both first variation formulas for the full profile class. `Gaussian.Profile` takes the exponent, divergence at zero, integrability at every positive distance and the growth condition at small positive frequencies. The proof controls the Gaussian integral by a summable series, differentiates it twice, then differentiates the energy sum. The pressure is positive by `Gaussian.Profile.pressure_positive`. The Riesz measure, its exact integral and the contact-unit formulas are included.
* **Lemma 48.4.** `Planar.sharp_bound` proves the bound and equality exactly at the two contact conditions. `Planar.unit_to_contact` verifies the change of scale on the specified lattices. The proof of `Poisson.poisson` uses the one-dimensional Mathlib theorem twice. An integrable bound and Fourier inversion control the intermediate transform, so the order of the sums can be exchanged. `Planar.triangular_poisson` carries this identity to the triangular lattice with the correct determinant.
* **Lemma 49.1, assuming GM.** `Planar.lemma49_1` uses the set of all other sites, the Lebesgue measures of closed Voronoi cells and the covolume of the period lattice. `Planar.all_period_bases` allows any pair of linearly independent generators. The hypotheses require a nonempty cell with distinct representatives modulo the periods. The proof identifies the Fourier coefficient at the origin as an explicit function of the Gaussian parameter and integrates the inequality after omitting the diagonal. No measurable choice of minorants is needed.
* **Further consequences.** `Planar.zero_excess_density` shows that zero summed local energy forces relative density one. `PlanarUnits.reference_zero` gives the zero local energy of the reference lattice, and `ContactUnits.excess_limit` transfers a contact-unit limit when supplied. The latter is only one step of Proposition 48.10.

**Reading the hypotheses.** The definition `Planar.GM` is the existence of sharp Gaussian minorants for all positive frequencies, an external premise in the paper. Lemmas 48.1 and 48.4 do not need this premise. The collision cost uses the extended nonnegative integral `Gaussian.extended`. Real-valued energies use the integral on positive distances. In the periodic comparison, `Planar.separated` excludes collisions between different labels and `Planar.pairTerm` removes the site itself. A real integral at zero cannot be used to represent the physical collision cost.

### Pointwise convention in Lemma 3.4

A distributional derivative determines its primitive only up to an additive constant and changes on null sets. For example, changing the value of a constant orbit-valued field at one endpoint leaves its weak derivative zero. An identity that transports arbitrary pointwise values could then fail with no jumps. In this project the values at non-atoms belong to the regulated representative, which is continuous there. One-sided limits determine all traces. The representative is chosen left-continuously at atoms. `Jumps.precise_increment` and `Jumps.continuous_increment` give the interval identities. This convention also matches the loop argument in the manuscript.

## What Theorems A, B and C still need

* **A.** Part (v) is checked, including the sharp isoperimetric comparison. The project also contains a one-dimensional BV theorem, rotation and orientation models, a connected transport criterion, parts of the small-loop estimate and several faceting and gauge computations. Completing A requires the manifold BV and curvature arguments, recovery and closure, and the remaining arguments of parts (i)–(iv).
* **B.** The diagonal comparison in `Relaxation.moving_shells` uses signed extended real excesses and no rate uniform in shape. The four zero criteria are derived from explicit inputs. Normalised shell compactness and existence of joint minimisers are established. In [MeasuredSelection.lean](CrystalLean/MeasuredSelection.lean) the compatibility predicate is the actual one. The B3 reduction needs geometric recovery on the listed admissible shapes. For B4, geometric recovery only at the cube suffices and uniqueness is proved. Both reductions still assume fixed-shell convergence and comparison on the given class and the moving input. The smooth shell class and cost functions are parameters.
* **C.** Both reference pressures and the periodic comparison for the planar particle argument are checked, the latter under GM. The three-dimensional particle argument has partial strain, pressure and recovery results. Deriving P2 from GM and P3 and P3′ from K1–K6 is still open. The external hypotheses named by the paper are not certified by this project.

See the scope and outstanding columns of `Coverage.csv` for the dependencies of individual claims.

## Reproduce the checks

Install Git, Python 3, Bash and Lean's toolchain manager elan. Then run this inside the folder `lean`. The first run needs internet access and several GB for Lean and Mathlib.

```bash
bash cache.sh
bash verify.sh
```

The first script fetches Mathlib's compiled files. The second one stops at any failure. It builds the project, lists the axioms of every declaration ([Audit.lean](Audit.lean)), replays every proof file in Lean's kernel with `leanchecker`, and prints the main statements into the folder `evidence`. The replay trusts the Lean distribution and the compiled Mathlib; it does not rebuild Mathlib from first principles.

The logs that are in `evidence` now come from the original run on a Mac: 250 files with 5,773 declarations, then the four files behind Lemma 10.5 and the opening of Section 11 (`extra-*.txt`). [check_angles.py](check_angles.py) repeats the finite calculation in the vertex argument with exact rational arithmetic, outside Lean.

## Versions

* Paper: [source at a560b8f](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/tree/a560b8fc7a1be0819d691e816b35324fe4971347), PDF SHA-256 `29d2cfbacfcf3ddd3549d741c6294401cbb7f0364908ec39d030da560668a557`
* Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`
* Mathlib v4.37.0, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`; all dependencies are pinned in `lake-manifest.json`

# The Full 3D Theory: the energy cost of curvature in two- and three-dimensional crystals

- **Author:** Daniel O'Keeffe ([ORCID 0009-0003-1160-8898](https://orcid.org/0009-0003-1160-8898))
- **Status:** preprint, second version of 28 December 2026, not peer reviewed
- **Paper:** [The_Full_3D_Theory.pdf](The_Full_3D_Theory.pdf) (421 pages)
- **Lean 4:** Theorem 10.1 is formally verified ([what is checked and what is not](#lean-4-verification))
- **Permanent record:** [doi:10.5281/zenodo.25718421](https://doi.org/10.5281/zenodo.25718421) (all versions)
- **On Hexagon:** [hexagon:2612.10383](https://hexagonmath.org/2612.10383)
- **Website:** [crystal-curvature-atlas.lovable.app](https://crystal-curvature-atlas.lovable.app), with the full paper as web pages and a search box for its 341 numbered statements

A crystal is a repeating pattern of particles. In flat space the pattern can keep one direction everywhere. On a curved surface or in a curved space it usually cannot: it breaks into grains that point different ways, and the grain boundaries between them cost energy. This paper works out when that cost vanishes, how large it is, which shapes avoid it, and how many defects it forces. It covers face-centred cubic (fcc) crystals in three-dimensional spaces and triangular crystals on surfaces.

## Lean 4 verification

[![Lean proof](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/actions/workflows/lean.yml/badge.svg)](https://github.com/okeeffedaniel-netizen/energy-cost-of-curvature-in-crystals/actions/workflows/lean.yml)

Theorem 10.1, the classification of the four-dimensional shapes, is formally verified in Lean 4. So far 17 of the paper's 304 statements are fully checked. Theorems A, B and C as a whole are not. The proof files, with a table of what is checked and what is still open, are in the folder [lean](lean/README.md). GitHub rebuilds them automatically.

## Three-dimensional crystals: questions this paper answers

### Is the face-centred cubic (fcc) lattice the best arrangement of repelling particles in three dimensions?

For steep repulsion, yes, up to an error smaller than the energy of a grain boundary. Take N particles in a flat periodic box in three dimensions that repel each other with energy r^(−s), an inverse power law (the Riesz energy). For all sufficiently large s, the face-centred cubic lattice (also spelled face-centered cubic) is asymptotically optimal: for large N, the lowest possible energy agrees with that of the lattice up to such an error. The paper assumes six statements from [Hales' proof of the Kepler conjecture (2005)](https://doi.org/10.4007/annals.2005.162.1065) and does not compute how large s must be (Theorem 36.1 and Proposition 45.3). The leading term was announced earlier by [D. Goel (2026)](https://doi.org/10.5281/zenodo.25432981).

### What does curvature cost a three-dimensional crystal?

A next-order term in the energy. In a curved three-dimensional space (a three-manifold), such as the three-dimensional sphere S³ (the 3-sphere or hypersphere), a face-centred cubic crystal cannot keep one direction. It breaks into grains, and this adds a positive term of order N^((s+2)/3) to the lowest energy of N particles with repulsion r^(−s). It comes after the leading term, which is of order N^(1+s/3) (Theorem 36.1, under the same assumptions).

### Is there a Read–Shockley law in three dimensions?

Yes, up to constant factors. Take two face-centred cubic crystals that meet at a grain boundary, and let θ be the smallest rotation that lines them up. The grain boundary energy per unit area lies between two constant multiples of θ log(eπ/θ), the law that [Read and Shockley (1950)](https://doi.org/10.1103/PhysRev.78.275) found from dislocations. Here it is derived from the energy of the particles (Theorem 36.1, under the same assumptions).

### Which four-dimensional shapes let a cubic crystal avoid the cost of curvature?

Exactly three families of convex polytopes. The full classification is: the four-dimensional boxes, among them the tesseract (four-dimensional cube, hypercube), one right simplex, and the prisms over one tetrahedron, a disphenoid. Of the six regular four-dimensional polytopes only the tesseract qualifies. The 5-cell, 16-cell, 24-cell, 120-cell and 600-cell do not. Among all the shapes that qualify, the tesseract holds the most volume for its area (Theorems 10.1 and 17.1, Proposition 11.1). This part is proved in full, without the assumptions above, and Theorem 10.1 is also formally verified in Lean 4.

## Crystals on surfaces, and the general rule

### How many defects does a crystal on a sphere need?

A number that grows like the square root of the number of particles. When N particles repel each other with energy r^(−s) on a closed curved surface such as a sphere, their lowest-energy state has two kinds of defects, sites with fewer than six neighbours and sites with more than six. In every region where the curvature is not zero, the number of each kind is of order √N. This is proved for straight-line distance and every s > 2, assuming sharp Gaussian bounds for the triangular lattice that OpenAI announced in September 2026 (Corollaries 48.8 and 58.5). It is in line with the grain boundary scars that [Bausch et al. (Science, 2003)](https://doi.org/10.1126/science.1081160) saw on colloidal crystals: there the number of excess defects in a scar grew linearly with the size of the sphere measured in particle spacings, which is the same as growing like √N.

### When can a crystal cover a curved space without paying for curvature?

Exactly when one orientation of its lattice returns to itself after being carried around every closed loop. In technical terms, the least grain boundary cost of a curved surface or three-dimensional space is zero if and only if its Levi-Civita holonomy group lies in one conjugate of the rotation group of the lattice. That group has 6 elements for the triangular lattice and 24 for the cubic lattice (Theorem 4.1).

### How much energy does curvature cost a crystal?

Near a point where the curvature has size κ, the least grain boundary cost in a small ball of radius r lies between two constant multiples of κ r^(d+1) log(eπ/(κr²)), where d = 2 for surfaces and d = 3 for three-dimensional spaces (Theorem 6.4). A grain boundary of misorientation angle t is charged t log(eπ/t) per unit of its length or area, the law of [Read and Shockley (1950)](https://doi.org/10.1103/PhysRev.78.275).

### Which shapes let a crystal avoid the cost?

Only certain polytopes. Take smooth convex surfaces of fixed area whose volume stays above a floor. Their cost can tend to zero exactly when they approach a polytope whose corner deficits are all multiples of 60 degrees (Theorem 14.1). The regular tetrahedron, octahedron and icosahedron qualify. The cube and the dodecahedron do not.

One dimension higher, in four-dimensional space, exactly three families qualify. They are listed above, under three-dimensional crystals.

### What does curvature add to the energy of N repelling particles?

A term of order N^((s+d−1)/d), where d = 2 for surfaces and d = 3 for three-dimensional spaces. It comes after the leading term of order N^(1+s/d), which depends on the space only through its volume, by a theorem of [Hardin and Saff (2005)](https://doi.org/10.1016/j.aim.2004.05.006). Its size is given by the cost above, up to constant factors, and it is zero exactly when that cost is zero (Theorem B). This is proved for surfaces and every s > 3 under the same assumption on the triangular lattice, and for three-dimensional spaces and all sufficiently large s, assuming six statements from [Hales' proof of the Kepler conjecture (2005)](https://doi.org/10.4007/annals.2005.162.1065).

### Does this solve the Thomson problem?

No. The Thomson problem asks for the best arrangement of N electric charges on a sphere, which is the case s = 1. The results here are for repulsion of shorter range (s > 2 at least) and for large N. Power laws other than the electric one, on a sphere, are often called the generalized Thomson problem.

## Abstract

A crystal on a curved surface or in a curved space must in general break into grains, and the grain boundaries cost energy. We determine when this cost vanishes, how large it is near a curved point, and which convex shapes can avoid it. A crystal on a Riemannian d-manifold (triangular for d = 2, cubic for d = 3) is modelled by a field of frames, modulo the point group G of the lattice, that is parallel away from its jumps; a jump of misorientation angle t costs t log(eπ/t), the Read–Shockley profile. We prove that the least cost vanishes exactly when the Levi-Civita holonomy lies in one conjugate of G, and that near a point where the curvature has size k > 0 the cost of a ball of radius r is comparable to k r^(d+1) log(eπ/(k r²)). Under an area constraint and a volume floor, smooth convex surfaces in R³ can shed the cost in the limit exactly at the polytopes whose vertex deficits are multiples of π/3, and smooth convex hypersurfaces in R⁴ exactly at three explicit families: the orthogonal boxes, one right simplex, and the prisms over one disphenoid. For N particles with the Riesz energy, the sum of |x − y|^(−s), on a fixed smooth compact manifold (on the sphere, the generalized Thomson problem), this cost gives, up to constant factors, the first geometry-dependent term of the minimal energy: on surfaces for s > 3, given sharp Gaussian minorants for the triangular lattice, and on three-manifolds for all s above an absolute threshold, which is not computed, given six statements from Hales' proof of the Kepler conjecture. Given the same minorants, ground states on a curved surface have defects of both signs, each of order √N (s > 2, chord distance). For convex shells in R⁴ that may vary with N we compare relaxed quantities, for the same s and given the same six statements: the relaxed excess energies of the particles lie between zero and the relaxed fixed-manifold limit, this limit is comparable to the relaxed geometric cost, and all of them vanish exactly at the three families; at positive values no lower bound of the relaxed particle energies by the geometric cost is proved. If the volume floor admits one of these polytopes, minimisers over shells and particles exist, their scaled excess energy tends to zero, and every limit of the minimising shells is such a polytope; at the largest such floor it is the regular four-cube. The three-dimensional particle argument develops a scheme of D. Goel for flat space. The proofs were written and checked with AI tools and have not been peer reviewed.

## What is proved, and what it rests on

| Part of the paper | Status |
|---|---|
| Geometry: when the cost vanishes, how large it is, which shapes avoid it (Theorem A) | Proved in full from textbook theorems and a finite computer enumeration |
| Particles on surfaces: energy for every s > 3, number of defects for every s > 2 with straight-line distance | Proved assuming that sharp Gaussian minorants exist for the triangular lattice. OpenAI announced this in September 2026 with a formal proof in Lean, which was not examined here |
| Particles in a fixed three-dimensional space: energy | Proved for all s above a threshold that is not computed, assuming six statements quoted from Hales' published proof of the Kepler conjecture |
| Convex shells in R⁴ that may change with the number of particles | Under the same assumptions: upper and lower bounds for the relaxed energies, exactly when they vanish, and the limits of the energy-minimising shells. Not proved: a lower bound of the relaxed particle energies by the grain boundary cost at positive values (Theorem B(B3), (B4) and Remark 23.2) |

## How it was made and checked

The intuition and the ideas came from the author; the mathematics was done by AI. The text and the proofs of this edition were written by an AI system, Claude (Anthropic), starting from the author's Unified edition of 26 December 2026, his manuscript on the planar case and his research notes. The proofs were then checked in separate runs of the same system, which may share its blind spots. Seven programs repeat the finite enumerations and test constants and identities numerically. No human specialist has checked the proofs. Section 24 of the paper says what was and what was not verified.

If you find a mistake, please open an issue.

## Relation to earlier work

The three-dimensional crystal argument builds on a method from D. Goel's preprint [3D crystallization proved for steep Lennard-Jones potentials; pressure flips hexagonal crystals to cubic](https://doi.org/10.5281/zenodo.25432981) (December 2026), which treats flat space. This work extends it to curved spaces and to the energy of grain boundaries. The physical theory of defects in curved crystals goes back to [Bowick, Nelson and Travesset (2000)](https://doi.org/10.1103/PhysRevB.62.8738).

The picture of a crystal that sheds curvature by becoming faceted also comes from physics. [Lidmar, Mirny and Nelson (2003)](https://doi.org/10.1103/PhysRevE.68.051910) explained the faceted shape of large viruses in this way. [Zaanen, Balm and Beekman (2022)](https://doi.org/10.21468/SciPostPhys.13.2.039) described how a crystal can confine the curvature of a sphere to the corners of a cube, and that of a three-dimensional sphere to the edges of a four-dimensional cube. The polyhedra whose corner deficits are multiples of 60 degrees belong to those studied by [Thurston (1998)](https://doi.org/10.2140/gtm.1998.1.511). Section 1.7 of the paper lists the other earlier work.

## Versions

- **Second version, 28 December 2026.** The abstract of the first version stated the comparison with the energy too broadly for convex shells in R⁴. It is now stated for fixed smooth manifolds, and the results on shells are described separately, as in Theorem B(B3) and (B4). Three references were added in Section 1.7. No theorem and no proof was changed.
- **First version, 28 December 2026.** [doi:10.5281/zenodo.25718422](https://doi.org/10.5281/zenodo.25718422)

## What is in this repository

| File or folder | Contents |
|---|---|
| `The_Full_3D_Theory.pdf` | the paper |
| `The_Full_3D_Theory.tex`, `sections/`, `figures/` | its LaTeX source |
| `verification/` | seven check programs in Python, with their logs |
| `lean/` | the Lean 4 proof files, what they check and what is still open |
| `CITATION.cff` | citation details that GitHub and reference managers can read |

To typeset the paper, run `pdflatex The_Full_3D_Theory.tex` three times in this folder. To run the checks, see [verification/README.txt](verification/README.txt); they need Python 3 with numpy and scipy.

## How to cite

O'Keeffe, D. (2026). *The Full 3D Theory: the energy cost of curvature in two- and three-dimensional crystals*. Preprint, second version, 28 December 2026. https://doi.org/10.5281/zenodo.25718421

```bibtex
@misc{OKeeffe2026EnergyCostOfCurvature,
  author = {O'Keeffe, Daniel},
  title  = {The {Full 3D Theory}: the energy cost of curvature in two- and three-dimensional crystals},
  year   = {2026},
  doi    = {10.5281/zenodo.25718421},
  note   = {Preprint, second version, 28 December 2026, not peer reviewed}
}
```

## Keywords

crystallization, three-dimensional crystals, face-centred cubic lattice, face-centered cubic (fcc), curved crystals, grain boundaries, Read–Shockley law, grain boundary scars, defects, curvature, holonomy, Riesz energy, next-order term, generalized Thomson problem, hypersphere, functions of bounded variation, convex polytopes, four-dimensional polytopes, tesseract, hypercube, sphere packing, Kepler conjecture, formal verification, Lean 4

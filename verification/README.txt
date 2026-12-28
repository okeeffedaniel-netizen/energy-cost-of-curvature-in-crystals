The Full 3D Theory: the energy cost of curvature in two- and three-dimensional crystals
Definitive edition
Verification programs (Appendix A of the manuscript)
====================================================

Seven programs accompany the manuscript.  Each prints one line per check,
beginning with PASS or FAIL, and exits with status 0 exactly when all its
checks pass.

  census.py      exact integer arithmetic, standard library only (about 1 s)
                 Section 10: the 240 Gram signatures, the 55 341 integer
                 matrices, the 105 that satisfy (N1),(N2) (listed with the
                 total angles at their four rays), the three that satisfy
                 (N3); the ray lists of Proposition 10.2; the count of
                 coverings used in Proposition 10.4.

  holonomy.py    numpy and scipy (about 90 s)
                 Holonomy groups of the regular part of the boundary of
                 convex polytopes in R^4: the three families, seventeen
                 control polytopes, and all subpolytopes of the four-cube.

  constants.py   numpy and scipy (about 20 s)
                 Constants and identities quoted in Parts I-V.

  transport.py   numpy (about 50 s)
                 Section 16: stability of the spherical transport
                 (Lemma 16.1), holonomy from the Gauss image on an ellipsoid,
                 the hulls K_lambda (Corollary 16.4(c)) and the product of a
                 disc and a square (Corollary 16.4(d)).

  closure.py     numpy (about 3 s)
                 Sections 17 to 21, the closure theorem in R^4: the gauge
                 calculus on convex graphs, the closed coframe of a field that
                 is transported along the slopes, the relation between the
                 second derivatives of a development and those of the graph
                 function, on smooth pieces and at ridges, the semiconcavity
                 of the squared distance, and the curvature carried by a line
                 of rank three.

  particle.py    numpy; exact rational arithmetic for the lattice sum (about 10 s)
                 Part VI: the constants and the two-sided bound of the affine
                 coercivity estimate, the enclosure of Z_{3,20}, the hexagonal
                 against the cubic row, the flux relation, the vertex balance
                 and the link areas on model polytopes, the flat torus with a
                 staggered displacement, the constants of the benchmarks, and (P9)
                 the constants and geometric facts used in the local credit
                 lemma: delta_oct and pt, the regular tetrahedron and the
                 ideal quarter, the two ideal stars, Barlow packings.
                 (P10) the weighted comparison of Sections 31-33: the ideal
                 stars and the 48 automorphisms of the star graph, first
                 derivatives of the two model cells, the bands and their
                 sums, the exact cancellation of the linear terms, and the
                 elementary inequalities of the patch lemma.
                 (P11) the graphs of the two ideal stars: 3-connected, eight
                 triangles, two at every vertex.
                 (P12) the explicit constants of the comparison (Section 42.1):
                 the coefficients of long bonds on the two cells, and the
                 arithmetic of the threshold of the effective search.

  planar.py      numpy and scipy (about 12 s)
                 Part VII: lattice constants, the one-bond inequality for
                 steep Gaussians, strain coercivity on periodic arrangements
                 with noise, vacancies, interstitials and grain boundaries,
                 the strip problem without a cutoff at s = 3, the bulk terms
                 on the sphere, and numerically minimised energies on the
                 sphere for s = 2.5, 3 and 5.

Run, for example:

  python3 census.py
  python3 holonomy.py
  python3 constants.py
  python3 transport.py
  python3 closure.py
  python3 particle.py
  python3 planar.py

verification_log.txt is the output of the first four programs,
verification_log_closure.txt that of closure.py, verification_log_particle.txt
that of particle.py, and verification_log_planar.txt that of planar.py, as run
for this edition
(Python 3.13.18, numpy 2.5.3, scipy 1.18.1).

Only the enumeration of Proposition 10.3 (census.py) enters a proof.  All
other computations are checks: they can expose an error, and they prove
nothing when they pass.

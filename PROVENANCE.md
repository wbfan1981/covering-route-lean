# Provenance and release scope

Initial 15-declaration release prepared: 2026-12-11.
7-module (191-declaration) expansion verified under pinned Lean v4.28.0: 2026-12-12.
Full 11-module (404-declaration) unconditional closure verified under pinned Lean v4.28.0: 2026-12-12.

## Source and expansion history

1. **Upstream seed (`RequestProject/SectionReview.lean`)**:
   Derived from the `output-final_aristotle/RequestProject` artifact accompanying
   Wenbo Fan's *Asymptotic Estimation for Planar Covering Route Distance*,
   preserving all 15 original definitions, hypotheses, and proof bodies intact.

   | Original upstream file | SHA-256 |
   |---|---|
   | `RequestProject/SectionReview.lean` | `1c29e18c67ceb13184108c4690d5f4d30cb83b54b737b053ca3112feab82c40d` |
   | `lake-manifest.json` | `116c6ef00aa899fb38c08c5e4c92c0e434d0e7f9d574fcb5d4d42cc90ffb07cb` |

2. **Full manuscript formalization (`RequestProject/*.lean`)**:
   Ten additional modules (`CoveringRoute.lean`, `DenseRegime.lean`,
   `SparseAndStops.lean`, `ThermodynamicLimit.lean`, `NonUniform.lean`,
   `AttainmentAndStaggered.lean`, `CorridorFunctional.lean`,
   `PointProcess.lean`, `PoissonThermodynamics.lean`, and
   `UnconditionalTheorems.lean`) plus the umbrella root `RequestProject.lean`
   were authored and kernel-verified against pinned `leanprover/lean4:v4.28.0`
   and `mathlib v4.28.0`, expanding the verified corpus from 15 to 404 proved
   `lemma` and `theorem` declarations with zero `sorry`, zero custom axioms,
   concrete `BoundaryFunctionalSpec` and point-process instantiations, and
   unconditional closure of all theoretical propositions, theorems, lemmas, and
   remarks.

No private build cache, credentials, simulation data, or external scratch files
are tracked in the repository; current file checksums are recorded in
`SHA256SUMS.txt`.

# Verification evidence and boundaries

## Local pinned verification performed

1. **Pinned toolchain and dependency build (`Lean v4.28.0 / Mathlib v4.28.0`)**:
   The entire library `RequestProject` (all eleven modules: `SectionReview`,
   `CoveringRoute`, `DenseRegime`, `SparseAndStops`, `ThermodynamicLimit`,
   `NonUniform`, `AttainmentAndStaggered`, `CorridorFunctional`,
   `PointProcess`, `PoissonThermodynamics`, and `UnconditionalTheorems`) was
   compiled locally under the exact declared pin `leanprover/lean4:v4.28.0` and
   `mathlib v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`) via
   `lake build RequestProject`.
2. **Comprehensive 404-declaration kernel axiom audit**:
   `lake env lean RequestProject/AxiomCheck.lean` was run through
   `scripts/verify.sh` across all 404 proved `lemma` and `theorem` declarations.
   Every declaration depends **only** on a subset of Lean's three standard
   foundational axioms:

   ```
   {propext, Classical.choice, Quot.sound}
   ```

   Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and
   zero custom `axiom` declarations appear anywhere in the codebase.
3. **Consumer import and smoke check**:
   `lake env lean RequestProject/Main.lean` succeeded with `autoImplicit = false`
   and `relaxedAutoImplicit = false`, verifying public re-exports across all
   eleven modules, including `CorridorFunctional.concreteBoundaryFunctionalSpec`,
   `PoissonThermodynamics.prop_dense_unconditional`,
   `PoissonThermodynamics.prop_sparse_*_unconditional`,
   `UnconditionalTheorems.thm_main_unconditional`,
   `UnconditionalTheorems.rem_stopcount_unconditional`,
   `UnconditionalTheorems.thm_nonuniform_unconditional`, and their canonical
   non-vacuity witnesses (`thm_main_canonical_nonvacuous`,
   `thm_nonuniform_canonical_nonvacuous`).
4. **Public-tree allowlist and text hygiene**:
   `python3 scripts/verify-public-text.py` checks the 40-file tracked allowlist,
   pinned toolchain/manifest strings, absence of `axiom`/`sorry`/`admit`
   declarations across all `.lean` files, exact declaration and `#print axioms`
   counts (404), and absence of private build paths.

## Mathematical finding confirmed during formalization

While formalizing the pointwise dense optimization lower bound
(`DenseRegime.dense_pointwise_lower_bound`, Appendix A.7, line 764 of `main.tex`),
Lean kernel verification confirmed the manuscript's exact substitution
`η = 2 - v / (2 ρ)` (yielding `η (2 - η) = (v / (2 ρ²)) (2 ρ - v / 2)` and
`fcost (a / (2 ρ)) η / ρ = (1 + a / v) / (2 ρ - v / 2)`), whereas an unhalved
substitution `2 - v / ρ` would fail by a factor of 2.

## Hosted CI status

The included `.github/workflows/lean.yml` workflow runs `leanprover/lean-action@v1`,
`scripts/verify.sh`, and `python3 scripts/verify-public-text.py` on GitHub-hosted
Ubuntu runners. Confirm the hosted GitHub Actions run after pushing before
displaying a hosted CI badge.

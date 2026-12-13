# Reproducibility and dependency pins

| Package | Version / revision |
|---|---|
| Lean 4 | `leanprover/lean4:v4.28.0` |
| mathlib | `v4.28.0`, `8f9d9cff6bd728b17a24e163c9402775d9e6a365` |
| plausible | `55c8532eb21ec9f6d565d51d96b8ca50bd1fbef3` |
| LeanSearchClient | `c5d5b8fe6e5158def25cd28eb94e4141ad97c843` |
| importGraph | `85b59af46828c029a9168f2f9c35119bd0721e6e` |
| proofwidgets | `v0.0.87`, `be3b2e63b1bbf496c478cef98b86972a37c1417d` |
| aesop | `f642a64c76df8ba9cb53dba3b919425a0c2aeaf1` |
| Qq | `b8f98e9087e02c8553945a2c5abf07cec8e798c3` |
| batteries | `495c008c3e3f4fb4256ff5582ddb3abf3198026f` |
| Cli | `v4.28.0`, `4f10f47646cb7d5748d6f423f4a07f98f7bbcc9e` |

The exact commit list above comes from `lake-manifest.json`. `lakefile.toml`
pins Mathlib tag `v4.28.0`, which resolves to revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

## Setup and verification

Use Lean's standard toolchain manager (`elan`) so that Lake selects `lean-toolchain`
(`leanprover/lean4:v4.28.0`). From the repository root:

```sh
lake exe cache get
lake build RequestProject
scripts/verify.sh
python3 scripts/verify-public-text.py
```

`lake exe cache get` downloads the official precompiled Mathlib `.olean` cache
for `v4.28.0`. Without it, `lake build` compiles Mathlib from source.
The Lean verification requires no simulation data, manuscript graphics, Overleaf
files, OSM credentials, or external datasets.

## Internal module and theorem dependency graphs

For kernel-extracted dependency graphs across the 11 proof modules and 20
manuscript results, see [`docs/DEPENDENCY_GRAPH.md`](DEPENDENCY_GRAPH.md) and
the interactive explorer [`docs/dependency-graph.html`](dependency-graph.html).
To regenerate them after building `RequestProject`:

```sh
lake env lean scripts/extract_deps.lean
python3 scripts/build_dep_graph.py
```


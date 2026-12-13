# Attribution and third-party notices

## Supplied proof artifact

The supplied `output-final_aristotle/README.md` states:

> This project was edited by Aristotle (https://aristotle.harmonic.fun).

It suggests the following attribution for that tool:

- Tag `@Aristotle-Harmonic` on relevant GitHub PRs/issues.
- Optionally include `Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>` in relevant commits.

The same upstream README was present in the material supplied for this export.
This repository is released under the Apache License 2.0 (see `LICENSE`) and
preserves the attribution above.

## Updated release organization and checks

The public packaging, documentation, verification scripts, and comment changes
were prepared in this Open Math OS project at the user's request.

## Dependencies (fetched on build, not bundled)

- Lean 4, `leanprover/lean4:v4.28.0`, Apache License 2.0:
  https://github.com/leanprover/lean4/blob/v4.28.0/LICENSE
- Mathlib 4, tag `v4.28.0`, Apache License 2.0:
  https://github.com/leanprover-community/mathlib4/blob/v4.28.0/LICENSE
- The other transitive packages are listed with exact commits in
  `lake-manifest.json` and `docs/DEPENDENCIES.md`; their licenses and notices
  remain in the respective upstream repositories.
- Lean action for the optional GitHub workflow:
  https://github.com/leanprover/lean-action (version reference `v1`).

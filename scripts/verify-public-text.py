#!/usr/bin/env python3
"""Allowlist and content check for the public Lean formalization tree."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else __file__).resolve().parent.parent
expected = {
    ".gitignore",
    ".github/workflows/lean.yml",
    "CITATION.cff",
    "LICENSE",
    "NOTICE.md",
    "PROVENANCE.md",
    "README.md",
    "RequestProject.lean",
    "RequestProject/AttainmentAndStaggered.lean",
    "RequestProject/AxiomCheck.lean",
    "RequestProject/CorridorFunctional.lean",
    "RequestProject/CoveringRoute.lean",
    "RequestProject/DenseRegime.lean",
    "RequestProject/Main.lean",
    "RequestProject/NonUniform.lean",
    "RequestProject/PointProcess.lean",
    "RequestProject/PoissonThermodynamics.lean",
    "RequestProject/SectionReview.lean",
    "RequestProject/SparseAndStops.lean",
    "RequestProject/ThermodynamicLimit.lean",
    "RequestProject/UnconditionalTheorems.lean",
    "SHA256SUMS.txt",
    "VALIDATION.md",
    "docs/DEPENDENCIES.md",
    "docs/DEPENDENCY_GRAPH.md",
    "docs/RESULTS.md",
    "docs/UPLOADING.md",
    "docs/dependency-data.json",
    "docs/dependency-graph.html",
    "docs/module-dependency-graph.dot",
    "docs/module-dependency-graph.svg",
    "docs/paper-dependency-graph.dot",
    "docs/paper-dependency-graph.svg",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "scripts/build_dep_graph.py",
    "scripts/extract_deps.lean",
    "scripts/verify-public-text.py",
    "scripts/verify.sh",
}

ignored_prefixes = (".lake/", ".git/")
ignored_names = {".DS_Store", ".build.log", "axioms.log"}


def is_tracked(rel: str, name: str) -> bool:
    if name in ignored_names:
        return False
    return not any(rel.startswith(pref) for pref in ignored_prefixes)


actual = {
    rel
    for p in root.rglob("*")
    if p.is_file()
    for rel in [str(p.relative_to(root))]
    if is_tracked(rel, p.name)
}
assert actual == expected, (sorted(expected - actual), sorted(actual - expected))
assert (root / "lean-toolchain").read_text() == "leanprover/lean4:v4.28.0\n"
lake = (root / "lakefile.toml").read_text()
assert 'rev = "v4.28.0"' in lake
assert 'name = "RequestProject"' in lake

proof_modules = [
    "RequestProject/SectionReview.lean",
    "RequestProject/CoveringRoute.lean",
    "RequestProject/DenseRegime.lean",
    "RequestProject/SparseAndStops.lean",
    "RequestProject/ThermodynamicLimit.lean",
    "RequestProject/NonUniform.lean",
    "RequestProject/AttainmentAndStaggered.lean",
    "RequestProject/CorridorFunctional.lean",
    "RequestProject/PointProcess.lean",
    "RequestProject/PoissonThermodynamics.lean",
    "RequestProject/UnconditionalTheorems.lean",
]

def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


decl_count = 0
for mod in proof_modules:
    text = (root / mod).read_text()
    code_only = strip_lean_comments(text)
    assert not re.search(r"\b(axiom|sorry|sorryAx|admit)\b", code_only), mod
    decl_count += len(re.findall(r"(?m)^(?:lemma|theorem)\s+", text))

assert (root / "RequestProject/SectionReview.lean").read_text().count("\nlemma ") == 15
assert decl_count == 404, f"Expected 404 proved declarations, found {decl_count}"

for rel in sorted(actual):
    path = root / rel
    if path.suffix in {
        ".lean",
        ".md",
        ".toml",
        ".py",
        ".sh",
        ".yml",
        ".cff",
        ".json",
        ".html",
        ".dot",
        ".svg",
    } or path.name in {
        ".gitignore",
        "LICENSE",
        "lean-toolchain",
    }:
        data = path.read_text()
        if path.name != "verify-public-text.py":
            assert "/workspace/nucleus/" not in data, path
            assert "/opt/mathlib" not in data, path

axiom_checks = (root / "RequestProject/AxiomCheck.lean").read_text().count("#print axioms")
assert axiom_checks == 404, f"Expected 404 #print axioms checks, found {axiom_checks}"
assert len(re.findall(r"\(\[.*?\]\(\.?\.?/", (root / "README.md").read_text())) == 0

import hashlib
sums_lines = [ln.strip() for ln in (root / "SHA256SUMS.txt").read_text().splitlines() if ln.strip()]
assert len(sums_lines) == len(expected) - 1
for ln in sums_lines:
    digest, rel_path = ln.split("  ", 1)
    actual_digest = hashlib.sha256((root / rel_path).read_bytes()).hexdigest()
    assert digest == actual_digest, f"SHA256 mismatch for {rel_path}: {digest} != {actual_digest}"

print("PASS: 40-file allowlist, SHA-256 checksums, 404 proved declarations, 404 axiom checks, zero sorry/axiom, and no private build paths.")

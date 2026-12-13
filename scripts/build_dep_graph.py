#!/usr/bin/env python3
"""Build kernel-verified dependency graphs (DOT, SVG, Mermaid MD, HTML) from docs/dependency-data.json.

Usage:
    python3 scripts/build_dep_graph.py
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import html
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "docs" / "dependency-data.json"
AXIOM_CHECK_PATH = ROOT / "RequestProject" / "AxiomCheck.lean"

MODULES_11 = [
    "RequestProject.SectionReview",
    "RequestProject.CoveringRoute",
    "RequestProject.DenseRegime",
    "RequestProject.SparseAndStops",
    "RequestProject.ThermodynamicLimit",
    "RequestProject.NonUniform",
    "RequestProject.AttainmentAndStaggered",
    "RequestProject.CorridorFunctional",
    "RequestProject.PointProcess",
    "RequestProject.PoissonThermodynamics",
    "RequestProject.UnconditionalTheorems",
]

MODULE_ROLES = {
    "RequestProject.SectionReview": "Seed algebra & scaling checks",
    "RequestProject.CoveringRoute": "Core formulation, Lemmas 1–3 & 10",
    "RequestProject.DenseRegime": "Dense G(κ), diamond measure, Remark 2",
    "RequestProject.SparseAndStops": "Sparse regime (Prop. 1) & Remark 1",
    "RequestProject.ThermodynamicLimit": "Lemmas 4–9, 11 & conditional Thm. 1",
    "RequestProject.NonUniform": "Riemann pinch & conditional Thm. 2",
    "RequestProject.AttainmentAndStaggered": "Exact attainment, staggered tour, SLLN",
    "RequestProject.CorridorFunctional": "Concrete corridor L^B (Lemma 5)",
    "RequestProject.PointProcess": "Borel measurability & Poisson measures",
    "RequestProject.PoissonThermodynamics": "Concrete limits, unconditional Props. 1–2",
    "RequestProject.UnconditionalTheorems": "Unconditional Thms. 1–2 & Remark 1",
}

CATEGORIES = {
    "foundation": {
        "label": "Foundations",
        "fill": "#eef2ff",
        "stroke": "#4f46e5",
        "text": "#1e1b4b",
        "badge": "#4338ca",
        "dark_fill": "#1e1b4b",
        "dark_stroke": "#818cf8",
        "dark_text": "#e0e7ff",
    },
    "lemma": {
        "label": "Lemmas (1–11)",
        "fill": "#eff6ff",
        "stroke": "#2563eb",
        "text": "#172554",
        "badge": "#1d4ed8",
        "dark_fill": "#172554",
        "dark_stroke": "#60a5fa",
        "dark_text": "#dbeafe",
    },
    "theorem": {
        "label": "Main Theorems (1–2)",
        "fill": "#ecfdf5",
        "stroke": "#059669",
        "text": "#064e3b",
        "badge": "#047857",
        "dark_fill": "#064e3b",
        "dark_stroke": "#34d399",
        "dark_text": "#d1fae5",
    },
    "proposition": {
        "label": "Propositions (1–2)",
        "fill": "#fffbeb",
        "stroke": "#d97706",
        "text": "#78350f",
        "badge": "#b45309",
        "dark_fill": "#451a03",
        "dark_stroke": "#fbbf24",
        "dark_text": "#fef3c7",
    },
    "remark": {
        "label": "Remarks (1–2)",
        "fill": "#faf5ff",
        "stroke": "#9333ea",
        "text": "#3b0764",
        "badge": "#7e22ce",
        "dark_fill": "#3b0764",
        "dark_stroke": "#c084fc",
        "dark_text": "#f3e8ff",
    },
}

MODULE_COLORS = {
    "seed": {"fill": "#f8fafc", "stroke": "#64748b", "text": "#0f172a"},
    "det": {"fill": "#eff6ff", "stroke": "#2563eb", "text": "#172554"},
    "prob": {"fill": "#eef2ff", "stroke": "#4f46e5", "text": "#1e1b4b"},
    "conc": {"fill": "#ecfdf5", "stroke": "#059669", "text": "#064e3b"},
}

MODULE_TIER_GROUP = {
    "RequestProject.SectionReview": "seed",
    "RequestProject.CoveringRoute": "det",
    "RequestProject.DenseRegime": "det",
    "RequestProject.SparseAndStops": "det",
    "RequestProject.ThermodynamicLimit": "prob",
    "RequestProject.NonUniform": "prob",
    "RequestProject.AttainmentAndStaggered": "det",
    "RequestProject.CorridorFunctional": "det",
    "RequestProject.PointProcess": "prob",
    "RequestProject.PoissonThermodynamics": "conc",
    "RequestProject.UnconditionalTheorems": "conc",
}


@dataclass(frozen=True)
class PaperNodeSpec:
    id: str
    short_title: str
    title: str
    section: str
    category: str
    summary: str
    decls: tuple[str, ...]


PAPER_SPECS: tuple[PaperNodeSpec, ...] = (
    PaperNodeSpec(
        id="prob_form",
        short_title="Problem Formulation",
        title="Problem Formulation",
        section="Sec. 2.1",
        category="foundation",
        summary="Planar l1 covering-route functional covCost (L_{c,a}(F)), TSP functional tspCost, and rectangle stop-clamping invariance.",
        decls=(
            "CoveringRoute.covCost",
            "CoveringRoute.tspCost",
            "CoveringRoute.covCost_restricted_eq",
        ),
    ),
    PaperNodeSpec(
        id="attainment",
        short_title="Exact Attainment",
        title="Exact Attainment of Minimum Cost",
        section="Sec. 2.1",
        category="foundation",
        summary="Compactness proof that an optimal feasible pair (S*, T*) attaining covCost c a F with |S*| <= |F| always exists.",
        decls=(
            "AttainmentAndStaggered.covCost_attained",
        ),
    ),
    PaperNodeSpec(
        id="point_proc",
        short_title="Point-Process Layer",
        title="Measurability & Spatial Point-Process Layer",
        section="Foundations",
        category="foundation",
        summary="Lower semicontinuity and Borel measurability of covCost/corridorSquareCost, concrete uniform/density/IID measures, and M-ary Poisson sub-/superadditivity.",
        decls=(
            "PointProcess.measurable_covCost_vec",
            "PointProcess.measurable_corridorSquareCost_vec",
            "PointProcess.uniformSquareMeasure",
            "PointProcess.densityMeasure",
            "PointProcess.canonicalIIDMeasure",
            "PointProcess.poisson_binary_subadditive",
            "PointProcess.regionPoisson_subadditive_M",
            "PointProcess.regionPoisson_superadditive_M",
            "PointProcess.admissible_clampedCovCost",
            "PointProcess.admissible_corridorSquareCost",
        ),
    ),
    PaperNodeSpec(
        id="lem_1",
        short_title="Lemma 1: Scaling",
        title="Lemma 1: Scaling & Coordinate Reduction",
        section="Sec. 2.2, eq. (3)",
        category="lemma",
        summary="Translation invariance, homogeneity L_{alpha c, alpha a}(alpha * F) = alpha L_{c,a}(F), and blown-up coordinate reduction.",
        decls=(
            "CoveringRoute.covCost_translate",
            "CoveringRoute.lem_scaling",
            "CoveringRoute.lem_scaling_reduction",
            "SectionReview.solutionCost_smul",
        ),
    ),
    PaperNodeSpec(
        id="lem_2",
        short_title="Lemma 2: Basic Bounds",
        title="Lemma 2: Smoothness & Normalized Bound",
        section="App. A.2.1, eqs. (15)-(16)",
        category="lemma",
        summary="Few's planar strip TSP bound, demand monotonicity, insertion/deletion smoothness, and normalized window upper bound.",
        decls=(
            "CoveringRoute.tspCost_le_strip_bound",
            "CoveringRoute.covCost_mono",
            "CoveringRoute.covCost_union_le",
            "CoveringRoute.lem_insertion_smoothness",
            "CoveringRoute.lem_poisson_normalized_bound",
        ),
    ),
    PaperNodeSpec(
        id="lem_3",
        short_title="Lemma 3: Subadditivity",
        title="Lemma 3: Partition & Grid Subadditivity",
        section="App. A.2.1, eq. (17)",
        category="lemma",
        summary="Anchor-tour grafting subadditivity over M subrectangles and m x m square grid error bound 20 m s.",
        decls=(
            "CoveringRoute.lem_partition_subadditivity",
            "CoveringRoute.lem_grid_subadditivity",
        ),
    ),
    PaperNodeSpec(
        id="lem_4",
        short_title="Lemma 4: Pos. Density",
        title="Lemma 4: Positive Asymptotic Density",
        section="App. A.2.2",
        category="lemma",
        summary="4r-separated demands force 2r-separated stops and tour length >= 2r(K-1)+, yielding positive Poisson density theta(r) > 0.",
        decls=(
            "DenseRegime.tourLen_ge_of_pairwise_separated",
            "ThermodynamicLimit.covCost_ge_of_separated_demands",
            "ThermodynamicLimit.thetaDensity_pos",
            "ThermodynamicLimit.lem_positive_density",
            "PoissonThermodynamics.PhiPoisson_lower_bound",
        ),
    ),
    PaperNodeSpec(
        id="lem_5",
        short_title="Lemma 5: Corridor L^B",
        title="Lemma 5: Boundary Functional & Repair",
        section="App. A.2.3, eqs. (18)-(20)",
        category="lemma",
        summary="Concrete single-route corridor functional corridorCost (L^B), superadditivity, perimeter-strip repair, and O((s+r)/s^2) repair gap.",
        decls=(
            "ThermodynamicLimit.covCost_small_window_le",
            "ThermodynamicLimit.perimeter_strip_point_covered",
            "ThermodynamicLimit.BoundaryFunctionalSpec",
            "ThermodynamicLimit.tendsto_boundary_repair_gap_zero",
            "CorridorFunctional.corridorCost_superadditive",
            "CorridorFunctional.covCost_le_corridorCost_repair",
            "CorridorFunctional.concreteBoundaryFunctionalSpec",
            "CorridorFunctional.exists_boundaryFunctionalSpec",
        ),
    ),
    PaperNodeSpec(
        id="lem_6",
        short_title="Lemma 6: Mean Limit",
        title="Lemma 6: Mean Thermodynamic Limit",
        section="App. A.2.4",
        category="lemma",
        summary="Dyadic and real-window ceiling tiling proving muTherm(r, a) = lim Phi(lambda)/lambda^2 in (0, inf) and defining phiKappa.",
        decls=(
            "ThermodynamicLimit.lem_mean_thermodynamic_limit",
            "PoissonThermodynamics.muTherm",
            "PoissonThermodynamics.phiKappa",
            "PoissonThermodynamics.tendsto_PhiPoisson_div_sq",
            "PoissonThermodynamics.muTherm_pos",
            "PoissonThermodynamics.phiKappa_pos",
            "PoissonThermodynamics.tendsto_PhiCorridor_div_sq",
            "PoissonThermodynamics.tendsto_PhiTSP_div_sq",
            "PoissonThermodynamics.beta1TSP_pos",
        ),
    ),
    PaperNodeSpec(
        id="lem_7",
        short_title="Lemma 7: Strong Limit",
        title="Lemma 7: Strong Fixed-Radius Limit",
        section="App. A.3.1",
        category="lemma",
        summary="Countable-K multigrid strong law of large numbers, real-window monotone interpolation, and sqrt(eta) intensity scaling.",
        decls=(
            "ThermodynamicLimit.tendsto_real_window_of_nat_monotone",
            "ThermodynamicLimit.lem_strong_intensity_scaling",
            "AttainmentAndStaggered.lem_strong_multigrid_ae",
            "PoissonThermodynamics.lem_strong_concrete",
        ),
    ),
    PaperNodeSpec(
        id="lem_8",
        short_title="Lemma 8: Intensity Cont.",
        title="Lemma 8: Intensity Stability & Continuity",
        section="App. A.3.2",
        category="lemma",
        summary="Intensity-superposition increment bound and continuity of phi_kappa(gamma) on (0, inf).",
        decls=(
            "ThermodynamicLimit.continuousOn_H_of_stability",
            "PoissonThermodynamics.intensity_increment_H",
            "PoissonThermodynamics.continuousOn_phiKappa",
        ),
    ),
    PaperNodeSpec(
        id="lem_9",
        short_title="Lemma 9: Var. Radius",
        title="Lemma 9: Variable-Radius & De-Poissonization",
        section="App. A.3.3-A.4",
        category="lemma",
        summary="Poisson Chernoff bound for variable-radius almost-sure limits and O(n^{-1/4}) mean de-Poissonization.",
        decls=(
            "ThermodynamicLimit.variable_radius_dilation",
            "ThermodynamicLimit.chernoff_poisson_exponent_ge_quarter",
            "ThermodynamicLimit.lem_variable_radius_ae",
            "ThermodynamicLimit.lem_mean_depoissonization",
        ),
    ),
    PaperNodeSpec(
        id="lem_10",
        short_title="Lemma 10: Local Replace",
        title="Lemma 10: Local Replacement Bound",
        section="App. A.5.1, eq. (32)",
        category="lemma",
        summary="Deterministic local perturbation bound a + 2c + 2 max(d1(x, z_x), d1(y, z_y)) upon replacing one demand point.",
        decls=(
            "CoveringRoute.covCost_insert_le_add_local",
            "CoveringRoute.lem_local_replacement",
        ),
    ),
    PaperNodeSpec(
        id="lem_11",
        short_title="Lemma 11: 4th-Moment Tail",
        title="Lemma 11: Fourth-Moment Martingale Concentration",
        section="App. A.5.2",
        category="lemma",
        summary="Self-contained Rosenthal fourth-moment martingale inequality, cell-miss tail bound, and Borel-Cantelli complete convergence.",
        decls=(
            "ThermodynamicLimit.martingale_fourth_moment_le",
            "ThermodynamicLimit.cell_miss_prob_le",
            "ThermodynamicLimit.prob_abs_gt_le_fourth_moment",
            "ThermodynamicLimit.summable_log_sq_div_sq",
            "ThermodynamicLimit.complete_convergence_implies_ae",
            "UnconditionalTheorems.single_increment_fourth_moment_le",
            "UnconditionalTheorems.binom_fourth_moment_le",
        ),
    ),
    PaperNodeSpec(
        id="thm_1",
        short_title="Theorem 1: BHH Law",
        title="Theorem 1: Homogeneous Scaling Law",
        section="Sec. 3",
        category="theorem",
        summary="Unconditional BHH-type scaling law: L_n / sqrt(A n) -> phi_kappa(gamma) > 0 both in expectation and almost surely, with canonical witness.",
        decls=(
            "ThermodynamicLimit.thm_main",
            "UnconditionalTheorems.thm_main_unconditional",
            "UnconditionalTheorems.thm_main_canonical_nonvacuous",
        ),
    ),
    PaperNodeSpec(
        id="thm_2",
        short_title="Theorem 2: Non-Uniform",
        title="Theorem 2: Non-Uniform Demand Scaling Law",
        section="Sec. 5, eq. (9), App. A.8",
        category="theorem",
        summary="Dyadic Riemann good-cell pinch and coupling proving L_n / sqrt(n) -> int_R sqrt(delta x) phi_kappa(gamma_0 delta x) in L1, E, and P.",
        decls=(
            "NonUniform.uniformContinuousOn_localIntegrand",
            "NonUniform.riemann_good_cells_tendsto_integral",
            "NonUniform.exceptional_region_upper_bound",
            "NonUniform.nonuniform_coupling_pointwise",
            "NonUniform.countable_grid_pinch",
            "NonUniform.thm_nonuniform",
            "UnconditionalTheorems.exists_good_dyadic_cells",
            "UnconditionalTheorems.poissonExp_nonuniform_L1_tendsto",
            "UnconditionalTheorems.thm_nonuniform_unconditional",
            "UnconditionalTheorems.thm_nonuniform_canonical_nonvacuous",
        ),
    ),
    PaperNodeSpec(
        id="prop_1",
        short_title="Prop. 1: Sparse Regime",
        title="Proposition 1: Sparse Regime & Non-Monotonicity",
        section="Sec. 3.1, eq. (6), App. A.6",
        category="proposition",
        summary="Finite-sample sparse sandwich, O(gamma^{3/2}) expansion around beta_1, phi_kappa(0+) = beta_1, and global non-monotonicity for kappa > 2.",
        decls=(
            "SparseAndStops.tspCost_le_tourLen_add_detours",
            "SparseAndStops.card_isolatedDemands_le_stops",
            "SparseAndStops.finite_sparse_sandwich",
            "SparseAndStops.prop_sparse_expansion",
            "SparseAndStops.prop_sparse_tendsto_zero",
            "SparseAndStops.prop_sparse_hump_of_gt_two",
            "SparseAndStops.prop_sparse_nonmonotone",
            "PoissonThermodynamics.prop_sparse_expansion_unconditional",
            "PoissonThermodynamics.prop_sparse_tendsto_zero_unconditional",
            "PoissonThermodynamics.prop_sparse_hump_unconditional",
            "PoissonThermodynamics.prop_sparse_nonmonotone_unconditional",
        ),
    ),
    PaperNodeSpec(
        id="prop_2",
        short_title="Prop. 2: Dense G(κ)",
        title="Proposition 2: Exact Dense Regime G(κ)",
        section="Sec. 3.2, eqs. (7)-(8), App. A.7",
        category="proposition",
        summary="Exact 2D Lebesgue l1 diamond area 2 rho^2, Jensen lower bound, staggered serpentine covering tour, and sqrt(gamma) phi_kappa(gamma) -> G(kappa).",
        decls=(
            "DenseRegime.csInf_fcost_eq_gExact",
            "DenseRegime.GExact_closed_form",
            "DenseRegime.GExact_lt_gExact",
            "DenseRegime.volume_l1BallAt",
            "DenseRegime.volume_diff_l1BallAt_le",
            "DenseRegime.concaveOn_fRho",
            "DenseRegime.dense_pointwise_lower_bound",
            "DenseRegime.prop_dense",
            "AttainmentAndStaggered.covCost_staggered_upper_bound",
            "PoissonThermodynamics.prop_dense_unconditional",
        ),
    ),
    PaperNodeSpec(
        id="rem_1",
        short_title="Remark 1: Stop Counts",
        title="Remark 1: Companion Stop-Count Law",
        section="Sec. 3, eqs. (4)-(5)",
        category="remark",
        summary="Concavity of kappa -> phi_kappa(gamma), subdifferential sandwich, and a.s. convergence |S_n*| / n -> phi'_kappa(gamma) / sqrt(gamma).",
        decls=(
            "SparseAndStops.concaveOn_sampleNormCost",
            "SparseAndStops.concaveOn_pointwise_limit",
            "SparseAndStops.stopCount_diff_quotient_sandwich",
            "SparseAndStops.rem_stopcount_tendsto",
            "SparseAndStops.rem_stopcount_zero_price",
            "SparseAndStops.rem_stopcount_dense_upper",
            "UnconditionalTheorems.concaveOn_phiKappa",
            "UnconditionalTheorems.rem_stopcount_unconditional",
        ),
    ),
    PaperNodeSpec(
        id="rem_2",
        short_title="Remark 2: Stop Price",
        title="Remark 2: Canonical Price of Stop Minimization",
        section="Sec. 3.2, App. A.9",
        category="remark",
        summary="Area stop-count lower bound, canonical diamond lattice tiling, and exact factor-2 tour length penalty 2 G(0) lambda^2 / r.",
        decls=(
            "DenseRegime.min_stops_square_lower_bound",
            "DenseRegime.diamondLattice_pairwise_separated",
            "DenseRegime.diamondLattice_covers_plane",
            "DenseRegime.rem_lexmin_factor_two",
        ),
    ),
)


def compute_ancestors(decl_map: dict[str, dict]) -> dict[str, set[str]]:
    """Compute transitive dependency sets over all Lean constants using iterative BFS."""
    anc: dict[str, set[str]] = {}
    for name in decl_map:
        visited: set[str] = set()
        q = deque(decl_map[name]["used"])
        while q:
            u = q.popleft()
            if u not in visited:
                visited.add(u)
                for p in decl_map[u]["used"]:
                    if p not in visited:
                        q.append(p)
        anc[name] = visited
    return anc


def transitive_reduction(nodes: list[str], edges_set: set[tuple[str, str]]) -> list[tuple[str, str]]:
    """Return the transitive reduction of a DAG (requires edges_set to be acyclic)."""
    reach: set[tuple[str, str]] = set(edges_set)
    changed = True
    while changed:
        changed = False
        for u in nodes:
            for m in nodes:
                if (u, m) not in reach:
                    continue
                for v in nodes:
                    if (m, v) in reach and (u, v) not in reach:
                        reach.add((u, v))
                        changed = True
    reduced = []
    for (u, v) in sorted(edges_set):
        if not any(c != u and c != v and (u, c) in reach and (c, v) in reach for c in nodes):
            reduced.append((u, v))
    return reduced


def topo_sort(nodes: list[str], edges_set: set[tuple[str, str]]) -> list[str]:
    in_deg = {n: 0 for n in nodes}
    adj: dict[str, list[str]] = {n: [] for n in nodes}
    for u, v in sorted(edges_set):
        adj[u].append(v)
        in_deg[v] += 1
    q = deque(sorted(n for n, d in in_deg.items() if d == 0))
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in adj[u]:
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q.append(v)
    if len(order) != len(nodes):
        rem = [n for n in nodes if n not in order]
        raise RuntimeError(f"Graph contains a cycle involving: {rem}")
    return order


def layered_layout(
    nodes: list[str],
    edges_for_layout: list[tuple[str, str]],
    box_w: int,
    box_h: int,
    h_gap: int,
    v_gap: int,
    margin_x: int,
    top_y: int,
    min_width: int = 0,
) -> tuple[dict[str, tuple[float, float]], dict[str, int], int, int]:
    """Longest-path layer assignment + multi-pass barycenter ordering + centered coordinates."""
    edges_set = set(edges_for_layout)
    order = topo_sort(nodes, edges_set)

    preds: dict[str, list[str]] = {n: [] for n in nodes}
    succs: dict[str, list[str]] = {n: [] for n in nodes}
    for u, v in edges_for_layout:
        preds[v].append(u)
        succs[u].append(v)

    layer: dict[str, int] = {n: 0 for n in nodes}
    for u in order:
        for v in succs[u]:
            if layer[v] < layer[u] + 1:
                layer[v] = layer[u] + 1

    max_layer = max(layer.values()) if layer else 0
    layers: list[list[str]] = [[] for _ in range(max_layer + 1)]
    for n in order:
        layers[layer[n]].append(n)

    # Multi-pass barycenter sweep to minimize edge crossings
    for _ in range(6):
        pos = {}
        for l_idx, row in enumerate(layers):
            for idx, n in enumerate(row):
                pos[n] = float(idx)
        for l_idx in range(1, len(layers)):
            def key_down(n: str) -> tuple[float, int]:
                ps = preds[n]
                if not ps:
                    return (pos[n], order.index(n))
                return (sum(pos[p] for p in ps) / len(ps), order.index(n))
            layers[l_idx].sort(key=key_down)
            for idx, n in enumerate(layers[l_idx]):
                pos[n] = float(idx)
        for l_idx in range(len(layers) - 2, -1, -1):
            def key_up(n: str) -> tuple[float, int]:
                ss = succs[n]
                if not ss:
                    return (pos[n], order.index(n))
                return (sum(pos[s] for s in ss) / len(ss), order.index(n))
            layers[l_idx].sort(key=key_up)
            for idx, n in enumerate(layers[l_idx]):
                pos[n] = float(idx)

    max_row_len = max((len(r) for r in layers), default=1)
    content_w = max_row_len * box_w + max(0, max_row_len - 1) * h_gap
    total_w = max(min_width, content_w + 2 * margin_x)

    coords: dict[str, tuple[float, float]] = {}
    for l_idx, row in enumerate(layers):
        row_w = len(row) * box_w + max(0, len(row) - 1) * h_gap
        start_x = (total_w - row_w) / 2.0
        y = top_y + l_idx * (box_h + v_gap)
        for idx, n in enumerate(row):
            x = start_x + idx * (box_w + h_gap)
            coords[n] = (x, y)

    total_h = top_y + (max_layer + 1) * box_h + max_layer * v_gap
    return coords, layer, int(total_w), int(total_h)


def edge_curve_and_mid(
    u_xy: tuple[float, float],
    v_xy: tuple[float, float],
    u_layer: int,
    v_layer: int,
    box_w: int,
    box_h: int,
    total_w: int,
    edge_idx: int,
) -> tuple[str, float, float]:
    """Compute smooth cubic Bezier path and true curve midpoint, bowing skip-layer edges cleanly."""
    sx, sy = u_xy[0] + box_w / 2.0, u_xy[1] + box_h
    tx, ty = v_xy[0] + box_w / 2.0, v_xy[1] - 2.0
    dy = (ty - sy) * 0.46
    span = v_layer - u_layer
    if span > 1:
        # Bow outward toward the nearer side margin so skip-layer edges never cut through intermediate boxes
        side = -1.0 if (sx + tx) * 0.5 <= total_w * 0.5 else 1.0
        bow = side * (95.0 + 28.0 * (span - 2) + (edge_idx % 3) * 38.0)
        c1x = max(24.0, min(total_w - 24.0, sx + bow))
        c1y = sy + dy
        c2x = max(24.0, min(total_w - 24.0, tx + bow))
        c2y = ty - dy
        t = 0.34 if (edge_idx % 2 == 0) else 0.66
    else:
        c1x, c1y = sx, sy + dy
        c2x, c2y = tx, ty - dy
        t = 0.5
    d = f"M {sx:.1f} {sy:.1f} C {c1x:.1f} {c1y:.1f}, {c2x:.1f} {c2y:.1f}, {tx:.1f} {ty:.1f}"
    mt = 1.0 - t
    mx = (mt ** 3) * sx + 3 * (mt ** 2) * t * c1x + 3 * mt * (t ** 2) * c2x + (t ** 3) * tx
    my = (mt ** 3) * sy + 3 * (mt ** 2) * t * c1y + 3 * mt * (t ** 2) * c2y + (t ** 3) * ty
    return d, mx, my


def render_paper_dot(
    specs_by_id: dict[str, PaperNodeSpec],
    reduced_edges: list[tuple[str, str]],
) -> str:
    lines = [
        "digraph PaperDependencyGraph {",
        '  rankdir=TB;',
        '  bgcolor="white";',
        '  pad="0.35";',
        '  nodesep="0.45";',
        '  ranksep="0.65";',
        '  node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=11, margin="0.14,0.08"];',
        '  edge [color="#64748b", penwidth=1.4, arrowsize=0.75];',
        "",
    ]
    for nid, spec in specs_by_id.items():
        cat = CATEGORIES[spec.category]
        label = f"{spec.short_title}\\n({spec.section} · {len(spec.decls)} decls)"
        lines.append(
            f'  {nid} [label="{label}", fillcolor="{cat["fill"]}", color="{cat["stroke"]}", fontcolor="{cat["text"]}"];'
        )
    lines.append("")
    for u, v in reduced_edges:
        lines.append(f"  {u} -> {v};")
    lines.append("}")
    return "\n".join(lines) + "\n"


def render_module_dot(
    modules: list[str],
    mod_stats: dict[str, dict],
    reduced_edges: list[tuple[str, str, int]],
) -> str:
    lines = [
        "digraph ModuleDependencyGraph {",
        '  rankdir=TB;',
        '  bgcolor="white";',
        '  pad="0.35";',
        '  nodesep="0.50";',
        '  ranksep="0.70";',
        '  node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=11, margin="0.16,0.09"];',
        '  edge [color="#475569", fontname="Helvetica", fontsize=9, fontcolor="#334155", penwidth=1.4, arrowsize=0.75];',
        "",
    ]
    for m in modules:
        short = m.split(".")[1]
        st = mod_stats[m]
        pal = MODULE_COLORS[MODULE_TIER_GROUP[m]]
        label = f"{short}\\n({st['audited']} audited · {st['loc']} LOC)"
        lines.append(
            f'  {short} [label="{label}", fillcolor="{pal["fill"]}", color="{pal["stroke"]}", fontcolor="{pal["text"]}"];'
        )
    lines.append("")
    for u, v, w in reduced_edges:
        lines.append(f'  {u.split(".")[1]} -> {v.split(".")[1]} [label=" {w}"];')
    lines.append("}")
    return "\n".join(lines) + "\n"


def render_paper_svg(
    specs_by_id: dict[str, PaperNodeSpec],
    reduced_edges: list[tuple[str, str]],
    total_reach_edges: int,
) -> str:
    nodes = list(specs_by_id.keys())
    box_w, box_h = 200, 62
    h_gap, v_gap = 28, 54
    margin_x, top_y = 90, 86
    coords, layers, w, h = layered_layout(nodes, reduced_edges, box_w, box_h, h_gap, v_gap, margin_x, top_y, min_width=1160)
    legend_h = 54
    total_h = h + legend_h + 24

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {total_h}" width="{w}" height="{total_h}" font-family="-apple-system, BlinkMacSystemFont, \'Segoe UI\', Helvetica, Arial, sans-serif">',
        "  <defs>",
        '    <marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">',
        '      <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="#64748b"/>',
        "    </marker>",
        '    <filter id="shadow" x="-5%" y="-5%" width="110%" height="115%">',
        '      <feDropShadow dx="0" dy="1.5" stdDeviation="2" flood-color="#0f172a" flood-opacity="0.08"/>',
        "    </filter>",
        "  </defs>",
        f'  <rect width="{w}" height="{total_h}" fill="#ffffff"/>',
        f'  <text x="{w / 2}" y="34" text-anchor="middle" font-size="19" font-weight="700" fill="#0f172a">Lean-Verified Paper Dependency Graph (covering-route-lean)</text>',
        f'  <text x="{w / 2}" y="56" text-anchor="middle" font-size="12" fill="#475569">Transitive reduction of exact Lean v4.28.0 kernel dependencies across 20 manuscript results ({len(reduced_edges)} reduced edges / {total_reach_edges} reachability edges)</text>',
        '  <g id="edges">',
    ]

    for idx, (u, v) in enumerate(reduced_edges):
        d, _, _ = edge_curve_and_mid(coords[u], coords[v], layers[u], layers[v], box_w, box_h, w, idx)
        parts.append(f'    <path d="{d}" fill="none" stroke="#94a3b8" stroke-width="1.65" marker-end="url(#arrow)"/>')

    parts.append("  </g>")
    parts.append('  <g id="nodes">')
    for nid in nodes:
        spec = specs_by_id[nid]
        cat = CATEGORIES[spec.category]
        x, y = coords[nid]
        cx = x + box_w / 2.0
        parts.append(f'    <g filter="url(#shadow)">')
        parts.append(
            f'      <rect x="{x:.1f}" y="{y:.1f}" width="{box_w}" height="{box_h}" rx="9" ry="9" fill="{cat["fill"]}" stroke="{cat["stroke"]}" stroke-width="1.8"/>'
        )
        parts.append(
            f'      <text x="{cx:.1f}" y="{y + 25:.1f}" text-anchor="middle" font-size="13" font-weight="700" fill="{cat["text"]}">{html.escape(spec.short_title)}</text>'
        )
        parts.append(
            f'      <text x="{cx:.1f}" y="{y + 44:.1f}" text-anchor="middle" font-size="10.5" fill="{cat["badge"]}">{html.escape(spec.section)} · {len(spec.decls)} decls</text>'
        )
        parts.append("    </g>")
    parts.append("  </g>")

    # Legend
    ly = h + 22
    items = list(CATEGORIES.values())
    item_w = 155
    start_lx = (w - len(items) * item_w) / 2.0
    parts.append('  <g id="legend">')
    for idx, cat in enumerate(items):
        lx = start_lx + idx * item_w
        parts.append(
            f'    <rect x="{lx:.1f}" y="{ly}" width="16" height="16" rx="4" fill="{cat["fill"]}" stroke="{cat["stroke"]}" stroke-width="1.6"/>'
        )
        parts.append(
            f'    <text x="{lx + 22:.1f}" y="{ly + 12}" font-size="11.5" font-weight="600" fill="#334155">{html.escape(cat["label"])}</text>'
        )
    parts.append("  </g>")
    parts.append("</svg>\n")
    return "\n".join(parts)


def render_module_svg(
    modules: list[str],
    mod_stats: dict[str, dict],
    reduced_edges: list[tuple[str, str, int]],
) -> str:
    layout_edges = [(u, v) for u, v, _ in reduced_edges]
    box_w, box_h = 228, 66
    h_gap, v_gap = 40, 62
    margin_x, top_y = 64, 86
    coords, layers, w, h = layered_layout(modules, layout_edges, box_w, box_h, h_gap, v_gap, margin_x, top_y, min_width=900)
    total_h = h + 66

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {total_h}" width="{w}" height="{total_h}" font-family="-apple-system, BlinkMacSystemFont, \'Segoe UI\', Helvetica, Arial, sans-serif">',
        "  <defs>",
        '    <marker id="arrow-m" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">',
        '      <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="#475569"/>',
        "    </marker>",
        '    <filter id="shadow-m" x="-5%" y="-5%" width="110%" height="115%">',
        '      <feDropShadow dx="0" dy="1.5" stdDeviation="2" flood-color="#0f172a" flood-opacity="0.08"/>',
        "    </filter>",
        "  </defs>",
        f'  <rect width="{w}" height="{total_h}" fill="#ffffff"/>',
        f'  <text x="{w / 2}" y="34" text-anchor="middle" font-size="19" font-weight="700" fill="#0f172a">Lean Module Kernel Dependency Graph (RequestProject.*)</text>',
        f'  <text x="{w / 2}" y="56" text-anchor="middle" font-size="12" fill="#475569">Transitive reduction of cross-module kernel references (11 proof modules, 404 audited lemmas/theorems; edge labels = direct constant refs)</text>',
        '  <g id="edges">',
    ]

    for idx, (u, v, weight) in enumerate(reduced_edges):
        d, mx, my = edge_curve_and_mid(coords[u], coords[v], layers[u], layers[v], box_w, box_h, w, idx)
        sw = min(3.2, 1.3 + weight / 90.0)
        parts.append(f'    <path d="{d}" fill="none" stroke="#64748b" stroke-width="{sw:.2f}" marker-end="url(#arrow-m)"/>')
        label = f"{weight} ref" if weight == 1 else f"{weight} refs"
        pw = max(44, len(label) * 6 + 10)
        parts.append(f'    <rect x="{mx - pw / 2:.1f}" y="{my - 9:.1f}" width="{pw}" height="18" rx="9" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>')
        parts.append(f'    <text x="{mx:.1f}" y="{my + 3.5:.1f}" text-anchor="middle" font-size="9.5" font-weight="600" fill="#334155">{label}</text>')

    parts.append("  </g>")
    parts.append('  <g id="nodes">')
    for m in modules:
        short = m.split(".")[1]
        st = mod_stats[m]
        pal = MODULE_COLORS[MODULE_TIER_GROUP[m]]
        x, y = coords[m]
        cx = x + box_w / 2.0
        parts.append('    <g filter="url(#shadow-m)">')
        parts.append(
            f'      <rect x="{x:.1f}" y="{y:.1f}" width="{box_w}" height="{box_h}" rx="9" ry="9" fill="{pal["fill"]}" stroke="{pal["stroke"]}" stroke-width="1.8"/>'
        )
        parts.append(
            f'      <text x="{cx:.1f}" y="{y + 24:.1f}" text-anchor="middle" font-size="13" font-weight="700" fill="{pal["text"]}">{html.escape(short)}</text>'
        )
        parts.append(
            f'      <text x="{cx:.1f}" y="{y + 42:.1f}" text-anchor="middle" font-size="10.5" fill="#334155">{st["audited"]} audited · {st["total"]} consts · {st["loc"]} LOC</text>'
        )
        parts.append(
            f'      <text x="{cx:.1f}" y="{y + 56:.1f}" text-anchor="middle" font-size="9.5" fill="#64748b">{html.escape(MODULE_ROLES[m])}</text>'
        )
        parts.append("    </g>")
    parts.append("  </g>")

    # Legend
    ly = h + 22
    leg_items = [
        ("Seed Layer", MODULE_COLORS["seed"]),
        ("Deterministic & Corridor", MODULE_COLORS["det"]),
        ("Thermodynamic & Point Process", MODULE_COLORS["prob"]),
        ("Unconditional Closure", MODULE_COLORS["conc"]),
    ]
    item_w = 200
    start_lx = (w - len(leg_items) * item_w) / 2.0
    parts.append('  <g id="legend">')
    for idx, (lbl, pal) in enumerate(leg_items):
        lx = start_lx + idx * item_w
        parts.append(f'    <rect x="{lx:.1f}" y="{ly}" width="16" height="16" rx="4" fill="{pal["fill"]}" stroke="{pal["stroke"]}" stroke-width="1.6"/>')
        parts.append(f'    <text x="{lx + 22:.1f}" y="{ly + 12}" font-size="11.5" font-weight="600" fill="#334155">{html.escape(lbl)}</text>')
    parts.append("  </g>")
    parts.append("</svg>\n")
    return "\n".join(parts)


def render_markdown(
    specs_by_id: dict[str, PaperNodeSpec],
    paper_red: list[tuple[str, str]],
    paper_all_edges: dict[tuple[str, str], list[tuple[str, str]]],
    modules: list[str],
    mod_stats: dict[str, dict],
    mod_red: list[tuple[str, str, int]],
    mod_all_edges: dict[tuple[str, str], int],
    import_edges: list[tuple[str, str]],
) -> str:
    # Build Mermaid for Paper Graph
    m_paper = ["```mermaid", "flowchart TB"]
    m_paper.append("  classDef foundation fill:#eef2ff,stroke:#4f46e5,color:#1e1b4b,stroke-width:1.5px;")
    m_paper.append("  classDef lemma fill:#eff6ff,stroke:#2563eb,color:#172554,stroke-width:1.5px;")
    m_paper.append("  classDef theorem fill:#ecfdf5,stroke:#059669,color:#064e3b,stroke-width:2px;")
    m_paper.append("  classDef proposition fill:#fffbeb,stroke:#d97706,color:#78350f,stroke-width:1.5px;")
    m_paper.append("  classDef remark fill:#faf5ff,stroke:#9333ea,color:#3b0764,stroke-width:1.5px;")
    for nid, spec in specs_by_id.items():
        m_paper.append(f'  {nid}["{spec.short_title}<br/><small>{spec.section}</small>"]:::{spec.category}')
    for u, v in paper_red:
        m_paper.append(f"  {u} --> {v}")
    m_paper.append("```")

    # Build Mermaid for Module Graph
    m_mod = ["```mermaid", "flowchart TB"]
    m_mod.append("  classDef seed fill:#f8fafc,stroke:#64748b,color:#0f172a,stroke-width:1.5px;")
    m_mod.append("  classDef det fill:#eff6ff,stroke:#2563eb,color:#172554,stroke-width:1.5px;")
    m_mod.append("  classDef prob fill:#eef2ff,stroke:#4f46e5,color:#1e1b4b,stroke-width:1.5px;")
    m_mod.append("  classDef conc fill:#ecfdf5,stroke:#059669,color:#064e3b,stroke-width:2px;")
    for m in modules:
        short = m.split(".")[1]
        st = mod_stats[m]
        tier = MODULE_TIER_GROUP[m]
        m_mod.append(f'  {short}["{short}<br/><small>{st["audited"]} audited · {st["loc"]} LOC</small>"]:::{tier}')
    for u, v, w in mod_red:
        m_mod.append(f'  {u.split(".")[1]} -->|"{w} refs"| {v.split(".")[1]}')
    m_mod.append("```")

    # Paper table
    p_preds: dict[str, list[str]] = {nid: [] for nid in specs_by_id}
    p_succs: dict[str, list[str]] = {nid: [] for nid in specs_by_id}
    for u, v in paper_red:
        p_preds[v].append(specs_by_id[u].short_title)
        p_succs[u].append(specs_by_id[v].short_title)

    p_rows = []
    for nid, spec in specs_by_id.items():
        mods = sorted({d.split(".")[0] for d in spec.decls})
        preds_str = ", ".join(p_preds[nid]) if p_preds[nid] else "—"
        succs_str = ", ".join(p_succs[nid]) if p_succs[nid] else "—"
        decls_str = ", ".join(f"`{d.split('.')[1]}`" for d in spec.decls[:4])
        if len(spec.decls) > 4:
            decls_str += f" (+{len(spec.decls) - 4} more)"
        p_rows.append(
            f"| **{spec.title}** | {spec.section} | {preds_str} | {succs_str} | {', '.join(f'`{m}`' for m in mods)} | {decls_str} |"
        )

    # Module table
    m_rows = []
    for m in modules:
        short = m.split(".")[1]
        st = mod_stats[m]
        imps = ", ".join(f"`{i.split('.')[1]}`" for i in st["imports"]) if st["imports"] else "—"
        in_refs = sum(w for (src, dst), w in mod_all_edges.items() if dst == m)
        out_refs = sum(w for (src, dst), w in mod_all_edges.items() if src == m)
        m_rows.append(
            f"| `{short}` | {st['audited']} | {st['non_internal']} | {st['total']} | {st['loc']} | {imps} | {in_refs} in / {out_refs} out |"
        )

    return f"""# Lean-Verified Dependency Graphs

Every dependency edge in this document is extracted directly from the compiled
**Lean `v4.28.0` / Mathlib `v4.28.0`** kernel environment (`scripts/extract_deps.lean`)
across all 12 `RequestProject` modules and 1,442 kernel constants (802 non-internal,
404 kernel-audited `lemma` / `theorem` declarations, zero `sorry`).

## Files & interactive viewer

- **Interactive HTML viewer (offline-ready)**: [dependency-graph.html](dependency-graph.html)
- **Paper-result graph**: [paper-dependency-graph.svg](paper-dependency-graph.svg) · [paper-dependency-graph.dot](paper-dependency-graph.dot)
- **Module graph**: [module-dependency-graph.svg](module-dependency-graph.svg) · [module-dependency-graph.dot](module-dependency-graph.dot)
- **Raw kernel dependency JSON**: [dependency-data.json](dependency-data.json)

---

## 1. Paper-result dependency graph (20 manuscript nodes)

This diagram shows the **transitive reduction** ({len(paper_red)} edges) of the
exact kernel reachability DAG ({len(paper_all_edges)} edges) among the paper's
foundations, Lemmas 1–11, Propositions 1–2, Remarks 1–2, and Theorems 1–2.

{chr(10).join(m_paper)}

> **Formalization structure note:** In the Lean kernel proof of `UnconditionalTheorems.thm_main_unconditional`,
> **Theorem 1** flows directly from **Lemma 6** (`tendsto_PhiPoisson_div_sq`), mean de-Poissonization, and
> **Lemma 11** (`binom_fourth_moment_le`, `complete_convergence_implies_ae`), while **Lemma 7** (strong fixed-radius
> SLLN) and **Lemma 9** (variable-radius Poisson limit) stand as formalized parallel/supporting branches from
> Appendix A.3.

### Paper-result dependency summary

| Result | Section / Eq. | Direct Reduced Prerequisites | Direct Reduced Dependents | Lean Module(s) | Key Declarations |
|---|---|---|---|---|---|
{chr(10).join(p_rows)}

---

## 2. Module dependency graph (11 proof modules)

While the Lean source files use a mostly linear `import` chain ({len(import_edges)} direct
`import` edges across the 11 proof modules, imported together by the umbrella module
`RequestProject.lean`), the **actual cross-module kernel reference graph** has
{len(mod_all_edges)} weighted edges and reduces to the {len(mod_red)}-edge DAG below.
For example, `NonUniform` imports `ThermodynamicLimit` in source order, yet its
kernel declarations directly reference only `CoveringRoute` (10 constant refs) because
`NonUniform` abstracts over `H` and `phi` before `UnconditionalTheorems` wires them
to `PoissonThermodynamics`.

{chr(10).join(m_mod)}

### Module statistics

| Module | Audited Lemmas/Theorems | Non-Internal Constants | Total Constants | Lines | Direct Imports | Cross-Module Kernel Refs |
|---|---:|---:|---:|---:|---|---|
{chr(10).join(m_rows)}

---

## Regenerating the graphs

From the repository root (after `lake build RequestProject`):

```sh
lake env lean scripts/extract_deps.lean
python3 scripts/build_dep_graph.py
```
"""


def render_html(payload: dict) -> str:
    payload_json = json.dumps(payload, separators=(",", ":"))
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>covering-route-lean — Dependency Graph Explorer</title>
<style>
  :root {{
    --bg: #f8fafc;
    --surface: #ffffff;
    --surface-2: #f1f5f9;
    --border: #e2e8f0;
    --text: #0f172a;
    --muted: #475569;
    --subtle: #64748b;
    --accent: #2563eb;
    --accent-soft: #dbeafe;
    --up: #0284c7;
    --down: #d97706;
    --sel: #10b981;
    --edge: #94a3b8;
    --shadow: 0 4px 18px rgba(15, 23, 42, 0.08);
  }}
  [data-theme="dark"] {{
    --bg: #0b1120;
    --surface: #111827;
    --surface-2: #1e293b;
    --border: #334155;
    --text: #f8fafc;
    --muted: #cbd5e1;
    --subtle: #94a3b8;
    --accent: #60a5fa;
    --accent-soft: #1e3a8a;
    --up: #38bdf8;
    --down: #fbbf24;
    --sel: #34d399;
    --edge: #64748b;
    --shadow: 0 4px 20px rgba(0, 0, 0, 0.45);
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    background: var(--bg);
    color: var(--text);
    height: 100vh;
    display: flex;
    flex-direction: column;
    overflow: hidden;
  }}
  header {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 12px;
    padding: 10px 16px;
    background: var(--surface);
    border-bottom: 1px solid var(--border);
    z-index: 10;
  }}
  .brand {{
    display: flex;
    flex-direction: column;
    margin-right: 8px;
  }}
  .brand h1 {{
    margin: 0;
    font-size: 15px;
    font-weight: 700;
    letter-spacing: -0.01em;
  }}
  .brand span {{
    font-size: 11.5px;
    color: var(--subtle);
  }}
  .tabs {{
    display: inline-flex;
    background: var(--surface-2);
    padding: 3px;
    border-radius: 8px;
    border: 1px solid var(--border);
  }}
  .tab {{
    border: none;
    background: transparent;
    color: var(--muted);
    padding: 6px 12px;
    border-radius: 6px;
    font-size: 12.5px;
    font-weight: 600;
    cursor: pointer;
  }}
  .tab.active {{
    background: var(--surface);
    color: var(--text);
    box-shadow: 0 1px 3px rgba(0,0,0,0.08);
  }}
  .controls {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px;
    margin-left: auto;
  }}
  input[type="search"], select {{
    background: var(--surface-2);
    color: var(--text);
    border: 1px solid var(--border);
    border-radius: 7px;
    padding: 6px 10px;
    font-size: 12.5px;
    outline: none;
  }}
  input[type="search"] {{ width: 210px; }}
  input[type="search"]:focus, select:focus {{ border-color: var(--accent); }}
  button.btn {{
    background: var(--surface-2);
    color: var(--text);
    border: 1px solid var(--border);
    border-radius: 7px;
    padding: 6px 10px;
    font-size: 12px;
    font-weight: 600;
    cursor: pointer;
  }}
  button.btn:hover {{ border-color: var(--accent); }}
  .subbar {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px;
    padding: 7px 16px;
    background: var(--surface);
    border-bottom: 1px solid var(--border);
    font-size: 12px;
  }}
  .chip {{
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 3px 9px;
    border-radius: 999px;
    border: 1px solid var(--border);
    background: var(--surface-2);
    color: var(--muted);
    cursor: pointer;
    font-weight: 600;
    font-size: 11.5px;
    user-select: none;
  }}
  .chip.active {{
    border-color: var(--accent);
    background: var(--accent-soft);
    color: var(--text);
  }}
  .dot {{
    width: 9px;
    height: 9px;
    border-radius: 50%;
    display: inline-block;
  }}
  .main {{
    flex: 1;
    display: flex;
    min-height: 0;
    position: relative;
  }}
  .canvas-wrap {{
    flex: 1;
    position: relative;
    overflow: hidden;
    cursor: grab;
    background: radial-gradient(circle at 1px 1px, var(--border) 1px, transparent 0);
    background-size: 24px 24px;
  }}
  .canvas-wrap:active {{ cursor: grabbing; }}
  svg#graph {{
    width: 100%;
    height: 100%;
    display: block;
  }}
  .node-group {{ cursor: pointer; transition: opacity 0.15s ease; }}
  .edge-path {{ fill: none; transition: opacity 0.15s ease, stroke 0.15s ease; }}
  .legend-float {{
    position: absolute;
    left: 14px;
    bottom: 14px;
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 9px;
    padding: 8px 12px;
    box-shadow: var(--shadow);
    font-size: 11.5px;
    display: flex;
    gap: 14px;
    align-items: center;
    pointer-events: none;
  }}
  .zoom-float {{
    position: absolute;
    right: 14px;
    bottom: 14px;
    display: flex;
    gap: 5px;
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 9px;
    padding: 5px;
    box-shadow: var(--shadow);
  }}
  aside#inspector {{
    width: 370px;
    max-width: 42vw;
    background: var(--surface);
    border-left: 1px solid var(--border);
    overflow-y: auto;
    padding: 16px;
    display: flex;
    flex-direction: column;
    gap: 14px;
  }}
  .badge {{
    display: inline-block;
    font-size: 11px;
    font-weight: 700;
    padding: 2px 8px;
    border-radius: 999px;
    border: 1px solid var(--border);
  }}
  .insp-title {{ margin: 4px 0 2px; font-size: 17px; font-weight: 700; }}
  .insp-sub {{ font-size: 12px; color: var(--subtle); }}
  .insp-desc {{ font-size: 13px; line-height: 1.5; color: var(--muted); margin: 0; }}
  .section-hdr {{
    font-size: 11.5px;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--subtle);
    font-weight: 700;
    margin: 0 0 6px;
  }}
  .rel-list {{
    display: flex;
    flex-direction: column;
    gap: 6px;
  }}
  .rel-item {{
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 7px;
    padding: 7px 9px;
    font-size: 12px;
  }}
  .rel-link {{
    color: var(--accent);
    font-weight: 600;
    cursor: pointer;
    text-decoration: none;
  }}
  .rel-link:hover {{ text-decoration: underline; }}
  .witness {{
    margin-top: 4px;
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 10.5px;
    color: var(--subtle);
    word-break: break-word;
  }}
  .decl-list {{
    display: flex;
    flex-direction: column;
    gap: 4px;
  }}
  .decl-item {{
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 11px;
    padding: 4px 7px;
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 5px;
    word-break: break-word;
  }}
  .stats-grid {{
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 8px;
  }}
  .stat-card {{
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 7px;
    padding: 8px 10px;
  }}
  .stat-val {{ font-size: 16px; font-weight: 700; }}
  .stat-lbl {{ font-size: 11px; color: var(--subtle); }}
  @media (max-width: 900px) {{
    .main {{ flex-direction: column; }}
    aside#inspector {{ width: 100%; max-width: 100%; height: 42vh; border-left: none; border-top: 1px solid var(--border); }}
  }}
</style>
</head>
<body>
<header>
  <div class="brand">
    <h1>covering-route-lean · Dependency Graph Explorer</h1>
    <span>Lean v4.28.0 / Mathlib v4.28.0 · 404 audited declarations · 0 sorry</span>
  </div>
  <div class="tabs">
    <button class="tab active" data-view="paper">Paper Results (20)</button>
    <button class="tab" data-view="modules">Lean Modules (11)</button>
  </div>
  <div class="controls">
    <input type="search" id="search" placeholder="Search node or Lean symbol..." />
    <select id="edgeMode"></select>
    <button class="btn" id="clearSel">Clear Selection</button>
    <button class="btn" id="downloadSvg">Export SVG</button>
    <button class="btn" id="themeBtn">Dark Mode</button>
  </div>
</header>
<div class="subbar" id="filterBar"></div>
<div class="main">
  <div class="canvas-wrap" id="canvasWrap">
    <svg id="graph" xmlns="http://www.w3.org/2000/svg">
      <defs>
        <marker id="arr-def" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
          <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="var(--edge)"/>
        </marker>
        <marker id="arr-up" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
          <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="var(--up)"/>
        </marker>
        <marker id="arr-down" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
          <path d="M 0 1.5 L 9 5 L 0 8.5 z" fill="var(--down)"/>
        </marker>
      </defs>
      <g id="viewport"></g>
    </svg>
    <div class="legend-float" id="selLegend">
      <span><span class="dot" style="background:var(--sel)"></span> Selected</span>
      <span><span class="dot" style="background:var(--up)"></span> Upstream Prerequisites</span>
      <span><span class="dot" style="background:var(--down)"></span> Downstream Dependents</span>
    </div>
    <div class="zoom-float">
      <button class="btn" id="zoomIn">+</button>
      <button class="btn" id="zoomOut">-</button>
      <button class="btn" id="zoomFit">Fit</button>
    </div>
  </div>
  <aside id="inspector"></aside>
</div>

<script>
const GRAPH_DATA = {payload_json};

const state = {{
  view: "paper",
  edgeMode: "reduced",
  selected: null,
  search: "",
  activeCats: new Set(Object.keys(GRAPH_DATA.categories)),
  theme: "light",
  panX: 0,
  panY: 0,
  scale: 1,
}};

const svg = document.getElementById("graph");
const viewport = document.getElementById("viewport");
const canvasWrap = document.getElementById("canvasWrap");
const edgeModeEl = document.getElementById("edgeMode");
const filterBar = document.getElementById("filterBar");
const inspector = document.getElementById("inspector");
const searchEl = document.getElementById("search");

function getCurrentGraph() {{
  return state.view === "paper" ? GRAPH_DATA.paper : GRAPH_DATA.modules;
}}

function getCurrentEdges() {{
  const g = getCurrentGraph();
  if (state.view === "paper") {{
    return state.edgeMode === "reduced" ? g.reduced_edges : g.all_edges;
  }} else {{
    if (state.edgeMode === "reduced") return g.reduced_edges;
    if (state.edgeMode === "all") return g.all_edges;
    return g.import_edges;
  }}
}}

function computeAncDesc(nodeId, edges) {{
  const anc = new Set();
  const desc = new Set();
  const q1 = [nodeId];
  while (q1.length) {{
    const cur = q1.shift();
    for (const e of edges) {{
      if (e.to === cur && !anc.has(e.from)) {{
        anc.add(e.from);
        q1.push(e.from);
      }}
    }}
  }}
  const q2 = [nodeId];
  while (q2.length) {{
    const cur = q2.shift();
    for (const e of edges) {{
      if (e.from === cur && !desc.has(e.to)) {{
        desc.add(e.to);
        q2.push(e.to);
      }}
    }}
  }}
  return {{ anc, desc }};
}}

function populateEdgeModes() {{
  edgeModeEl.innerHTML = "";
  const opts = state.view === "paper"
    ? [
        ["reduced", "Transitive Reduction (" + GRAPH_DATA.paper.reduced_edges.length + " edges)"],
        ["all", "All Kernel Reachability (" + GRAPH_DATA.paper.all_edges.length + " edges)"],
      ]
    : [
        ["reduced", "Kernel Refs — Reduced (" + GRAPH_DATA.modules.reduced_edges.length + " edges)"],
        ["all", "Kernel Refs — All Weighted (" + GRAPH_DATA.modules.all_edges.length + " edges)"],
        ["imports", "Lean import Chain (" + GRAPH_DATA.modules.import_edges.length + " edges)"],
      ];
  for (const [val, lbl] of opts) {{
    const o = document.createElement("option");
    o.value = val;
    o.textContent = lbl;
    edgeModeEl.appendChild(o);
  }}
  if (![...edgeModeEl.options].some(o => o.value === state.edgeMode)) {{
    state.edgeMode = "reduced";
  }}
  edgeModeEl.value = state.edgeMode;
}}

function renderFilterBar() {{
  filterBar.innerHTML = "";
  if (state.view === "paper") {{
    const label = document.createElement("span");
    label.style.color = "var(--subtle)";
    label.style.fontWeight = "600";
    label.textContent = "Categories:";
    filterBar.appendChild(label);
    for (const [cid, cat] of Object.entries(GRAPH_DATA.categories)) {{
      const chip = document.createElement("span");
      chip.className = "chip" + (state.activeCats.has(cid) ? " active" : "");
      chip.innerHTML = `<span class="dot" style="background:${{cat.stroke}}"></span>${{cat.label}}`;
      chip.onclick = () => {{
        if (state.activeCats.has(cid)) {{
          if (state.activeCats.size > 1) state.activeCats.delete(cid);
        }} else {{
          state.activeCats.add(cid);
        }}
        renderFilterBar();
        renderGraph();
      }};
      filterBar.appendChild(chip);
    }}
  }} else {{
    const note = document.createElement("span");
    note.style.color = "var(--muted)";
    note.textContent = "Note: Source files form a linear import chain; Kernel Refs mode shows actual cross-module constant dependencies extracted from Lean v4.28.0.";
    filterBar.appendChild(note);
  }}
}}

function matchesSearch(node) {{
  const q = state.search.trim().toLowerCase();
  if (!q) return true;
  if (node.title.toLowerCase().includes(q) || node.short_title.toLowerCase().includes(q)) return true;
  if (node.summary && node.summary.toLowerCase().includes(q)) return true;
  if (node.section && node.section.toLowerCase().includes(q)) return true;
  if (node.decls && node.decls.some(d => d.toLowerCase().includes(q))) return true;
  return false;
}}

function nodePalette(node) {{
  const dark = state.theme === "dark";
  if (state.view === "paper") {{
    const c = GRAPH_DATA.categories[node.category];
    return {{
      fill: dark ? c.dark_fill : c.fill,
      stroke: dark ? c.dark_stroke : c.stroke,
      text: dark ? c.dark_text : c.text,
      sub: dark ? c.dark_stroke : c.badge,
    }};
  }}
  const map = {{
    seed: {{ fill: dark ? "#1e293b" : "#f8fafc", stroke: dark ? "#94a3b8" : "#64748b", text: dark ? "#f8fafc" : "#0f172a" }},
    det: {{ fill: dark ? "#172554" : "#eff6ff", stroke: dark ? "#60a5fa" : "#2563eb", text: dark ? "#dbeafe" : "#172554" }},
    prob: {{ fill: dark ? "#1e1b4b" : "#eef2ff", stroke: dark ? "#818cf8" : "#4f46e5", text: dark ? "#e0e7ff" : "#1e1b4b" }},
    conc: {{ fill: dark ? "#064e3b" : "#ecfdf5", stroke: dark ? "#34d399" : "#059669", text: dark ? "#d1fae5" : "#064e3b" }},
  }};
  const p = map[node.tier];
  return {{ ...p, sub: p.stroke }};
}}

function renderGraph() {{
  const g = getCurrentGraph();
  const edges = getCurrentEdges();
  const nodesById = Object.fromEntries(g.nodes.map(n => [n.id, n]));
  const {{ anc, desc }} = state.selected && nodesById[state.selected]
    ? computeAncDesc(state.selected, edges)
    : {{ anc: new Set(), desc: new Set() }};

  const hasSearch = state.search.trim().length > 0;
  const visibleNodeIds = new Set(g.nodes.filter(n => {{
    if (state.view === "paper" && !state.activeCats.has(n.category)) return false;
    return true;
  }}).map(n => n.id));

  let htmlStr = "";
  const bw = g.box_w, bh = g.box_h;

  // Edges
  edges.forEach((e, idx) => {{
    if (!visibleNodeIds.has(e.from) || !visibleNodeIds.has(e.to)) return;
    const u = nodesById[e.from];
    const v = nodesById[e.to];
    const sx = u.x + bw / 2, sy = u.y + bh;
    const tx = v.x + bw / 2, ty = v.y - 2;
    const dy = (ty - sy) * 0.46;
    const span = (v.layer || 0) - (u.layer || 0);
    let c1x = sx, c1y = sy + dy, c2x = tx, c2y = ty - dy;
    let t = 0.5;
    if (span > 1 && state.edgeMode !== "all") {{
      const side = (sx + tx) * 0.5 <= g.width * 0.5 ? -1 : 1;
      const bow = side * (95 + 28 * (span - 2) + (idx % 3) * 38);
      c1x = sx + bow;
      c2x = tx + bow;
      t = (idx % 2 === 0) ? 0.34 : 0.66;
    }}
    const d = `M ${{sx}} ${{sy}} C ${{c1x}} ${{c1y}}, ${{c2x}} ${{c2y}}, ${{tx}} ${{ty}}`;

    let stroke = "var(--edge)";
    let marker = "url(#arr-def)";
    let opacity = state.edgeMode === "all" ? 0.38 : 0.85;
    let sw = e.weight ? Math.min(3.2, 1.3 + e.weight / 90) : 1.7;

    if (state.selected && nodesById[state.selected]) {{
      const isUp = (e.to === state.selected || anc.has(e.to)) && (anc.has(e.from) || e.from === state.selected);
      const isDown = (e.from === state.selected || desc.has(e.from)) && (desc.has(e.to) || e.to === state.selected);
      if (isUp && (anc.has(e.from) || e.from === state.selected) && (e.to === state.selected || anc.has(e.to))) {{
        stroke = "var(--up)";
        marker = "url(#arr-up)";
        opacity = 0.95;
        sw = Math.max(sw, 2.2);
      }} else if (isDown) {{
        stroke = "var(--down)";
        marker = "url(#arr-down)";
        opacity = 0.95;
        sw = Math.max(sw, 2.2);
      }} else {{
        opacity = 0.1;
      }}
    }}

    htmlStr += `<path class="edge-path" d="${{d}}" stroke="${{stroke}}" stroke-width="${{sw}}" opacity="${{opacity}}" marker-end="${{marker}}"/>`;
    if (e.weight && (state.edgeMode !== "all" || opacity > 0.5)) {{
      const mt = 1 - t;
      const mx = mt*mt*mt*sx + 3*mt*mt*t*c1x + 3*mt*t*t*c2x + t*t*t*tx;
      const my = mt*mt*mt*sy + 3*mt*mt*t*c1y + 3*mt*t*t*c2y + t*t*t*ty;
      htmlStr += `<g opacity="${{opacity}}"><rect x="${{mx - 22}}" y="${{my - 9}}" width="44" height="17" rx="8.5" fill="var(--surface)" stroke="var(--border)" stroke-width="1"/><text x="${{mx}}" y="${{my + 3}}" text-anchor="middle" font-size="9.5" font-weight="600" fill="var(--muted)">${{e.weight}}</text></g>`;
    }}
  }});

  // Nodes
  for (const n of g.nodes) {{
    if (!visibleNodeIds.has(n.id)) continue;
    const pal = nodePalette(n);
    let opacity = 1.0;
    let stroke = pal.stroke;
    let sw = 1.8;

    if (state.selected && nodesById[state.selected]) {{
      if (n.id === state.selected) {{
        stroke = "var(--sel)";
        sw = 3.2;
      }} else if (anc.has(n.id)) {{
        stroke = "var(--up)";
        sw = 2.6;
      }} else if (desc.has(n.id)) {{
        stroke = "var(--down)";
        sw = 2.6;
      }} else {{
        opacity = 0.22;
      }}
    }}
    if (hasSearch) {{
      if (matchesSearch(n)) {{
        sw = Math.max(sw, 2.8);
      }} else {{
        opacity = Math.min(opacity, 0.2);
      }}
    }}

    const cx = n.x + bw / 2;
    const sub = state.view === "paper"
      ? `${{n.section}} · ${{n.decls.length}} decls`
      : `${{n.audited}} audited · ${{n.loc}} LOC`;
    const sub2 = state.view === "modules" ? `<text x="${{cx}}" y="${{n.y + 54}}" text-anchor="middle" font-size="9.5" fill="var(--subtle)">${{n.role}}</text>` : "";

    htmlStr += `
      <g class="node-group" data-id="${{n.id}}" opacity="${{opacity}}">
        <rect x="${{n.x}}" y="${{n.y}}" width="${{bw}}" height="${{bh}}" rx="9" ry="9" fill="${{pal.fill}}" stroke="${{stroke}}" stroke-width="${{sw}}"/>
        <text x="${{cx}}" y="${{n.y + 24}}" text-anchor="middle" font-size="13" font-weight="700" fill="${{pal.text}}">${{n.short_title}}</text>
        <text x="${{cx}}" y="${{n.y + 41}}" text-anchor="middle" font-size="10.5" fill="${{pal.sub}}">${{sub}}</text>
        ${{sub2}}
      </g>`;
  }}

  viewport.innerHTML = htmlStr;
  for (const el of viewport.querySelectorAll(".node-group")) {{
    el.addEventListener("click", (ev) => {{
      ev.stopPropagation();
      const nid = el.getAttribute("data-id");
      state.selected = state.selected === nid ? null : nid;
      renderGraph();
      renderInspector();
    }});
  }}
  applyTransform();
}}

function renderInspector() {{
  const g = getCurrentGraph();
  const edges = getCurrentEdges();
  const nodesById = Object.fromEntries(g.nodes.map(n => [n.id, n]));
  const n = state.selected ? nodesById[state.selected] : null;

  if (!n) {{
    if (state.view === "paper") {{
      inspector.innerHTML = `
        <div>
          <span class="badge">Paper-Result View</span>
          <h2 class="insp-title">Select a manuscript result</h2>
          <p class="insp-desc">Click any node in the graph to inspect its direct kernel prerequisites, direct dependents, witness Lean declaration pairs, and mapped Lean declarations.</p>
        </div>
        <div class="stats-grid">
          <div class="stat-card"><div class="stat-val">20</div><div class="stat-lbl">Manuscript Nodes</div></div>
          <div class="stat-card"><div class="stat-val">${{g.reduced_edges.length}} / ${{g.all_edges.length}}</div><div class="stat-lbl">Reduced / All Edges</div></div>
          <div class="stat-card"><div class="stat-val">404</div><div class="stat-lbl">Audited Theorems</div></div>
          <div class="stat-card"><div class="stat-val">0</div><div class="stat-lbl">sorry / Custom Axioms</div></div>
        </div>
      `;
    }} else {{
      inspector.innerHTML = `
        <div>
          <span class="badge">Module View</span>
          <h2 class="insp-title">Select a Lean module</h2>
          <p class="insp-desc">Click any module node to inspect its audited theorem count, total kernel constants, line count, direct imports, and incoming/outgoing cross-module constant references.</p>
        </div>
        <div class="stats-grid">
          <div class="stat-card"><div class="stat-val">11</div><div class="stat-lbl">Proof Modules</div></div>
          <div class="stat-card"><div class="stat-val">1,442</div><div class="stat-lbl">Total Constants</div></div>
          <div class="stat-card"><div class="stat-val">802</div><div class="stat-lbl">Non-Internal Consts</div></div>
          <div class="stat-card"><div class="stat-val">${{g.all_edges.length}}</div><div class="stat-lbl">Weighted Kernel Edges</div></div>
        </div>
      `;
    }}
    return;
  }}

  const inEdges = edges.filter(e => e.to === n.id);
  const outEdges = edges.filter(e => e.from === n.id);

  function relListHtml(list, dir) {{
    if (!list.length) return `<div class="insp-sub">None</div>`;
    return `<div class="rel-list">` + list.map(e => {{
      const otherId = dir === "in" ? e.from : e.to;
      const other = nodesById[otherId];
      let extra = "";
      if (e.witnesses && e.witnesses.length) {{
        const w = e.witnesses[0];
        extra = `<div class="witness">${{w[0]}} &rarr; ${{w[1]}}${{e.witnesses.length > 1 ? ` (+${{e.witnesses.length - 1}} pairs)` : ""}}</div>`;
      }} else if (e.weight) {{
        extra = `<div class="witness">${{e.weight}} direct constant reference(s)</div>`;
      }}
      return `<div class="rel-item"><a class="rel-link" data-jump="${{otherId}}">${{other.short_title}}</a>${{extra}}</div>`;
    }}).join("") + `</div>`;
  }}

  let bodyExtra = "";
  if (state.view === "paper") {{
    const cat = GRAPH_DATA.categories[n.category];
    bodyExtra = `
      <div>
        <span class="badge" style="border-color:${{cat.stroke}};color:${{cat.badge}}">${{cat.label}} · ${{n.section}}</span>
        <h2 class="insp-title">${{n.title}}</h2>
        <p class="insp-desc">${{n.summary}}</p>
      </div>
      <div>
        <h3 class="section-hdr">Direct Prerequisites (${{inEdges.length}})</h3>
        ${{relListHtml(inEdges, "in")}}
      </div>
      <div>
        <h3 class="section-hdr">Direct Dependents (${{outEdges.length}})</h3>
        ${{relListHtml(outEdges, "out")}}
      </div>
      <div>
        <h3 class="section-hdr">Mapped Lean Declarations (${{n.decls.length}})</h3>
        <div class="decl-list">${{n.decls.map(d => `<div class="decl-item">${{d}}</div>`).join("")}}</div>
      </div>
    `;
  }} else {{
    bodyExtra = `
      <div>
        <span class="badge">RequestProject.${{n.short_title}}</span>
        <h2 class="insp-title">${{n.short_title}}</h2>
        <p class="insp-desc">${{n.role}}</p>
      </div>
      <div class="stats-grid">
        <div class="stat-card"><div class="stat-val">${{n.audited}}</div><div class="stat-lbl">Audited Lemmas/Thms</div></div>
        <div class="stat-card"><div class="stat-val">${{n.non_internal}} / ${{n.total}}</div><div class="stat-lbl">Public / Total Consts</div></div>
        <div class="stat-card"><div class="stat-val">${{n.loc}}</div><div class="stat-lbl">Lines of Lean</div></div>
        <div class="stat-card"><div class="stat-val">${{n.imports.length}}</div><div class="stat-lbl">Direct RP Imports</div></div>
      </div>
      <div>
        <h3 class="section-hdr">Incoming Dependencies (${{inEdges.length}})</h3>
        ${{relListHtml(inEdges, "in")}}
      </div>
      <div>
        <h3 class="section-hdr">Outgoing Dependents (${{outEdges.length}})</h3>
        ${{relListHtml(outEdges, "out")}}
      </div>
      <div>
        <h3 class="section-hdr">Direct Imports</h3>
        <div class="decl-list">${{n.imports.length ? n.imports.map(i => `<div class="decl-item">${{i}}</div>`).join("") : '<div class="insp-sub">None (seed module)</div>'}}</div>
      </div>
    `;
  }}

  inspector.innerHTML = bodyExtra;
  for (const lnk of inspector.querySelectorAll(".rel-link")) {{
    lnk.addEventListener("click", () => {{
      state.selected = lnk.getAttribute("data-jump");
      renderGraph();
      renderInspector();
    }});
  }}
}}

function applyTransform() {{
  viewport.setAttribute("transform", `translate(${{state.panX}},${{state.panY}}) scale(${{state.scale}})`);
}}

function fitGraph() {{
  const g = getCurrentGraph();
  const rect = canvasWrap.getBoundingClientRect();
  const pad = 36;
  const sx = (rect.width - pad * 2) / g.width;
  const sy = (rect.height - pad * 2) / g.height;
  state.scale = Math.max(0.25, Math.min(1.25, Math.min(sx, sy)));
  state.panX = (rect.width - g.width * state.scale) / 2;
  state.panY = (rect.height - g.height * state.scale) / 2;
  applyTransform();
}}

// Pan & zoom interactions
let dragging = false, startX = 0, startY = 0;
canvasWrap.addEventListener("mousedown", (e) => {{
  dragging = true;
  startX = e.clientX - state.panX;
  startY = e.clientY - state.panY;
}});
window.addEventListener("mousemove", (e) => {{
  if (!dragging) return;
  state.panX = e.clientX - startX;
  state.panY = e.clientY - startY;
  applyTransform();
}});
window.addEventListener("mouseup", () => {{ dragging = false; }});
canvasWrap.addEventListener("click", () => {{
  if (state.selected) {{
    state.selected = null;
    renderGraph();
    renderInspector();
  }}
}});
canvasWrap.addEventListener("wheel", (e) => {{
  e.preventDefault();
  const rect = canvasWrap.getBoundingClientRect();
  const mx = e.clientX - rect.left;
  const my = e.clientY - rect.top;
  const factor = e.deltaY < 0 ? 1.1 : 0.9;
  const newScale = Math.max(0.2, Math.min(2.8, state.scale * factor));
  state.panX = mx - (mx - state.panX) * (newScale / state.scale);
  state.panY = my - (my - state.panY) * (newScale / state.scale);
  state.scale = newScale;
  applyTransform();
}}, {{ passive: false }});

document.getElementById("zoomIn").onclick = () => {{ state.scale = Math.min(2.8, state.scale * 1.18); applyTransform(); }};
document.getElementById("zoomOut").onclick = () => {{ state.scale = Math.max(0.2, state.scale * 0.85); applyTransform(); }};
document.getElementById("zoomFit").onclick = fitGraph;
document.getElementById("clearSel").onclick = () => {{ state.selected = null; renderGraph(); renderInspector(); }};
document.getElementById("themeBtn").onclick = (e) => {{
  state.theme = state.theme === "light" ? "dark" : "light";
  document.documentElement.setAttribute("data-theme", state.theme);
  e.target.textContent = state.theme === "light" ? "Dark Mode" : "Light Mode";
  renderGraph();
}};
document.getElementById("downloadSvg").onclick = () => {{
  const clone = svg.cloneNode(true);
  const blob = new Blob([clone.outerHTML], {{ type: "image/svg+xml;charset=utf-8" }});
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = state.view === "paper" ? "paper-dependency-graph.svg" : "module-dependency-graph.svg";
  a.click();
  URL.revokeObjectURL(url);
}};

for (const tab of document.querySelectorAll(".tab")) {{
  tab.onclick = () => {{
    document.querySelectorAll(".tab").forEach(t => t.classList.remove("active"));
    tab.classList.add("active");
    state.view = tab.getAttribute("data-view");
    state.selected = null;
    state.edgeMode = "reduced";
    populateEdgeModes();
    renderFilterBar();
    renderGraph();
    renderInspector();
    fitGraph();
  }};
}}

edgeModeEl.onchange = () => {{
  state.edgeMode = edgeModeEl.value;
  renderGraph();
  renderInspector();
}};

searchEl.oninput = () => {{
  state.search = searchEl.value;
  renderGraph();
}};

populateEdgeModes();
renderFilterBar();
renderGraph();
renderInspector();
fitGraph();
window.addEventListener("resize", fitGraph);
</script>
</body>
</html>
"""


def main() -> int:
    if not DATA_PATH.exists():
        print(f"Missing {DATA_PATH}. Run: lake env lean scripts/extract_deps.lean", file=sys.stderr)
        return 1

    data = json.loads(DATA_PATH.read_text())
    decl_map = {d["name"]: d for d in data["declarations"]}
    mod_meta = {m["name"]: m for m in data["modules"]}

    # Validate all paper declarations exist
    specs_by_id = {s.id: s for s in PAPER_SPECS}
    for s in PAPER_SPECS:
        for d in s.decls:
            if d not in decl_map:
                raise KeyError(f"Paper node {s.id} references missing declaration: {d}")

    anc = compute_ancestors(decl_map)

    # 1. Paper graph
    paper_all_edges: dict[tuple[str, str], list[tuple[str, str]]] = {}
    for a in PAPER_SPECS:
        for b in PAPER_SPECS:
            if a.id == b.id:
                continue
            pairs = [(x, y) for x in a.decls for y in b.decls if x in anc[y]]
            if pairs:
                paper_all_edges[(a.id, b.id)] = sorted(pairs)

    paper_ids = [s.id for s in PAPER_SPECS]
    # Verify strict acyclicity
    topo_sort(paper_ids, set(paper_all_edges.keys()))
    paper_red = transitive_reduction(paper_ids, set(paper_all_edges.keys()))

    p_coords, p_layers, p_w, p_h = layered_layout(paper_ids, paper_red, 200, 62, 28, 54, 90, 32, min_width=1160)

    # 2. Module graph
    axiom_names = re.findall(r"^#print axioms\s+(\S+)", AXIOM_CHECK_PATH.read_text(), re.M)
    audited_by_mod = {m: 0 for m in MODULES_11}
    for ax in axiom_names:
        audited_by_mod["RequestProject." + ax.split(".")[0]] += 1

    mod_stats: dict[str, dict] = {}
    for m in MODULES_11:
        short = m.split(".")[1]
        loc = len((ROOT / "RequestProject" / f"{short}.lean").read_text().splitlines())
        tot = sum(1 for d in data["declarations"] if d["module"] == m)
        non_int = sum(1 for d in data["declarations"] if d["module"] == m and not d["isInternal"])
        mod_stats[m] = {
            "audited": audited_by_mod[m],
            "non_internal": non_int,
            "total": tot,
            "loc": loc,
            "imports": [i for i in mod_meta[m]["imports"] if i in MODULES_11],
        }

    mod_all_edges: dict[tuple[str, str], int] = {}
    for d in data["declarations"]:
        m_dst = d["module"]
        if m_dst not in mod_stats:
            continue
        for u in d["used"]:
            m_src = decl_map[u]["module"]
            if m_src != m_dst and m_src in mod_stats:
                mod_all_edges[(m_src, m_dst)] = mod_all_edges.get((m_src, m_dst), 0) + 1

    topo_sort(MODULES_11, set(mod_all_edges.keys()))
    mod_red_pairs = transitive_reduction(MODULES_11, set(mod_all_edges.keys()))
    mod_red = [(u, v, mod_all_edges[(u, v)]) for u, v in mod_red_pairs]
    import_edges = sorted((imp, m) for m in MODULES_11 for imp in mod_stats[m]["imports"])

    m_coords, m_layers, m_w, m_h = layered_layout(MODULES_11, mod_red_pairs, 228, 66, 40, 62, 64, 32, min_width=900)

    # Write DOT & SVG
    (ROOT / "docs" / "paper-dependency-graph.dot").write_text(render_paper_dot(specs_by_id, paper_red))
    (ROOT / "docs" / "module-dependency-graph.dot").write_text(render_module_dot(MODULES_11, mod_stats, mod_red))
    (ROOT / "docs" / "paper-dependency-graph.svg").write_text(render_paper_svg(specs_by_id, paper_red, len(paper_all_edges)))
    (ROOT / "docs" / "module-dependency-graph.svg").write_text(render_module_svg(MODULES_11, mod_stats, mod_red))

    # Write Markdown
    (ROOT / "docs" / "DEPENDENCY_GRAPH.md").write_text(
        render_markdown(specs_by_id, paper_red, paper_all_edges, MODULES_11, mod_stats, mod_red, mod_all_edges, import_edges)
    )

    # Build HTML payload
    html_payload = {
        "categories": CATEGORIES,
        "paper": {
            "box_w": 200,
            "box_h": 62,
            "width": p_w,
            "height": p_h + 32,
            "nodes": [
                {
                    "id": s.id,
                    "short_title": s.short_title,
                    "title": s.title,
                    "section": s.section,
                    "category": s.category,
                    "summary": s.summary,
                    "decls": list(s.decls),
                    "layer": p_layers[s.id],
                    "x": round(p_coords[s.id][0], 1),
                    "y": round(p_coords[s.id][1], 1),
                }
                for s in PAPER_SPECS
            ],
            "reduced_edges": [
                {"from": u, "to": v, "witnesses": paper_all_edges[(u, v)][:12]}
                for u, v in paper_red
            ],
            "all_edges": [
                {"from": u, "to": v, "witnesses": pairs[:8]}
                for (u, v), pairs in sorted(paper_all_edges.items())
            ],
        },
        "modules": {
            "box_w": 228,
            "box_h": 66,
            "width": m_w,
            "height": m_h + 32,
            "nodes": [
                {
                    "id": m,
                    "short_title": m.split(".")[1],
                    "title": m,
                    "role": MODULE_ROLES[m],
                    "tier": MODULE_TIER_GROUP[m],
                    "layer": m_layers[m],
                    **mod_stats[m],
                    "x": round(m_coords[m][0], 1),
                    "y": round(m_coords[m][1], 1),
                }
                for m in MODULES_11
            ],
            "reduced_edges": [
                {"from": u, "to": v, "weight": w}
                for u, v, w in mod_red
            ],
            "all_edges": [
                {"from": u, "to": v, "weight": w}
                for (u, v), w in sorted(mod_all_edges.items())
            ],
            "import_edges": [
                {"from": u, "to": v}
                for u, v in import_edges
            ],
        },
    }
    (ROOT / "docs" / "dependency-graph.html").write_text(render_html(html_payload))

    print(
        f"Generated dependency graphs: "
        f"{len(PAPER_SPECS)} paper nodes ({len(paper_red)} reduced / {len(paper_all_edges)} total edges), "
        f"{len(MODULES_11)} modules ({len(mod_red)} reduced / {len(mod_all_edges)} weighted kernel edges, {len(import_edges)} import edges)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

"""Standalone Zero-Float pure-stdlib pytest suite for PreorderFilter."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_preorder_filter import (  # noqa: E402
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    acyclic_band3_masks,
    c_nm1_exact,
    circulant_masks,
    cube_aug_masks,
    cycle_poly_s,
    cycle_poly_t,
    draconian_sequences,
    ehrhart_from_postnikov,
    hstar_from_ehrhart,
    jacobi_hypergeom,
    magic_poly_exact,
    rank2_base_ehrhart_val,
    rank2_indep_ehrhart_val,
    rank2_indep_hstar_coeff,
    rank2_indep_hstar_poly,
    thawinrak_s_poly,
    thawinrak_t_poly,
    verify_all,
)

ALLOWED_ENGINE_IMPORTS = frozenset(
    {
        "__future__",
        "dataclasses",
        "fractions",
        "hashlib",
        "itertools",
        "json",
        "math",
        "pathlib",
        "re",
        "time",
        "typing",
    }
)
FORBIDDEN_FLOAT_NAMES = frozenset({"float", "complex", "round"})
FORBIDDEN_FLOAT_MATH_ATTRS = frozenset({"exp", "log", "sin", "cos", "sqrt", "inf", "nan", "pi", "e"})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 5 exact Zero-Float checks and the 13-module static Lean manifest audit."""
    return verify_all()


def _assert_no_float_values(obj: Any, path: str = "$") -> None:
    assert not isinstance(obj, float), f"Float found in JSON report at {path}: {obj!r}"
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_float_values(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_float_values(v, f"{path}[{idx}]")


def test_01_pure_stdlib_zero_float_ast_isolation() -> None:
    """Confirm verify_preorder_filter.py uses pure stdlib only with strict Zero-Float AST."""
    fp = VERIFY_DIR.joinpath("verify_preorder_filter.py")
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), f"Float literal at line {node.lineno}"
        assert not isinstance(node, ast.Div), "True-division '/' forbidden in exact verifier"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN_FLOAT_NAMES, f"Forbidden float helper {node.id!r}"
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
            assert node.attr not in FORBIDDEN_FLOAT_MATH_ATTRS, f"Float math.{node.attr} forbidden"
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_13_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, Lean 4.36 module headers, and proof-free Statement.lean."""
    assert len(MODULE_MANIFEST) == 13
    assert len(MASTER_THEOREMS) == 7
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 13
    assert lean["total_lines"] == 16_721
    assert lean["total_bytes"] == 915_837
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES == 27
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES == 1_106
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 2_409
    assert lean["total_src_theorems"] == 369
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["lines"] == 576
    assert stmt["bytes"] == 33_843
    assert stmt["import_count"] == 8
    assert stmt["exact_imports"] is True
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_postnikov_and_conj61_disproofs(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1: C_6^(3) (666, 14208, c_5=-1), C_n^(k), path3_n, Y>=2, Remark 6.2."""
    t1 = report["checks"]["MainThm1_Postnikov_And_Conj61_Disproof"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert t1["c63_draconian_count"] == 666
    assert t1["c63_ehr_0_1_2"] == [1, 666, 14208]
    assert t1["c63_c5"] == "-1"
    assert t1["circulant_cases_verified"] == 25
    assert t1["path3_cases_verified"] == 7
    assert t1["path3_6_edges"] == 15
    assert t1["path3_6_c5"] == "-1/6"
    assert t1["weighted_c63_y2_c6"] == "-1"
    assert t1["remark_6_2_c1"] == "-7/6"

    assert c_nm1_exact(5, circulant_masks(5, 3)) == Fraction(0)
    assert c_nm1_exact(7, circulant_masks(7, 5)) == Fraction(0)
    assert c_nm1_exact(6, circulant_masks(6, 3)) == Fraction(-1)
    assert c_nm1_exact(4, acyclic_band3_masks(4)) == Fraction(1, 6)
    assert c_nm1_exact(5, acyclic_band3_masks(5)) == Fraction(0)
    assert c_nm1_exact(6, acyclic_band3_masks(6)) == Fraction(-1, 6)
    assert magic_poly_exact(3, draconian_sequences([0b111]), (1,)) == [
        Fraction(1),
        Fraction(-7, 6),
        Fraction(1, 3),
        Fraction(0),
    ]


def test_04_main_thm2_conj61_sharp_threshold(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2: n<=3 complete positivity (15 S_3-orbits / 51 bases) & n=4,5 shadows (396)."""
    t2 = report["checks"]["MainThm2_Conj61_Sharp_Threshold"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert t2["n2_minimal_hall_bases"] == 4
    assert t2["n3_minimal_hall_bases"] == 51
    assert t2["n3_s3_orbits"] == 15
    assert t2["n4_shadow_tuples"] == 25
    assert t2["n5_shadow_tuples"] == 371
    assert t2["total_shadow_tuples"] == 396
    assert t2["n4_hall_valid_shadows"] == 16
    assert t2["n5_hall_valid_shadows"] == 243
    assert t2["total_hall_valid_shadows"] == 259
    assert t2["n4_min_shadow"] == "0"
    assert t2["n5_min_shadow"] == "0"
    assert t2["sharp_6d_c5"] == "-1"


def test_05_main_thm3_rank2_bridges_and_conj63_disproofs(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3: rank-2 bridges (exact deg n, s>=3), M(2,2) dim drop, concrete & a>=10^15."""
    t3 = report["checks"]["MainThm3_Rank2_Bridge_And_Conj63_Disproof"]
    assert t3["status"] == "PASS" and t3["passed"] is True
    assert t3["bridge_cases_verified"] == 7
    assert t3["disconnected_m22_base_dim"] == 3
    assert t3["concrete_dim"] == 1164
    assert t3["concrete_K"] == 46
    assert t3["concrete_z"] == 481
    assert t3["concrete_laguerre_margin_pos"] is True
    assert t3["infinite_K"] == 38
    assert t3["infinite_z"] == 290
    assert t3["infinite_a0"] == 10 ** 15
    assert t3["infinite_laguerre_margin_pos"] is True

    assert rank2_indep_hstar_coeff((3, 5, 7), 0) == 1
    assert rank2_indep_hstar_poly((2, 3)) == [1, 6, 3]
    vals_i = [rank2_indep_ehrhart_val((2, 2), t) for t in range(5)]
    assert hstar_from_ehrhart(4, vals_i) == [1, 4, 1]
    vals_b32 = [rank2_base_ehrhart_val((3, 2), t) for t in range(5)]
    assert sum(hstar_from_ehrhart(4, vals_b32)) == 0 and sum(hstar_from_ehrhart(3, vals_b32[:4])) == 3


def test_06_main_thm4_j_formulas_6d_separation_and_problem64(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4: c<=2 J-formulas, Rodrigues, 6D C_6^(3) h* sign changes, and Problem 6.4."""
    t4 = report["checks"]["MainThm4_JFormulas_6DSep_And_Prob64"]
    assert t4["status"] == "PASS" and t4["passed"] is True
    assert t4["j_formula_pairs_verified"] == 6
    assert t4["rodrigues_cases_verified"] == 21
    assert t4["c63_hstar"] == [1, 659, 9567, 20651, 8506, 456]
    assert t4["c63_hstar_signs"] == [-1, 1, -1, 1, -1, 1]
    assert t4["prob64_t_checked_k"] == 5
    assert t4["prob64_s_cases_checked"] == 15
    assert all(c >= 0 for c in t4["cube_aug_n3_scaled_mag"])

    assert jacobi_hypergeom(2, 3) == [1, 6, 3]
    assert [Fraction(24) * c for c in thawinrak_t_poly(3)] == [Fraction(c) for c in cycle_poly_t(3)]
    assert [Fraction(6) * c for c in thawinrak_s_poly(2, 3)] == [Fraction(c) for c in cycle_poly_s(2, 3)]
    seqs_c63 = draconian_sequences(circulant_masks(6, 3))
    assert ehrhart_from_postnikov(seqs_c63, (1,) * 6, 1) == 666
    assert len(cube_aug_masks([0b011, 0b110, 0b100], 3)) == 6


def test_07_nonvacuity_and_zero_float_json_report(report: dict[str, Any]) -> None:
    """Verify all 5 Non-Vacuity witnesses, JSON serialization, max_abs_error == 0, and Zero-Float output."""
    nv = report["checks"]["NonVacuity_5_Witnesses"]
    assert nv["status"] == "PASS" and nv["passed"] is True
    assert nv["witness_count"] == 5
    assert nv["witnesses"]["NV1_c63_lattice_count"]["draconian_count"] == 666
    assert nv["witnesses"]["NV2_path3_6_edges"]["edges"] == 15
    assert nv["witnesses"]["NV3_pos_and_rem62"]["delta3_c1"] == "-7/6"
    assert nv["witnesses"]["NV4_rank2_m3_561_600"]["dim"] == 1164
    assert nv["witnesses"]["NV5_real_rooted_witnesses"]["c63_hstar_1"] == 659

    assert report["status"] == "PASS"
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["checks_passed"] == 5
    assert report["checks_total"] == 5
    assert isinstance(report["wall_time_ms"], int)
    _assert_no_float_values(report)
    decoded = json.loads(json.dumps(report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
    _assert_no_float_values(decoded)

"""Pure-stdlib Zero-Float exact verification suite for PreorderFilter.

Primary source: Warut Thawinrak, "Preorder-Filter Polytopes: Lattice-Point Enumeration,
Magic Positivity, and Beyond", arXiv:2612.13314v1 (math.CO, 2026-12-08).
Prior-art attribution split: Houshan Fu, arXiv:2609.37439v2 (matroid base polytopes);
Avila, Ferroni, and Morales, arXiv:2603.19194v2 (Pitman-Stanley polytopes).

Zero external runtime dependencies (Python 3.10+ standard library only), strict
Zero-Float arithmetic (exact int and fractions.Fraction, max_abs_error == "0"),
and 13-module + barrel static Lean 4.36.0 manifest & hygiene audit.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
import json
from math import comb, factorial
from pathlib import Path
import re
import time
from typing import Any, Callable, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_PACKAGE_NAME = "preorder_filter_polytopes"
EXPECTED_BARREL_LINES = 27
EXPECTED_BARREL_BYTES = 1106
EXPECTED_BARREL_SHA256 = "98633d0e131dc5ff39b2b2b8a5a92e36a50c88693320320b0e9c137cc9668a0e"
EXPECTED_STATEMENT_SHA256 = "bfb33d72d3cf65e7bc3eb6a219113d2c72222cdaa69399fbb68a7db53ff4c582"
EXPECTED_MASTER_SHA256 = "7072f4dd943c0b8adadc7b2ea3c29965191ba12561014273cbc6b7b11b77ecb0"

STATEMENT_ONLY_IMPORTS: tuple[str, ...] = (
    "Mathlib.Algebra.Algebra.Rat",
    "Mathlib.Algebra.Polynomial.AlgebraMap",
    "Mathlib.Analysis.Convex.Hull",
    "Mathlib.Basic.Complex.Basic",
    "Mathlib.Data.Fintype.Pi",
    "Mathlib.Data.Fintype.Powerset",
    "Mathlib.Data.Set.Card",
    "Mathlib.GroupTheory.Perm.Cycle.Type",
)

MASTER_THEOREMS: tuple[str, ...] = (
    "mainTheorem1Spec",
    "mainTheorem2Spec",
    "mainTheorem3Spec",
    "mainTheorem4Spec",
    "nonVacuitySpec",
    "preorderFilterMaster",
    "universal_disproofs_and_cube_aug",
)

FORBIDDEN_LEAN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "csimp",
    "partial",
    "initialize",
    "builtin_initialize",
    "run_cmd",
    "opaque",
    "macro",
    "macro_rules",
    "syntax",
    "maxHeartbeats",
)

_Z = Fraction(0)
_ONE = Fraction(1)


@dataclass(frozen=True)
class ModuleSpec:
    name: str
    lines: int
    bytes: int
    sha256: str
    src_theorems: int

    @property
    def rel_path(self) -> str:
        return f"PreorderFilter/{self.name}.lean"


MODULE_MANIFEST: tuple[ModuleSpec, ...] = (
    ModuleSpec("Statement", 576, 33843, "bfb33d72d3cf65e7bc3eb6a219113d2c72222cdaa69399fbb68a7db53ff4c582", 0),
    ModuleSpec("TreeFlow", 805, 40408, "4de26e78ad5d9231efae1eabecedd6dd0fc6e992f629e661d1c21085dd226e41", 26),
    ModuleSpec("Postnikov", 1922, 104082, "fe57a42e28ece20b1f1fd85d886ff8bd4e217702941e67987d45231e20661c93", 29),
    ModuleSpec("MagicDisproof", 1842, 99904, "2fd335ea31ec9851e6c93817975aa07b046bcaf3cf12187e76103b8620130dc5", 50),
    ModuleSpec("MagicShadows", 588, 32704, "fb33c245e0502f3d2f4997a2a035af3115483a918e8635c952ee9b841d060583", 21),
    ModuleSpec("MagicSharp", 1732, 94329, "121003cc5ef84d9b81baef09a6eaa1754e94eeda49463d83e93a9f9779eceb59", 60),
    ModuleSpec("Rank2Bridge", 2409, 128585, "dac08aa8712bc96e614097703c354c4e579885d302898d384ba4fb3bcdf96519", 46),
    ModuleSpec("LaguerreDisproof", 1740, 94077, "d5aa81e2539c8fc735299e2fd06b931d2a3f85868b37167ffc2c1e7dcc5c2861", 39),
    ModuleSpec("InfiniteFamily", 1104, 65476, "77963ae2daaf1997f8056b6d97211f99795f315b86398b9cae18a79d2f4b88af", 18),
    ModuleSpec("Boundaries", 1089, 57173, "6544c9ac3e6fa97b224699f9c276b4bbc53bdba9e086b6cea3576a0beb5b5887", 27),
    ModuleSpec("Problem64", 1226, 71182, "edaf9e9475caee75086f91a4260eae4c65cbc99d955f8f7e8e89578949742e25", 20),
    ModuleSpec("CubeAug", 1574, 87497, "f94aaa1aae6d8f0e30f4c930663352beaef6c36ad042ac7508f77af3565b680f", 26),
    ModuleSpec("Master", 114, 6577, "7072f4dd943c0b8adadc7b2ea3c29965191ba12561014273cbc6b7b11b77ecb0", 7),
)

OPEN_BOUNDARIES: tuple[str, ...] = (
    "Full magic positivity of P_G(y) in dimensions n in {4, 5} for interior coefficients c_2, c_3 and arbitrary m > n, y >= 1 (MainTheorem2Spec proves n <= 3 completely and c_{n-1}(P_G) >= 0 for all n <= 5, m = n, y = 1).",
    "Whether uniform dilations y_1, ..., y_m >= 2 on all coordinates (e.g., 2 P_G) restore magic positivity for arbitrary G with 1 in P_G.",
    "Unconditional real-rootedness of h*(I(M(c, a, b)), t) for c in {1, 2} across all 1 <= a <= b, and the minimal dimension n < 1164 of a general integral polymatroid counterexample to Conjecture 6.3.",
    "Direct bijective translation of the Problem 6.4 cycle-colored permutation model onto a lucky-type statistic directly on tau-parking words W_tau.",
)

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "primary_source_author": "Warut Thawinrak (Beijing International Center for Mathematical Research)",
    "primary_source_title": "Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond",
    "primary_source_arxiv": "arXiv:2612.13314v1",
    "primary_source_date": "2026-12-08",
    "exploratory_solver_disclosure": (
        "Preliminary exploratory scripts were used solely for heuristic candidate-parameter "
        "discovery prior to exact verification and are not shipped as proof evidence; every "
        "verification check here uses 100% pure Python stdlib exact int/Fraction arithmetic "
        "and every theorem is formally verified in the Lean 4.36.0 + Mathlib4 kernel."
    ),
    "open_boundaries": OPEN_BOUNDARIES,
}


# --- Pure-Stdlib Zero-Float Polynomial, Draconian & Graph Primitives ---

def _fdiv(a: Fraction, b: Fraction) -> Fraction:
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _trim(coeffs: Sequence[Any], zero: Any = 0) -> list[Any]:
    out = list(coeffs)
    while len(out) > 1 and out[-1] == zero:
        out.pop()
    return out


def _poly_mul(a: Sequence[Any], b: Sequence[Any], zero: Any = 0) -> list[Any]:
    out = [zero] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def _poly_add_frac(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    out = [_Z] * max(len(a), len(b))
    for i, ai in enumerate(a):
        out[i] += ai
    for i, bi in enumerate(b):
        out[i] += bi
    return _trim(out, _Z)


def _poly_eval_frac(coeffs: Sequence[int | Fraction], x: Fraction) -> Fraction:
    acc = _Z
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def circulant_masks(n: int, k: int) -> list[int]:
    return [sum(1 << ((i + j) % n) for j in range(k)) for i in range(n)]


def acyclic_band3_masks(n: int) -> list[int]:
    return [sum(1 << r for r in range(i, min(n, i + 3))) for i in range(n)]


def cube_aug_masks(masks: Sequence[int], n: int) -> list[int]:
    return list(masks) + [1 << j for j in range(n)]


def draconian_sequences(masks: Sequence[int]) -> list[tuple[int, ...]]:
    """Enumerate all G-draconian sequences a in Z>=0^m with sum_{i in S} a_i <= |U_{i in S} I_i|."""
    m = len(masks)
    union_masks = [0]
    for mask in masks:
        union_masks.extend([u | mask for u in union_masks])
    union_sizes = [u.bit_count() for u in union_masks]
    res: list[tuple[int, ...]] = []

    def _dfs(idx: int, cur_a: list[int], sum_a: list[int]) -> None:
        if idx == m:
            res.append(tuple(cur_a))
            return
        half = 1 << idx
        ub = min(union_sizes[half + s] - sum_a[s] for s in range(half))
        for val in range(ub + 1):
            cur_a.append(val)
            _dfs(idx + 1, cur_a, sum_a + [x + val for x in sum_a])
            cur_a.pop()

    _dfs(0, [], [0])
    return res


def ehrhart_from_postnikov(seqs: Sequence[tuple[int, ...]], y: Sequence[int], t: int) -> int:
    total = 0
    for a in seqs:
        term = 1
        for ai, yi in zip(a, y):
            if ai:
                term *= comb(t * yi + ai - 1, ai)
        total += term
    return total


def magic_poly_scaled(n: int, seqs: Sequence[tuple[int, ...]], y: Sequence[int]) -> list[int]:
    nfact = factorial(n)
    pow_1mw: list[list[int]] = [[1]]
    for _ in range(n):
        pow_1mw.append(_poly_mul(pow_1mw[-1], [1, -1]))
    total = [0] * (n + 1)
    for a in seqs:
        denom = 1
        poly = pow_1mw[n - sum(a)]
        for ai, yi in zip(a, y):
            if ai:
                denom *= factorial(ai)
                for r in range(ai):
                    poly = _poly_mul(poly, [r, yi - r])
        mult = nfact // denom
        for idx, coeff in enumerate(poly):
            total[idx] += mult * coeff
    return total


def magic_poly_exact(n: int, seqs: Sequence[tuple[int, ...]], y: Sequence[int]) -> list[Fraction]:
    nfact = factorial(n)
    return [Fraction(c, nfact) for c in magic_poly_scaled(n, seqs, y)]


def hstar_from_ehrhart(dim: int, vals: Sequence[int]) -> list[int]:
    return _trim(
        [
            sum(
                (-1 if (j - i) & 1 else 1) * comb(dim + 1, j - i) * vals[i]
                for i in range(j + 1)
            )
            for j in range(len(vals))
        ]
    )


def _brute_lattice_pg(n: int, masks: Sequence[int], y: Sequence[int], t: int) -> int:
    cap = [sum(t * yi for mk, yi in zip(masks, y) if mk & s) for s in range(1 << n)]

    def _rec(idx: int, sub_sums: list[int]) -> int:
        half = 1 << idx
        ub = min(cap[half + s] - sub_sums[s] for s in range(half))
        if ub < 0:
            return 0
        if idx == n - 1:
            return ub + 1
        return sum(_rec(idx + 1, sub_sums + [x + v for x in sub_sums]) for v in range(ub + 1))

    return _rec(0, [0])


def _shadow_euler_sum(n_dim: int, k_sz: int, shadows: Sequence[int]) -> Fraction:
    mr = n_dim - 1
    u_sh = [0] * (1 << mr)
    pop = [0] * (1 << mr)
    mdef = [0] * (1 << mr)
    for mk in range(1, 1 << mr):
        lsb = mk & -mk
        bit = lsb.bit_length() - 1
        prev = mk ^ lsb
        u_sh[mk] = u_sh[prev] | shadows[bit]
        pop[mk] = pop[prev] + 1
        md = pop[mk] - u_sh[mk].bit_count()
        tmp = mk
        while tmp:
            lb = tmp & -tmp
            md = max(md, mdef[mk ^ lb])
            tmp ^= lb
        mdef[mk] = md
    acc = sum(
        (
            Fraction(
                sum((-1 if (pop[mk] & 1) else 1) for mk in range(1 << mr) if mdef[mk] <= k_sz - a),
                a * (a - 1),
            )
            for a in range(2, k_sz + 1)
        ),
        _Z,
    )
    return -acc if (n_dim & 1) else acc


def c_nm1_exact(n: int, masks: Sequence[int]) -> Fraction:
    return sum(
        (
            _shadow_euler_sum(n, masks[i].bit_count(), [masks[j] & ~masks[i] for j in range(n) if j != i])
            for i in range(n)
            if masks[i].bit_count() >= 2
        ),
        _Z,
    )


def rank2_indep_hstar_coeff(classes: Sequence[int], r: int) -> int:
    n = sum(classes)
    return comb(n + 1, 2 * r) - sum(
        comb(c_l + 1, 2 * r - i) * comb(n - c_l, i)
        for c_l in classes
        for i in range(max(0, 2 * r - c_l - 1), min(r - 1, n - c_l) + 1)
    )


def rank2_indep_hstar_poly(classes: Sequence[int]) -> list[int]:
    return _trim([rank2_indep_hstar_coeff(classes, r) for r in range(sum(classes) + 1)])


def rank2_indep_ehrhart_val(classes: Sequence[int], t: int) -> int:
    n = sum(classes)
    return comb(2 * t + n, n) - sum(
        comb(s + j - 1, j - 1) * comb(2 * t - s + n - j, n - j)
        for j in classes
        for s in range(t + 1, 2 * t + 1)
    )


def rank2_base_ehrhart_val(classes: Sequence[int], t: int) -> int:
    n = sum(classes)
    return comb(2 * t + n - 1, n - 1) - sum(
        comb(s + j - 1, j - 1) * comb(2 * t - s + n - j - 1, n - j - 1)
        for j in classes
        for s in range(t + 1, 2 * t + 1)
    )


def jacobi_hypergeom(a: int, b: int) -> list[int]:
    return [comb(a, j) * comb(b, j) for j in range(a + 1)]


def _cycle_lengths(perm: Sequence[int]) -> list[int]:
    seen = [False] * len(perm)
    lens: list[int] = []
    for i in range(len(perm)):
        if not seen[i]:
            cur = i
            length = 0
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
                length += 1
            lens.append(length)
    return lens


def _cycle_poly(n_perm: int, deg_cap: int, init_poly: list[int], factor_fn: Callable[[int], list[int]]) -> list[int]:
    total = [0] * (deg_cap + 1)
    for pi in itertools.permutations(range(n_perm)):
        p = list(init_poly)
        for cl in _cycle_lengths(pi):
            p = _poly_mul(p, factor_fn(cl))
        for idx, val in enumerate(p):
            total[idx] += val
    return _trim(total)


def thawinrak_t_poly(k: int) -> list[Fraction]:
    acc = [_Z]
    for d in range(1, k + 1):
        poly = [_ONE]
        for r in range(1, d + 1):
            poly = _poly_mul(poly, [Fraction(-(r - 1)), Fraction(r)], _Z)
        scale = Fraction(comb(k - 1, d - 1), factorial(d + 1))
        acc = _poly_add_frac(acc, [scale * c for c in poly])
    return acc


def thawinrak_s_poly(v: int, k: int) -> list[Fraction]:
    if k == 0:
        return [_ONE]
    acc = [_Z]
    for b in range(1, k + 1):
        poly = [_ONE]
        for r in range(b):
            poly = _poly_mul(poly, [Fraction(-r), Fraction(v + r)], _Z)
        scale = Fraction(comb(k - 1, b - 1), factorial(b))
        acc = _poly_add_frac(acc, [scale * c for c in poly])
    return acc


def cycle_poly_t(k: int) -> list[int]:
    return _cycle_poly(k - 1, k, [0, k], lambda cl: [1] * (cl + 1))


def cycle_poly_s(v: int, k: int) -> list[int]:
    return _cycle_poly(k, k, [1], lambda cl: [0] + [v] * cl)


def _symbolic_magic_scaled_mv(n: int, masks: Sequence[int]) -> list[dict[tuple[int, ...], int]]:
    nfact = factorial(n)
    zero_exp = (0,) * len(masks)
    pow_1mw: list[list[int]] = [[1]]
    for _ in range(n):
        pow_1mw.append(_poly_mul(pow_1mw[-1], [1, -1]))
    res: list[dict[tuple[int, ...], int]] = [{} for _ in range(n + 1)]
    for a in draconian_sequences(masks):
        denom = 1
        cur: list[dict[tuple[int, ...], int]] = [{zero_exp: c} if c else {} for c in pow_1mw[n - sum(a)]]
        for i, ai in enumerate(a):
            if ai:
                denom *= factorial(ai)
                for r in range(ai):
                    nxt: list[dict[tuple[int, ...], int]] = [{} for _ in range(len(cur) + 1)]
                    for w_deg, mp in enumerate(cur):
                        for exp, coeff in mp.items():
                            if r:
                                nxt[w_deg][exp] = nxt[w_deg].get(exp, 0) + coeff * r
                                nxt[w_deg + 1][exp] = nxt[w_deg + 1].get(exp, 0) - coeff * r
                            e_inc = exp[:i] + (exp[i] + 1,) + exp[i + 1 :]
                            nxt[w_deg + 1][e_inc] = nxt[w_deg + 1].get(e_inc, 0) + coeff
                    cur = nxt
        mult = nfact // denom
        for w_deg, mp in enumerate(cur):
            dst = res[w_deg]
            for exp, coeff in mp.items():
                if coeff:
                    val = dst.get(exp, 0) + mult * coeff
                    if val:
                        dst[exp] = val
                    elif exp in dst:
                        del dst[exp]
    return res


def _shift_mv_nonneg(poly: dict[tuple[int, ...], int], base: Sequence[int]) -> bool:
    shifted: dict[tuple[int, ...], int] = {}
    m = len(base)
    for exp, coeff in poly.items():
        terms: list[tuple[list[int], int]] = [([0] * m, coeff)]
        for i, e in ((j, ej) for j, ej in enumerate(exp) if ej):
            vi = base[i]
            nxt_terms: list[tuple[list[int], int]] = []
            for cur_e, cur_c in terms:
                for p in range(e + 1):
                    factor = comb(e, p) * (vi ** (e - p))
                    if factor:
                        ne = list(cur_e)
                        ne[i] = p
                        nxt_terms.append((ne, cur_c * factor))
            terms = nxt_terms
        for ne, c_val in terms:
            key = tuple(ne)
            shifted[key] = shifted.get(key, 0) + c_val
    return all(v >= 0 for v in shifted.values())


def _eval_012(coeffs: Sequence[Fraction], z0: int, alternating: bool) -> tuple[Fraction, Fraction, Fraction]:
    v0 = v1 = v2 = _Z
    for k, ck in enumerate(coeffs):
        sg = -1 if (alternating and (k & 1)) else 1
        v0 += sg * ck * (z0 ** k)
        if k >= 1:
            v1 += sg * k * ck * (z0 ** (k - 1))
        if k >= 2:
            v2 += sg * k * (k - 1) * ck * (z0 ** (k - 2))
    return v0, v1, v2


# --- Check 1: Main Theorem 1 ---

def verify_main_thm1() -> dict[str, Any]:
    c63 = circulant_masks(6, 3)
    seqs6 = draconian_sequences(c63)
    assert len(seqs6) == 666
    ehr6 = [ehrhart_from_postnikov(seqs6, (1,) * 6, t) for t in range(7)]
    brute6 = [_brute_lattice_pg(6, c63, (1,) * 6, t) for t in range(3)]
    assert brute6 == ehr6[:3] == [1, 666, 14208]
    mag6 = magic_poly_exact(6, seqs6, (1,) * 6)
    assert mag6 == [_ONE, Fraction(5), Fraction(157, 12), Fraction(257, 12), Fraction(95, 6), Fraction(-1), _Z]
    assert mag6[0] == _ONE and mag6[1] == 6 * (_ONE + Fraction(1, 2) + Fraction(1, 3)) - 6 == Fraction(5)
    assert all(
        sum(mag6[i] * (t ** i) * ((1 + t) ** (6 - i)) for i in range(7)) == Fraction(ehr6[t])
        for t in range(7)
    )
    g_nt = [0b011, 0b110, 0b100]
    seqs_nt = draconian_sequences(g_nt)
    for y_nt in ((1, 1, 1), (2, 1, 3)):
        assert all(
            ehrhart_from_postnikov(seqs_nt, y_nt, t) == _brute_lattice_pg(3, g_nt, y_nt, t)
            for t in range(4)
        )
    circ_checked = 0
    for k in (2, 3, 4, 5):
        for n in range(max(4, k + 1), 11):
            got = c_nm1_exact(n, circulant_masks(n, k))
            assert got == _ONE + Fraction(((-1) ** k) * comb(n - 2, k - 1), k)
            if k in (3, 5) and n == k + 2:
                assert got == _Z
            if k in (3, 5) and n >= k + 3:
                assert got < _Z
            circ_checked += 1
    p3_checked = 0
    for n in range(4, 11):
        p3 = acyclic_band3_masks(n)
        assert all(
            ((p3[i] >> i) & 1) and all(r >= i for r in range(n) if (p3[i] >> r) & 1)
            for i in range(n)
        )
        got_p3 = c_nm1_exact(n, p3)
        assert got_p3 == Fraction(-(n - 5), 6) and (n < 6 or got_p3 < _Z)
        p3_checked += 1
    p3_6_edges = sum(mk.bit_count() for mk in acyclic_band3_masks(6))
    assert p3_6_edges == 15
    seqs_ext = draconian_sequences(c63 + [1 << 6])
    assert len(seqs_ext) == 1332
    for y_last in (2, 5):
        assert magic_poly_exact(7, seqs_ext, (1,) * 6 + (y_last,))[6] == Fraction(-(y_last - 1)) < _Z
    for n_w in range(6, 11):
        c_base = c_nm1_exact(n_w, circulant_masks(n_w, 3))
        for y_last in (2, 5, 10):
            assert Fraction(y_last - 1) * c_base == Fraction(-(y_last - 1) * n_w * (n_w - 5), 6) < _Z
    mag_simp = magic_poly_exact(3, draconian_sequences([0b111]), (1,))
    assert mag_simp == [_ONE, Fraction(-7, 6), Fraction(1, 3), _Z]
    return {
        "passed": True,
        "c63_draconian_count": len(seqs6),
        "c63_ehr_0_1_2": brute6,
        "c63_c5": str(mag6[5]),
        "circulant_cases_verified": circ_checked,
        "path3_cases_verified": p3_checked,
        "path3_6_edges": p3_6_edges,
        "path3_6_c5": "-1/6",
        "weighted_c63_y2_c6": "-1",
        "remark_6_2_c1": str(mag_simp[1]),
    }


# --- Check 2: Main Theorem 2 ---

def verify_main_thm2() -> dict[str, Any]:
    mv2 = _symbolic_magic_scaled_mv(2, [1, 2, 3])
    n2_bases = 0
    for comb_idx in itertools.combinations_with_replacement(range(3), 2):
        v = [0, 0, 0]
        for idx in comb_idx:
            v[idx] += 1
        if v[0] + v[2] >= 1 and v[1] + v[2] >= 1:
            n2_bases += 1
            assert _shift_mv_nonneg(mv2[1], v) and _shift_mv_nonneg(mv2[2], v)
    assert n2_bases == 4
    mv3 = _symbolic_magic_scaled_mv(3, [1, 2, 4, 3, 5, 6, 7])
    n3_bases = 0
    orbits: set[tuple[int, ...]] = set()
    for comb_idx in itertools.combinations_with_replacement(range(7), 3):
        v = [0] * 7
        for idx in comb_idx:
            v[idx] += 1
        a1, a2, a3, b12, b13, b23, dd = v
        if (
            min(a1 + b12 + b13 + dd, a2 + b12 + b23 + dd, a3 + b13 + b23 + dd) >= 1
            and min(
                a1 + a2 + b12 + b13 + b23 + dd,
                a1 + a3 + b12 + b13 + b23 + dd,
                a2 + a3 + b12 + b13 + b23 + dd,
            )
            >= 2
        ):
            n3_bases += 1
            bmap = {(0, 1): b12, (0, 2): b13, (1, 2): b23}
            orbits.add(
                min(
                    (
                        v[p[0]],
                        v[p[1]],
                        v[p[2]],
                        bmap[(min(p[0], p[1]), max(p[0], p[1]))],
                        bmap[(min(p[0], p[2]), max(p[0], p[2]))],
                        bmap[(min(p[1], p[2]), max(p[1], p[2]))],
                        dd,
                    )
                    for p in itertools.permutations(range(3))
                )
            )
            assert _shift_mv_nonneg(mv3[1], v) and _shift_mv_nonneg(mv3[2], v) and _shift_mv_nonneg(mv3[3], v)
    assert n3_bases == 51 and len(orbits) == 15
    cand_counts: dict[int, int] = {}
    hall_counts: dict[int, int] = {}
    shadow_mins: dict[int, Fraction] = {}
    for n_dim in (4, 5):
        tot_c = 0
        hall_c = 0
        mn: Fraction | None = None
        for k_sz in range(2, n_dim + 1):
            r = n_dim - k_sz
            for sh in itertools.combinations_with_replacement(range(1 << r), n_dim - 1):
                tot_c += 1
                if not all(sum(1 for s in sh if s & u) >= u.bit_count() for u in range(1, 1 << r)):
                    continue
                val = _shadow_euler_sum(n_dim, k_sz, sh)
                assert val >= _Z
                mn = val if mn is None or val < mn else mn
                hall_c += 1
        assert mn == _Z
        cand_counts[n_dim] = tot_c
        hall_counts[n_dim] = hall_c
        shadow_mins[n_dim] = mn
    assert cand_counts == {4: 25, 5: 371} and hall_counts == {4: 16, 5: 243}
    c63_c5 = c_nm1_exact(6, circulant_masks(6, 3))
    assert c63_c5 == Fraction(-1)
    return {
        "passed": True,
        "n2_minimal_hall_bases": n2_bases,
        "n3_minimal_hall_bases": n3_bases,
        "n3_s3_orbits": len(orbits),
        "n4_shadow_tuples": cand_counts[4],
        "n5_shadow_tuples": cand_counts[5],
        "total_shadow_tuples": cand_counts[4] + cand_counts[5],
        "n4_hall_valid_shadows": hall_counts[4],
        "n5_hall_valid_shadows": hall_counts[5],
        "total_hall_valid_shadows": hall_counts[4] + hall_counts[5],
        "n4_min_shadow": str(shadow_mins[4]),
        "n5_min_shadow": str(shadow_mins[5]),
        "sharp_6d_c5": str(c63_c5),
    }


# --- Check 3: Main Theorem 3 ---

def _tail_frac(m_param: int, z0: int, k_cut: int, order: int) -> Fraction:
    k = k_cut + 1
    fall = 1
    for i in range(order):
        fall *= k - i
    first = Fraction(fall * (k + 1) * factorial(m_param) * (z0 ** (k - order)), factorial(k) * factorial(m_param + k))
    ratio = Fraction(z0 * (k + 2), (k + 1) * (m_param + k + 1) * (k + 1 - order))
    assert ratio < _ONE
    return _fdiv(first, _ONE - ratio)


def _lowdeg_c_bound(a: int, delta: int, z0: int, order: int) -> Fraction:
    d = a + 3
    assert comb(2 * a + delta, 2) <= 9 * d * d and 1 + 4 * (2 * a + delta) <= 9 * d * d
    return Fraction(27 * (d ** 4) * (z0 ** (a + 2 - order)), d ** (2 * a))


def verify_main_thm3() -> dict[str, Any]:
    bridge_cases = 0
    for cls in ((2, 2), (2, 3), (1, 3, 5), (2, 4, 6), (3, 5, 7), (4, 6, 9), (1, 2, 2, 3)):
        n = sum(cls)
        vals_i = [rank2_indep_ehrhart_val(cls, t) for t in range(n + 2)]
        hi = hstar_from_ehrhart(n, vals_i[: n + 1])
        assert hi == rank2_indep_hstar_poly(cls) and sum(hi) > 0
        assert all(sum(hi[j] * comb(t + n - j, n) for j in range(len(hi))) == vals_i[t] for t in range(n + 2))
        vals_f = [rank2_base_ehrhart_val((1,) + cls, t) for t in range(n + 2)]
        hf = hstar_from_ehrhart(n, vals_f[: n + 1])
        assert sum(hf) > 0 and all(
            sum(hf[j] * comb(t + n - j, n) for j in range(len(hf))) == vals_f[t] for t in range(n + 2)
        )
        hf_t = list(hf) + [0] * max(0, 2 - len(hf))
        hf_t[1] += 1
        assert hi == _trim(hf_t)
        if len(cls) >= 3:
            c0 = cls[0]
            vals_b = [rank2_base_ehrhart_val((c0 + 1,) + cls[1:], t) for t in range(n + 2)]
            hb = hstar_from_ehrhart(n, vals_b[: n + 1])
            assert sum(hb) > 0 and all(
                sum(hb[j] * comb(t + n - j, n) for j in range(len(hb))) == vals_b[t] for t in range(n + 2)
            )
            diff = _trim([hi[r] - (hb[r] if r < len(hb) else 0) for r in range(len(hi))])
            assert diff == [0] + [comb(c0 + 1, j + 1) * comb(n - c0 - 1, j) for j in range(c0 + 1)]
        bridge_cases += 1
    vals_b32 = [rank2_base_ehrhart_val((3, 2), t) for t in range(6)]
    assert vals_b32 == [comb(t + 2, 2) * comb(t + 1, 1) for t in range(6)]
    assert sum(hstar_from_ehrhart(4, vals_b32[:5])) == 0 and sum(hstar_from_ehrhart(3, vals_b32[:4])) == 3

    a_c, del_c, z_c, k_c, m_c = 561, 39, 481, 46, 37
    d_c = a_c + 3
    denom_c = comb(a_c + del_c + 1, m_c)
    assert (a_c + del_c + 3) * (a_c + del_c + 2) <= 2 * d_c * d_c
    c_terms = [
        Fraction(
            sum(comb(a_c + 3, s) * comb(a_c + del_c + 1, m_c + 2 * k - s) for s in range(k + 1))
            - (
                sum(comb(a_c + 1, u) * comb(a_c + del_c + 3, m_c + 2 * k - u) for u in range(k - 2))
                if k >= 3
                else 0
            ),
            denom_c * (d_c ** (2 * k)),
        )
        for k in range(k_c + 1)
    ]
    q0, q1, q2 = _eval_012(c_terms, z_c, alternating=True)
    e0c, e1c, e2c = (3 * _tail_frac(m_c, z_c, k_c, o) + _lowdeg_c_bound(a_c, del_c, z_c, o) for o in (0, 1, 2))
    lag_c_gap = (q0 - e0c) * (q2 - e2c) - (abs(q1) + e1c) ** 2
    assert q0 - e0c > _Z and q2 - e2c > _Z and lag_c_gap > _Z

    del_i, z_i, k_i, m_i, a0 = 29, 290, 38, 27, 10 ** 15
    assert del_i * (del_i - 1) <= a0 + 3 and (a0 + del_i + 3) * (a0 + del_i + 2) <= 2 * (a0 + 3) ** 2
    assert 27 * (z_i ** 6) * (10 ** 30) < (a0 + 3) ** 8
    l_terms = [
        Fraction(
            factorial(m_i) * (3 * k * k + (3 * del_i - 2) * k + del_i * (del_i - 1)),
            factorial(k) * factorial(k + del_i),
        )
        for k in range(k_i + 1)
    ]
    e_terms = [
        sum(
            (
                Fraction(
                    (s * (s - 1) // 2 + (2 * k - s) * (2 * k - s - 1) // 2) * factorial(m_i),
                    factorial(s) * factorial(m_i + 2 * k - s),
                )
                for s in range(k + 1)
            ),
            _Z,
        )
        + sum(
            (
                Fraction(
                    max(2 * del_i, u * (u + 3) // 2 + max(0, (2 * k - u - 2) * (2 * k - u - 3) // 2))
                    * factorial(m_i),
                    factorial(u) * factorial(m_i + 2 * k - u),
                )
                for u in range(max(0, k - 2))
            ),
            _Z,
        )
        for k in range(k_i + 1)
    ]
    l0, l1, l2 = _eval_012(l_terms, z_i, alternating=True)
    s0, s1, s2 = _eval_012(e_terms, z_i, alternating=False)
    ld_inf = Fraction(1, 10 ** 30)
    e0i, e1i, e2i = (
        Fraction(sv.numerator, sv.denominator * a0) + 3 * _tail_frac(m_i, z_i, k_i, o) + ld_inf
        for o, sv in ((0, s0), (1, s1), (2, s2))
    )
    lag_i_gap = (l0 - e0i) * (l2 - e2i) - (abs(l1) + e1i) ** 2
    assert l0 - e0i > _Z and l2 - e2i > _Z and lag_i_gap > _Z
    return {
        "passed": True,
        "bridge_cases_verified": bridge_cases,
        "disconnected_m22_base_dim": 3,
        "concrete_dim": 3 + 561 + 600,
        "concrete_K": k_c,
        "concrete_z": z_c,
        "concrete_laguerre_margin_pos": lag_c_gap > _Z,
        "infinite_K": k_i,
        "infinite_z": z_i,
        "infinite_a0": a0,
        "infinite_laguerre_margin_pos": lag_i_gap > _Z,
    }


# --- Check 4: Main Theorem 4 ---

def _poly_deriv_int(coeffs: Sequence[int]) -> list[int]:
    return [i * coeffs[i] for i in range(1, len(coeffs))] if len(coeffs) > 1 else [0]


def verify_main_thm4() -> dict[str, Any]:
    j_pairs = ((1, 1), (1, 4), (2, 2), (2, 5), (3, 4), (4, 7))
    for a, b in j_pairs:
        assert rank2_indep_hstar_poly((a, b)) == jacobi_hypergeom(a, b)
        j1 = jacobi_hypergeom(a + 1, b + 1)
        j1[1] -= 1
        assert rank2_indep_hstar_poly((1, a, b)) == _trim(j1)
        j2 = jacobi_hypergeom(a + 2, b + 2)
        for idx, val in enumerate(jacobi_hypergeom(a + 1, b + 1)):
            j2[idx + 1] -= val
        j2[1] -= 3
        j2[2] -= a + b
        assert rank2_indep_hstar_poly((2, a, b)) == _trim(j2)
    rodrigues_checked = 0
    for a in range(1, 7):
        for b in range(a, 7):
            p = [0] * a + [comb(b, j) for j in range(b + 1)]
            af = factorial(a)
            for _ in range(a):
                p = _poly_deriv_int(p)
            assert all(c % af == 0 for c in p)
            rhs = [0] * (b + 1)
            for j in range(a + 1):
                c_ab = comb(a, j) * comb(b, j)
                for r in range(b - j + 1):
                    rhs[j + r] += c_ab * comb(b - j, r)
            assert _trim([c // af for c in p]) == _trim(rhs)
            rodrigues_checked += 1
    seqs6 = draconian_sequences(circulant_masks(6, 3))
    h6 = hstar_from_ehrhart(6, [ehrhart_from_postnikov(seqs6, (1,) * 6, t) for t in range(7)])
    assert h6 == [1, 659, 9567, 20651, 8506, 456]
    pts = (Fraction(-20), Fraction(-3), Fraction(-1), Fraction(-1, 5), Fraction(-1, 20), _Z)
    signs = [1 if _poly_eval_frac(h6, x) > _Z else -1 for x in pts]
    assert signs == [-1, 1, -1, 1, -1, 1]
    for k in range(1, 6):
        lhs_t = _trim([Fraction(factorial(k + 1)) * c for c in thawinrak_t_poly(k)], _Z)
        assert lhs_t == [Fraction(c) for c in cycle_poly_t(k)] and all(c.denominator == 1 and c >= _Z for c in lhs_t)
    s_cases = 0
    for k in range(5):
        for v in (1, 2, 3):
            lhs_s = _trim([Fraction(factorial(k)) * c for c in thawinrak_s_poly(v, k)], _Z)
            assert lhs_s == [Fraction(c) for c in cycle_poly_s(v, k)] and all(c.denominator == 1 and c >= _Z for c in lhs_s)
            s_cases += 1
    g_nt = [0b011, 0b110, 0b100]
    y_nt = (1, 2, 3)
    mag_aug_direct = magic_poly_scaled(3, draconian_sequences(cube_aug_masks(g_nt, 3)), y_nt + (1, 1, 1))
    mag_aug_comb = [0, 0, 0, 0]
    mag_aug_s = [_Z]
    for kv in draconian_sequences(g_nt):
        mult = factorial(3) // (factorial(kv[0]) * factorial(kv[1]) * factorial(kv[2]))
        p_int = [1]
        p_rat = [_ONE]
        for ki, yi in zip(kv, y_nt):
            p_int = _poly_mul(p_int, cycle_poly_s(yi, ki))
            p_rat = _poly_mul(p_rat, thawinrak_s_poly(yi, ki), _Z)
        for idx, val in enumerate(p_int):
            mag_aug_comb[idx] += mult * val
        mag_aug_s = _poly_add_frac(mag_aug_s, p_rat)
    assert mag_aug_direct == mag_aug_comb and all(c >= 0 for c in mag_aug_direct)
    assert [Fraction(c, factorial(3)) for c in mag_aug_direct] == mag_aug_s + [_Z] * (4 - len(mag_aug_s))
    for t in (1, 2):
        cap_g = [sum(t * yi for mk, yi in zip(g_nt, y_nt) if mk & s) for s in range(8)]
        pts_g = {
            (x0, x1, x2)
            for x0 in range(cap_g[1] + 1)
            for x1 in range(min(cap_g[2], cap_g[3] - x0) + 1)
            for x2 in range(max(-1, min(cap_g[4], cap_g[5] - x0, cap_g[6] - x1, cap_g[7] - x0 - x1)) + 1)
        }
        pts_mink = {
            (x0 + u0, x1 + u1, x2 + u2)
            for x0, x1, x2 in pts_g
            for u0 in range(t + 1)
            for u1 in range(t + 1)
            for u2 in range(t + 1)
        }
        assert len(pts_mink) == _brute_lattice_pg(3, cube_aug_masks(g_nt, 3), y_nt + (1, 1, 1), t)
    return {
        "passed": True,
        "j_formula_pairs_verified": len(j_pairs),
        "rodrigues_cases_verified": rodrigues_checked,
        "c63_hstar": h6,
        "c63_hstar_signs": signs,
        "prob64_t_checked_k": 5,
        "prob64_s_cases_checked": s_cases,
        "cube_aug_n3_scaled_mag": mag_aug_direct,
    }


def verify_nonvacuity(t1: dict[str, Any], t2: dict[str, Any], t3: dict[str, Any], t4: dict[str, Any]) -> dict[str, Any]:
    assert t1["c63_draconian_count"] == 666 and t1["c63_ehr_0_1_2"][1] == 666
    assert t1["path3_6_edges"] == 15 and t1["remark_6_2_c1"] == "-7/6"
    mag_p3_3 = magic_poly_exact(3, draconian_sequences(acyclic_band3_masks(3)), (1, 1, 1))
    assert all(c >= _Z for c in mag_p3_3) and t2["n3_s3_orbits"] == 15 and t2["total_shadow_tuples"] == 396
    assert t3["concrete_dim"] == 1164 and t3["concrete_laguerre_margin_pos"] is True
    j23 = jacobi_hypergeom(2, 3)
    assert j23 == [1, 6, 3] and j23[1] * j23[1] - 4 * j23[0] * j23[2] == 24 > 0
    j23_signs = [1 if _poly_eval_frac(j23, x) > _Z else -1 for x in (Fraction(-3), Fraction(-1), _Z)]
    assert j23_signs == [1, -1, 1] and t4["c63_hstar"][1] == 659 and t4["c63_hstar_signs"] == [-1, 1, -1, 1, -1, 1]
    return {
        "passed": True,
        "witness_count": 5,
        "witnesses": {
            "NV1_c63_lattice_count": {"draconian_count": 666, "c5": t1["c63_c5"]},
            "NV2_path3_6_edges": {"edges": 15, "c5": t1["path3_6_c5"]},
            "NV3_pos_and_rem62": {"path3_3_magic": [str(c) for c in mag_p3_3], "delta3_c1": t1["remark_6_2_c1"]},
            "NV4_rank2_m3_561_600": {"classes": [3, 561, 600], "dim": 1164},
            "NV5_real_rooted_witnesses": {"j23": j23, "j23_signs": j23_signs, "c63_hstar_1": 659},
        },
    }


# --- Static Lean 4.36 Manifest & Purity Audit ---

def _strip_lean_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and c == "-" and nxt == "-":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif c == "/" and nxt == "-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and c == "-" and nxt == "/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if c == "\n" else " ")
            i += 1
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n:
                ch = src[i]
                if ch == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif ch == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if ch == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def audit_lean_manifest_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    violations: list[str] = []
    tot_lines = tot_bytes = tot_src = max_lines = 0
    stmt_info: dict[str, Any] = {}
    stmt_sha = ""
    master_sha = ""

    for spec in MODULE_MANIFEST:
        fp = repo_root.joinpath(spec.rel_path)
        if not fp.is_file():
            violations.append(f"Missing module: {spec.rel_path}")
            continue
        raw_disk = fp.read_bytes()
        # Accept exact archival CRLF bytes or pure-LF Git checkout bytes (reject mixed EOLs).
        raw = raw_disk.replace(b"\n", b"\r\n") if b"\r" not in raw_disk else raw_disk
        text = raw.decode("utf-8")
        lines = text.splitlines()
        sha = hashlib.sha256(raw).hexdigest()
        code = _strip_lean_comments_and_strings(text)
        src_thms = len(
            re.findall(
                r"^\s*(?:@\[[^\]]+\]\s+)?(?:(?:private|protected|public)\s+)*(?:theorem|lemma)\b",
                code,
                re.M,
            )
        )
        if not lines or lines[0].strip() != "module":
            violations.append(f"{spec.rel_path}: missing top-level Lean 4.36 'module' header")
        bad_kw = [kw for kw in FORBIDDEN_LEAN_TOKENS if re.search(rf"\b{kw}\b", code)]
        if re.search(r"\bIO\.|\bLean\.Elab\b", code):
            bad_kw.append("IO./Lean.Elab")
        if len(lines) != spec.lines:
            violations.append(f"{spec.rel_path}: lines {len(lines)} != {spec.lines}")
        if len(raw) != spec.bytes:
            violations.append(f"{spec.rel_path}: bytes {len(raw)} != {spec.bytes}")
        if sha != spec.sha256:
            violations.append(f"{spec.rel_path}: sha256 mismatch")
        if src_thms != spec.src_theorems:
            violations.append(f"{spec.rel_path}: src_theorems {src_thms} != {spec.src_theorems}")
        if bad_kw:
            violations.append(f"{spec.rel_path}: forbidden tokens {bad_kw}")
        if spec.name == "Statement":
            stmt_sha = sha
            imps = [
                m.group(1)
                for m in re.finditer(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", code, re.M)
            ]
            math_only = all(x.startswith("Mathlib.") for x in imps) and not any(
                x.startswith("PreorderFilter") for x in imps
            )
            has_props = re.search(r":\s*Prop\b", code) is not None
            exact_imps = tuple(imps) == STATEMENT_ONLY_IMPORTS
            forb_stmt = [
                kw
                for kw in ("theorem", "lemma", "example", "by", "sorry", "axiom", "admit")
                if re.search(rf"\b{kw}\b", code)
            ]
            if not (exact_imps and math_only and has_props and src_thms == 0 and not forb_stmt and len(lines) <= 1000 and len(raw) <= 102400):
                violations.append(f"{spec.rel_path}: statement purity or cap failure")
            stmt_info = {
                "lines": len(lines),
                "bytes": len(raw),
                "sha256": sha,
                "import_count": len(imps),
                "exact_imports": exact_imps,
                "mathlib_only_imports": math_only,
                "has_prop_specs": has_props,
                "forbidden_statement_tokens": forb_stmt,
                "zero_proofs": src_thms == 0,
            }
        elif spec.name == "Master":
            master_sha = sha
            for thm in MASTER_THEOREMS:
                if not re.search(rf"\btheorem\s+{re.escape(thm)}\b", code):
                    violations.append(f"{spec.rel_path}: missing master theorem {thm}")
        tot_lines += len(lines)
        tot_bytes += len(raw)
        tot_src += src_thms
        max_lines = max(max_lines, len(lines))

    barrel_fp = repo_root.joinpath("PreorderFilter.lean")
    barrel_disk = barrel_fp.read_bytes()
    barrel_raw = (
        barrel_disk.replace(b"\r\n", b"\n")
        if b"\r\n" in barrel_disk and b"\n" not in barrel_disk.replace(b"\r\n", b"")
        else barrel_disk
    )
    barrel_lines = len(barrel_raw.decode("utf-8").splitlines())
    barrel_sha = hashlib.sha256(barrel_raw).hexdigest()
    if barrel_lines != EXPECTED_BARREL_LINES or len(barrel_raw) != EXPECTED_BARREL_BYTES or barrel_sha != EXPECTED_BARREL_SHA256:
        violations.append("PreorderFilter.lean: barrel manifest mismatch")

    manifest_data = json.loads(repo_root.joinpath("lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entry = next((p for p in manifest_data.get("packages", []) if p.get("name") == "mathlib"), {})
    if manifest_data.get("name") != EXPECTED_PACKAGE_NAME:
        violations.append(f"lake-manifest.json name mismatch: {manifest_data.get('name')!r}")
    if mathlib_entry.get("rev") != EXPECTED_MATHLIB_REV or mathlib_entry.get("inputRev") != "v4.36.0":
        violations.append("lake-manifest.json mathlib rev/inputRev mismatch")

    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(MODULE_MANIFEST),
        "total_lines": tot_lines,
        "total_bytes": tot_bytes,
        "barrel_lines": barrel_lines,
        "barrel_bytes": len(barrel_raw),
        "barrel_sha256": barrel_sha,
        "max_module_lines": max_lines,
        "total_src_theorems": tot_src,
        "statement_sha256": stmt_sha,
        "master_sha256": master_sha,
        "statement_module_purity": stmt_info,
        "mathlib_manifest": {"rev": mathlib_entry.get("rev"), "inputRev": mathlib_entry.get("inputRev")},
    }


def verify_all(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    t0_ns = time.monotonic_ns()
    t1 = verify_main_thm1()
    t2 = verify_main_thm2()
    t3 = verify_main_thm3()
    t4 = verify_main_thm4()
    nv = verify_nonvacuity(t1, t2, t3, t4)
    checks = {
        "MainThm1_Postnikov_And_Conj61_Disproof": {"status": "PASS", **t1},
        "MainThm2_Conj61_Sharp_Threshold": {"status": "PASS", **t2},
        "MainThm3_Rank2_Bridge_And_Conj63_Disproof": {"status": "PASS", **t3},
        "MainThm4_JFormulas_6DSep_And_Prob64": {"status": "PASS", **t4},
        "NonVacuity_5_Witnesses": {"status": "PASS", **nv},
    }
    lean_static = audit_lean_manifest_static(repo_root)
    fast_passed = sum(1 for v in checks.values() if v.get("passed") is True)
    all_passed = fast_passed == len(checks) and lean_static["passed"]
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    return {
        "status": "PASS" if all_passed else "FAIL",
        "passed": all_passed,
        "max_abs_error": "0",
        "checks_passed": fast_passed,
        "checks_total": len(checks),
        "lean_static_audit": lean_static,
        "checks": checks,
        "wall_time_ms": elapsed_ms,
        "scope": PRIMARY_SOURCE_SCOPE,
    }


def main() -> int:
    report = verify_all()
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

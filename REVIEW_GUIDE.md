# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, side condition, boundary case, and headline theorem
of the accompanying self-contained manuscript (`paper/Main.tex`)—addressing both open conjectures
(`Conjecture 6.1` and `Conjecture 6.3`) and the building-block (`T_k`, `S_k`) and cube-augmented
(`P_G(y) + [0, 1]^n`) cycle-colored permutation identities for `Problem 6.4` from:

> - **Primary Source:** Warut Thawinrak (Beijing International Center for Mathematical Research), *Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*, Dec 2026 ([`arXiv:2612.13314v1`](https://arxiv.org/abs/2612.13314), Section 6, pp. 24–25; rendered PDF 27 pp.).
> - **Key Prior-Art Attribution Split:** Alexander Postnikov, *Permutohedra, associahedra, and beyond* ([`doi:10.1093/imrn/rnn153`](https://doi.org/10.1093/imrn/rnn153), 2009 `Thm. 11.3` on trimmed generalized permutohedra; `(1a)` proves the origin-adjoined form of Thawinrak `Lemma 2.5`); Houshan Fu, *Real-rootedness and ultra log-concavity of rank-two matroid Ehrhart $`h^*`$-polynomials* ([`arXiv:2609.37439v2`](https://arxiv.org/abs/2609.37439), Nov 2026, matroid **base** polytopes $`B(M)`$ via non-effective Bessel asymptotics); Nicolas Avila, Luis Ferroni, and Alejandro H. Morales, *Luck and magic for Pitman–Stanley polytopes and parking functions* ([`arXiv:2603.19194v2`](https://arxiv.org/abs/2603.19194), Apr 2026).

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`PreorderFilter/Statement.lean`](PreorderFilter/Statement.lean):

- **File:** `PreorderFilter/Statement.lean`
- **Size & SHA-256 (`palomar` branch — docstring/comment clarifications only, `0` Lean declaration/type/proof diff vs. `main@fc364bc`):**
  - `615` lines, `37,886` bytes (CRLF) / `37,271` bytes (LF) (`≤ 1,000` lines / `≤ 100 KiB` cap)
  - **Full SHA-256 (`palomar`, CRLF disk):** `58d6121ad648fbeb1b835ba7715361499970f30e1e5bf7c0d1a1cd37262c19ed`
  - **Full SHA-256 (`palomar`, LF Git):** `446f4f5c57cf8a028a18bcdf9a6940380eceefcd6513bb032ac91c3b026ebe80`
- **Archival `v1.0.0` (`main@fc364bc`, Zenodo `10.5281/zenodo.25173029`):** `576` lines, `33,843` bytes, **Full SHA-256:** `bfb33d72d3cf65e7bc3eb6a219113d2c72222cdaa69399fbb68a7db53ff4c582`
- **Imports & Purity:** `8` explicit `public import Mathlib.*` lines (`L3–L10`; `10` direct header imports including Lean 4's `2` implicit `Init` modules), `0` local imports, `0` user theorems/proofs (`3` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `74` non-internal / `83` total declarations).

A human referee does **not** need to read the `16,145` lines of downstream proofs across Modules 1–12 to trust logical validity: once the definitions and `: Prop` statements in `PreorderFilter/Statement.lean` are accepted as faithful to `arXiv:2612.13314v1` and Edmonds/Postnikov/Ehrhart theory, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 13 acyclic Lean 4.36 module-header declaration modules + thin root barrel
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (45 computable defs:
#    27 real/Finset/spec defs + 18 choice-free discrete defs), Tier 2 (70 principal
#    theorems across 12 proof modules), Tier 3 (15 non-exempt .lean files clean of
#    compiler overrides and extended meta/IO/partial tokens)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks (zero IO.)
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 13 declaration modules; thin barrel excluded)
for mod in Statement TreeFlow Postnikov MagicDisproof MagicShadows MagicSharp \
           Rank2Bridge LaguerreDisproof InfiniteFamily Boundaries Problem64 \
           CubeAug Master; do
  lake env leanchecker -v "PreorderFilter.$mod"
done

# 6. Pure-stdlib Zero-Float exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`PreorderFilter/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`G = (L \sqcup R, E),\; I_i = N_G(\ell_i)`$ | `BipartiteGraph` (`L110`) | Bipartite graph with $`m`$ left vertices, $`n`$ right vertices, neighborhoods $`I_i \subseteq \operatorname{Fin} n`$ (empty $`I_i`$ allowed) |
| $`\Delta_I^0,\; P_G(\mathbf{y})`$ | `stdBasisVec`, `coordSimplex`, `minkowskiPolytope` (`L114–L129`) | Genuine real convex-hull simplex $`\operatorname{conv}(\{0\} \cup \{e_k : k \in I\})`$ and Minkowski sum $`\sum_{i=1}^m y_i \Delta_{I_i}^0 \subset \mathbb{R}^n`$ |
| $`t \cdot P \cap \mathbb{Z}^n,\; \mathbf{1} \in P_G`$ | `dilatedSet`, `latticePoints`, `latticePointCount`, `minkowskiLatticePoints`, `MinkowskiPolytopeContainsOne` (`L132–L151`) | Integer lattice points in real dilates $`t \cdot P`$, exact `Set.ncard`, and unit-vector containment $`\mathbf{1} \in P_G(\mathbf{1})`$ |
| $`D(G),\; \operatorname{Ehr}(P_G(\mathbf{y}), t)`$ | `IsDraconian`, `draconianFinset`, `risingChoosePoly`, `pgEhrhartPoly`, `IsEhrhartPoly` (`L155–L182`) | $`G`$-draconian sequences $`\sum_{i \in S} a_i \le \lvert \bigcup_{i \in S} I_i \rvert`$, rising binomials $`\binom{y_i t + a_i - 1}{a_i}`$, and exact Ehrhart predicate |
| $`\operatorname{Mag}_d(p, w),\; h^*(p, t)`$ | `magicPoly`, `IsMagicPositive`, `hStarPoly`, `IsRealRooted`, `harmonicRat`, `cNm1Formula` (`L186–L222`) | Magic polynomial $`(1-w)^d p(w/(1-w))`$, coefficient nonnegativity, $`h^*`$-polynomial, anti-vacuous real-rootedness, harmonic numbers, and universal $`c_{n-1}`$ Euler-characteristic formula |
| $`C_n^{(k)},\; \mathrm{path3}_n,\; C_n^{(3)} \sqcup K_{1,1},\; G \sqcup I_n`$ | `circulantGraph`, `acyclicBand3Graph`, `circulantDisjointEdge`, `weightUnitLast`, `singleFullGraph`, `cubeAugGraph`, `cubeAugWeight` (`L228–L259`) | $`k`$-circulant, directed-acyclic (upper-triangular) reflexive 3-band, weighted product, Remark 6.2 simplex $`\Delta_{[n]}^0`$, and cube-augmented graph |
| $`P_f,\; I(M),\; B(M)`$ | `IntegralPolymatroid`, `.Valid`, `polymatroidPolytope`, `pgRankFn`, `rank2RankFn`, `rank2IndepPolytope`, `rank2BasePolytope`, `rank2IndepHStarPoly` (`L265–L325`) | Edmonds integral polymatroids, induced $`P_{f_{G,\mathbf{y}}}`$, loopless rank-2 matroid independence/base polytopes, and closed-form $`h^*(I(M))`$ |
| $`M \cup \{e_0\},\; M^{+\ell_0},\; J_{a,b}(t)`$ | `rank2AddFree`, `rank2IncrClass`, `twoClassMap`, `threeClassMap`, `jacobiHypergeom` (`L328–L346`) | Free-element extension, parallel-class increment, 2- and 3-class rank-2 matroids $`M(a,b)`$, $`M(c,a,b)`$, and Jacobi polynomial $`J_{a,b}(t)`$ |
| $`\varphi_a, T_k, \psi_b, S_k,\; \operatorname{cyc}(\pi)`$ | `phiPoly`, `thawinrakT`, `psiPoly`, `thawinrakS`, `allCycleLengths`, `cyclePolyT`, `cyclePolyS` (`L352–L394`) | Thawinrak `Eq. (22)/(32)/(44)/(47)` magic building blocks and cycle-colored permutation polynomials |

---

## 3. Three-Column Boundary Sheet (`arXiv:2612.13314v1` & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **Main Thm 1(a)** (Origin-adjoined Postnikov enumeration formula / Thawinrak `Lem. 2.5`, no custom axioms) | `MainTheorem1Spec` cl. 1 (`Statement.lean`; `Postnikov.lean:32,407,1876,1898`) | $`\forall m, n, G, \mathbf{y}`$: `pgPolymatroid G y` is Edmonds-valid, `minkowskiPolytope G y = polymatroidPolytope (pgPolymatroid G y)`, `IsEhrhartPoly (minkowskiPolytope G y) (pgEhrhartPoly G y)`, and `(pgEhrhartPoly G y).natDegree ≤ n` (origin-adjoined $`\Delta_I^0`$, adapting Postnikov 2009 `Thm. 11.3` from trimmed generalized permutohedra; handles $`y_i = 0`$ and $`I_i = \emptyset`$ uniformly; relies solely on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]`) |
| **Main Thm 1(b)** (Magic inversion `Eq. (1)` & universal ambient degree-$`n`$ boundary laws) | `MainTheorem1Spec` cl. 2–5 (`Statement.lean`; `MagicDisproof.lean:120,401,621,711`) | $`\forall d, p`$ with $`\deg p \le d`$: exact `Eq. (1)` inversion; $`\forall G, \mathbf{y}`$ in **ambient degree $`n = \lvert R \rvert`$** (`magicPoly n`, coinciding with intrinsic $`\dim P_G(\mathbf{y})`$ when full-dimensional): $`c_0 = 1`$, $`c_1 = \sum y_i H_{\lvert I_i \rvert} - n`$ ($`\ge 0`$ if $`\mathbf{1} \in P_G`$ and $`y_i \ge 1`$); for $`n \ge 2`$, square $`m = n`$, unit weights $`\mathbf{y} = \mathbf{1}`$, and $`\mathbf{1} \in P_G`$: $`c_n = 0`$ and $`c_{n-1} = \mathrm{cNm1Formula}(G)`$ |
| **Main Thm 1(c)** (Circulant $`C_n^{(k)}`$ exact formula & odd-$`k`$ disproof of `Conjecture 6.1`) | `MainTheorem1Spec` cl. 6–7 (`Statement.lean:424–431`; `MagicDisproof.lean:1269,1329`) | $`\forall 2 \le k < n`$: $`\mathbf{1} \in P_{C_n^{(k)}}`$ and $`c_{n-1}(P_{C_n^{(k)}}) = 1 + \frac{(-1)^k}{k}\binom{n-2}{k-1}`$; for all odd $`k \ge 3`$, exact boundary zero at $`n = k + 2`$ and $`\neg \mathrm{IsMagicPositive}`$ for all $`n \ge k + 3`$ |
| **Main Thm 1(d)** (Directed-acyclic upper-triangular `path3_n` exact formula & unit-weight $`P_G`$ disproof) | `MainTheorem1Spec` cl. 8–9 (`Statement.lean:433–439`; `MagicDisproof.lean:1535,1597`) | $`\forall n \ge 4`$: $`\mathbf{1} \in P_{\mathrm{path3}_n}`$, $`r \in I_i \implies i \le r`$ (directed-acyclic reflexive relation; note bipartite graph has 4-cycles), and $`c_{n-1}(P_{\mathrm{path3}_n}) = -(n - 5)/6`$ ($`> 0`$ at $`n = 4`$, $`0`$ at $`n = 5`$); $`\neg \mathrm{IsMagicPositive}`$ for the unit-weight bipartite $`P_G`$ formulation of `Conjecture 6.1` for all $`n \ge 6`$ |
| **Main Thm 1(e)** (Non-unit weight product $`C_n^{(3)} \sqcup K_{1,1}`$) | `MainTheorem1Spec` cl. 10 (`Statement.lean:441–446`; `MagicDisproof.lean:1760`) | $`\forall n \ge 6, Y \ge 2`$: $`\mathbf{1} \in P_{C_n^{(3)} \sqcup K_{1,1}}`$, $`\mathbf{y} = (1,\dots,1,Y) \ge \mathbf{1}`$, $`c_n = -(Y-1)\frac{n(n-5)}{6} < 0`$, and $`\neg \mathrm{IsMagicPositive}`$ |
| **Main Thm 2** (Dimensional threshold for `Conjecture 6.1`) | `MainTheorem2Spec` (`Statement.lean:452–460`; `MagicShadows.lean:507,539`; `MagicSharp.lean:90,326,1593,1711`) | Complete positive proof for all $`n \in \{1, 2, 3\}`$ ($`\forall m, \forall G`$ with $`\mathbf{1} \in P_G`$, $`\forall y_i \ge 1`$, via 15 $`S_3`$-orbits / 51 minimal Hall bases); complete $`c_{n-1}(P_G) \ge 0`$ for all $`n \in \{2, 3, 4, 5\}`$ (square $`m = n`$, unit weights $`\mathbf{y} = \mathbf{1}`$, $`\mathbf{1} \in P_G`$, 396 shadow tuples / 259 Hall-valid); 6D witness $`c_5(P_{C_6^{(3)}}) = -1`$, establishing $`n = 6`$ as minimal specifically for $`c_{n-1}(P_G) < 0`$ among square, unit-weight instances with $`\mathbf{1} \in P_G`$ |
| **Main Thm 3(a)–(d)** (Classical $`h^*`$ basis, rank-2 Edmonds validity, closed-form $`h^*(I(M))`$, and two coefficient identities) | `MainTheorem3Spec` cl. 1–4 (`Statement.lean:468–497`; `Rank2Bridge.lean:430,2060,2218,2295`) | Classical Ehrhart–Stanley binomial-basis $`h^*`$ identity `(3a)`; $`\forall s \ge 2`$ surjective `cls`: Edmonds-valid, `ehr.natDegree = n`, closed-form $`h^*(I(M))`$; exact $`h^*`$-coefficient identities with additive corrections to connected codimension-1 base polytopes: free-element identity $`h^*(I(M)) = h^*(B(M \cup \{e_0\})) + t`$ ($`s \ge 2`$, exact deg $`n`$) and connected parallel-class increment identity ($`3 \le s`$, exact deg $`n`$ on both $`I(M)`$ and $`B(M^{+\ell_0})`$) |
| **Main Thm 3(e)–(f)** (Separate Laguerre certificates disproving `Conjecture 6.3` at $`c = 3`$) | `MainTheorem3Spec` cl. 5–6 (`Statement.lean:499–510`; `LaguerreDisproof.lean:1550`; `InfiniteFamily.lean:890`) | Separate self-contained Laguerre-inequality certificates establishing `Valid` and `¬ IsRealRooted (hStarPoly n ehr)` concretely for $`I(M(3, 561, 600)) \subset \mathbb{R}^{1164}`$ (`K = 46, z = 481`, `ehr.natDegree = 1164`) and unconditionally for all $`a \ge 10^{15}`$ via $`I(M(3, a, a + 29)) \subset \mathbb{R}^{2a+32}`$ (`K = 38, z = 290`, `ehr.natDegree = 2a + 32`), exhibiting class size $`c = 3`$ ($`c \in \{1, 2\}`$ open) |
| **Main Thm 4(a)–(c)** ($`c \le 2`$ $`J`$-formulas, classical $`c = 0`$ Jacobi real-rootedness, 6D separation) | `MainTheorem4Spec` cl. 1–3 (`Statement.lean:518–529`; `Boundaries.lean:163,197,339,670,995`) | $`\forall 1 \le a \le b`$: exact $`c = 0, 1, 2`$ $`J`$-formulas and a self-contained Rodrigues + Rolle + Möbius proof of classical Jacobi polynomial real-rootedness `IsRealRooted (jacobiHypergeom a b)`; at $`n = 6`$, $`C_6^{(3)}`$ has $`\mathbf{1} \in P_G`$, $`\neg \mathrm{IsMagicPositive}`$, yet `IsRealRooted (hStarPoly 6 ...)` (5 strict sign changes + IVT) |
| **Main Thm 4(d)** (`Problem 6.4` building blocks $`T_k, S_k`$ & cube-augmented $`P_G(\mathbf{y}) + [0, 1]^n`$ + Thawinrak `Cor. 1.3`) | `MainTheorem4Spec` cl. 4–6 (`Statement.lean`; `Problem64.lean:704,1047`; `CubeAug.lean:279,1426,1480`) | $`\forall k \ge 1`$: $`(k+1)! T_k = \mathrm{cyclePolyT}(k)`$; $`\forall v, k`$: $`k! S_k = \mathrm{cyclePolyS}(v, k)`$; $`\forall G, \mathbf{y}`$: geometric Minkowski-sum equality $`P_{G \sqcup I_n}(\mathbf{y}, \mathbf{1}) = P_G(\mathbf{y}) + [0, 1]^n`$, $`\operatorname{Mag}_n = \sum_{\mathbf{k} \in D(G)} \prod_i S_{k_i}(w; y_i)`$, exact $`n!`$-integrality, and reproduction of Thawinrak `Corollary 1.3` unconditional `IsMagicPositive` *(no formalized Lean link to $`Q_\tau(\mathbf{1}, \mathbf{v})`$)* |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean`; `Boundaries.lean:1051`) | `NV1` ($`C_6^{(3)}`$ lattice count `666`), `NV2` (15-edge directed-acyclic reflexive witness `path3_6`, not edge-minimal), `NV3` ($`n=3`$ positive + Remark 6.2 $`c_1 = -7/6`$), `NV4` ($`M(3,561,600)`$ class sizes & $`0 \in P`$), `NV5` ($`J_{2,3}`$ & $`h^*(P_{C_6^{(3)}})`$ real-rooted with $`h^*_1 = 659`$) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `PreorderFilter/Master.lean` (`nonVacuitySpec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI, zero `IO.`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps formally refuted (`scripts/specification_checks.lean` §1):** $`C_6^{(3)}`$ fails magic positivity (`invalid_c63_not_magic_positive`), directed-acyclic 15-edge `path3_6` fails magic positivity (`invalid_path3_6_not_magic_positive`), weighted $`C_6^{(3)} \sqcup K_{1,1}`$ at $`Y = 2`$ has $`c_6 = -1`$ and fails magic positivity (`invalid_weighted_c63_y2_not_magic_positive`), Remark 6.2 simplex $`\Delta_{[3]}^0`$ fails $`\mathbf{1} \in P`$ with $`c_1 = -7/6`$ (`invalid_singleFull3_remark62`), and concrete 0/1 polymatroid $`I(M(3, 561, 600))`$ fails real-rootedness (`invalid_m3_561_600_not_real_rooted`).
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):** Exact circulant boundary zero $`c_4(P_{C_5^{(3)}}) = 0`$ (`positive_c53_exact_boundary_zero`), exact `path3_n` transition $`c_3(\mathrm{path3}_4) = 1/6 > 0`$, $`c_4(\mathrm{path3}_5) = 0`$, $`c_5(\mathrm{path3}_6) = -1/6 < 0`$ (`positive_path3_n4_and_n5_before_disproof`), 6D separation on $`C_6^{(3)}`$ with $`c_5 = -1`$ vs. real-rooted $`h^*`$ (`h^*_1 = 659`) (`positive_c63_exact_c5_and_hstar_separation`), $`n = 3`$ positive witness + $`J_{2,3}`$ real-rootedness (`positive_n3_magic_and_j23_real_rooted`), and Problem 6.4 $`T_3`$/$`S_3`$ identities + cube-augmentation restoration of magic positivity on $`P_{C_6^{(3)}} + [0, 1]^6`$ (`positive_problem64_T3_S3_and_cubeAug_restores_c63`).

### 4.2 Dual-Definition & Derived Equivalences
- Genuine real convex-hull Minkowski sum equals Edmonds polymatroid polytope: `minkowskiPolytope G y = polymatroidPolytope (pgPolymatroid G y)` (`Postnikov.lean:407`).
- Real containment $`\mathbf{1} \in P_G`$ equals Hall's condition and existence of a right-saturating matching: `minkowskiPolytopeContainsOne_iff_hall` & `minkowskiPolytopeContainsOne_iff_exists_matching` (`Postnikov.lean:454,471`).
- Exact magic expansion inversion `magicPoly_inversion` (`MagicDisproof.lean:120`) and exact binomial-basis $`h^*`$-characterization `hStarPoly_binomial_basis` (`Rank2Bridge.lean:430`).
- Anti-vacuous complex-root `IsRealRooted p` factors `p.map (algebraMap ℚ ℝ)` inline into real linear factors over `ℝ` via `IsAlgClosed.splits` inside `isRealRooted_laguerre_rat` (`LaguerreDisproof.lean:65`) to prove the rational Laguerre inequality $`p(z) p''(z) \le (p'(z))^2`$.
- Exact geometric Minkowski-sum equivalence `minkowskiPolytope (cubeAugGraph G) (cubeAugWeight y) = P_G(y) + [0, 1]^n` (`CubeAug.lean:1426`).

### 4.3 Primary-Source Baseline Reproductions (`arXiv:2612.13314v1`)
- **Origin-adjoined Postnikov enumeration formula (Thawinrak `Lem. 2.5`, adapting Postnikov `Thm. 11.3`):** Proved from scratch on $`P_G(\mathbf{y}) = \sum y_i \Delta_{I_i}^0`$ with no custom axioms, relying solely on Lean's standard permitted axioms `[propext, Classical.choice, Quot.sound]` (`Postnikov.lean:1876`; no separate Lean declaration for Postnikov's trimmed formulation is compared).
- **Thawinrak `Remark 6.2` (p. 24):** $`\Delta_{[3]}^0`$ fails $`\mathbf{1} \in P`$ and has $`c_1 = -7/6 < 0`$ (`NonVacuitySpec` `NV3`).
- **Thawinrak `Corollary 1.3` (cube-augmented $`P_G(\mathbf{y}) + [0, 1]^n`$):** Unconditional magic positivity and exact $`S_k`$ decomposition proved for every bipartite graph $`G`$ and arbitrary $`\mathbf{y} \in \mathbb{N}^m`$ (`CubeAug.lean:1480`).

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `2 ≤ n` in `MainTheorem1Spec` cl. 5 ($`c_n = 0`$) | At $`n = 1`$, $`P_{K_{1,1}} = [0, 1]`$ has $`\operatorname{Ehr}(t) = 1 + t`$, so $`\operatorname{Mag}_1 = 1`$ has $`c_1 = 0`$, whereas $`n = 0`$ has $`c_0 = 1 \ne 0`$; moreover `cNm1Formula` sums over $`a \ge 2`$ requiring $`n \ge 2`$ |
| Drop `Odd k` in `MainTheorem1Spec` cl. 7 | For even $`k \ge 2`$, $`c_{n-1}(P_{C_n^{(k)}}) = 1 + \frac{1}{k}\binom{n-2}{k-1} > 0`$ for all $`n > k`$ |
| Drop `6 ≤ n` to `4 ≤ n` in `MainTheorem1Spec` cl. 9 | Formula $`c_{n-1}(P_{\mathrm{path3}_n}) = -(n - 5)/6`$ holds for all $`n \ge 4`$, giving $`c_3 = +1/6 > 0`$ ($`n = 4`$) and $`c_4 = 0`$ ($`n = 5`$); negativity begins strictly at $`n = 6`$ ($`c_5 = -1/6`$) |
| Drop `3 ≤ s` to `2 ≤ s` in `MainTheorem3Spec` (3d) | For $`s = 2`$, $`M(2, 2)^{+0} = M(3, 2) = U_{1,3} \oplus U_{1,2}`$ is disconnected, so $`B(M(3, 2)) = \Delta_2 \times \Delta_1`$ has dimension $`3 < 4 = n`$ (`ehrB.natDegree = 3 ≠ 4`) |
| Drop `MinkowskiPolytopeContainsOne G` in `MainTheorem2Spec` | Remark 6.2 simplex $`\Delta_{[3]}^0`$ ($`n = 3`$) fails magic positivity with $`c_1 = -7/6 < 0`$ |
| Drop `2 ≤ Y` in `MainTheorem1Spec` cl. 10 | At $`Y = 1`$, $`c_n = -(1 - 1)\frac{n(n-5)}{6} = 0`$ (the $`K_{1,1}`$ factor $`1 + t`$ preserves $`c_n = 0`$) |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Zero-based indexing (`Fin`):** All vertex, parallel-class, and polynomial indices are `0`-indexed via `Fin n` / `ℕ`.
2. **Empty neighborhoods & zero weights:** `BipartiteGraph` permits empty neighborhoods $`I_i = \emptyset`$ and `minkowskiPolytope G y` permits $`y_i = 0`$; `risingChoosePoly 0 0 = 1` and `risingChoosePoly 0 (a+1) = 0` handle zero weights seamlessly.
3. **Anti-vacuous real-rootedness & exact degree:** `IsRealRooted p := p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.im = 0` rules out the zero polynomial, and `MainTheorem3Spec` `(3b)–(3f)` asserts exact equality `ehr.natDegree = n` (not merely `≤ n`).
4. **Computable vs. noncomputable split:** `19` real/polynomial/multiset definitions in `PreorderFilter/Statement.lean` are `noncomputable def`, whereas `45` exported computable definitions (`27` Tier 1a real/`Finset`/spec defs under standard three axioms, `18` Tier 1b strictly choice-free discrete defs inside `[propext, Quot.sound]`) are audited `!isNoncomputable && !isUnsafe` in `scripts/check_axioms.lean`.
5. **Lean 4.36 `module` headers & linter note:** All `16` `.lean` files (`PreorderFilter.lean`, 13 modules in `PreorderFilter/`, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`) carry Lean 4.36 `module` headers. Building `PreorderFilter` emits one harmless unused-simp-argument linter hint (`fac` at `PreorderFilter/Rank2Bridge.lean:1869:15`) with `0` errors, `0` `sorry`, and `0` custom axioms.

---

## 5. Manuscript-to-Lean Deviations

Every mathematical theorem in `paper/Main.tex` is proved verbatim in Lean 4.36.0 (`PreorderFilter/Master.lean`) with **zero** unproven hypotheses, **zero** `sorry`s, and **no** custom axioms (relying solely on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]`). The following six representation, provenance, and archival conventions bridge prose and Lean syntax transparently:

1. **Origin-adjoined Postnikov formula vs. trimmed generalized permutohedra:** Postnikov (2009, `Thm. 11.3`) counts lattice points in *trimmed* generalized permutohedra built from standard simplices $`\Delta_I = \operatorname{conv}\{e_k : k \in I\}`$ without the origin, whereas `MainTheorem1Spec` `(1a)` proves the **origin-adjoined** enumeration formula (Thawinrak `Lemma 2.5`, for $`P_G(\mathbf{y}) = \sum y_i \Delta_{I_i}^0`$ with $`\Delta_I^0 = \operatorname{conv}(\{0\} \cup \{e_k : k \in I\})`$). Geometrically, adjoining a $`0`$-th coordinate embeds $`\Delta_I^0 \subset \mathbb{R}^n`$ as $`\Delta_{I \cup \{0\}} \subset \mathbb{R}^{n+1}`$; no separate Lean declaration for Postnikov's original trimmed formulation is compared.
2. **Ambient degree $`n = \lvert R \rvert`$ convention for `magicPoly n`:** Lean defines `magicPoly n (pgEhrhartPoly G y)` using the **ambient degree $`n = \lvert R \rvert`$** (number of right vertices, always $`\ge \deg \operatorname{Ehr}_G(\mathbf{y}; t)`$), which agrees with the intrinsic dimension $`\dim P_G(\mathbf{y})`$ whenever $`P_G(\mathbf{y})`$ is full-dimensional (in particular whenever $`\mathbf{1} \in P_G`$ and $`y_i \ge 1`$). On lower-dimensional degenerate inputs (e.g., $`m = 1, n = 2, I_0 = \{0\}, y_0 = 1`$, where $`P = [0, 1] \times \{0\}`$ has intrinsic $`\dim = 1`$ with intrinsic $`\operatorname{Mag}_1 = 1`$, $`[w^1]\operatorname{Mag}_1 = 0`$, whereas ambient $`\operatorname{Mag}_2 = 1 - w`$ has $`[w^1]\operatorname{Mag}_2 = -1 = H_1 - 2`$), the universal $`c_1`$ formula in `(1b)` refers strictly to the ambient degree-$`n`$ transform.
3. **Directed-acyclic (`path3_n`) & `NV2` non-minimality qualification:** In prose and `Statement.lean` (`acyclicBand3Graph`), the relation $`I_i = \{r : i \le r < \min(n, i + 3)\}`$ is described strictly as a *directed-acyclic (upper-triangular) reflexive relation* ($`r \in I_i \implies i \le r`$, formalized directly in `MainTheorem1Spec` clause 8), since the underlying undirected bipartite graph contains 4-cycles. Its exact formula $`c_{n-1}(P_{\mathrm{path3}_n}) = -(n - 5)/6`$ holds for all $`n \ge 4`$ (clause 8), while negativity and disproof of magic positivity hold for the **unit-weight bipartite $`P_G`$ formulation of `Conjecture 6.1`** for all $`n \ge 6`$ (clause 9); no formalized identification to a relaxed-transitivity variant of Thawinrak `Theorem 1` on $`Q_\tau(\mathbf{1}, \mathbf{v})`$ is claimed. Moreover, the 15-edge witness `path3_6` in `NV2` is **not** edge-minimal (deleting edge `(1, 2)` in 0-based indexing preserves reflexivity, upper-triangularity, $`\mathbf{1} \in P_G`$, and $`c_5 = -1/6`$ on a 14-edge graph); dimension-6 minimality is reserved strictly for Main Theorem 2's square, unit-weight $`c_{n-1}(P_G) < 0`$ result.
4. **Concrete finite-precision vs. pure-integer Laguerre reflection & bridge role:** In `Main.tex` Section 5, `(3d)` is an exact $`h^*`$-polynomial coefficient identity with an additive correction (which can alter root locations), while the concrete (`I(M(3, 561, 600))`, `K = 46, z = 481`) and effective infinite (`∀ a ≥ 10^{15}, I(M(3, a, a + 29))`, `K = 38, z = 290`) non-real-rootedness proofs `(3e)`–`(3f)` are established by separate self-contained Laguerre-inequality certificates using the `[B1]` unsigned triangle bound, discharged in `PreorderFilter/LaguerreDisproof.lean` and `PreorderFilter/InfiniteFamily.lean` by kernel `decide` over scaled `Int` fixed-point accumulators (`10^{20}` and `10^{18}`, respectively, `0` `native_decide`) formally linked to exact rational `recScaledPoly` derivatives via `int_ediv_rat_bounds` and `laguerre_viol_of_int_bounds`. General codimension 1 of $`B(M)`$ applies to **connected** loopless rank-2 matroids ($`s \ge 3`$; disconnected $`s = 2`$ has codimension 2, as in $`B(M(3, 2)) = \Delta_2 \times \Delta_1`$).
5. **Source-based provenance, Problem 6.4 $`Q_\tau`$ scope & preserved open boundaries:** `formalization.yaml` records source-based provenance: Postnikov (2009 `Thm. 11.3`) is adapted in its origin-adjoined form in `(1a)`, Thawinrak (`Corollary 1.3`) cube-augmentation positivity is reproduced/adapted in `(4d)`, classical `(3a)` Ehrhart–Stanley binomial-basis $`h^*`$ identity and `(4b)` Jacobi polynomial real-rootedness (via Möbius transform from classical Jacobi zeros) are explicitly credited as classical, and Houshan Fu's (`arXiv:2609.37439v2`) base-polytope work is separated from our separate Laguerre certificates at exhibited class size $`c = 3`$. On `Problem 6.4`, `(4d)` proves the building-block identities for $`T_k, S_k`$ and the cube-augmented $`P_G(\mathbf{y}) + [0, 1]^n`$ formula, without formalizing a statement connecting the scaled magic coefficients of general preorder-filter polytopes $`Q_\tau(\mathbf{1}, \mathbf{v})`$ to the cycle-colored counts (distinct from the separate open bijection onto $`\tau`$-parking words $`\mathcal{W}_\tau`$). Documented literature searches covered arXiv, MathSciNet, and Google Scholar through Dec 2026; where exhaustive historical priority has not been determined, novelty is unknown. Preliminary exploratory scripts used for heuristic parameter discovery prior to exact verification are not shipped as proof evidence; and all open boundaries ($`n \in \{4, 5\}`$ interior coefficients / $`m > n`$, uniform dilations $`y_i \ge 2`$, unconditional $`c \in \{1, 2\}`$ real-rootedness and minimal $`n < 1164`$ counterexample to `Conjecture 6.3`, and the $`Q_\tau`$ link / direct bijection onto $`\tau`$-parking words $`\mathcal{W}_\tau`$) remain open and unproved.
6. **Palomar-branch docstring/prose updates & archival `v1.0.0` `Main.pdf`:** On the `palomar` branch, `paper/Main.tex`, `PreorderFilter/Statement.lean` (docstring/comment clarifications only; `0` declaration/type/proof diff vs. `main@fc364bc`, updated 64-hex SHA-256 listed above alongside archival `v1.0.0` SHA-256), and `PreorderFilter/Master.lean` (docstring-only edits) carry these provenance and scope clarifications while archival `v1.0.0` `paper/Main.pdf` (matching Zenodo `doi:10.5281/zenodo.25173029`) and `main@fc364bc` remain unmodified.

---

## 6. Complete 13-Module & Barrel SHA-256 Manifest

| # | File | Lines | Bytes | Src Thms | SHA-256 (first 16 hex; full for `Statement.lean` above) |
| :-: | :--- | --: | --: | --: | :--- |
| — | `PreorderFilter.lean` *(thin barrel)* | 27 | 1,106 | 0 | `98633d0e131dc5ff` |
| 0 | `PreorderFilter/Statement.lean` *(palomar docstring-aligned; `main` archival `576L`/`bfb33d72...`)* | 615 | 37,886 | 0 | `58d6121ad648fbeb1b835ba7715361499970f30e1e5bf7c0d1a1cd37262c19ed` *(LF: `446f4f5c57cf8a028a18bcdf9a6940380eceefcd6513bb032ac91c3b026ebe80`)* |
| 1 | `PreorderFilter/TreeFlow.lean` | 805 | 40,408 | 26 | `4de26e78ad5d9231` |
| 2 | `PreorderFilter/Postnikov.lean` | 1,922 | 104,082 | 29 | `fe57a42e28ece20b` |
| 3 | `PreorderFilter/MagicDisproof.lean` | 1,842 | 99,904 | 50 | `2fd335ea31ec9851` |
| 4 | `PreorderFilter/MagicShadows.lean` | 588 | 32,704 | 21 | `fb33c245e0502f3d` |
| 5 | `PreorderFilter/MagicSharp.lean` | 1,732 | 94,329 | 60 | `121003cc5ef84d9b` |
| 6 | `PreorderFilter/Rank2Bridge.lean` | 2,409 | 128,585 | 46 | `dac08aa8712bc96e` |
| 7 | `PreorderFilter/LaguerreDisproof.lean` | 1,740 | 94,077 | 39 | `d5aa81e2539c8fc7` |
| 8 | `PreorderFilter/InfiniteFamily.lean` | 1,104 | 65,476 | 18 | `77963ae2daaf1997` |
| 9 | `PreorderFilter/Boundaries.lean` | 1,089 | 57,173 | 27 | `6544c9ac3e6fa97b` |
| 10 | `PreorderFilter/Problem64.lean` | 1,226 | 71,182 | 20 | `edaf9e9475caee75` |
| 11 | `PreorderFilter/CubeAug.lean` | 1,574 | 87,497 | 26 | `f94aaa1aae6d8f0e` |
| 12 | `PreorderFilter/Master.lean` *(palomar docstring-aligned; `main` archival `114L`/`7072f4dd...`)* | 125 | 7,779 | 7 | `90b0960189efe21e` *(LF: `4c49e0e64faa7ee4`)* |
| **Total** | **13 declaration modules + thin barrel** | **16,798** | **922,188** | **369** | *(391 non-internal kernel theorems / 618 non-internal / 2,718 total decls; `main@fc364bc` archival `16,748L`)* |

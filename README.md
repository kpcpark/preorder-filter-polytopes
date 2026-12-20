# Disproving Magic Positivity and Polymatroid Real-Rootedness Conjectures on Preorder-Filter Polytopes

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (576 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(576%20lines)-blueviolet)](PreorderFilter/Statement.lean)
[![Verify CI](https://github.com/kpcpark/preorder-filter-polytopes/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/preorder-filter-polytopes/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173028.svg)](https://doi.org/10.5281/zenodo.25173028)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`16,721` lines across `13` strictly acyclic Lean 4.36 `module`-header declaration modules plus `27`-line zero-declaration thin root barrel `PreorderFilter.lean` = `16,748` total lines in independent namespace `PreorderFilter`; `369` source theorems / `391` non-internal kernel theorems / `2,718` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `PreorderFilter.Statement`, Tier 1a/1b computability audit on `45` definitions [`18` strictly choice-free inside `[propext, Quot.sound]`, `27` under standard three axioms], Tier 2 audit on `70` principal theorems across all `12` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 extended source guard across all `15` non-exempt `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`PreorderFilter/Statement.lean`](PreorderFilter/Statement.lean) (`576` lines, `33,843` bytes, `8` Mathlib-only public imports; mapped 1:1 to `arXiv:2612.13314v1` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **100% pure Python 3.10+ standard-library Zero-Float** exact verification suite (`verify/verify_preorder_filter.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Disproving Magic Positivity and Polymatroid Real-Rootedness Conjectures on Preorder-Filter Polytopes: Sharp Dimensional Thresholds, Rank-2 Independence–Base Bridges, and Cycle-Colored Permutations**
> Yoon-Jong Lee (2026) — Addressing Section 6 (`Conjecture 6.1`, `Conjecture 6.3`, and the building-block $`T_k, S_k`$ and cube-augmented $`P_G(\mathbf{y}) + [0, 1]^n`$ cycle-colored permutation identities for `Problem 6.4`) of Warut Thawinrak (*Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond*, [`arXiv:2612.13314v1`](https://arxiv.org/abs/2612.13314), Dec 2026), with explicit prior-art attribution separating Postnikov (2009 `Thm. 11.3`), Houshan Fu ([`arXiv:2609.37439v2`](https://arxiv.org/abs/2609.37439), matroid base polytopes), and Avila–Ferroni–Morales ([`arXiv:2603.19194v2`](https://arxiv.org/abs/2603.19194)).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25173028`](https://doi.org/10.5281/zenodo.25173028)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25173029`](https://doi.org/10.5281/zenodo.25173029)
- **Repository:** [`kpcpark/preorder-filter-polytopes`](https://github.com/kpcpark/preorder-filter-polytopes)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) *(archival `v1.0.0` PDF matching Zenodo `doi:10.5281/zenodo.25173029`)* · [`paper/Main.tex`](paper/Main.tex) *(on this `palomar` branch, `paper/Main.tex` carries provenance and scope prose clarifications without rebuilding the archival `v1.0.0` PDF)*
- **Proof-free specification & audit map:** [`PreorderFilter/Statement.lean`](PreorderFilter/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully match the real convex-hull generalized permutohedra $`P_G(\mathbf{y})`$, Edmonds integral polymatroids $`P_f`$, rank-2 matroid independence/base polytopes $`I(M), B(M)`$, magic positivity, and real-rootedness in `arXiv:2612.13314v1`. Inspect the single proof-free file **[`PreorderFilter/Statement.lean`](PreorderFilter/Statement.lean)** (on this `palomar` branch: `615` lines, `37,886` bytes CRLF / `37,271` bytes LF, docstring-only clarifications with `0` declaration/code diff from archival `v1.0.0` `main@fc364bc` [`576` lines, `33,843` bytes, SHA-256 `bfb33d72d3cf65e7bc3eb6a219113d2c72222cdaa69399fbb68a7db53ff4c582`]; current `palomar` SHA-256 `58d6121ad648fbeb1b835ba7715361499970f30e1e5bf7c0d1a1cd37262c19ed` [CRLF] / `446f4f5c57cf8a028a18bcdf9a6940380eceefcd6513bb032ac91c3b026ebe80` [LF]) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and Manuscript-to-Lean deviations):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `PreorderFilter/Statement.lean` carries a Lean 4.36 `module` header, declares `8` explicit `public import Mathlib.*` lines (`L3–L10`; `10` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `PreorderFilter.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`3` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `74` non-internal / `83` total kernel declarations.
2. **Genuine real convex-hull & Edmonds definitions:** `minkowskiPolytope G y` is defined directly via Mathlib's `convexHull ℝ` over standard basis vectors (`stdBasisVec`), `IsEhrhartPoly` counts genuine integer lattice points `Set.ncard (latticePoints (dilatedSet t P))`, `IntegralPolymatroid.Valid` checks Edmonds' normalized/monotone/submodular axioms, `IsRealRooted p` is anti-vacuous (`p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.im = 0`), and `MainTheorem3Spec` enforces exact degree `ehr.natDegree = n`.
3. **Fail-closed kernel, computability, metadata & extended Tier 3 source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `preorderFilterMaster` (`PreorderFilter/Master.lean`) + all `5` sub-specification theorems and the `: Prop` specs in `PreorderFilter/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `PreorderFilter.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`27` defs) & Tier 1b (`18` defs):** `45` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `18` discrete definitions (`weightUnitLast`, `cubeAugGraph`, `cubeAugWeight`, `rank2AddFree`, `rank2IncrClass`, `twoClassMap`, `threeClassMap`, shadow-certificate and `Int` fixed-point reflection helpers) are strictly free of `Classical.choice` (`[propext, Quot.sound]`), while `27` real/`Finset`/specification definitions use standard `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`70` theorems):** principal theorems spanning all `12` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard:** verifies Lean 4.36 `module` headers, line/byte caps, zero `unsafe`/`implemented_by`/`extern`/`csimp` and zero extended forbidden tokens (`partial`/`initialize`/`run_cmd`/`IO.`/`Lean.Elab`/`opaque`/`macro`/`syntax`) across all `15` non-exempt `.lean` files, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean` (zero `IO.`), and required sequential `lake env leanchecker -v` `.olean` replay across all `13` declaration modules.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Main Theorem 1 (Origin-Adjoined Postnikov Enumeration Formula & Infinite Disproofs of `Conjecture 6.1`)** | **(1a)** Self-contained proof (no custom axioms; relying solely on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]`) of `minkowskiPolytope G y = polymatroidPolytope (pgPolymatroid G y)` and the **origin-adjoined** form of Postnikov's lattice-point enumeration formula (Thawinrak `Lemma 2.5`, for $`P_G(\mathbf{y}) = \sum y_i \Delta_{I_i}^0`$, adapting Postnikov 2009 `Thm. 11.3` from trimmed generalized permutohedra; no separate trimmed declaration is compared) via cut-sum $`w`$-regular spanning trees and `Finset.exists_min_image` cycle swap; **(1b)** Exact `Eq. (1)` magic inversion and universal **ambient degree-$`n`$ (`n = |R|`)** boundary laws ($`c_0 = 1`$ and $`c_1 = \sum y_i H_{\lvert I_i \rvert} - n`$ for all $`G, \mathbf{y}`$ in `magicPoly n`, coinciding with intrinsic $`\dim P_G(\mathbf{y})`$ when full-dimensional; $`c_1 \ge 0`$ whenever $`\mathbf{1} \in P_G`$ and $`y_i \ge 1`$ for all $`i`$; and for $`n \ge 2`$, square $`m = n`$, unit weights $`\mathbf{y} = \mathbf{1}`$, and $`\mathbf{1} \in P_G`$: $`c_n = 0`$ and $`c_{n-1} = \mathrm{cNm1Formula}(G)`$); **(1c)** Exact circulant formula $`c_{n-1}(P_{C_n^{(k)}}) = 1 + \frac{(-1)^k}{k}\binom{n-2}{k-1}`$ ($`2 \le k < n`$), giving exact boundary zero at $`n = k + 2`$ and disproof for all odd $`k \ge 3, n \ge k + 3`$; **(1d)** Exact directed-acyclic (upper-triangular) reflexive 3-band formula $`c_{n-1}(P_{\mathrm{path3}_n}) = -(n - 5)/6`$ ($`n \ge 4`$), disproving magic positivity for the unit-weight bipartite $`P_G`$ formulation of `Conjecture 6.1` for all $`n \ge 6`$ (15-edge witness `path3_6`); **(1e)** Non-unit weighted product $`C_n^{(3)} \sqcup K_{1,1}`$ ($`n \ge 6, Y \ge 2`$) with $`c_n = -(Y - 1)\frac{n(n - 5)}{6} < 0`$ | `mainTheorem1Spec` (`Master.lean` / `TreeFlow.lean` / `Postnikov.lean` / `MagicDisproof.lean`) |
| **Main Theorem 2 (Dimensional Threshold for `Conjecture 6.1`)** | Complete positive proof of `Conjecture 6.1` for all $`n \in \{1, 2, 3\}`$ (arbitrary $`m`$, arbitrary $`y_i \ge 1`$, $`\mathbf{1} \in P_G`$, collapsing 51 minimal Hall bases to `15` $`S_3`$-orbits with nonnegative shifted polynomials); complete proof of $`c_{n-1}(P_G) \ge 0`$ for all $`n \in \{2, 3, 4, 5\}`$ (square $`m = n`$, unit weights $`\mathbf{y} = \mathbf{1}`$, $`\mathbf{1} \in P_G`$, exhausting all `396` vertex-shadow tuples / `259` Hall-valid, min `0`); and 6D witness $`c_5(P_{C_6^{(3)}}) = -1`$, pinning $`n = 6`$ as the exact minimal dimension for a negative penultimate magic coefficient $`c_{n-1}(P_G) < 0`$ among square, unit-weight instances with $`\mathbf{1} \in P_G`$ (full magic positivity in $`n \in \{4, 5\}`$ remains open) | `mainTheorem2Spec` (`Master.lean` / `MagicShadows.lean` / `MagicSharp.lean`) |
| **Main Theorem 3 (Rank-2 Coefficient Identities & Laguerre Disproofs of `Conjecture 6.3`)** | **(3a)–(3b)** Classical Ehrhart–Stanley binomial-basis $`h^*`$ identity, Edmonds validity, exact `ehr.natDegree = n`, and closed-form $`h^*(I(M))`$ for all loopless rank-2 matroids ($`s \ge 2`$); **(3c)–(3d)** Exact $`h^*`$-polynomial coefficient identities with additive corrections linking full-dimensional $`I(M)`$ to connected codimension-1 base polytopes: free-element identity ($`s \ge 2`$: $`h^*(I(M)) = h^*(B(M \cup \{e_0\})) + t`$) and connected parallel-class increment identity ($`3 \le s`$, exact deg $`n`$: $`h^*(I(M)) = h^*(B(M^{+\ell_0})) + \sum_{j=0}^{c} \binom{c+1}{j+1}\binom{n-c-1}{j} t^{j+1}`$), motivated by Houshan Fu's (`arXiv:2609.37439v2`) base-polytope work; **(3e)–(3f)** Separate self-contained Laguerre-inequality certificates establishing non-real-rootedness of $`I(M(3, 561, 600)) \subset \mathbb{R}^{1164}`$ (`K = 46, z = 481`) and unconditionally for all $`a \ge 10^{15}`$ via $`I(M(3, a, a + 29)) \subset \mathbb{R}^{2a+32}`$ (`K = 38, z = 290`) via unsigned triangle-inequality reflection, exhibiting class size $`c = 3`$ ($`c \in \{1, 2\}`$ open) | `mainTheorem3Spec` (`Master.lean` / `Rank2Bridge.lean` / `LaguerreDisproof.lean` / `InfiniteFamily.lean`) |
| **Main Theorem 4 ($`c \le 2`$ Formulas, 6D Separation & `Problem 6.4` Building-Block / Cube-Augmentation Identities)** | **(4a)–(4b)** Exact $`c = 0, 1, 2`$ $`J`$-polynomial formulas and a self-contained Rodrigues + Rolle + Möbius proof of classical Jacobi polynomial real-rootedness `IsRealRooted (jacobiHypergeom a b)` (which follows via fractional linear change of variable from classical Jacobi zeros); **(4c)** Explicit 6D separation inside $`\mathbf{1} \in P_G`$: $`C_6^{(3)}`$ fails magic positivity ($`c_5 = -1`$) yet $`h^*(P_{C_6^{(3)}}, t) = 1 + 659t + 9567t^2 + 20651t^3 + 8506t^4 + 456t^5`$ is real-rooted (5 strict sign changes + IVT); **(4d)** Exact cycle-colored permutation identities for the Problem 6.4 building blocks $`(k+1)! T_k(w)`$ and $`k! S_k(w; v)`$, geometric Minkowski-sum equivalence $`P_{G \sqcup I_n}(\mathbf{y}, \mathbf{1}) = P_G(\mathbf{y}) + [0, 1]^n`$, exact $`n!`$-integrality of $`n! \operatorname{Mag}_n(P_G(\mathbf{y}) + [0, 1]^n, w)`$, and reproduction of Thawinrak `Corollary 1.3` unconditional cube-augmentation magic positivity *(no formalized Lean statement links $`Q_\tau(\mathbf{1}, \mathbf{v})`$ to these cycle-colored counts)* | `mainTheorem4Spec` (`Master.lean` / `Boundaries.lean` / `Problem64.lean` / `CubeAug.lean`) |
| **Non-Vacuity (`NV1`–`NV5`)** | Concrete kernel witnesses: `NV1` ($`C_6^{(3)}`$ lattice count `666`), `NV2` (15-edge directed-acyclic reflexive witness `path3_6`; not edge-minimal), `NV3` ($`n = 3`$ positive + Remark 6.2 $`c_1 = -7/6`$), `NV4` ($`M(3, 561, 600)`$ class sizes & $`0 \in P`$), `NV5` ($`J_{2,3}`$ & $`h^*(P_{C_6^{(3)}})`$ real-rooted with $`h^*_1 = 659`$) | `nonVacuitySpec` (`Master.lean` / `Boundaries.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5 (`Manuscript-to-Lean Deviations`):

- **Source-based provenance, origin-adjoined Postnikov relation & literature search scope:** This repository is classified as **source-based** in `formalization.yaml`: `(1a)` proves the **origin-adjoined** form of Postnikov's lattice-point enumeration formula (Thawinrak `Lemma 2.5`, for $`P_G(\mathbf{y}) = \sum y_i \Delta_{I_i}^0`$ with $`\Delta_I^0 = \operatorname{conv}(\{0\} \cup \{e_k : k \in I\})`$, adapting Postnikov 2009 `Thm. 11.3` from trimmed generalized permutohedra built from $`\Delta_I`$ without the origin; adjoining a $`0`$-th coordinate embeds $`\Delta_I^0`$ as $`\Delta_{I \cup \{0\}} \subset \mathbb{R}^{n+1}`$, and no separate Lean declaration for the trimmed formulation is compared), `(4d)` reproduces/adapts Thawinrak (`arXiv:2612.13314v1`, `Corollary 1.3`) cube-augmentation magic positivity, and `(3a)`/`(4b)` include self-contained proofs of the classical Ehrhart–Stanley binomial-basis $`h^*`$ identity (Ehrhart 1962; Stanley 1980) and classical Jacobi polynomial real-rootedness (via fractional linear Möbius change of variable from classical Jacobi zeros, Szegő 1939), alongside explicitly separated background references to Brändén (2006 `Thm. 4.2`), Edmonds (1970) / Welsh (1976), Avila–Ferroni–Morales (`arXiv:2603.19194v2`), and Houshan Fu (`arXiv:2609.37439v2`, matroid base polytopes $`B(M)`$ at $`c = 4`$ via non-effective Bessel asymptotics). The companion manuscript (`doi:10.5281/zenodo.25173029`) first presents the universal ambient degree-$`n`$ $`c_{n-1}`$ formula and infinite disproofs of `Conjecture 6.1` for unit-weight and weighted $`P_G`$, the $`n \le 3 / n \le 5 /`$ restricted $`n = 6`$ threshold, the rank-2 independence–base coefficient identities `(3c)`–`(3d)` (whose additive corrections can alter root locations) together with the separate effective Laguerre certificates `(3e)`–`(3f)` for full-dimensional 0/1 $`I(M)`$ at exhibited class size $`c = 3`$, the 6D magic-vs-real-rooted separation, and the `Problem 6.4` cycle-colored permutation integrality identities for the building blocks $`T_k, S_k`$ and cube-augmented polytopes $`P_G(\mathbf{y}) + [0, 1]^n`$. Literature searches covered arXiv, MathSciNet, and Google Scholar through December 2026 across generalized permutohedra, magic positivity, and rank-2 matroid $`h^*`$-polynomials; where exhaustive historical priority has not been established, novelty is unknown.
- **Axiom transparency, ambient degree $`n`$, `path3_n` / `NV2` scope, codimension-1 connectedness & Laguerre reflection:** All Lean proofs use **no custom axioms** while relying on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]` (for example, the draconian duality proof uses classical decidability on finite sets). Throughout Lean and the manuscript, `magicPoly n` uses the **ambient degree $`n = \lvert R \rvert`$** (number of right vertices, coinciding with intrinsic $`\dim P_G(\mathbf{y})`$ whenever $`P_G(\mathbf{y})`$ is full-dimensional, e.g., when $`\mathbf{1} \in P_G, y_i \ge 1`$, while differing on lower-dimensional degenerate inputs such as a unit segment in $`\mathbb{R}^2`$). `acyclicBand3Graph` (`path3_n`) is qualified strictly as a directed-acyclic (upper-triangular) reflexive counterexample to the **unit-weight bipartite $`P_G`$ formulation of `Conjecture 6.1`** ($`r \in I_i \implies i \le r`$; exact formula for $`n \ge 4`$, disproof for $`n \ge 6`$; the 15-edge witness `path3_6` in `NV2` is not edge-minimal since deleting edge `(1, 2)` leaves a 14-edge witness with $`c_5 = -1/6`$, and no formalized identification to a relaxed-transitivity variant of Thawinrak `Theorem 1` on $`Q_\tau(\mathbf{1}, \mathbf{v})`$ is claimed). For loopless rank-2 matroid base polytopes $`B(M)`$, codimension 1 ($`\dim B(M) = n - 1`$) holds when $`M`$ is connected ($`s \ge 3`$ parallel classes; disconnected $`s = 2`$ has codimension 2, e.g., $`B(M(3, 2)) = \Delta_2 \times \Delta_1 \subset \mathbb{R}^5`$). Laguerre violations in Modules 7–8 are discharged by kernel `decide` over scaled `Int` fixed-point accumulators formally proved sound against exact rational derivatives.
- **Archival `v1.0.0` PDF, `palomar` docstring alignment & compiler linter note:** On this `palomar` branch, `paper/Main.tex`, `PreorderFilter/Statement.lean` (docstring/comment edits only; `0` Lean declaration/type/proof diff), and `PreorderFilter/Master.lean` (docstring-only edits) reflect the provenance and scope clarifications above while archival `v1.0.0` `paper/Main.pdf` (matching Zenodo `doi:10.5281/zenodo.25173029`) and `main@fc364bc` remain unmodified. Building `PreorderFilter` emits one harmless Lean 4.36 unused-simp-argument hint (`fac` at `PreorderFilter/Rank2Bridge.lean:1869:15`), with `0` errors, `0` `sorry`, and `0` custom axioms.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_preorder_filter.py`](verify/verify_preorder_filter.py) (`verify/test_verify.py`, `7` pytest tests, `< 1s`) uses **100% Python 3.10+ standard library only** under **strict Zero-Float exact arithmetic** (`fractions.Fraction` and arbitrary-precision integers, `0` float literals, `0` true-division `/` operators, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), exploratory rational and symbolic algebra scripts were used solely for heuristic candidate-parameter search prior to exact verification. Every check in `verify/verify_preorder_filter.py` is 100% pure-stdlib Zero-Float exact arithmetic, and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following four questions remain **open** and are not claimed:

1. **Full magic positivity in dimensions $`n \in \{4, 5\}`$:** Nonnegativity of interior coefficients $`c_2, c_3`$ and arbitrary $`m > n, \mathbf{y} \ge 1`$ (`MainTheorem2Spec` proves $`n \le 3`$ completely and $`c_{n-1}(P_G) \ge 0`$ for all $`n \le 5, m = n, \mathbf{y} = \mathbf{1}`$).
2. **Uniform dilations $`y_1, \dots, y_m \ge 2`$:** Whether uniform dilations (e.g., $`2 P_G`$) restore magic positivity for every bipartite graph $`G`$ with $`\mathbf{1} \in P_G`$.
3. **Unconditional $`c \in \{1, 2\}`$ real-rootedness & minimal counterexample dimension for `Conjecture 6.3`:** Proving real-rootedness of $`h^*(I(M(c, a, b)), t)`$ for $`c \in \{1, 2\}`$ across all $`1 \le a \le b`$, and determining the minimal dimension $`n < 1164`$ of a general integral polymatroid counterexample to `Conjecture 6.3`.
4. **`Problem 6.4` $`Q_\tau`$ connection & direct bijection onto $`\tau`$-parking words $`\mathcal{W}_\tau`$:** Connecting the scaled magic coefficients of general preorder-filter polytopes $`Q_\tau(\mathbf{1}, \mathbf{v})`$ to the cycle-colored permutation counts is not formalized in Lean (`MainTheorem4Spec` `(4d)` establishes the building-block identities for $`T_k, S_k`$ and the cube-augmented $`P_G(\mathbf{y}) + [0, 1]^n`$ formula), and separately, translating the cycle-colored permutation model onto a direct "lucky"-type statistic on $`\tau`$-parking words $`\mathcal{W}_\tau`$ remains open.

---

## 5. Repository Layout

```text
preorder-filter-polytopes/
├── PreorderFilter.lean                 # Thin 0-declaration root barrel (27L, module header)
├── PreorderFilter/
│   ├── Statement.lean                  # Proof-free Mathlib-only spec (576L, 0 user thms)
│   ├── TreeFlow.lean                   # Module 1: Bipartite spanning trees, cut-sum flows & potentials (805L)
│   ├── Postnikov.lean                  # Module 2: Real convexHull R = polymatroid & Postnikov Thm 11.3 (1,922L)
│   ├── MagicDisproof.lean              # Module 3: Magic laws, c_{n-1} formula & Conj. 6.1 disproofs (1,842L)
│   ├── MagicShadows.lean               # Module 4: n = 4, 5 shadow certificates across 396 tuples (588L)
│   ├── MagicSharp.lean                 # Module 5: n <= 3 15-orbit positivity & Main Thm 2 assembly (1,732L)
│   ├── Rank2Bridge.lean                # Module 6: Rank-2 Edmonds validity & independence-base bridges (2,409L)
│   ├── LaguerreDisproof.lean           # Module 7: Laguerre inequality, [B1] bound & I(M(3,561,600)) (1,740L)
│   ├── InfiniteFamily.lean             # Module 8: Effective all a >= 10^15 disproof & Main Thm 3 (1,104L)
│   ├── Boundaries.lean                 # Module 9: c <= 2 J-formulas, Rodrigues, 6D sep & NV1-NV5 (1,089L)
│   ├── Problem64.lean                  # Module 10: Cycle-colored permutation identities for T_k, S_k (1,226L)
│   ├── CubeAug.lean                    # Module 11: Positive Draconian cube-augmentation & Main Thm 4 (1,574L)
│   └── Master.lean                     # Module 12: All 5 specs & preorderFilterMaster (114L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 extended audit (module header)
│   └── specification_checks.lean       # Machine-checked SpecSanity checks, zero IO. (module header)
├── verify/
│   ├── verify_preorder_filter.py       # Pure-stdlib Zero-Float exact verifier (max_abs_error = 0)
│   ├── test_verify.py                  # 7 pytest verification checks (< 1s)
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof manuscript
│   └── Main.pdf                        # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml        # Serial build, module/Tier-3/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, SHA-256 & Deviations
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of `PreorderFilter/Statement.lean` against the rendered PDF of `arXiv:2612.13314v1`, prior-art attribution separating classical and recent literature (in particular Houshan Fu's `arXiv:2609.37439v2` base-polytope work and Avila–Ferroni–Morales' `arXiv:2603.19194v2`), and explicit preservation of Lean-vs-prose and open-problem boundaries. All formal theorem statements in `PreorderFilter/Statement.lean` (and `Challenge.lean`) are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, compiler overrides, or meta/IO escape hatches (relying solely on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815

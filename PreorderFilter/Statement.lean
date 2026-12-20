module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Preorder-Filter Polytopes, Magic Positivity, and Real-Rootedness of Integral Polymatroids
## Module 0: Proof-Free Formal Specification (`PreorderFilter/Statement.lean`)

This proof-free specification module isolates every mathematical definition, concrete
construction, and headline theorem statement for our source-based formalization
addressing `Conjecture 6.1`, `Conjecture 6.3`, and the building-block (`T_k`, `S_k`)
and cube-augmented (`P_G(y) + [0, 1]^n`) cycle-colored permutation identities for
`Problem 6.4` from:

- **Primary Source:** Warut Thawinrak,
  *"Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond"*,
  `arXiv:2612.13314v1` (`[math.CO]`, 8 Dec 2026; rendered PDF 27 pp.,
  `sha256[:16] = 991999d0d8b4bf86`).

It uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(`theorem` / `lemma` / `example` / `by` count = `0`), verified via
`scripts/check_axioms.lean` (Tier 0 standalone `.olean` isolation). Every top-level `: Prop` specification
is proved verbatim in `PreorderFilter/Master.lean` with no custom axioms, relying solely
on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]`.

### Source-Based Provenance & Classical Attribution Split

- **Prior & Classical Literature (explicitly credited and separated):**
  - Ehrhart (1962) and Stanley (1980): Ehrhart polynomials and the classical binomial-basis
    $h^*$-polynomial identity included in `MainTheorem3Spec` `(3a)` for self-containedness.
  - Classical Jacobi polynomial real-rootedness (Szegő, *Orthogonal Polynomials*): real-rootedness
    of $J_{a,b}(t)$ in `MainTheorem4Spec` `(4b)` follows by a fractional linear Möbius change of
    variable from the real zeros of classical Jacobi polynomials and is given a self-contained
    Rodrigues–Rolle–Möbius proof here.
  - Postnikov (2009, Thm. 11.3, `doi:10.1093/imrn/rnn153`): Postnikov's original Theorem 11.3
    counts lattice points in *trimmed* generalized permutohedra built from standard simplices
    $\Delta_I = \operatorname{conv}\{e_k : k \in I\}$ without the origin. `MainTheorem1Spec` `(1a)`
    proves the **origin-adjoined** enumeration formula (Thawinrak `Lemma 2.5`, for
    $P_G(\mathbf{y}) = \sum y_i \Delta_{I_i}^0$ with $\Delta_I^0 = \operatorname{conv}(\{0\} \cup \{e_k : k \in I\})$)
    from scratch with no custom axioms (relying solely on Lean's permitted standard axioms
    `[propext, Classical.choice, Quot.sound]`, including classical decidability on finite sets)
    via `Finset.exists_min_image` cut-sum $w$-regular spanning trees. Geometrically, adjoining
    a $0$-th coordinate lifts $\Delta_I^0 \subset \mathbb{R}^n$ to $\Delta_{I \cup \{0\}} \subset \mathbb{R}^{n+1}$;
    no separate Lean declaration for Postnikov's original trimmed formulation is compared.
  - Brändén (2006, Thm. 4.2) & Ferroni–Higashitani (2024): magic positivity and its
    implication of real-rootedness of $h^*$-polynomials.
  - Edmonds (1970) & Welsh (1976): integral polymatroids and matroid polytopes.
  - **Houshan Fu (`arXiv:2609.37439v2`, Nov 2026):** disproved Ferroni's conjecture for
    **matroid base polytopes** $B(M(4, 561, 600))$ and $B(M(4, a, a + 29))$ via
    non-effective Bessel asymptotics (exclusively base polytopes $B(M) \subset \{\sum x_i = r\}$).
    Fu's base-polytope work motivates our `Conjecture 6.3` investigation: in `MainTheorem3Spec`,
    `(3c)`–`(3d)` establish exact $h^*$-polynomial coefficient identities with explicit additive
    corrections linking full-dimensional $0/1$ $I(M)$ to connected codimension-1 base polytopes
    $B(M \cup \{e_0\})$ ($s \ge 2$) and $B(M^{+\ell_0})$ ($s \ge 3$)—since an additive polynomial
    can shift root locations, these identities do not transfer non-real-rootedness directly—while
    separate self-contained Laguerre-inequality certificates (`(3e)`–`(3f)`, using no custom axioms;
    permitted standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) prove
    non-real-rootedness directly for $I(M(3, 561, 600))$ and for all $a \ge 10^{15}$ via
    $I(M(3, a, a + 29))$, exhibiting class size $c = 3$ with $c \in \{1, 2\}$ open.
  - Avila–Ferroni–Morales (`arXiv:2603.19194v2`, Apr 2026): magic positivity for
    Pitman–Stanley polytopes and sufficiently large parameter regimes.
  - Warut Thawinrak (`arXiv:2612.13314v1`, Dec 2026): magic positivity of preorder-filter
    polytopes $Q_\tau(\mathbf{1}, \mathbf{v})$ (`Theorem 1`), cube-augmentation magic positivity
    (`Corollary 1.3`, reproduced/adapted in `MainTheorem4Spec` `(4d)`), explicit polynomials
    `T_k` / `S_k` (`Eq. (22)/(32)/(44)/(47)`), and Section 6 open problems
    (`Conjecture 6.1`, `Remark 6.2`, `Conjecture 6.3`, `Problem 6.4`).

### Rendered Source Conventions (`arXiv:2612.13314v1`)

- **`Eq. (1)/(7)/(8)` (`eq:magic-expansion`, `eq:magic-Ehrhart`) & Ambient Degree Convention:**
  For any integer $d \ge \deg p$,
  $\operatorname{Mag}_d(p, w) = (1 - w)^d p(w / (1 - w)) = \sum_{k=0}^d p_k w^k (1 - w)^{d - k}$
  satisfies $p(t) = \sum_{i=0}^d c_i t^i (1 + t)^{d - i}$; $p$ is *magic positive* in degree $d$
  iff $c_i \ge 0$ for all $0 \le i \le d$. Throughout `MainTheorem1Spec`–`MainTheorem4Spec`,
  `magicPoly n (pgEhrhartPoly G y)` uses the **ambient degree $n = |R|$** (number of right vertices,
  always $\ge \deg \operatorname{Ehr}_G(\mathbf{y}; t)$ by `(1a)`), which coincides with the
  intrinsic polytope dimension $\dim P_G(\mathbf{y})$ whenever $P_G(\mathbf{y})$ is full-dimensional
  (in particular whenever $\mathbf{1} \in P_G$ and $y_i \ge 1$).
- **`Eq. (9)–(10)` & `Def. 2.3` / `Lem. 2.5` (`eq:P_G`, `lem:postnikov`):**
  For a bipartite graph $G = (L \sqcup R, E)$ with $|L| = m$, $|R| = n$,
  $I_i = N_G(\ell_i) \subseteq [n]$, $\Delta_I^0 = \operatorname{conv}(\{0\} \cup \{e_k : k \in I\}) \subset \mathbb{R}^n$,
  and $P_G(\mathbf{y}) = \sum_{i=1}^m y_i \Delta_{I_i}^0 \subset \mathbb{R}^n$.
- **`Conjecture 6.1` (`conj:general-PG`, p. 24):**
  Claimed that whenever $\mathbf{1} \in P_G$, $P_G(\mathbf{y})$ is magic positive for all
  integers $y_1, \dots, y_m \ge 1$. Disproved for the bipartite $P_G$ formulations in
  `MainTheorem1Spec` (including the directed-acyclic reflexive unit-weight $P_G$ family `path3_n`),
  with the dimensional threshold ($n \le 3$ full positivity, $n \le 5$ $c_{n-1} \ge 0$ for square
  unit-weight instances with $\mathbf{1} \in P_G$, and minimal $n = 6$ for $c_{n-1}(P_G) < 0$ in
  that class) established in `MainTheorem2Spec`.
- **`Conjecture 6.3` (`conj:general-polymatroid-real-roots`, p. 24):**
  Claimed that every integral polymatroid $P \subset \mathbb{R}^n$ has a real-rooted
  $h^*$-polynomial. Disproved at exhibited class size $c = 3$ concretely (`I(M(3, 561, 600))`)
  and on an unconditional effective infinite family (`∀ a ≥ 10^15, I(M(3, a, a + 29))`) via
  separate Laguerre certificates in `MainTheorem3Spec`.
- **`Problem 6.4` (`prob:comb-magic`, p. 25):**
  `MainTheorem4Spec` `(4d)` establishes exact cycle-colored permutation integrality identities
  for the building-block polynomials $(k + 1)! T_k(w)$ and $k! S_k(w; v)$ together with the
  polytope-level formula for cube-augmented polytopes $n! \operatorname{Mag}_n(P_G(\mathbf{y}) + [0, 1]^n, w)$
  (and reproduces Thawinrak `Corollary 1.3` magic positivity); it does **not** include a formalized
  statement linking the scaled magic coefficients of general preorder-filter polytopes
  $Q_\tau(\mathbf{1}, \mathbf{v})$ to those cycle-colored counts.

### Explicitly Preserved Open Boundaries & Unformalized Scope (Never Overclaimed)

1. Full magic positivity of $P_G(\mathbf{y})$ in dimensions $n \in \{4, 5\}$ for interior
   coefficients $c_2, c_3$ and arbitrary $m > n, \mathbf{y} \ge 1$ (`MainTheorem2Spec`
   proves $n \le 3$ completely and $c_{n-1}(P_G) \ge 0$ for all $n \le 5, m = n, \mathbf{y} = \mathbf{1}, \mathbf{1} \in P_G$).
2. Whether uniform dilations $y_1, \dots, y_m \ge 2$ on all coordinates (e.g. $2 P_G$)
   restore magic positivity for arbitrary $G$ with $\mathbf{1} \in P_G$.
3. Unconditional real-rootedness of $h^*(I(M(c, a, b)), t)$ for $c \in \{1, 2\}$ across
   all $1 \le a \le b$, and the minimal dimension $n < 1164$ of a general integral
   polymatroid counterexample to Conjecture 6.3.
4. Problem 6.4 scope: connecting the scaled magic coefficients of general preorder-filter
   polytopes $Q_\tau(\mathbf{1}, \mathbf{v})$ to the cycle-colored permutation counts is not
   formalized here, and separately, direct bijective translation onto a "lucky"-type statistic
   on $\tau$-parking words $\mathcal{W}_\tau$ remains open.
-/

namespace PreorderFilter

@[expose] public section

open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Bipartite Graphs, Genuine Real Minkowski Polytopes (`convexHull ℝ`), & Draconian Sequences -/

/-- A bipartite graph $G = (L \sqcup R, E)$ with $m$ left vertices and $n$ right vertices,
represented by right-neighborhoods $I_i = N_G(\ell_i) \subseteq \operatorname{Fin} n$
(Thawinrak `Eq. (9)–(10)`). Empty neighborhoods $I_i = \emptyset$ are permitted. -/
structure BipartiteGraph (m n : ℕ) where
  neighbors : Fin m → Finset (Fin n)

/-- Standard basis vector $e_k \in \mathbb{R}^n$. -/
def stdBasisVec {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  Pi.single k (1 : ℝ)

/-- Coordinate simplex $\Delta_I^0 = \operatorname{conv}(\{0\} \cup \{e_k : k \in I\}) \subset \mathbb{R}^n$
(Thawinrak `Eq. (2)`). -/
noncomputable def coordSimplex {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (insert (0 : Fin n → ℝ) ((I : Set (Fin n)).image stdBasisVec))

/-- Genuine real Minkowski sum $P_G(\mathbf{y}) = \sum_{i=1}^m y_i \Delta_{I_i}^0 \subset \mathbb{R}^n$
(Thawinrak `Eq. (10)`). -/
noncomputable def minkowskiPolytope {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    ∃ v : Fin m → Fin n → ℝ,
      (∀ i : Fin m, v i ∈ coordSimplex (G.neighbors i)) ∧
      x = ∑ i : Fin m, (y i : ℝ) • v i}

/-- Nonnegative integer dilation $t \cdot P = \{t p : p \in P\} \subset \mathbb{R}^n$. -/
def dilatedSet {n : ℕ} (t : ℕ) (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ p ∈ P, x = (t : ℝ) • p}

/-- Integer lattice points $P \cap \mathbb{Z}^n$ of a subset $P \subset \mathbb{R}^n$. -/
def latticePoints {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ | (fun j => (x j : ℝ)) ∈ P}

/-- Lattice-point cardinality $|t \cdot P \cap \mathbb{Z}^n|$ via `Set.ncard`. -/
noncomputable def latticePointCount {n : ℕ} (P : Set (Fin n → ℝ)) (t : ℕ) : ℕ :=
  Set.ncard (latticePoints (dilatedSet t P))

/-- Lattice points of $P_G(\mathbf{y})$ inside $\mathbb{Z}^n$. -/
noncomputable def minkowskiLatticePoints {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    Set (Fin n → ℤ) :=
  latticePoints (minkowskiPolytope G y)

/-- Containment hypothesis $\mathbf{1} \in P_G = P_G(\mathbf{1})$ of Conjecture 6.1,
stated directly on the genuine real convex-hull polytope. -/
def MinkowskiPolytopeContainsOne {m n : ℕ} (G : BipartiteGraph m n) : Prop :=
  (fun _ : Fin n => (1 : ℝ)) ∈ minkowskiPolytope G (fun _ => 1)

/-- $G$-draconian sequence predicate (Thawinrak `Def. 2.3`, Postnikov `Thm. 11.3`):
$\sum_{i \in S} a_i \le |\bigcup_{i \in S} I_i|$ for every $S \subseteq L$. -/
abbrev IsDraconian {m n : ℕ} (G : BipartiteGraph m n) (a : Fin m → ℕ) : Prop :=
  ∀ S : Finset (Fin m), ∑ i ∈ S, a i ≤ (S.biUnion G.neighbors).card

/-- Computable finite set $D(G)$ of all $G$-draconian sequences. -/
def draconianFinset {m n : ℕ} (G : BipartiteGraph m n) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
    (fun a => ∀ S : Finset (Fin m), ∑ i ∈ S, a i ≤ (S.biUnion G.neighbors).card)

/-- Rising binomial polynomial $\binom{y t + a - 1}{a} = \frac{1}{a!}\prod_{r=0}^{a-1}(y t + r) \in \mathbb{Q}[t]$.
Handles $a = 0$ (value $1$) and $y = 0, a \ge 1$ (value $0$) uniformly. -/
noncomputable def risingChoosePoly (y a : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial a : ℚ)⁻¹) *
    ∏ r ∈ Finset.range a, (Polynomial.C (y : ℚ) * Polynomial.X + Polynomial.C (r : ℚ))

/-- Postnikov candidate Ehrhart polynomial
$\sum_{\mathbf{a} \in D(G)} \prod_{i=1}^m \binom{y_i t + a_i - 1}{a_i} \in \mathbb{Q}[t]$
(Thawinrak `Lemma 2.5`). -/
noncomputable def pgEhrhartPoly {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    Polynomial ℚ :=
  ∑ a ∈ draconianFinset G, ∏ i : Fin m, risingChoosePoly (y i) (a i)

/-! ### 2. Ehrhart Polynomials, Magic Polynomials, $h^*$-Polynomials, and Real-Rootedness -/

/-- Exact Ehrhart polynomial specification on a genuine real polytope $P \subset \mathbb{R}^n$:
for every $t \in \mathbb{N}$, $t \cdot P \cap \mathbb{Z}^n$ is finite and has cardinality $p(t)$. -/
def IsEhrhartPoly {n : ℕ} (P : Set (Fin n → ℝ)) (p : Polynomial ℚ) : Prop :=
  ∀ t : ℕ, (latticePoints (dilatedSet t P)).Finite ∧
    (latticePointCount P t : ℚ) = p.eval (t : ℚ)

/-- Degree-$d$ magic polynomial $\operatorname{Mag}_d(p, w) = (1 - w)^d p(w / (1 - w))$
(Thawinrak `Eq. (1)/(7)/(8)`). -/
noncomputable def magicPoly (d : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (p.coeff k) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k)

/-- Magic positivity in dimension $d$: every coefficient $c_0, \dots, c_d$ of
$\operatorname{Mag}_d(p, w)$ is nonnegative. -/
def IsMagicPositive (d : ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ i ∈ Finset.range (d + 1), 0 ≤ (magicPoly d p).coeff i

/-- Ehrhart $h^*$-polynomial of a degree-$\le d$ Ehrhart polynomial $p \in \mathbb{Q}[t]$:
$h^*_j = \sum_{i=0}^j (-1)^{j - i} \binom{d + 1}{j - i} p(i)$ for $0 \le j \le d$. -/
noncomputable def hStarPoly (d : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C
      (∑ i ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) * p.eval (i : ℚ)) *
    Polynomial.X ^ j

/-- Anti-vacuous real-rootedness of a rational polynomial: $p \ne 0$ and every complex root
$z \in \mathbb{C}$ of $p$ lies on the real line ($\operatorname{Im}(z) = 0$). -/
def IsRealRooted (p : Polynomial ℚ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0

/-- $k$-th harmonic number $H_k = \sum_{r=1}^k \frac{1}{r} \in \mathbb{Q}$. -/
def harmonicRat (k : ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, ((r + 1 : ℕ) : ℚ)⁻¹

/-- Universal topological Euler-characteristic formula for $c_{n-1}(P_G)$ when $n \ge 2$,
$m = n$, $\mathbf{y} = \mathbf{1}$, and $\mathbf{1} \in P_G$. -/
noncomputable def cNm1Formula {n : ℕ} (G : BipartiteGraph n n) : ℚ :=
  (-1 : ℚ) ^ n *
    ∑ i : Fin n,
      ∑ a ∈ Finset.Icc 2 (G.neighbors i).card,
        ((a * (a - 1) : ℕ) : ℚ)⁻¹ *
          ∑ S ∈ ((Finset.univ.erase i).powerset.filter fun S =>
            IsDraconian G (fun j => if j = i then a else if j ∈ S then 1 else 0)),
            (-1 : ℚ) ^ S.card

/-! ### 3. Concrete Graph Families for Conjecture 6.1 & Remark 6.2 -/

/-- $k$-circulant bipartite graph $C_n^{(k)}$ on $n \times n$:
left vertex $i$ connects to $\{i, i + 1, \dots, i + k - 1\} \pmod n$. -/
def circulantGraph (n k : ℕ) : BipartiteGraph n n where
  neighbors i := Finset.univ.filter fun r : Fin n => (r.val + n - i.val) % n < k

/-- Directed-acyclic (upper-triangular) reflexive 3-band graph $\mathrm{path3}_n$ on $n \times n$:
left vertex $i$ connects to $\{r \in \operatorname{Fin} n : i \le r < i + 3\}$. -/
def acyclicBand3Graph (n : ℕ) : BipartiteGraph n n where
  neighbors i := Finset.univ.filter fun r : Fin n => i.val ≤ r.val ∧ r.val < i.val + 3

/-- Disjoint union $C_n^{(3)} \sqcup K_{1,1}$ on $(n + 1) \times (n + 1)$, yielding
$P_{C_n^{(3)} \sqcup K_{1,1}}(1, \dots, 1, Y) = P_{C_n^{(3)}} \times [0, Y]$. -/
def circulantDisjointEdge (n : ℕ) : BipartiteGraph (n + 1) (n + 1) where
  neighbors :=
    Fin.lastCases {Fin.last n} fun i : Fin n =>
      ((circulantGraph n 3).neighbors i).image Fin.castSucc

/-- Weight vector $(1, \dots, 1, Y) \in \mathbb{N}^{n + 1}$ with $Y$ on the disjoint edge. -/
def weightUnitLast (n Y : ℕ) : Fin (n + 1) → ℕ :=
  Fin.lastCases Y fun _ => 1

/-- Single full-neighborhood left vertex ($m = 1, I_0 = \operatorname{Fin} n$),
whose polytope is the coordinate simplex $\Delta_{[n]}^0$ of Remark 6.2. -/
def singleFullGraph (n : ℕ) : BipartiteGraph 1 n where
  neighbors _ := Finset.univ

/-- Cube-augmented bipartite graph $G \sqcup I_n$ representing $P_G(\mathbf{y}) + [0, 1]^n$
(Thawinrak `Corollary 1.3` and `Problem 6.4`). -/
def cubeAugGraph {m n : ℕ} (G : BipartiteGraph m n) : BipartiteGraph (m + n) n where
  neighbors := Fin.addCases G.neighbors fun j : Fin n => {j}

/-- Weight vector $(\mathbf{y}, \mathbf{1}) \in \mathbb{N}^{m + n}$ for $P_G(\mathbf{y}) + [0, 1]^n$. -/
def cubeAugWeight {m n : ℕ} (y : Fin m → ℕ) : Fin (m + n) → ℕ :=
  Fin.addCases y fun _ => 1

/-! ### 4. Edmonds Integral Polymatroids & Rank-2 Matroids (`Conjecture 6.3`) -/

/-- An Edmonds integral polymatroid rank function $\operatorname{rk} : 2^{[n]} \to \mathbb{N}$
on ground set $\operatorname{Fin} n$ (Edmonds 1970; Welsh 1976). -/
structure IntegralPolymatroid (n : ℕ) where
  rk : Finset (Fin n) → ℕ

/-- Edmonds integral polymatroid axioms: normalized ($\operatorname{rk}(\emptyset) = 0$),
monotone, and submodular. -/
def IntegralPolymatroid.Valid {n : ℕ} (P : IntegralPolymatroid n) : Prop :=
  P.rk ∅ = 0 ∧
  (∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → P.rk S ≤ P.rk T) ∧
  (∀ S T : Finset (Fin n), P.rk (S ∪ T) + P.rk (S ∩ T) ≤ P.rk S + P.rk T)

/-- Real polymatroid polytope $P_f = \{x \in \mathbb{R}_{\ge 0}^n : \sum_{i \in S} x_i \le f(S)\;\forall S \subseteq [n]\}$
(Edmonds 1970; Thawinrak Conjecture 6.3). -/
def polymatroidPolytope {n : ℕ} (P : IntegralPolymatroid n) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin n, 0 ≤ x i) ∧
    ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ (P.rk S : ℝ)}

/-- Polymatroid rank function induced by $P_G(\mathbf{y})$:
$f_{G, \mathbf{y}}(S) = \sum_{i : I_i \cap S \ne \emptyset} y_i$. -/
def pgRankFn {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ i : Fin m, if (G.neighbors i ∩ S).Nonempty then y i else 0

/-- Integral polymatroid structure induced by $P_G(\mathbf{y})$. -/
def pgPolymatroid {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) : IntegralPolymatroid n :=
  ⟨pgRankFn G y⟩

/-- Rank function of a loopless rank-2 matroid determined by parallel-class assignment
`cls : Fin n → Fin s`: $\operatorname{rk}(S) = \min(2, |\operatorname{cls}(S)|)$. -/
def rank2RankFn {n s : ℕ} (cls : Fin n → Fin s) (S : Finset (Fin n)) : ℕ :=
  min 2 (S.image cls).card

/-- Integral polymatroid structure induced by a loopless rank-2 matroid. -/
def rank2Polymatroid {n s : ℕ} (cls : Fin n → Fin s) : IntegralPolymatroid n :=
  ⟨rank2RankFn cls⟩

/-- Size of parallel class $\ell \in \operatorname{Fin} s$ in a rank-2 matroid. -/
def rank2ClassSize {n s : ℕ} (cls : Fin n → Fin s) (ℓ : Fin s) : ℕ :=
  (Finset.univ.filter fun i : Fin n => cls i = ℓ).card

/-- Real independence polytope $I(M) \subset \mathbb{R}^n$ of a loopless rank-2 matroid. -/
def rank2IndepPolytope {n s : ℕ} (cls : Fin n → Fin s) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin n, 0 ≤ x i) ∧
    ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ (rank2RankFn cls S : ℝ)}

/-- Real matroid base polytope $B(M) = \{x \in I(M) : \sum_{i=1}^n x_i = 2\} \subset \mathbb{R}^n$. -/
def rank2BasePolytope {n s : ℕ} (cls : Fin n → Fin s) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ∈ rank2IndepPolytope cls ∧ ∑ i : Fin n, x i = 2}

/-- Closed-form $r$-th coefficient of $h^*(I(M), t)$ for a loopless rank-2 matroid:
$\binom{n+1}{2r} - \sum_{\ell} \sum_{i=0}^{r-1} \binom{c_\ell + 1}{2r - i} \binom{n - c_\ell}{i}$. -/
noncomputable def rank2IndepHStarCoeff {n s : ℕ} (cls : Fin n → Fin s) (r : ℕ) : ℚ :=
  (Nat.choose (n + 1) (2 * r) : ℚ) -
    ∑ ℓ : Fin s,
      ∑ i ∈ Finset.range r,
        (Nat.choose (rank2ClassSize cls ℓ + 1) (2 * r - i) : ℚ) *
          (Nat.choose (n - rank2ClassSize cls ℓ) i : ℚ)

/-- Exact closed-form $h^*$-polynomial of $I(M)$ for a loopless rank-2 matroid. -/
noncomputable def rank2IndepHStarPoly {n s : ℕ} (cls : Fin n → Fin s) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (n + 1), Polynomial.C (rank2IndepHStarCoeff cls r) * Polynomial.X ^ r

/-- Free-element extension $M \cup \{e_0\}$ adding a new singleton parallel class. -/
def rank2AddFree {n s : ℕ} (cls : Fin n → Fin s) : Fin (n + 1) → Fin (s + 1) :=
  Fin.lastCases (Fin.last s) fun i => (cls i).castSucc

/-- Parallel-class increment $M^{+\ell_0}$ adding one element to parallel class $\ell_0$. -/
def rank2IncrClass {n s : ℕ} (cls : Fin n → Fin s) (ℓ₀ : Fin s) : Fin (n + 1) → Fin s :=
  Fin.lastCases ℓ₀ cls

/-- Canonical 2-parallel-class rank-2 matroid $M(a, b)$ on $\operatorname{Fin}(a + b)$. -/
def twoClassMap (a b : ℕ) (i : Fin (a + b)) : Fin 2 :=
  if i.val < a then 0 else 1

/-- Canonical 3-parallel-class rank-2 matroid $M(c, a, b)$ on $\operatorname{Fin}(c + a + b)$. -/
def threeClassMap (c a b : ℕ) (i : Fin (c + a + b)) : Fin 3 :=
  if i.val < c then 0 else if i.val < c + a then 1 else 2

/-- Jacobi / hypergeometric polynomial $J_{a, b}(t) = \sum_{j=0}^a \binom{a}{j}\binom{b}{j} t^j$. -/
noncomputable def jacobiHypergeom (a b : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (a + 1),
    Polynomial.C ((Nat.choose a j * Nat.choose b j : ℕ) : ℚ) * Polynomial.X ^ j

/-! ### 5. Problem 6.4 Polynomials (`Eq. (22)/(32)/(44)/(47)`) & Cycle-Colored Permutations -/

/-- Auxiliary polynomial $\varphi_a(w) = \frac{1}{a!}\prod_{r=1}^{a-1}(r w - (r - 1))$
(Thawinrak `Eq. (22)`). -/
noncomputable def phiPoly (a : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial a : ℚ)⁻¹) *
    ∏ r ∈ Finset.Ico 1 a, (Polynomial.C (r : ℚ) * Polynomial.X - Polynomial.C ((r - 1 : ℕ) : ℚ))

/-- Magic building-block polynomial $T_k(w) = \sum_{d=1}^k \binom{k - 1}{d - 1} \varphi_{d + 1}(w)$
(Thawinrak `Eq. (32)`, `Lemma 5.1`). -/
noncomputable def thawinrakT (k : ℕ) : Polynomial ℚ :=
  ∑ d ∈ Finset.Icc 1 k,
    Polynomial.C (Nat.choose (k - 1) (d - 1) : ℚ) * phiPoly (d + 1)

/-- Auxiliary polynomial $\psi_b(w; v) = \frac{1}{b!}\prod_{r=0}^{b-1}(v w - r(1 - w))$
(Thawinrak `Eq. (44)`). -/
noncomputable def psiPoly (v b : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial b : ℚ)⁻¹) *
    ∏ r ∈ Finset.range b,
      (Polynomial.C (v : ℚ) * Polynomial.X - Polynomial.C (r : ℚ) * (1 - Polynomial.X))

/-- Weighted magic building-block polynomial
$S_k(w; v) = \sum_{b=1}^k \binom{k - 1}{b - 1} \psi_b(w; v)$ for $k \ge 1$, $S_0(w; v) = 1$
(Thawinrak `Eq. (47)`, `Lemma 5.2`). -/
noncomputable def thawinrakS (v k : ℕ) : Polynomial ℚ :=
  if k = 0 then 1
  else
    ∑ b ∈ Finset.Icc 1 k,
      Polynomial.C (Nat.choose (k - 1) (b - 1) : ℚ) * psiPoly v b

/-- Full cycle-length multiset of a permutation $\pi \in S_n$, including 1-cycles (fixed points). -/
noncomputable def allCycleLengths {n : ℕ} (π : Equiv.Perm (Fin n)) : Multiset ℕ :=
  π.cycleType + Multiset.replicate (n - π.cycleType.sum) 1

/-- Cycle-colored permutation polynomial for $(k + 1)! T_k(w)$:
$k w \sum_{\pi \in S_{k - 1}} \prod_{c \in \operatorname{cyc}(\pi)} \sum_{j=0}^c w^j$. -/
noncomputable def cyclePolyT (k : ℕ) : Polynomial ℚ :=
  Polynomial.C (k : ℚ) * Polynomial.X *
    ∑ π : Equiv.Perm (Fin (k - 1)),
      ((allCycleLengths π).map fun c => ∑ j ∈ Finset.range (c + 1), Polynomial.X ^ j).prod

/-- Cycle-colored permutation polynomial for $k! S_k(w; v)$:
$\sum_{\pi \in S_k} \prod_{c \in \operatorname{cyc}(\pi)} v \sum_{j=1}^c w^j$. -/
noncomputable def cyclePolyS (v k : ℕ) : Polynomial ℚ :=
  ∑ π : Equiv.Perm (Fin k),
    ((allCycleLengths π).map fun c =>
      Polynomial.C (v : ℚ) * ∑ j ∈ Finset.Icc 1 c, Polynomial.X ^ j).prod

/-! ### 6. Headline Theorem Specifications (Proved Verbatim in `PreorderFilter/Master.lean`) -/

/-- **Main Theorem 1:** Self-contained proof (no custom axioms; relying solely on Lean's
permitted standard axioms `[propext, Classical.choice, Quot.sound]`) of the origin-adjoined
Postnikov lattice-point enumeration formula (Thawinrak `Lemma 2.5`), universal ambient
degree-`n` magic boundary laws (`n = |R|`) and `n ≥ 2` `c_{n-1}` Euler-characteristic formula,
and universal infinite disproofs of the bipartite `P_G` formulations of Thawinrak
`Conjecture 6.1` (`C_n^(k)`, unit-weight directed-acyclic `path3_n`, and non-unit weighted
`C_n^(3) ⊔ K_{1,1}`). -/
def MainTheorem1Spec : Prop :=
  -- (1a) Real convex-hull polytope = Edmonds polymatroid + origin-adjoined Postnikov formula (Thawinrak Lem. 2.5)
  (∀ (m n : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ),
    (pgPolymatroid G y).Valid ∧
    minkowskiPolytope G y = polymatroidPolytope (pgPolymatroid G y) ∧
    IsEhrhartPoly (minkowskiPolytope G y) (pgEhrhartPoly G y) ∧
    (pgEhrhartPoly G y).natDegree ≤ n) ∧
  -- (1b) Exact magic expansion inversion (Thawinrak Eq. (1)) & universal boundary laws
  (∀ (d : ℕ) (p : Polynomial ℚ), p.natDegree ≤ d →
    p = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C ((magicPoly d p).coeff i) * Polynomial.X ^ i * (1 + Polynomial.X) ^ (d - i)) ∧
  (∀ (m n : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ),
    (magicPoly n (pgEhrhartPoly G y)).coeff 0 = 1 ∧
    (magicPoly n (pgEhrhartPoly G y)).coeff 1 =
      (∑ i : Fin m, (y i : ℚ) * harmonicRat (G.neighbors i).card) - (n : ℚ)) ∧
  (∀ (m n : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ),
    MinkowskiPolytopeContainsOne G → (∀ i, 1 ≤ y i) →
    0 ≤ (magicPoly n (pgEhrhartPoly G y)).coeff 1) ∧
  (∀ (n : ℕ) (G : BipartiteGraph n n), 2 ≤ n → MinkowskiPolytopeContainsOne G →
    (magicPoly n (pgEhrhartPoly G (fun _ => 1))).coeff n = 0 ∧
    (magicPoly n (pgEhrhartPoly G (fun _ => 1))).coeff (n - 1) = cNm1Formula G) ∧
  -- (1c) Circulant exact formula and infinite odd-k disproof of Conjecture 6.1
  (∀ n k : ℕ, 2 ≤ k → k < n →
    MinkowskiPolytopeContainsOne (circulantGraph n k) ∧
    (magicPoly n (pgEhrhartPoly (circulantGraph n k) (fun _ => 1))).coeff (n - 1) =
      1 + ((-1 : ℚ) ^ k / (k : ℚ)) * (Nat.choose (n - 2) (k - 1) : ℚ)) ∧
  (∀ k : ℕ, 3 ≤ k → Odd k →
    (magicPoly (k + 2) (pgEhrhartPoly (circulantGraph (k + 2) k) (fun _ => 1))).coeff (k + 1) = 0 ∧
    ∀ n : ℕ, k + 3 ≤ n →
      ¬ IsMagicPositive n (pgEhrhartPoly (circulantGraph n k) (fun _ => 1))) ∧
  -- (1d) Directed-acyclic (upper-triangular) reflexive 3-band exact formula and infinite disproof
  (∀ n : ℕ, 4 ≤ n →
    MinkowskiPolytopeContainsOne (acyclicBand3Graph n) ∧
    (∀ i r : Fin n, r ∈ (acyclicBand3Graph n).neighbors i → i.val ≤ r.val) ∧
    (magicPoly n (pgEhrhartPoly (acyclicBand3Graph n) (fun _ => 1))).coeff (n - 1) =
      -(((n : ℚ) - 5) / 6)) ∧
  (∀ n : ℕ, 6 ≤ n →
    ¬ IsMagicPositive n (pgEhrhartPoly (acyclicBand3Graph n) (fun _ => 1))) ∧
  -- (1e) Non-unit weight product family C_n^(3) ⊔ K_{1,1}
  (∀ n Y : ℕ, 6 ≤ n → 2 ≤ Y →
    MinkowskiPolytopeContainsOne (circulantDisjointEdge n) ∧
    (∀ i, 1 ≤ weightUnitLast n Y i) ∧
    (magicPoly (n + 1) (pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y))).coeff n =
      -(((Y : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 5) / 6)) ∧
    ¬ IsMagicPositive (n + 1) (pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y)))

/-- **Main Theorem 2:** Dimensional threshold for Conjecture 6.1:
complete positive proof for all $n \in \{1, 2, 3\}$ (arbitrary $m$, arbitrary $\mathbf{y} \ge 1$,
$\mathbf{1} \in P_G$), and complete nonnegativity of $c_{n-1}(P_G)$ for all $n \in \{2, 3, 4, 5\}$
(square $m = n$, unit weights $\mathbf{y} = \mathbf{1}$, $\mathbf{1} \in P_G$), pinning $n = 6$
as the exact minimal dimension specifically for $c_{n-1}(P_G) < 0$ among square, unit-weight
instances with $\mathbf{1} \in P_G$ (full magic positivity in $n \in \{4, 5\}$ remains open). -/
def MainTheorem2Spec : Prop :=
  (∀ (m n : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ),
    1 ≤ n → n ≤ 3 → MinkowskiPolytopeContainsOne G → (∀ i, 1 ≤ y i) →
    IsMagicPositive n (pgEhrhartPoly G y)) ∧
  (∀ (n : ℕ) (G : BipartiteGraph n n),
    2 ≤ n → n ≤ 5 → MinkowskiPolytopeContainsOne G →
    0 ≤ (magicPoly n (pgEhrhartPoly G (fun _ => 1))).coeff (n - 1)) ∧
  (MinkowskiPolytopeContainsOne (circulantGraph 6 3) ∧
    (magicPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))).coeff 5 = -1)

/-- **Main Theorem 3:** Classical Ehrhart–Stanley `h*` binomial-basis identity `(3a)`, closed-form
`h*(I(M))` `(3b)`, exact `h*`-polynomial coefficient identities with explicit additive corrections
linking full-dimensional `I(M)` to connected codimension-1 base polytopes `(3c)`–`(3d)` (motivated
by Houshan Fu `arXiv:2609.37439v2`), and separate Laguerre-inequality certificates disproving
Thawinrak `Conjecture 6.3` concretely via $I(M(3, 561, 600)) \subset \mathbb{R}^{1164}$ and
unconditionally for all $a \ge 10^{15}$ via $I(M(3, a, a + 29))$ at exhibited class size $c = 3$
($c \in \{1, 2\}$ open). -/
def MainTheorem3Spec : Prop :=
  -- (3a) Classical Ehrhart-Stanley h*-polynomial binomial-basis characterization
  (∀ (d : ℕ) (p : Polynomial ℚ), p.natDegree ≤ d →
    ∀ t : ℕ, p.eval (t : ℚ) =
      ∑ j ∈ Finset.range (d + 1),
        (hStarPoly d p).coeff j * (Nat.choose (t + d - j) d : ℚ)) ∧
  -- (3b) Genuine Edmonds polymatroid and closed-form h*(I(M)) for all loopless rank-2 matroids
  (∀ (n s : ℕ) (cls : Fin n → Fin s), 2 ≤ s → Function.Surjective cls →
    (rank2Polymatroid cls).Valid ∧
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid cls)) ehr ∧
      ehr.natDegree = n ∧
      hStarPoly n ehr = rank2IndepHStarPoly cls) ∧
  -- (3c) Universal free-element bridge h*(I(M)) = h*(B(M ∪ {e_0})) + t (exact dim n)
  (∀ (n s : ℕ) (cls : Fin n → Fin s), 2 ≤ s → Function.Surjective cls →
    ∃ (ehrI ehrB : Polynomial ℚ),
      IsEhrhartPoly (rank2IndepPolytope cls) ehrI ∧ ehrI.natDegree = n ∧
      IsEhrhartPoly (rank2BasePolytope (rank2AddFree cls)) ehrB ∧ ehrB.natDegree = n ∧
      hStarPoly n ehrI = hStarPoly n ehrB + Polynomial.X) ∧
  -- (3d) Universal connected parallel-class increment bridge (3 ≤ s, exact dim n)
  (∀ (n s : ℕ) (cls : Fin n → Fin s) (ℓ₀ : Fin s),
    3 ≤ s → Function.Surjective cls →
    ∃ (ehrI ehrB : Polynomial ℚ),
      IsEhrhartPoly (rank2IndepPolytope cls) ehrI ∧ ehrI.natDegree = n ∧
      IsEhrhartPoly (rank2BasePolytope (rank2IncrClass cls ℓ₀)) ehrB ∧ ehrB.natDegree = n ∧
      hStarPoly n ehrI = hStarPoly n ehrB +
        ∑ j ∈ Finset.range (rank2ClassSize cls ℓ₀ + 1),
          Polynomial.C
            ((Nat.choose (rank2ClassSize cls ℓ₀ + 1) (j + 1) *
              Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) j : ℕ) : ℚ) *
          Polynomial.X ^ (j + 1)) ∧
  -- (3e) Concrete 0/1 disproof of Conjecture 6.3: I(M(3, 561, 600)) ⊂ ℝ^{1164}
  ((rank2Polymatroid (threeClassMap 3 561 600)).Valid ∧
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid (threeClassMap 3 561 600))) ehr ∧
      ehr.natDegree = 3 + 561 + 600 ∧
      ¬ IsRealRooted (hStarPoly (3 + 561 + 600) ehr)) ∧
  -- (3f) Effective infinite family disproof of Conjecture 6.3: ∀ a ≥ 10^15, I(M(3, a, a + 29))
  (∀ a : ℕ, 10 ^ 15 ≤ a →
    (rank2Polymatroid (threeClassMap 3 a (a + 29))).Valid ∧
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid (threeClassMap 3 a (a + 29)))) ehr ∧
      ehr.natDegree = 3 + a + (a + 29) ∧
      ¬ IsRealRooted (hStarPoly (3 + a + (a + 29)) ehr))

/-- **Main Theorem 4:** Exact $c \in \{0, 1, 2\}$ rank-2 independence $J$-polynomial formulas,
self-contained Rodrigues + Rolle + Möbius proof of classical Jacobi real-rootedness ($c = 0$),
explicit 6D magic-vs-real-rooted separation inside $\mathbf{1} \in P_G$, exact cycle-colored
permutation identities for the Problem 6.4 building blocks $T_k$, $S_k$ and cube-augmented
polytopes $P_G(\mathbf{y}) + [0, 1]^n$ (without formalizing a $Q_\tau(\mathbf{1}, \mathbf{v})$
link), and reproduction of Thawinrak `Corollary 1.3` unconditional cube-augmentation magic positivity. -/
def MainTheorem4Spec : Prop :=
  -- (4a) Exact c = 0, 1, 2 J-polynomial formulas
  (∀ a b : ℕ, 1 ≤ a → a ≤ b →
    rank2IndepHStarPoly (twoClassMap a b) = jacobiHypergeom a b ∧
    rank2IndepHStarPoly (threeClassMap 1 a b) = jacobiHypergeom (a + 1) (b + 1) - Polynomial.X ∧
    rank2IndepHStarPoly (threeClassMap 2 a b) =
      jacobiHypergeom (a + 2) (b + 2) - Polynomial.X * jacobiHypergeom (a + 1) (b + 1) -
        Polynomial.C 3 * Polynomial.X - Polynomial.C ((a + b : ℕ) : ℚ) * Polynomial.X ^ 2) ∧
  -- (4b) Classical c = 0 Jacobi real-rootedness via Rodrigues + Rolle + Möbius pullback
  (∀ a b : ℕ, 1 ≤ a → a ≤ b → IsRealRooted (jacobiHypergeom a b)) ∧
  -- (4c) Explicit 6D separation inside 1 ∈ P_G: C_6^(3) fails magic positivity yet h* IS real-rooted
  (MinkowskiPolytopeContainsOne (circulantGraph 6 3) ∧
    ¬ IsMagicPositive 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)) ∧
    IsRealRooted (hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)))) ∧
  -- (4d) Problem 6.4 building-block (T_k, S_k) & cube-augmented P_G(y) + [0, 1]^n cycle-colored integrality + Cor. 1.3 positivity
  (∀ k : ℕ, 1 ≤ k →
    Polynomial.C ((Nat.factorial (k + 1) : ℕ) : ℚ) * thawinrakT k = cyclePolyT k) ∧
  (∀ v k : ℕ,
    Polynomial.C ((Nat.factorial k : ℕ) : ℚ) * thawinrakS v k = cyclePolyS v k) ∧
  (∀ (m n : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ),
    minkowskiPolytope (cubeAugGraph G) (cubeAugWeight y) =
      {x : Fin n → ℝ | ∃ p ∈ minkowskiPolytope G y, ∃ u : Fin n → ℝ,
        (∀ j : Fin n, 0 ≤ u j ∧ u j ≤ 1) ∧ x = p + u} ∧
    magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) =
      ∑ k ∈ draconianFinset G, ∏ i : Fin m, thawinrakS (y i) (k i) ∧
    Polynomial.C ((Nat.factorial n : ℕ) : ℚ) *
        magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) =
      ∑ k ∈ draconianFinset G,
        Polynomial.C (((Nat.factorial n / ∏ i : Fin m, Nat.factorial (k i)) : ℕ) : ℚ) *
          ∏ i : Fin m, cyclePolyS (y i) (k i) ∧
    IsMagicPositive n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)))

/-- **Non-Vacuity (`NV1`–`NV5`):** Concrete kernel witnesses verifying non-vacuity of all
polytope, polymatroid, magic-positivity, and real-rootedness predicates. -/
def NonVacuitySpec : Prop :=
  -- NV1: C_6^(3) lattice points and concrete Ehrhart value |P_{C_6^(3)} ∩ ℤ^6| = 666
  (MinkowskiPolytopeContainsOne (circulantGraph 6 3) ∧
    (fun _ : Fin 6 => (1 : ℤ)) ∈ minkowskiLatticePoints (circulantGraph 6 3) (fun _ => 1) ∧
    latticePointCount (minkowskiPolytope (circulantGraph 6 3) (fun _ => 1)) 1 = 666) ∧
  -- NV2: 15-edge directed-acyclic reflexive witness path3_6
  (MinkowskiPolytopeContainsOne (acyclicBand3Graph 6) ∧
    (∑ i : Fin 6, ((acyclicBand3Graph 6).neighbors i).card) = 15) ∧
  -- NV3: Positive magic witness (n = 3) and Remark 6.2 simplex counterexample (1 ∉ Δ_[3]^0)
  (IsMagicPositive 3 (pgEhrhartPoly (acyclicBand3Graph 3) (fun _ => 1)) ∧
    ¬ MinkowskiPolytopeContainsOne (singleFullGraph 3) ∧
    (magicPoly 3 (pgEhrhartPoly (singleFullGraph 3) (fun _ => 1))).coeff 1 = -(7 / 6 : ℚ)) ∧
  -- NV4: Concrete rank-2 polymatroid witness M(3, 561, 600)
  (Function.Surjective (threeClassMap 3 561 600) ∧
    rank2ClassSize (threeClassMap 3 561 600) 0 = 3 ∧
    rank2ClassSize (threeClassMap 3 561 600) 1 = 561 ∧
    rank2ClassSize (threeClassMap 3 561 600) 2 = 600 ∧
    (rank2Polymatroid (threeClassMap 3 561 600)).Valid ∧
    (0 : Fin (3 + 561 + 600) → ℝ) ∈ polymatroidPolytope (rank2Polymatroid (threeClassMap 3 561 600))) ∧
  -- NV5: Concrete real-rootedness witnesses (J_{2,3} and h*(P_{C_6^(3)}) with h*_1 = 659)
  (IsRealRooted (jacobiHypergeom 2 3) ∧
    IsRealRooted (hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))) ∧
    (hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))).coeff 1 = 659)

end

end PreorderFilter

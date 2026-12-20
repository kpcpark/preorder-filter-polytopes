module

public import PreorderFilter.Statement
public import PreorderFilter.TreeFlow
public import PreorderFilter.Postnikov
public import PreorderFilter.MagicDisproof
public import PreorderFilter.MagicShadows
public import PreorderFilter.MagicSharp
public import PreorderFilter.Rank2Bridge
public import PreorderFilter.LaguerreDisproof
public import PreorderFilter.InfiniteFamily
public import PreorderFilter.Boundaries
public import PreorderFilter.Problem64
public import PreorderFilter.CubeAug

/-!
# Preorder-Filter Polytopes, Magic Positivity, and Real-Rootedness of Integral Polymatroids
## Module 12: Thin Master Assembly (`PreorderFilter/Master.lean`)

Thin master assembly importing all 12 preceding modules (`PreorderFilter.Statement`,
`PreorderFilter.TreeFlow`, `PreorderFilter.Postnikov`, `PreorderFilter.MagicDisproof`,
`PreorderFilter.MagicShadows`, `PreorderFilter.MagicSharp`, `PreorderFilter.Rank2Bridge`,
`PreorderFilter.LaguerreDisproof`, `PreorderFilter.InfiniteFamily`, `PreorderFilter.Boundaries`,
`PreorderFilter.Problem64`, and `PreorderFilter.CubeAug`) and discharging every top-level `: Prop`
specification in `PreorderFilter/Statement.lean` verbatim with zero `sorry`, zero custom `axiom`,
zero `native_decide`, and zero `maxHeartbeats` overrides:

1. `mainTheorem1Spec : MainTheorem1Spec` — Self-contained proof (no custom axioms; relying solely
   on Lean's permitted standard axioms `[propext, Classical.choice, Quot.sound]`) of the
   origin-adjoined Postnikov lattice-point enumeration formula (Thawinrak `Lemma 2.5`), exact
   magic expansion inversion (`Eq. (1)`), universal ambient degree-`n` magic boundary laws
   (`n = |R|`: `c_0 = 1`, `c_1 = ∑ y_i H_{|I_i|} - n`, nonnegative when `1 ∈ P_G` and `y_i ≥ 1`;
   for `n ≥ 2, m = n, y = 1, 1 ∈ P_G`: `c_n = 0`, `c_{n-1} = cNm1Formula G`), exact circulant
   formula `c_{n-1}(P_{C_n^{(k)}}) = 1 + ((-1)^k/k) C(n-2, k-1)` disproving Thawinrak
   `Conjecture 6.1` for all odd `k ≥ 3` and `n ≥ k + 3`, exact directed-acyclic (upper-triangular)
   reflexive 3-band formula `c_{n-1}(P_{path3_n}) = -(n - 5)/6` (`n ≥ 4`, disproving magic
   positivity for the unit-weight bipartite `P_G` formulation for all `n ≥ 6`), and non-unit
   weighted product disproof `C_n^{(3)} ⊔ K_{1,1}` (`n ≥ 6, Y ≥ 2`).
2. `mainTheorem2Spec : MainTheorem2Spec` — Dimensional threshold for `Conjecture 6.1`:
   complete positive proof for all `n ∈ {1, 2, 3}` (arbitrary `m`, `y ≥ 1`, `1 ∈ P_G` via 15
   `S_3`-orbits), complete `c_{n-1}(P_G) ≥ 0` for all `n ∈ {2, 3, 4, 5}` (square `m = n`, unit
   weights `y = 1`, `1 ∈ P_G`), and 6D witness `c_5(P_{C_6^{(3)}}) = -1`, pinning `n = 6` as
   minimal specifically for `c_{n-1}(P_G) < 0` in that square unit-weight class.
3. `mainTheorem3Spec : MainTheorem3Spec` — Classical Ehrhart–Stanley `h*`-polynomial binomial-basis
   characterization `(3a)`, Edmonds integral polymatroid & closed-form `h*(I(M))` for all loopless
   rank-2 matroids `(3b)`, exact `h*`-coefficient identities with explicit additive corrections
   linking full-dimensional `I(M)` to connected codimension-1 base polytopes `B(M ∪ {e_0})`
   (`s ≥ 2`) and `B(M^{+ℓ_0})` (`s ≥ 3`, exact dim `n`, motivated by Houshan Fu
   `arXiv:2609.37439v2`), and separate self-contained Laguerre-inequality certificates establishing
   non-real-rootedness concretely for `I(M(3, 561, 600)) ⊂ ℝ^{1164}` and unconditionally for all
   `a ≥ 10^15` via `I(M(3, a, a + 29))` at exhibited class size `c = 3` (`c ∈ {1, 2}` open).
4. `mainTheorem4Spec : MainTheorem4Spec` — Exact `c = 0, 1, 2` `J`-polynomial formulas,
   self-contained Rodrigues + Rolle + Möbius proof of classical `c = 0` Jacobi polynomial
   real-rootedness `IsRealRooted (jacobiHypergeom a b)`, explicit 6D magic-vs-real-rooted
   separation on `C_6^(3)` (5 strict rational sign changes + IVT), exact cycle-colored permutation
   identities for the Problem 6.4 building blocks `(k+1)! T_k`, `k! S_k` and cube-augmented
   polytopes `P_G(y) + [0, 1]^n` (without formalizing a `Q_τ` link), and reproduction of
   Thawinrak `Corollary 1.3` unconditional cube-augmentation magic positivity.
5. `nonVacuitySpec : NonVacuitySpec` — Concrete kernel-verified witnesses `NV1`–`NV5` (including
   the 15-edge directed-acyclic reflexive witness `path3_6` in `NV2`) ruling out vacuous polytope,
   polymatroid, magic-positivity, and real-rootedness predicates.
-/

namespace PreorderFilter

@[expose] public section

/-- **Main Theorem 1:** Origin-adjoined Postnikov enumeration formula (Thawinrak `Lemma 2.5`; no
    custom axioms, standard Lean axioms only), universal ambient degree-`n` magic boundary laws,
    and universal infinite disproofs of the bipartite `P_G` formulations of Thawinrak `Conjecture 6.1`. -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  mainTheorem1_proved

/-- **Main Theorem 2:** Dimensional threshold for `Conjecture 6.1` (`n ≤ 3` positive,
    `n ≤ 5` `c_{n-1} ≥ 0` for square unit-weight instances with `1 ∈ P_G`, and minimal 6D
    `c_5 = -1` counterexample `C_6^(3)` in that class). -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  mainTheorem2_proved

/-- **Main Theorem 3:** Classical `h*` binomial-basis identity, rank-2 independence–base
    coefficient identities with additive corrections, and separate Laguerre certificates
    disproving Thawinrak `Conjecture 6.3` via `I(M(3, 561, 600))` and `∀ a ≥ 10^15, I(M(3, a, a + 29))`. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  mainTheorem3_proved

/-- **Main Theorem 4:** Exact `c ≤ 2` `J`-formulas, classical `c = 0` Jacobi real-rootedness,
    6D magic-vs-real-rooted separation on `C_6^(3)`, exact cycle-colored permutation integrality
    for the Problem 6.4 building blocks `T_k`, `S_k` and cube-augmented polytopes
    `P_G(y) + [0, 1]^n`, and Thawinrak `Corollary 1.3` cube-augmentation magic positivity. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  mainTheorem4_proved

/-- **Non-Vacuity (`NV1`–`NV5`):** Concrete kernel-verified witnesses across all specifications. -/
theorem nonVacuitySpec : NonVacuitySpec :=
  nonVacuity_proved

/-- **Master Conjunction:** All five headline specifications verified jointly. -/
theorem preorderFilterMaster :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧
      MainTheorem4Spec ∧ NonVacuitySpec :=
  ⟨mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec, mainTheorem4Spec, nonVacuitySpec⟩

/-- Explicit universal `∀` summary of the infinite-family disproofs of Conjectures 6.1 and 6.3
    and universal Problem 6.4 cube-augmentation magic positivity. -/
theorem universal_disproofs_and_cube_aug :
    (∀ k : ℕ, 3 ≤ k → Odd k → ∀ n : ℕ, k + 3 ≤ n →
      ¬ IsMagicPositive n (pgEhrhartPoly (circulantGraph n k) (fun _ => 1))) ∧
    (∀ n : ℕ, 6 ≤ n →
      ¬ IsMagicPositive n (pgEhrhartPoly (acyclicBand3Graph n) (fun _ => 1))) ∧
    (∀ a : ℕ, 10 ^ 15 ≤ a →
      (rank2Polymatroid (threeClassMap 3 a (a + 29))).Valid ∧
      ∃ ehr : Polynomial ℚ,
        IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid (threeClassMap 3 a (a + 29)))) ehr ∧
        ehr.natDegree = 3 + a + (a + 29) ∧
        ¬ IsRealRooted (hStarPoly (3 + a + (a + 29)) ehr)) ∧
    (∀ (m n : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ),
      IsMagicPositive n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y))) :=
  ⟨fun k hk hodd => (mainTheorem1Spec.2.2.2.2.2.2.1 k hk hodd).2,
   mainTheorem1Spec.2.2.2.2.2.2.2.2.1,
   mainTheorem3Spec.2.2.2.2.2,
   fun _ _ G y => (mainTheorem4Spec.2.2.2.2.2 _ _ G y).2.2.2⟩

end

end PreorderFilter

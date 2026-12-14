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

1. `mainTheorem1Spec : MainTheorem1Spec` — Self-contained real convex-hull Postnikov Theorem 11.3
   (`0` axioms), exact magic expansion inversion (`Eq. (1)`), universal magic boundary laws
   (`c_0 = 1`, `c_1 = ∑ y_i H_{|I_i|} - n ≥ 0`, `c_n = 0`, `c_{n-1} = cNm1Formula G`), exact
   circulant formula `c_{n-1}(P_{C_n^{(k)}}) = 1 + ((-1)^k/k) C(n-2, k-1)` disproving Thawinrak
   `Conjecture 6.1` for all odd `k ≥ 3` and `n ≥ k + 3`, exact directed-acyclic (upper-triangular)
   reflexive 3-band formula `c_{n-1}(P_{path3_n}) = -(n - 5)/6` (`n ≥ 4`, disproving magic positivity for all `n ≥ 6`), and non-unit weighted
   product disproof `C_n^{(3)} ⊔ K_{1,1}` (`n ≥ 6, Y ≥ 2`).
2. `mainTheorem2Spec : MainTheorem2Spec` — Sharp dimensional threshold for `Conjecture 6.1`:
   complete positive proof for all `n ∈ {1, 2, 3}` (arbitrary `m` and `y ≥ 1` via 15 `S_3`-orbits),
   complete `c_{n-1}(P_G) ≥ 0` for all `n ∈ {2, 3, 4, 5}` (`m = n, y = 1`), and sharp 6D witness
   `c_5(P_{C_6^{(3)}}) = -1`.
3. `mainTheorem3Spec : MainTheorem3Spec` — Exact `h*`-polynomial binomial-basis characterization,
   Edmonds integral polymatroid & closed-form `h*(I(M))` for all loopless rank-2 matroids,
   universal free-element and connected (`s ≥ 3`, exact dim `n`) parallel-class increment bridges
   (extending Houshan Fu `arXiv:2609.37439v2` base-polytope machinery to full-dimensional 0/1
   independence polytopes and lowering `c = 4 → 3`), concrete 0/1 disproof of `Conjecture 6.3` via
   `I(M(3, 561, 600)) ⊂ ℝ^{1164}`, and effective unconditional infinite family disproof
   `∀ a ≥ 10^15, I(M(3, a, a + 29))`.
4. `mainTheorem4Spec : MainTheorem4Spec` — Exact `c = 0, 1, 2` `J`-polynomial formulas,
   unconditional `c = 0` Rodrigues + Rolle + Möbius real-rootedness `IsRealRooted (jacobiHypergeom a b)`,
   explicit 6D magic-vs-real-rooted separation on `C_6^(3)` (5 strict rational sign changes + IVT),
   and Problem 6.4 exact cycle-colored permutation integrality for `(k+1)! T_k`, `k! S_k`, and
   `P_G(y) + [0, 1]^n` (via the Positive Draconian Cube-Augmentation Law) + unconditional magic
   positivity of every cube-augmented polytope.
5. `nonVacuitySpec : NonVacuitySpec` — Concrete kernel-verified witnesses `NV1`–`NV5` ruling out
   vacuous polytope, polymatroid, magic-positivity, and real-rootedness predicates.
-/

namespace PreorderFilter

@[expose] public section

/-- **Main Theorem 1:** Self-contained Postnikov Theorem 11.3, universal magic boundary laws,
    and universal infinite disproofs of Thawinrak `Conjecture 6.1`. -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  mainTheorem1_proved

/-- **Main Theorem 2:** Sharp dimensional threshold for `Conjecture 6.1` (`n ≤ 3` positive,
    `n ≤ 5` `c_{n-1} ≥ 0`, sharp 6D counterexample `C_6^(3)`). -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  mainTheorem2_proved

/-- **Main Theorem 3:** Universal rank-2 independence–base bridges, concrete 0/1 disproof
    `I(M(3, 561, 600))`, and effective infinite family disproof `∀ a ≥ 10^15, I(M(3, a, a + 29))`
    of Thawinrak `Conjecture 6.3`. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  mainTheorem3_proved

/-- **Main Theorem 4:** Exact `c ≤ 2` `J`-formulas, `c = 0` Rodrigues real-rootedness,
    6D magic-vs-real-rooted separation on `C_6^(3)`, and Problem 6.4 cycle-colored permutation
    integrality for `T_k`, `S_k`, and `P_G(y) + [0, 1]^n`. -/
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

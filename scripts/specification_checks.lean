module

public import PreorderFilter

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying:
1. Negative trap counterexamples refuting Conjecture 6.1 (`C_6^(3)`, directed-acyclic `path3_6`,
   non-unit weighted `C_6^(3) ⊔ K_{1,1}` with `Y = 2`), Remark 6.2 (`1 ∉ Δ_[3]^0` with `c_1 = -7/6`),
   and Conjecture 6.3 (`I(M(3, 561, 600)) ⊂ ℝ^1164` non-real-rooted).
2. Positive & worked-example checks matching the manuscript's Section 1.3 worked example and
   sharp thresholds (`C_5^(3)` exact boundary zero `c_4 = 0`; `path3_n` exact formula at `n = 4`
   [`c_3 = 1/6`] and `n = 5` [`c_4 = 0`] vs. disproof at `n = 6` [`c_5 = -1/6`]; `n = 3` magic
   positivity; `J_{2,3}` real-rootedness; 6D `C_6^(3)` magic failure vs. `h*` real-rootedness;
   Problem 6.4 `T_3` / `S_3` cycle-colored permutation identities; and cube-augmentation restoration
   of magic positivity on `P_{C_6^(3)} + [0, 1]^6`).
3. Direct compile-time specification-lock reproductions for all five headline specifications and
   both master theorems in `PreorderFilter/Master.lean`.
-/

namespace PreorderFilter.SpecChecks

open Finset

/-! ### 1. Negative Trap Counterexamples -/

theorem invalid_c63_not_magic_positive :
    ¬ IsMagicPositive 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)) :=
  (mainTheorem1Spec.2.2.2.2.2.2.1 3 (by decide) ⟨1, rfl⟩).2 6 (by decide)

theorem invalid_path3_6_not_magic_positive :
    ¬ IsMagicPositive 6 (pgEhrhartPoly (acyclicBand3Graph 6) (fun _ => 1)) :=
  mainTheorem1Spec.2.2.2.2.2.2.2.2.1 6 (by decide)

theorem invalid_weighted_c63_y2_not_magic_positive :
    (magicPoly 7 (pgEhrhartPoly (circulantDisjointEdge 6) (weightUnitLast 6 2))).coeff 6 = -1 ∧
    ¬ IsMagicPositive 7 (pgEhrhartPoly (circulantDisjointEdge 6) (weightUnitLast 6 2)) := by
  have h := mainTheorem1Spec.2.2.2.2.2.2.2.2.2 6 2 (by decide) (by decide)
  refine ⟨?_, h.2.2.2⟩
  have hc := h.2.2.1
  norm_num at hc
  exact hc

theorem invalid_singleFull3_remark62 :
    ¬ MinkowskiPolytopeContainsOne (singleFullGraph 3) ∧
    (magicPoly 3 (pgEhrhartPoly (singleFullGraph 3) (fun _ => 1))).coeff 1 = -(7 / 6 : ℚ) :=
  ⟨nonVacuitySpec.2.2.1.2.1, nonVacuitySpec.2.2.1.2.2⟩

theorem invalid_m3_561_600_not_real_rooted :
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid (threeClassMap 3 561 600))) ehr ∧
      ehr.natDegree = 3 + 561 + 600 ∧
      ¬ IsRealRooted (hStarPoly (3 + 561 + 600) ehr) :=
  mainTheorem3Spec.2.2.2.2.1.2

/-! ### 2. Positive & Worked-Example Structural Checks -/

theorem positive_c53_exact_boundary_zero :
    (magicPoly 5 (pgEhrhartPoly (circulantGraph 5 3) (fun _ => 1))).coeff 4 = 0 := by
  have h := (mainTheorem1Spec.2.2.2.2.2.2.1 3 (by decide) ⟨1, rfl⟩).1
  simpa only [Nat.reduceAdd] using h

theorem positive_path3_n4_and_n5_before_disproof :
    (magicPoly 4 (pgEhrhartPoly (acyclicBand3Graph 4) (fun _ => 1))).coeff 3 = 1 / 6 ∧
    (magicPoly 5 (pgEhrhartPoly (acyclicBand3Graph 5) (fun _ => 1))).coeff 4 = 0 ∧
    (magicPoly 6 (pgEhrhartPoly (acyclicBand3Graph 6) (fun _ => 1))).coeff 5 = -(1 / 6 : ℚ) := by
  have h4 := (mainTheorem1Spec.2.2.2.2.2.2.2.1 4 (by decide)).2.2
  have h5 := (mainTheorem1Spec.2.2.2.2.2.2.2.1 5 (by decide)).2.2
  have h6 := (mainTheorem1Spec.2.2.2.2.2.2.2.1 6 (by decide)).2.2
  norm_num at h4 h5 h6
  exact ⟨h4, h5, h6⟩

theorem positive_c63_exact_c5_and_hstar_separation :
    (magicPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))).coeff 5 = -1 ∧
    ¬ IsMagicPositive 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)) ∧
    IsRealRooted (hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))) ∧
    (hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))).coeff 1 = 659 :=
  ⟨mainTheorem2Spec.2.2.2,
   mainTheorem4Spec.2.2.1.2.1,
   mainTheorem4Spec.2.2.1.2.2,
   nonVacuitySpec.2.2.2.2.2.2⟩

theorem positive_n3_magic_and_j23_real_rooted :
    IsMagicPositive 3 (pgEhrhartPoly (acyclicBand3Graph 3) (fun _ => 1)) ∧
    rank2IndepHStarPoly (twoClassMap 2 3) = jacobiHypergeom 2 3 ∧
    IsRealRooted (jacobiHypergeom 2 3) :=
  ⟨nonVacuitySpec.2.2.1.1,
   (mainTheorem4Spec.1 2 3 (by decide) (by decide)).1,
   nonVacuitySpec.2.2.2.2.1⟩

theorem positive_problem64_T3_S3_and_cubeAug_restores_c63 :
    Polynomial.C ((Nat.factorial 4 : ℕ) : ℚ) * thawinrakT 3 = cyclePolyT 3 ∧
    Polynomial.C ((Nat.factorial 3 : ℕ) : ℚ) * thawinrakS 2 3 = cyclePolyS 2 3 ∧
    IsMagicPositive 6 (pgEhrhartPoly (cubeAugGraph (circulantGraph 6 3)) (cubeAugWeight (fun _ => 1))) :=
  ⟨mainTheorem4Spec.2.2.2.1 3 (by decide),
   mainTheorem4Spec.2.2.2.2.1 2 3,
   (mainTheorem4Spec.2.2.2.2.2 6 6 (circulantGraph 6 3) (fun _ => 1)).2.2.2⟩

/-! ### 3. Direct Specification-Lock Reproductions -/

example : MainTheorem1Spec := mainTheorem1Spec
example : MainTheorem2Spec := mainTheorem2Spec
example : MainTheorem3Spec := mainTheorem3Spec
example : MainTheorem4Spec := mainTheorem4Spec
example : NonVacuitySpec := nonVacuitySpec
example :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧
      MainTheorem4Spec ∧ NonVacuitySpec :=
  preorderFilterMaster

end PreorderFilter.SpecChecks

#eval "SPECIFICATION_CHECKS_PASS"

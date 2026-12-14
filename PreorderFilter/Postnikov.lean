module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic
public import PreorderFilter.Statement
public import PreorderFilter.TreeFlow

/-!
# Preorder-Filter Polytopes — Module 2: Real Convex Hull ↔ Hall & Self-Contained Postnikov Theorem 11.3

This module proves, from zero external axioms:
1. Genuine real `convexHull ℝ` equality `minkowskiPolytope G y = polymatroidPolytope (pgPolymatroid G y)`
   via submodular coordinate peeling (no LP duality or max-flow axioms required).
2. Matching characterization of `MinkowskiPolytopeContainsOne G` (`1 ∈ P_G`).
3. Weight-cloning stars-and-bars reduction (handling `y_i = 0` and `t = 0` uniformly).
4. Cut-sum tree flow `f_T(e)`, powers-of-2 zero-degeneracy, `Finset.exists_min_image`
   single cycle-swap contradiction, and weak LP duality uniqueness for `w`-regular spanning
   trees → Postnikov's Theorem 11.3 (`IsEhrhartPoly (minkowskiPolytope G y) (pgEhrhartPoly G y)`).
-/

namespace PreorderFilter

@[expose] public section

open Finset

/-! ### 1. Edmonds Polymatroid Validity & Coordinate Simplex Characterization -/

theorem pgPolymatroid_valid {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    (pgPolymatroid G y).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pgPolymatroid, pgRankFn]
  · intro S T hST
    dsimp [pgPolymatroid, pgRankFn]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      rcases h1 with ⟨j, hj⟩
      rw [Finset.mem_inter] at hj
      exact h2 ⟨j, Finset.mem_inter.mpr ⟨hj.1, hST hj.2⟩⟩
    · exact Nat.zero_le _
    · exact le_rfl
  · intro S T
    dsimp [pgPolymatroid, pgRankFn]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hS : (G.neighbors i ∩ S).Nonempty <;>
    by_cases hT : (G.neighbors i ∩ T).Nonempty
    · have hUT : (G.neighbors i ∩ (S ∪ T)).Nonempty := by
        rcases hS with ⟨j, hj⟩
        rw [Finset.mem_inter] at hj
        exact ⟨j, Finset.mem_inter.mpr ⟨hj.1, Finset.mem_union_left T hj.2⟩⟩
      split_ifs <;> omega
    · have hUT : (G.neighbors i ∩ (S ∪ T)).Nonempty := by
        rcases hS with ⟨j, hj⟩
        rw [Finset.mem_inter] at hj
        exact ⟨j, Finset.mem_inter.mpr ⟨hj.1, Finset.mem_union_left T hj.2⟩⟩
      have hIT : ¬ (G.neighbors i ∩ (S ∩ T)).Nonempty := by
        rintro ⟨j, hj⟩
        rw [Finset.mem_inter, Finset.mem_inter] at hj
        exact hT ⟨j, Finset.mem_inter.mpr ⟨hj.1, hj.2.2⟩⟩
      simp [hS, hT, hUT, hIT]
    · have hUT : (G.neighbors i ∩ (S ∪ T)).Nonempty := by
        rcases hT with ⟨j, hj⟩
        rw [Finset.mem_inter] at hj
        exact ⟨j, Finset.mem_inter.mpr ⟨hj.1, Finset.mem_union_right S hj.2⟩⟩
      have hIT : ¬ (G.neighbors i ∩ (S ∩ T)).Nonempty := by
        rintro ⟨j, hj⟩
        rw [Finset.mem_inter, Finset.mem_inter] at hj
        exact hS ⟨j, Finset.mem_inter.mpr ⟨hj.1, hj.2.1⟩⟩
      simp [hS, hT, hUT, hIT]
    · have hUT : ¬ (G.neighbors i ∩ (S ∪ T)).Nonempty := by
        rintro ⟨j, hj⟩
        rw [Finset.mem_inter, Finset.mem_union] at hj
        rcases hj.2 with h1 | h2
        · exact hS ⟨j, Finset.mem_inter.mpr ⟨hj.1, h1⟩⟩
        · exact hT ⟨j, Finset.mem_inter.mpr ⟨hj.1, h2⟩⟩
      have hIT : ¬ (G.neighbors i ∩ (S ∩ T)).Nonempty := by
        rintro ⟨j, hj⟩
        rw [Finset.mem_inter, Finset.mem_inter] at hj
        exact hS ⟨j, Finset.mem_inter.mpr ⟨hj.1, hj.2.1⟩⟩
      simp [hS, hT, hUT, hIT]

lemma zero_mem_coordSimplex {n : ℕ} (I : Finset (Fin n)) :
    (0 : Fin n → ℝ) ∈ coordSimplex I :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

lemma stdBasisVec_mem_coordSimplex {n : ℕ} {I : Finset (Fin n)} {k : Fin n} (hk : k ∈ I) :
    stdBasisVec k ∈ coordSimplex I :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩)

theorem mem_coordSimplex_iff {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    v ∈ coordSimplex I ↔
      (∀ j : Fin n, 0 ≤ v j) ∧ (∀ j : Fin n, j ∉ I → v j = 0) ∧ ∑ j ∈ I, v j ≤ 1 := by
  constructor
  · intro hv
    let S : Set (Fin n → ℝ) :=
      {w | (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ I → w j = 0) ∧ ∑ j ∈ I, w j ≤ 1}
    have hconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun j => by dsimp; nlinarith [hx.1 j, hy.1 j], fun j hj => by
        dsimp; rw [hx.2.1 j hj, hy.2.1 j hj]; ring, ?_⟩
      calc ∑ j ∈ I, (a * x j + b * y j)
          = a * ∑ j ∈ I, x j + b * ∑ j ∈ I, y j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := by nlinarith [hx.2.2, hy.2.2]
        _ = 1 := by linarith
    have hsub : insert (0 : Fin n → ℝ) ((I : Set (Fin n)).image stdBasisVec) ⊆ S := by
      rintro w (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩
      · refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
        · by_cases hjk : j = k <;> simp [stdBasisVec, hjk]
        · have hne : j ≠ k := fun h => hj (h ▸ hk)
          simp [stdBasisVec, hne]
        · calc ∑ j ∈ I, stdBasisVec k j
              = ∑ j ∈ I, (if j = k then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp [stdBasisVec, Pi.single_apply]
            _ = 1 := by simp [Finset.mem_coe.mp hk]
            _ ≤ 1 := le_rfl
    exact convexHull_min hsub hconv hv
  · rintro ⟨hv0, hvsupp, hvsum⟩
    let t : Finset (Option (Fin n)) := insert none (I.image some)
    let w : Option (Fin n) → ℝ := fun o =>
      match o with
      | none => 1 - ∑ j ∈ I, v j
      | some j => v j
    let f : Option (Fin n) → (Fin n → ℝ) := fun o =>
      match o with
      | none => 0
      | some j => stdBasisVec j
    have hnone_not_mem : (none : Option (Fin n)) ∉ I.image some := by simp
    have hw_sum : ∑ o ∈ t, w o = 1 := by
      rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      simp [w]
    have hw_nonneg : ∀ o ∈ t, 0 ≤ w o := by
      intro o ho
      rw [Finset.mem_insert] at ho
      rcases ho with rfl | ho
      · simp [w]; linarith
      · rcases Finset.mem_image.mp ho with ⟨j, _, rfl⟩
        exact hv0 j
    have hf_mem : ∀ o ∈ t, f o ∈ insert (0 : Fin n → ℝ) ((I : Set (Fin n)).image stdBasisVec) := by
      intro o ho
      rw [Finset.mem_insert] at ho
      rcases ho with rfl | ho
      · exact Set.mem_insert _ _
      · rcases Finset.mem_image.mp ho with ⟨j, hj, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
    have hcm : t.centerMass w f ∈ coordSimplex I :=
      (convex_convexHull ℝ _).centerMass_mem hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
        (fun o ho => subset_convexHull ℝ _ (hf_mem o ho))
    have hcm_eq : t.centerMass w f = v := by
      rw [t.centerMass_eq_of_sum_1 f hw_sum]
      ext j
      rw [Finset.sum_apply, Finset.sum_insert hnone_not_mem,
        Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      simp only [w, f, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add]
      by_cases hj : j ∈ I
      · rw [Finset.sum_eq_single j]
        · simp [stdBasisVec]
        · intro k _ hkj
          simp [stdBasisVec, hkj.symm]
        · intro h; exact absurd hj h
      · rw [hvsupp j hj]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hjk : j ≠ k := fun h => hj (h ▸ hk)
        simp [stdBasisVec, hjk]
    rwa [hcm_eq] at hcm

/-! ### 2. Submodular Peeling: Real `minkowskiPolytope = polymatroidPolytope` & Matching Equivalence -/

/-- Single-step coordinate peeling for any monotone submodular function `g : Finset (Fin n) → ℝ`. -/
private lemma submodular_peel_real {n : ℕ}
    (g : Finset (Fin n) → ℝ)
    (hg_mono : ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → g S ≤ g T)
    (hg_sub : ∀ S T : Finset (Fin n), g (S ∪ T) + g (S ∩ T) ≤ g S + g T)
    (A : Finset (Fin n)) :
    ∀ (u : Fin n → ℝ) (B : ℝ),
      (∀ k, 0 ≤ u k) → 0 ≤ B →
      (∀ S : Finset (Fin n), ∑ k ∈ S, u k ≤ g S + if (A ∩ S).Nonempty then B else 0) →
      ∃ w : Fin n → ℝ,
        (∀ k, 0 ≤ w k) ∧ (∀ k, w k ≤ u k) ∧ (∀ k, k ∉ A → w k = 0) ∧
        (∑ k ∈ A, w k ≤ B) ∧
        (∀ S : Finset (Fin n), ∑ k ∈ S, (u k - w k) ≤ g S) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro u B hu hB hinv
    refine ⟨0, fun _ => le_rfl, hu, fun _ _ => rfl, by simpa using hB, fun S => ?_⟩
    simpa using hinv S
  | @insert j A' hj ih =>
    intro u B hu hB hinv
    let lowerSet : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S : Finset (Fin n) => (insert j A') ∩ S = {j}
    have hsing_mem : ({j} : Finset (Fin n)) ∈ lowerSet := by simp [lowerSet]
    have hne_lower : lowerSet.Nonempty := ⟨{j}, hsing_mem⟩
    let L : ℝ := lowerSet.sup' hne_lower fun S => ∑ k ∈ S, u k - g S
    let δ : ℝ := max 0 L
    have hδ0 : 0 ≤ δ := le_max_left 0 L
    have hL_le : ∀ S ∈ lowerSet, ∑ k ∈ S, u k - g S ≤ δ := fun S hS =>
      le_trans (Finset.le_sup' (fun S => ∑ k ∈ S, u k - g S) hS) (le_max_right 0 L)
    have hδ_le_u : δ ≤ u j := by
      refine max_le (hu j) ?_
      dsimp [L]
      rw [Finset.sup'_le_iff]
      intro S hS
      rw [Finset.mem_filter] at hS
      have hjS : j ∈ S := by
        have : j ∈ (insert j A') ∩ S := by rw [hS.2]; simp
        exact (Finset.mem_inter.mp this).2
      have hdisj : ¬ ((insert j A') ∩ (S.erase j)).Nonempty := by
        rintro ⟨k, hk⟩
        rw [Finset.mem_inter, Finset.mem_erase] at hk
        have : k ∈ (insert j A') ∩ S := Finset.mem_inter.mpr ⟨hk.1, hk.2.2⟩
        rw [hS.2, Finset.mem_singleton] at this
        exact hk.2.1 this
      have h1 := hinv (S.erase j)
      simp only [hdisj, ↓reduceIte, add_zero] at h1
      have h2 := hg_mono (Finset.erase_subset j S)
      have hsum : ∑ k ∈ S, u k = u j + ∑ k ∈ S.erase j, u k := by
        rw [← Finset.add_sum_erase _ _ hjS]
      linarith
    have hδ_le_B : δ ≤ B := by
      refine max_le hB ?_
      dsimp [L]
      rw [Finset.sup'_le_iff]
      intro S hS
      rw [Finset.mem_filter] at hS
      have hne : ((insert j A') ∩ S).Nonempty := by rw [hS.2]; exact Finset.singleton_nonempty j
      have h1 := hinv S
      simp only [hne, ↓reduceIte] at h1
      linarith
    let u' : Fin n → ℝ := fun k => if k = j then u j - δ else u k
    have hu' : ∀ k, 0 ≤ u' k := by
      intro k; dsimp [u']; split_ifs <;> linarith [hu k]
    have hinv' : ∀ S : Finset (Fin n),
        ∑ k ∈ S, u' k ≤ g S + if (A' ∩ S).Nonempty then B - δ else 0 := by
      intro S
      have hsum_u' : ∑ k ∈ S, u' k = (∑ k ∈ S, u k) - if j ∈ S then δ else 0 := by
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hjS, ← Finset.add_sum_erase _ u hjS]
          have hrest : ∑ k ∈ S.erase j, u' k = ∑ k ∈ S.erase j, u k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [u', (Finset.mem_erase.mp hk).1]
          rw [hrest]; simp [u']; ring
        · simp only [hjS, ↓reduceIte, sub_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k ≠ j := fun h => hjS (h ▸ hk)
          simp [u', hne]
      rw [hsum_u']
      by_cases hjS : j ∈ S <;> by_cases hA'S : (A' ∩ S).Nonempty
      · have hne : ((insert j A') ∩ S).Nonempty := ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_self j A', hjS⟩⟩
        have h1 := hinv S; simp only [hne, ↓reduceIte] at h1
        simp only [hjS, hA'S, ↓reduceIte]; linarith
      · have hmem : S ∈ lowerSet := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ S, Finset.ext fun k => ?_⟩
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hkA', hkS⟩
            · rfl
            · exact absurd ⟨k, Finset.mem_inter.mpr ⟨hkA', hkS⟩⟩ hA'S
          · rintro rfl; exact ⟨Or.inl rfl, hjS⟩
        have h2 := hL_le S hmem
        simp only [hjS, hA'S, ↓reduceIte, add_zero]; linarith
      · simp only [hjS, hA'S, ↓reduceIte, sub_zero]
        have h1 : δ ≤ g S + B - ∑ k ∈ S, u k := by
          refine max_le ?_ ?_
          · have hne : ((insert j A') ∩ S).Nonempty := by
              rcases hA'S with ⟨k, hk⟩
              rw [Finset.mem_inter] at hk
              exact ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hk.1, hk.2⟩⟩
            have hi := hinv S; simp only [hne, ↓reduceIte] at hi; linarith
          · dsimp [L]
            rw [Finset.sup'_le_iff]
            intro R hR
            rw [Finset.mem_filter] at hR
            have hjR : j ∈ R := by
              have : j ∈ (insert j A') ∩ R := by rw [hR.2]; simp
              exact (Finset.mem_inter.mp this).2
            have hRS_union : ((insert j A') ∩ (R ∪ S)).Nonempty :=
              ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_self j A', Finset.mem_union_left S hjR⟩⟩
            have hRS_inter : ¬ ((insert j A') ∩ (R ∩ S)).Nonempty := by
              rintro ⟨k, hk⟩
              rw [Finset.mem_inter, Finset.mem_inter] at hk
              have hkR : k ∈ (insert j A') ∩ R := Finset.mem_inter.mpr ⟨hk.1, hk.2.1⟩
              rw [hR.2, Finset.mem_singleton] at hkR
              exact hjS (hkR ▸ hk.2.2)
            have hiu := hinv (R ∪ S); simp only [hRS_union, ↓reduceIte] at hiu
            have hii := hinv (R ∩ S); simp only [hRS_inter, ↓reduceIte, add_zero] at hii
            have hsum_ui : (∑ k ∈ R ∪ S, u k) + (∑ k ∈ R ∩ S, u k) =
                (∑ k ∈ R, u k) + (∑ k ∈ S, u k) := Finset.sum_union_inter
            have hsub := hg_sub R S
            linarith
        linarith
      · have hnone : ¬ ((insert j A') ∩ S).Nonempty := by
          rintro ⟨k, hk⟩
          rw [Finset.mem_inter, Finset.mem_insert] at hk
          rcases hk.1 with rfl | hkA'
          · exact hjS hk.2
          · exact hA'S ⟨k, Finset.mem_inter.mpr ⟨hkA', hk.2⟩⟩
        have h1 := hinv S; simp only [hnone, ↓reduceIte, add_zero] at h1
        simp only [hjS, hA'S, ↓reduceIte, sub_zero, add_zero]; exact h1
    rcases ih u' (B - δ) hu' (by linarith) hinv' with ⟨w', hw'0, hw'le, hw'supp, hw'sum, hw'g⟩
    let w : Fin n → ℝ := fun k => if k = j then δ else w' k
    refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp [w]; split_ifs
      · exact hδ0
      · exact hw'0 k
    · intro k; dsimp [w]; split_ifs with hkj
      · subst hkj; exact hδ_le_u
      · simpa [u', hkj] using hw'le k
    · intro k hk
      have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self j A')
      have hkA' : k ∉ A' := fun h => hk (Finset.mem_insert_of_mem h)
      simp [w, hkj, hw'supp k hkA']
    · rw [Finset.sum_insert hj]
      have hrest : ∑ k ∈ A', w k = ∑ k ∈ A', w' k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ j := fun h => hj (h ▸ hk)
        simp [w, hne]
      rw [hrest]; simp [w]; linarith
    · intro S
      have hsame : ∑ k ∈ S, (u k - w k) = ∑ k ∈ S, (u' k - w' k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; simp [u', w, hw'supp k hj]
        · simp [u', w, hkj]
      rw [hsame]; exact hw'g S

private lemma polymatroid_decomp_real {n : ℕ} :
    ∀ (m : ℕ) (G : BipartiteGraph m n) (y : Fin m → ℕ) (x : Fin n → ℝ),
      x ∈ polymatroidPolytope (pgPolymatroid G y) → x ∈ minkowskiPolytope G y
  | 0, G, y, x, ⟨hx0, hxS⟩ => by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    ext j
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply]
    have h1 := hxS {j}
    simp [pgPolymatroid, pgRankFn] at h1
    linarith [hx0 j]
  | m + 1, G, y, x, ⟨hx0, hxS⟩ => by
    let G' : BipartiteGraph m n := ⟨fun i => G.neighbors i.castSucc⟩
    let y' : Fin m → ℕ := fun i => y i.castSucc
    let g : Finset (Fin n) → ℝ := fun S => (pgRankFn G' y' S : ℝ)
    have hvalid := pgPolymatroid_valid G' y'
    have hg_mono : ∀ ⦃S T⦄, S ⊆ T → g S ≤ g T := fun S T h => by
      dsimp [g]; exact_mod_cast hvalid.2.1 h
    have hg_sub : ∀ S T, g (S ∪ T) + g (S ∩ T) ≤ g S + g T := fun S T => by
      dsimp [g]; exact_mod_cast hvalid.2.2 S T
    have hinv : ∀ S : Finset (Fin n),
        ∑ k ∈ S, x k ≤ g S + if (G.neighbors (Fin.last m) ∩ S).Nonempty then (y (Fin.last m) : ℝ) else 0 := by
      intro S
      have h1 := hxS S
      dsimp [pgPolymatroid, pgRankFn] at h1
      rw [Fin.sum_univ_castSucc] at h1
      push_cast at h1
      simpa [g, G', y', pgRankFn] using h1
    rcases submodular_peel_real g hg_mono hg_sub (G.neighbors (Fin.last m)) x (y (Fin.last m) : ℝ)
        hx0 (Nat.cast_nonneg _) hinv with ⟨w, hw0, hwle, hwsupp, hwsum, hwg⟩
    have hx' : (fun k => x k - w k) ∈ polymatroidPolytope (pgPolymatroid G' y') :=
      ⟨fun k => by linarith [hwle k], hwg⟩
    rcases polymatroid_decomp_real m G' y' (fun k => x k - w k) hx' with ⟨v', hv'mem, hv'eq⟩
    let vlast : Fin n → ℝ :=
      if y (Fin.last m) = 0 then 0 else ((y (Fin.last m) : ℝ)⁻¹) • w
    have hvlast_mem : vlast ∈ coordSimplex (G.neighbors (Fin.last m)) := by
      dsimp [vlast]
      split_ifs with hy0
      · exact zero_mem_coordSimplex _
      · have hypos : (0 : ℝ) < (y (Fin.last m) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0)
        rw [mem_coordSimplex_iff]
        refine ⟨fun k => mul_nonneg (inv_nonneg.mpr hypos.le) (hw0 k),
          fun k hk => by simp [hwsupp k hk], ?_⟩
        rw [show ∑ k ∈ G.neighbors (Fin.last m), ((y (Fin.last m) : ℝ)⁻¹ • w) k =
              (y (Fin.last m) : ℝ)⁻¹ * ∑ k ∈ G.neighbors (Fin.last m), w k by simp [Finset.mul_sum]]
        rw [inv_mul_le_iff₀ hypos, mul_one]; exact hwsum
    have hvlast_scale : (y (Fin.last m) : ℝ) • vlast = w := by
      dsimp [vlast]
      split_ifs with hy0
      · ext k
        have hwk : w k = 0 := by
          by_cases hk : k ∈ G.neighbors (Fin.last m)
          · have hle : w k ≤ ∑ j ∈ G.neighbors (Fin.last m), w j :=
              Finset.single_le_sum (fun j _ => hw0 j) hk
            simp [hy0] at hwsum; linarith [hw0 k]
          · exact hwsupp k hk
        simp [hy0, hwk]
      · have hyne : (y (Fin.last m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy0
        rw [smul_smul, mul_inv_cancel₀ hyne, one_smul]
    refine ⟨Fin.lastCases vlast v', fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hvlast_mem
      · simpa [G'] using hv'mem j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hvlast_scale]
      ext k
      have hvk := congr_fun hv'eq k
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvk ⊢
      linarith

theorem minkowskiPolytope_eq_polymatroidPolytope {m n : ℕ}
    (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    minkowskiPolytope G y = polymatroidPolytope (pgPolymatroid G y) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun j => ?_, fun S => ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      have hvi := (mem_coordSimplex_iff (G.neighbors i) (v i)).mp (hv i)
      exact mul_nonneg (Nat.cast_nonneg _) (hvi.1 j)
    · dsimp [pgPolymatroid, pgRankFn]
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]; push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      have hvi := (mem_coordSimplex_iff (G.neighbors i) (v i)).mp (hv i)
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      split_ifs with hne
      · have hle : ∑ j ∈ S, v i j ≤ 1 := by
          calc ∑ j ∈ S, v i j
              = ∑ j ∈ S ∩ G.neighbors i, v i j := by
                  symm
                  refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
                  exact hvi.2.1 j (fun h => hnot (Finset.mem_inter.mpr ⟨hj, h⟩))
            _ ≤ ∑ j ∈ G.neighbors i, v i j :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun j _ _ => hvi.1 j)
            _ ≤ 1 := hvi.2.2
        nlinarith [Nat.cast_nonneg (α := ℝ) (y i)]
      · have hzero : ∑ j ∈ S, v i j = 0 := by
          refine Finset.sum_eq_zero fun j hj => hvi.2.1 j fun h => ?_
          exact hne ⟨j, Finset.mem_inter.mpr ⟨h, hj⟩⟩
        simp [hzero]
  · exact polymatroid_decomp_real m G y x

theorem dilatedSet_minkowskiPolytope {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) (t : ℕ) :
    dilatedSet t (minkowskiPolytope G y) = minkowskiPolytope G (fun i => t * y i) := by
  ext x
  constructor
  · rintro ⟨p, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; push_cast; rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨∑ i : Fin m, (y i : ℝ) • v i, ⟨v, hv, rfl⟩, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; push_cast; rfl

theorem minkowskiPolytopeContainsOne_iff_hall {m n : ℕ} (G : BipartiteGraph m n) :
    MinkowskiPolytopeContainsOne G ↔
      ∀ S : Finset (Fin n), S.card ≤ (Finset.univ.filter fun i : Fin m => (G.neighbors i ∩ S).Nonempty).card := by
  unfold MinkowskiPolytopeContainsOne
  rw [minkowskiPolytope_eq_polymatroidPolytope]
  constructor
  · rintro ⟨_, hS⟩ S
    have h1 := hS S
    dsimp [pgPolymatroid, pgRankFn] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole] at h1
    exact_mod_cast h1
  · intro h
    refine ⟨fun _ => zero_le_one, fun S => ?_⟩
    dsimp [pgPolymatroid, pgRankFn]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
    exact_mod_cast h S

theorem minkowskiPolytopeContainsOne_iff_exists_matching {m n : ℕ} (G : BipartiteGraph m n) :
    MinkowskiPolytopeContainsOne G ↔
      ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ j : Fin n, j ∈ G.neighbors (f j) := by
  rw [minkowskiPolytopeContainsOne_iff_hall]
  let adjR : Fin n → Finset (Fin m) := fun j => Finset.univ.filter fun i => j ∈ G.neighbors i
  have hbiUnion : ∀ S : Finset (Fin n),
      S.biUnion adjR = Finset.univ.filter fun i : Fin m => (G.neighbors i ∩ S).Nonempty := by
    intro S; ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, adjR,
      Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨j, hjS, hji⟩; exact ⟨j, hji, hjS⟩
    · rintro ⟨j, hji, hjS⟩; exact ⟨j, hjS, hji⟩
  simpa [adjR, hbiUnion] using Finset.all_card_le_biUnion_card_iff_existsInjective' adjR

theorem square_containsOne_all_subset_draconian {n : ℕ} (G : BipartiteGraph n n)
    (h1 : MinkowskiPolytopeContainsOne G) (S : Finset (Fin n)) :
    IsDraconian G (fun i => if i ∈ S then 1 else 0) := by
  rcases (minkowskiPolytopeContainsOne_iff_exists_matching G).mp h1 with ⟨f, hfinj, hfmem⟩
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf_bij
  intro T
  calc ∑ i ∈ T, (if i ∈ S then (1 : ℕ) else 0)
      ≤ ∑ _i ∈ T, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = T.card := by simp
    _ = (T.image e.symm).card := (Finset.card_image_of_injective T e.symm.injective).symm
    _ ≤ (T.biUnion G.neighbors).card := by
        refine Finset.card_le_card fun j hj => ?_
        rcases Finset.mem_image.mp hj with ⟨i, hiT, rfl⟩
        rw [Finset.mem_biUnion]
        refine ⟨i, hiT, ?_⟩
        have hmem := hfmem (e.symm i)
        have hfe : f (e.symm i) = i := e.apply_symm_apply i
        rwa [hfe] at hmem

/-! ### 3. Stars-and-Bars & Weight-Cloning Reduction -/

/-- Number of tuples `f : Fin k → ℕ` summing to `a` is `Nat.choose (k + a - 1) a`. -/
lemma card_fin_sum_eq (k a : ℕ) :
    ((Fintype.piFinset fun _ : Fin k => Finset.range (a + 1)).filter
      fun f : Fin k → ℕ => ∑ r : Fin k, f r = a).card = Nat.choose (k + a - 1) a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero =>
      have : ((Fintype.piFinset fun _ : Fin 0 => Finset.range 1).filter
          fun f : Fin 0 → ℕ => ∑ r : Fin 0, f r = 0) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨fun i => Fin.elim0 i, by simp⟩⟩
      rw [this]; simp
    | succ a =>
      have : ((Fintype.piFinset fun _ : Fin 0 => Finset.range (a + 2)).filter
          fun f : Fin 0 → ℕ => ∑ r : Fin 0, f r = a + 1) = ∅ := by
        ext f; simp
      rw [this, Finset.card_empty]
      have hlt : 0 + (a + 1) - 1 < a + 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm
  | succ k ih =>
    cases k with
    | zero =>
      have hset : ((Fintype.piFinset fun _ : Fin 1 => Finset.range (a + 1)).filter
          fun f : Fin 1 → ℕ => ∑ r : Fin 1, f r = a) = {fun _ => a} := by
        ext f
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · rintro ⟨_, hfa⟩; ext i; fin_cases i; exact hfa
        · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self a, rfl⟩
      rw [hset, Finset.card_singleton]
      simp [Nat.choose_self]
    | succ k' =>
      let S := (Fintype.piFinset fun _ : Fin (k' + 2) => Finset.range (a + 1)).filter
        fun f : Fin (k' + 2) → ℕ => ∑ r : Fin (k' + 2), f r = a
      let fiber (x : ℕ) :=
        (Fintype.piFinset fun _ : Fin (k' + 1) => Finset.range (a - x + 1)).filter
          fun g : Fin (k' + 1) → ℕ => ∑ r : Fin (k' + 1), g r = a - x
      have hcard : S.card = ∑ x ∈ Finset.range (a + 1), (fiber x).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun f _ => ⟨f 0, fun r => f r.succ⟩) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          have hsum := hf.2
          rw [Fin.sum_univ_succ] at hsum
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩⟩
          rw [Fintype.mem_piFinset]
          intro r
          have hle : f r.succ ≤ ∑ j : Fin (k' + 1), f j.succ :=
            Finset.single_le_sum (f := fun j : Fin (k' + 1) => f j.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro f1 _ f2 _ h
          have h0 : f1 0 = f2 0 := congr_arg Sigma.fst h
          have htail : (fun r : Fin (k' + 1) => f1 r.succ) = fun r => f2 r.succ := by
            simpa using eq_of_heq (Sigma.mk.inj_iff.mp h).2
          ext i
          refine Fin.cases h0 (fun r => congr_fun htail r) i
        · rintro ⟨x, g⟩ h
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset] at h
          dsimp only at h
          refine ⟨Fin.cons x g, ?_, ?_⟩
          · rw [Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨fun i => Fin.cases (by simp [h.1])
              (fun r => by have := Finset.mem_range.mp (h.2.1 r); simp only [Fin.cons_succ, Finset.mem_range]; omega) i, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, h.2.2]
            omega
          · ext <;> simp
      rw [hcard]
      have hsum_ih : ∑ x ∈ Finset.range (a + 1), (fiber x).card =
          ∑ x ∈ Finset.range (a + 1), Nat.choose (k' + 1 + (a - x) - 1) (a - x) :=
        Finset.sum_congr rfl fun x _ => ih (a - x)
      rw [hsum_ih]
      have hrev : ∑ x ∈ Finset.range (a + 1), Nat.choose (k' + 1 + (a - x) - 1) (a - x) =
          ∑ j ∈ Finset.range (a + 1), Nat.choose (k' + j) j := by
        rw [← Finset.sum_range_reflect (fun j => Nat.choose (k' + j) j) (a + 1)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have h1 : a + 1 - 1 - x = a - x := by omega
        have h2 : k' + 1 + (a - x) - 1 = k' + (a - x) := by omega
        rw [h1, h2]
      rw [hrev]
      have hhockey : ∀ b : ℕ, ∑ j ∈ Finset.range (b + 1), Nat.choose (k' + j) j =
          Nat.choose (k' + b + 1) b := by
        intro b
        induction b with
        | zero => simp
        | succ b ihb =>
          rw [Finset.sum_range_succ, ihb]
          have h1 : k' + (b + 1) + 1 = (k' + b + 1) + 1 := by omega
          rw [h1, Nat.choose_succ_succ]
          have h2 : k' + (b + 1) = k' + b + 1 := by omega
          rw [h2]
      have heq : k' + 2 + a - 1 = k' + a + 1 := by omega
      rw [heq]; exact hhockey a

lemma risingChoosePoly_eval_nat (y a t : ℕ) :
    (risingChoosePoly y a).eval (t : ℚ) = (Nat.choose (t * y + a - 1) a : ℚ) := by
  unfold risingChoosePoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X]
  cases a with
  | zero => simp
  | succ a =>
    cases hty : t * y with
    | zero =>
      have hprod0 : ∏ r ∈ Finset.range (a + 1), ((y : ℚ) * (t : ℚ) + (r : ℚ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos a)) ?_
        have : (y : ℚ) * (t : ℚ) = 0 := by
          have : y * t = 0 := by rw [mul_comm]; exact hty
          exact_mod_cast this
        simp [this]
      rw [hprod0, mul_zero]
      simp
    | succ s =>
      have hcast : (y : ℚ) * (t : ℚ) = (s + 1 : ℕ) := by
        have : y * t = s + 1 := by rw [mul_comm]; exact hty
        exact_mod_cast this
      have hprod : ∏ r ∈ Finset.range (a + 1), ((y : ℚ) * (t : ℚ) + (r : ℚ)) =
          ((Nat.descFactorial (s + a + 1) (a + 1) : ℕ) : ℚ) := by
        have hnat : ∏ r ∈ Finset.range (a + 1), (s + 1 + r) = Nat.descFactorial (s + a + 1) (a + 1) := by
          rw [Nat.descFactorial_eq_prod_range]
          rw [← Finset.prod_range_reflect (fun r => s + a + 1 - r) (a + 1)]
          refine Finset.prod_congr rfl fun r hr => ?_
          have hr' := Finset.mem_range.mp hr
          omega
        rw [← hnat, Nat.cast_prod]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [hcast]; push_cast; ring
      rw [hprod]
      have hsub : s + 1 + (a + 1) - 1 = s + a + 1 := by omega
      rw [hsub, Nat.choose_eq_descFactorial_div_factorial]
      have hdvd : (a + 1).factorial ∣ Nat.descFactorial (s + a + 1) (a + 1) :=
        Nat.factorial_dvd_descFactorial _ _
      have hne : ((Nat.factorial (a + 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.cast_div hdvd hne, div_eq_inv_mul]

/-- General draconian sequence set for arbitrary finite left/right vertex types. -/
def genDraconianFinset {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (adj : L → Finset R) : Finset (L → ℕ) :=
  (Fintype.piFinset fun _ : L => Finset.range (Fintype.card R + 1)).filter
    (fun a => ∀ S : Finset L, ∑ i ∈ S, a i ≤ (S.biUnion adj).card)

lemma mem_genDraconianFinset {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (adj : L → Finset R) (a : L → ℕ) :
    a ∈ genDraconianFinset adj ↔ ∀ S : Finset L, ∑ i ∈ S, a i ≤ (S.biUnion adj).card := by
  simp only [genDraconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have h1 := h {i}
  simp only [Finset.sum_singleton, Finset.singleton_biUnion] at h1
  exact Nat.lt_succ_of_le (le_trans h1 (Finset.card_le_univ _))

/-- Weight-cloning stars-and-bars identity: `|D(G[y])| = ∑_{a ∈ D(G)} ∏_i C(y_i + a_i - 1, a_i)`. -/
theorem card_cloned_draconian {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    (genDraconianFinset (L := Σ i : Fin m, Fin (y i)) (R := Fin n)
      (fun u => G.neighbors u.1)).card =
    ∑ a ∈ draconianFinset G, ∏ i : Fin m, Nat.choose (y i + a i - 1) (a i) := by
  classical
  let L := Σ i : Fin m, Fin (y i)
  let adj : L → Finset (Fin n) := fun u => G.neighbors u.1
  let blockSum : (L → ℕ) → (Fin m → ℕ) := fun b i => ∑ r : Fin (y i), b ⟨i, r⟩
  have hmaps : ∀ b ∈ genDraconianFinset adj, blockSum b ∈ draconianFinset G := by
    intro b hb
    rw [mem_genDraconianFinset] at hb
    simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    have hD : ∀ S : Finset (Fin m), ∑ i ∈ S, blockSum b i ≤ (S.biUnion G.neighbors).card := by
      intro S
      let T : Finset L := S.sigma fun i => Finset.univ
      have hsum : ∑ i ∈ S, blockSum b i = ∑ u ∈ T, b u := by
        dsimp [blockSum, T]; rw [Finset.sum_sigma]
      rw [hsum]
      calc ∑ u ∈ T, b u ≤ (T.biUnion adj).card := hb T
        _ ≤ (S.biUnion G.neighbors).card := by
            refine Finset.card_le_card fun j hj => ?_
            rcases Finset.mem_biUnion.mp hj with ⟨⟨i, r⟩, huT, hji⟩
            rw [Finset.mem_sigma] at huT
            exact Finset.mem_biUnion.mpr ⟨i, huT.1, hji⟩
    refine ⟨fun i => ?_, hD⟩
    have h1 := hD {i}
    simp only [Finset.sum_singleton, Finset.singleton_biUnion] at h1
    exact Nat.lt_succ_of_le (le_trans h1 (by simpa using Finset.card_le_univ (G.neighbors i)))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haD : IsDraconian G a := (Finset.mem_filter.mp ha).2
  let prodFib := Fintype.piFinset fun i : Fin m =>
    (Fintype.piFinset fun _ : Fin (y i) => Finset.range (a i + 1)).filter
      fun g : Fin (y i) → ℕ => ∑ r : Fin (y i), g r = a i
  have hcard_prod : prodFib.card = ∏ i : Fin m, Nat.choose (y i + a i - 1) (a i) := by
    dsimp [prodFib]
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => card_fin_sum_eq (y i) (a i)
  rw [← hcard_prod]
  refine Finset.card_bij (fun b _ i r => b ⟨i, r⟩) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb
    dsimp [prodFib]
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    have hbi : ∑ r : Fin (y i), b ⟨i, r⟩ = a i := congr_fun hb.2 i
    refine ⟨fun r => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hbi⟩
    rw [← hbi]
    exact Finset.single_le_sum (f := fun r : Fin (y i) => b ⟨i, r⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  · intro b1 _ b2 _ h
    ext ⟨i, r⟩
    exact congr_fun (congr_fun h i) r
  · intro g hg
    dsimp [prodFib] at hg
    rw [Fintype.mem_piFinset] at hg
    let b : L → ℕ := fun u => g u.1 u.2
    have hbsum : blockSum b = a := by ext i; exact (Finset.mem_filter.mp (hg i)).2
    have hbD : b ∈ genDraconianFinset adj := by
      rw [mem_genDraconianFinset]
      intro T
      let S : Finset (Fin m) := T.image Sigma.fst
      calc ∑ u ∈ T, b u
          ≤ ∑ u ∈ S.sigma (fun i => (Finset.univ : Finset (Fin (y i)))), b u := by
              refine Finset.sum_le_sum_of_subset fun u hu => ?_
              rw [Finset.mem_sigma]
              exact ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
        _ = ∑ i ∈ S, blockSum b i := by rw [Finset.sum_sigma]
        _ = ∑ i ∈ S, a i := by rw [hbsum]
        _ ≤ (S.biUnion G.neighbors).card := haD S
        _ = (T.biUnion adj).card := by
            congr 1; ext j
            simp only [Finset.mem_biUnion, Finset.mem_image, S, adj]
            constructor
            · rintro ⟨i, ⟨u, huT, rfl⟩, hji⟩; exact ⟨u, huT, hji⟩
            · rintro ⟨u, huT, hji⟩; exact ⟨u.1, ⟨u, huT, rfl⟩, hji⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨hbD, hbsum⟩, rfl⟩

/-- Dual draconian correspondence: integer lattice points of `P_G(y)` biject with `D(G[y]*)`. -/
theorem minkowskiLatticePoints_finite_and_card {m n : ℕ}
    (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    (minkowskiLatticePoints G y).Finite ∧
    Set.ncard (minkowskiLatticePoints G y) =
      (genDraconianFinset (L := Fin n) (R := Σ i : Fin m, Fin (y i))
        (fun j => Finset.univ.filter fun u => j ∈ G.neighbors u.1)).card := by
  classical
  let R := Σ i : Fin m, Fin (y i)
  let adjDual : Fin n → Finset R := fun j => Finset.univ.filter fun u => j ∈ G.neighbors u.1
  let F : Finset (Fin n → ℤ) :=
    (genDraconianFinset adjDual).image fun x j => (x j : ℤ)
  have hrank_eq : ∀ S : Finset (Fin n),
      (S.biUnion adjDual).card = pgRankFn G y S := by
    intro S
    have hset : S.biUnion adjDual =
        (Finset.univ.filter fun i : Fin m => (G.neighbors i ∩ S).Nonempty).sigma
          fun _ => Finset.univ := by
      ext ⟨i, r⟩
      rw [Finset.mem_biUnion, Finset.mem_sigma]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, adjDual,
        Finset.Nonempty, Finset.mem_inter]
      constructor
      · rintro ⟨j, hjS, hji⟩; exact ⟨j, hji, hjS⟩
      · rintro ⟨j, hji, hjS⟩; exact ⟨j, hjS, hji⟩
    rw [hset, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin, pgRankFn, Finset.sum_filter]
  have hEq : minkowskiLatticePoints G y = (F : Set (Fin n → ℤ)) := by
    ext z
    simp only [minkowskiLatticePoints, latticePoints, Set.mem_ofPred_eq,
      minkowskiPolytope_eq_polymatroidPolytope, polymatroidPolytope, pgPolymatroid,
      Finset.mem_coe, F, Finset.mem_image]
    constructor
    · rintro ⟨hz0, hzS⟩
      let x : Fin n → ℕ := fun j => Int.toNat (z j)
      have hzx : ∀ j, (x j : ℤ) = z j := fun j =>
        Int.toNat_of_nonneg (by exact_mod_cast hz0 j)
      refine ⟨x, ?_, funext hzx⟩
      rw [mem_genDraconianFinset]
      intro S
      rw [hrank_eq S]
      have h1 := hzS S
      have hcast : (∑ j ∈ S, (z j : ℝ)) = ((∑ j ∈ S, x j : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        exact_mod_cast (hzx j).symm
      rw [hcast] at h1
      exact_mod_cast h1
    · rintro ⟨x, hx, rfl⟩
      rw [mem_genDraconianFinset] at hx
      refine ⟨fun j => by push_cast; exact Nat.cast_nonneg (x j), fun S => ?_⟩
      have h1 := hx S
      rw [hrank_eq S] at h1
      push_cast
      exact_mod_cast h1
  rw [hEq]
  refine ⟨F.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  dsimp [F]
  refine Finset.card_image_of_injective _ fun x1 x2 h => ?_
  ext j
  exact Int.ofNat.inj (congr_fun h j)

/-! ### 4. Powers-of-2 Perturbation, `w`-Regular Spanning Trees, and Postnikov Theorem 11.3 -/

section PostnikovDuality

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Extended edge set `Ẽ` of bipartite graph `adj : L → Finset R`. -/
def extEdges (adj : L → Finset R) : Finset (Option L × Option R) :=
  Finset.univ.filter fun e =>
    (match e with
    | (some i, some j) => decide (j ∈ adj i)
    | _ => true) = true

/-- Left degree minus 1 on original left vertices `L`. -/
def leftDeg (T : Finset (Option L × Option R)) (i : L) : ℕ :=
  (Finset.univ.filter fun r : Option R => (some i, r) ∈ T).card - 1

/-- Every spanning tree `T ⊆ extEdges adj` has `leftDeg T ∈ D(adj)`. -/
lemma leftDeg_mem_genDraconian (adj : L → Finset R) {T : Finset (Option L × Option R)}
    (hsub : T ⊆ extEdges adj) (hT : (bipGraph T).IsTree) :
    leftDeg T ∈ genDraconianFinset adj := by
  classical
  rw [mem_genDraconianFinset]
  have hdeg_pos : ∀ i : L, 1 ≤ (Finset.univ.filter fun r : Option R => (some i, r) ∈ T).card := by
    intro i
    obtain ⟨p, _, _⟩ := hT.existsUnique_path (Sum.inl (some i)) (Sum.inr none)
    cases p with
    | @cons _ w _ hadj _ =>
      cases w with
      | inl _ => exact False.elim hadj
      | inr r => exact Finset.one_le_card.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj⟩⟩
  intro S
  let Vfin : Finset (Option L ⊕ Option R) :=
    (S.image (fun i => Sum.inl (some i))) ∪
      (insert (Sum.inr none) ((S.biUnion adj).image (fun j => Sum.inr (some j))))
  let Vset : Set (Option L ⊕ Option R) := (Vfin : Set (Option L ⊕ Option R))
  have hne : Nonempty Vset := ⟨⟨Sum.inr none, by simp [Vset, Vfin]⟩⟩
  have hacyc : ((bipGraph T).induce Vset).IsAcyclic := hT.isAcyclic.induce Vset
  have hcard_le := hacyc.ncard_edgeSet_add_one_le_card
  have hVcard : Nat.card Vset = S.card + 1 + (S.biUnion adj).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hdisj1 : Disjoint (S.image fun i : L => (Sum.inl (some i) : Option L ⊕ Option R))
        (insert (Sum.inr none) ((S.biUnion adj).image fun j : R => Sum.inr (some j))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
      simp at hv2
    have hnot_none : (Sum.inr none : Option L ⊕ Option R) ∉
        (S.biUnion adj).image (fun j : R => Sum.inr (some j)) := by simp
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hnot_none,
      Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj (Sum.inl.inj h)),
      Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj (Sum.inr.inj h))]
    omega
  let E_S : Finset (Option L × Option R) :=
    T.filter fun e => ∃ i ∈ S, e.1 = some i
  have hES_card : E_S.card = ∑ i ∈ S, (leftDeg T i + 1) := by
    have h1 : ∑ i ∈ S, (leftDeg T i + 1) =
        ∑ i ∈ S, (Finset.univ.filter fun r : Option R => (some i, r) ∈ T).card :=
      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hdeg_pos i)
    rw [h1, ← Finset.card_sigma]
    refine Finset.card_bij (fun e he => ⟨(Finset.mem_filter.mp he).2.choose, e.2⟩) ?_ ?_ ?_
    · intro ⟨l, r⟩ he
      have hspec := (Finset.mem_filter.mp he).2.choose_spec
      dsimp only at hspec
      have heT : (l, r) ∈ T := (Finset.mem_filter.mp he).1
      rw [hspec.2] at heT
      exact Finset.mem_sigma.mpr ⟨hspec.1, Finset.mem_filter.mpr ⟨Finset.mem_univ r, heT⟩⟩
    · intro ⟨l1, r1⟩ h1 ⟨l2, r2⟩ h2 heq
      have hs1 := (Finset.mem_filter.mp h1).2.choose_spec.2
      have hs2 := (Finset.mem_filter.mp h2).2.choose_spec.2
      dsimp only at hs1 hs2
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      have hl : l1 = l2 := by rw [hs1, hs2, heq.1]
      exact Prod.ext hl heq.2
    · rintro ⟨i, r⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      have hmem : (some i, r) ∈ E_S := Finset.mem_filter.mpr ⟨h.2.2, ⟨i, h.1, rfl⟩⟩
      refine ⟨(some i, r), hmem, ?_⟩
      have hch : (Finset.mem_filter.mp hmem).2.choose = i :=
        Option.some.inj ((Finset.mem_filter.mp hmem).2.choose_spec.2).symm
      ext
      · exact hch
      · simp
  have hES_le : E_S.card ≤ ((bipGraph T).induce Vset).edgeSet.ncard := by
    have hcond : ∀ e ∈ E_S, Sum.inl e.1 ∈ Vset ∧ Sum.inr e.2 ∈ Vset := by
      intro ⟨l, r⟩ he
      rw [Finset.mem_filter] at he
      rcases he.2 with ⟨i, hiS, rfl⟩
      refine ⟨by simp [Vset, Vfin]; exact hiS, ?_⟩
      have hmem_ext := hsub he.1
      rw [extEdges, Finset.mem_filter] at hmem_ext
      cases r with
      | none => simp [Vset, Vfin]
      | some j =>
        simp only [decide_eq_true_eq] at hmem_ext
        simp only [Vset, Vfin, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
        right; right; exact ⟨j, Finset.mem_biUnion.mpr ⟨i, hiS, hmem_ext.2⟩, rfl⟩
    have himg_sub : (E_S.image fun e : Option L × Option R =>
        if h : Sum.inl e.1 ∈ Vset ∧ Sum.inr e.2 ∈ Vset then
          s((⟨Sum.inl e.1, h.1⟩ : Vset), (⟨Sum.inr e.2, h.2⟩ : Vset))
        else s(⟨Sum.inr none, by simp [Vset, Vfin]⟩, ⟨Sum.inr none, by simp [Vset, Vfin]⟩) : Set _) ⊆
        ((bipGraph T).induce Vset).edgeSet := by
      intro s hs
      rw [Finset.mem_coe, Finset.mem_image] at hs
      rcases hs with ⟨e, he, rfl⟩
      have hc := hcond e he
      split_ifs
      exact (Finset.mem_filter.mp he).1
    have hcard_img : (E_S.image fun e : Option L × Option R =>
        if h : Sum.inl e.1 ∈ Vset ∧ Sum.inr e.2 ∈ Vset then
          s((⟨Sum.inl e.1, h.1⟩ : Vset), (⟨Sum.inr e.2, h.2⟩ : Vset))
        else s(⟨Sum.inr none, by simp [Vset, Vfin]⟩, ⟨Sum.inr none, by simp [Vset, Vfin]⟩)).card = E_S.card := by
      refine Finset.card_image_of_injOn fun e1 he1 e2 he2 h => ?_
      have hc1 := hcond e1 he1
      have hc2 := hcond e2 he2
      split_ifs at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj (congr_arg Subtype.val h1)) (Sum.inr.inj (congr_arg Subtype.val h2))
      · exact absurd (congr_arg Subtype.val h1) (by simp)
    rw [← hcard_img, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg_sub (Set.toFinite _)
  have hsum_add : ∑ i ∈ S, (leftDeg T i + 1) = (∑ i ∈ S, leftDeg T i) + S.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Powers-of-2 perturbed supply/demand vector `pertB` and its integer/fractional parts. -/
noncomputable def intB (a : L → ℕ) : Option L ⊕ Option R → ℤ
  | Sum.inl none => ((Fintype.card R - ∑ i : L, a i : ℕ) : ℤ)
  | Sum.inl (some i) => (a i : ℤ)
  | Sum.inr none => 0
  | Sum.inr (some _) => -1

noncomputable def epsF : Option L ⊕ Option R → ℤ
  | Sum.inl none => 1
  | Sum.inl (some i) => (2 ^ ((Fintype.equivFin L i).val + 1) : ℤ)
  | Sum.inr none => -((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℤ)
  | Sum.inr (some _) => 0

noncomputable def epsVal (L : Type*) [Fintype L] : ℚ :=
  ((2 ^ (Fintype.card L + 2) : ℕ) : ℚ)⁻¹

noncomputable def pertB (a : L → ℕ) (v : Option L ⊕ Option R) : ℚ :=
  (intB a v : ℚ) + epsVal L * (epsF v : ℚ)

omit [DecidableEq L] [DecidableEq R] in
lemma sum_intB_eq_zero {a : L → ℕ} (hsum : ∑ i : L, a i ≤ Fintype.card R) :
    ∑ v : Option L ⊕ Option R, (intB a v : ℚ) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [intB, Int.cast_natCast, Int.cast_zero, Int.cast_neg, Int.cast_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one, zero_add]
  have hcast : ((Fintype.card R - ∑ i : L, a i : ℕ) : ℚ) =
      (Fintype.card R : ℚ) - ∑ i : L, (a i : ℚ) := by
    rw [Nat.cast_sub hsum, Nat.cast_sum]
  rw [hcast]; ring

lemma sum_pow2_succ (M : ℕ) :
    1 + ∑ k : Fin M, (2 : ℤ) ^ (k.val + 1) = ((2 ^ (M + 1) - 1 : ℕ) : ℤ) := by
  have hgeom : ∀ n : ℕ, 1 + ∑ k ∈ Finset.range n, 2 ^ (k + 1) = 2 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ]
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega
  have hfin : ∑ k : Fin M, 2 ^ (k.val + 1) = ∑ k ∈ Finset.range M, 2 ^ (k + 1) :=
    Fin.sum_univ_eq_sum_range (fun k => 2 ^ (k + 1)) M
  have hnat := hgeom M
  rw [← hfin] at hnat
  exact_mod_cast hnat

omit [DecidableEq L] [DecidableEq R] in
lemma sum_epsF_eq_zero : ∑ v : Option L ⊕ Option R, (epsF (R := R) v : ℚ) = 0 := by
  have hz : ∑ v : Option L ⊕ Option R, epsF (R := R) v = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp only [epsF, Finset.sum_const_zero, add_zero]
    have hsum : ∑ i : L, (2 : ℤ) ^ ((Fintype.equivFin L i).val + 1) =
        ∑ k : Fin (Fintype.card L), (2 : ℤ) ^ (k.val + 1) :=
      Fintype.sum_equiv (Fintype.equivFin L) _ _ fun _ => rfl
    rw [hsum]
    linarith [sum_pow2_succ (Fintype.card L)]
  exact_mod_cast hz

omit [DecidableEq L] [DecidableEq R] in
lemma sum_pertB_eq_zero {a : L → ℕ} (hsum : ∑ i : L, a i ≤ Fintype.card R) :
    ∑ v : Option L ⊕ Option R, pertB (R := R) a v = 0 := by
  unfold pertB
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_intB_eq_zero hsum, sum_epsF_eq_zero]
  ring

lemma epsF_cut_bounds (A : Finset (Option L ⊕ Option R)) :
    (Sum.inr none ∉ A → 0 ≤ ∑ v ∈ A, epsF v ∧ ∑ v ∈ A, epsF v ≤ (2 ^ (Fintype.card L + 1) - 1 : ℕ)) ∧
    (Sum.inr none ∉ A → (∃ l : Option L, Sum.inl l ∈ A) → 1 ≤ ∑ v ∈ A, epsF v) ∧
    (Sum.inr none ∈ A → -((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℤ) ≤ ∑ v ∈ A, epsF v ∧
      ∑ v ∈ A, epsF v ≤ 0) := by
  have hall_L : ∑ l : Option L, epsF (R := R) (Sum.inl l) = ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℤ) := by
    rw [Fintype.sum_option]
    simp only [epsF]
    have hsum : ∑ i : L, (2 : ℤ) ^ ((Fintype.equivFin L i).val + 1) =
        ∑ k : Fin (Fintype.card L), (2 : ℤ) ^ (k.val + 1) :=
      Fintype.sum_equiv (Fintype.equivFin L) _ _ fun _ => rfl
    rw [hsum]; exact sum_pow2_succ (Fintype.card L)
  have hpos_L : ∀ l : Option L, (1 : ℤ) ≤ epsF (R := R) (Sum.inl l) := by
    intro l
    cases l with
    | none => simp [epsF]
    | some i =>
      dsimp [epsF]
      exact_mod_cast Nat.one_le_pow ((Fintype.equivFin L i).val + 1) 2 (by omega)
  have hsum_split : ∀ S : Finset (Option L ⊕ Option R),
      ∑ v ∈ S, epsF v =
        (∑ l ∈ Finset.univ.filter (fun l : Option L => Sum.inl l ∈ S), epsF (R := R) (Sum.inl l)) +
        if Sum.inr none ∈ S then -((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℤ) else 0 := by
    intro S
    have h1 : ∑ v ∈ S, epsF v = ∑ v : Option L ⊕ Option R, if v ∈ S then epsF v else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, Fintype.sum_sum_type, ← Finset.sum_filter,
      Fintype.sum_option (f := fun r : Option R => if Sum.inr r ∈ S then epsF (L := L) (R := R) (Sum.inr r) else 0)]
    have hR0 : ∑ j : R, (if Sum.inr (some j) ∈ S then epsF (L := L) (R := R) (Sum.inr (some j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => by split_ifs <;> rfl
    rw [hR0, add_zero]
    simp [epsF]
  have hL_nonneg : ∀ S : Finset (Option L), 0 ≤ ∑ l ∈ S, epsF (R := R) (Sum.inl l) := fun S =>
    Finset.sum_nonneg fun l _ => le_trans (by norm_num) (hpos_L l)
  have hL_le : ∀ S : Finset (Option L),
      ∑ l ∈ S, epsF (R := R) (Sum.inl l) ≤ ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℤ) := fun S => by
    rw [← hall_L]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun l _ _ => le_trans (by norm_num) (hpos_L l))
  refine ⟨fun hnot => ?_, fun hnot ⟨l, hl⟩ => ?_, fun hmem => ?_⟩
  · simp only [hsum_split A, hnot, ↓reduceIte, add_zero]
    exact ⟨hL_nonneg _, hL_le _⟩
  · simp only [hsum_split A, hnot, ↓reduceIte, add_zero]
    have hl' : l ∈ Finset.univ.filter (fun l : Option L => Sum.inl l ∈ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
    exact le_trans (hpos_L l)
      (Finset.single_le_sum (fun x _ => le_trans (by norm_num) (hpos_L x)) hl')
  · simp only [hsum_split A, hmem, ↓reduceIte]
    have h1 := hL_nonneg (Finset.univ.filter fun l : Option L => Sum.inl l ∈ A)
    have h2 := hL_le (Finset.univ.filter fun l : Option L => Sum.inl l ∈ A)
    omega

/-- Zero-degeneracy: `cutFlow T (pertB a) e ≠ 0` for every spanning tree `T` and edge `e ∈ T`. -/
lemma cutFlow_pertB_ne_zero {a : L → ℕ} (hsum : ∑ i : L, a i ≤ Fintype.card R)
    {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree) {e : Option L × Option R} (he : e ∈ T) :
    cutFlow T (pertB a) e ≠ 0 := by
  have heps_pos : (0 : ℚ) < epsVal L := by
    unfold epsVal
    exact inv_pos.mpr (by exact_mod_cast Nat.pow_pos (by omega : 0 < 2))
  have heps_mul_lt : ∀ z : ℤ, 0 < z → z ≤ (2 ^ (Fintype.card L + 1) - 1 : ℕ) →
      epsVal L * (z : ℚ) < 1 := by
    intro z hz1 hz2
    unfold epsVal
    rw [inv_mul_lt_iff₀ (by exact_mod_cast Nat.pow_pos (by omega : 0 < 2)), mul_one]
    have hpow : (2 ^ (Fintype.card L + 1) - 1 : ℕ) < 2 ^ (Fintype.card L + 2) := by
      have h1 : 2 ^ (Fintype.card L + 2) = 2 * 2 ^ (Fintype.card L + 1) := by ring
      have h2 : 1 ≤ 2 ^ (Fintype.card L + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hz' : (z : ℚ) ≤ ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℚ) := by exact_mod_cast hz2
    have hpow' : ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℚ) < ((2 ^ (Fintype.card L + 2) : ℕ) : ℚ) := by
      exact_mod_cast hpow
    linarith
  have hdecomp : cutFlow T (pertB a) e =
      ((∑ v ∈ cutLeft T e, intB a v : ℤ) : ℚ) + epsVal L * ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) := by
    unfold cutFlow pertB
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum, Int.cast_sum]
  by_cases hnone : Sum.inr none ∈ cutLeft T e
  · have hnoneR : Sum.inr none ∉ cutRight T e :=
      Finset.disjoint_left.mp (cutLeft_disjoint_cutRight hT he) hnone
    by_cases hexL : ∃ l : Option L, Sum.inl l ∈ cutRight T e
    · have hR_ge : 1 ≤ ∑ v ∈ cutRight T e, epsF v := (epsF_cut_bounds (cutRight T e)).2.1 hnoneR hexL
      have hR_le : ∑ v ∈ cutRight T e, epsF v ≤ (2 ^ (Fintype.card L + 1) - 1 : ℕ) :=
        ((epsF_cut_bounds (cutRight T e)).1 hnoneR).2
      have hsum_eps : (∑ v ∈ cutLeft T e, epsF v) + (∑ v ∈ cutRight T e, epsF v) = 0 := by
        rw [← Finset.sum_union (cutLeft_disjoint_cutRight hT he), cutLeft_union_cutRight hT he]
        exact_mod_cast sum_epsF_eq_zero (L := L) (R := R)
      set k : ℤ := ∑ v ∈ cutLeft T e, intB a v
      set F_R : ℤ := ∑ v ∈ cutRight T e, epsF v
      have hFL : ∑ v ∈ cutLeft T e, epsF v = -F_R := by omega
      have hfrac_pos : 0 < epsVal L * (F_R : ℚ) := mul_pos heps_pos (by exact_mod_cast hR_ge)
      have hfrac_lt : epsVal L * (F_R : ℚ) < 1 := heps_mul_lt F_R (by omega) hR_le
      rw [hdecomp, hFL, Int.cast_neg, mul_neg]
      intro h0
      have hkeq : (k : ℚ) = epsVal L * (F_R : ℚ) := by linarith
      have hk_gt : (0 : ℤ) < k := by exact_mod_cast (hkeq ▸ hfrac_pos)
      have hk_lt : k < (1 : ℤ) := by exact_mod_cast (hkeq ▸ hfrac_lt)
      omega
    · push Not at hexL
      have hflip : cutFlow T (pertB a) e = - ∑ v ∈ cutRight T e, pertB a v := by
        unfold cutFlow
        have htot := Finset.sum_union (cutLeft_disjoint_cutRight hT he) (f := pertB a)
        rw [cutLeft_union_cutRight hT he, sum_pertB_eq_zero hsum] at htot
        linarith
      rw [hflip]
      have hR_val : ∑ v ∈ cutRight T e, pertB a v = - ((cutRight T e).card : ℚ) := by
        calc ∑ v ∈ cutRight T e, pertB a v
            = ∑ _v ∈ cutRight T e, (-1 : ℚ) := by
                refine Finset.sum_congr rfl fun v hv => ?_
                cases v with
                | inl l => exact absurd hv (hexL l)
                | inr r =>
                  cases r with
                  | none => exact absurd hv hnoneR
                  | some j => simp [pertB, intB, epsF]
          _ = - ((cutRight T e).card : ℚ) := by simp
      rw [hR_val, neg_neg]
      have hpos : 0 < (cutRight T e).card := Finset.card_pos.mpr ⟨Sum.inr e.2, inr_mem_cutRight T e⟩
      exact ne_of_gt (Nat.cast_pos.mpr hpos)
  · have hL_ge : 1 ≤ ∑ v ∈ cutLeft T e, epsF v :=
      (epsF_cut_bounds (cutLeft T e)).2.1 hnone ⟨e.1, inl_mem_cutLeft T e⟩
    have hL_le : ∑ v ∈ cutLeft T e, epsF v ≤ (2 ^ (Fintype.card L + 1) - 1 : ℕ) :=
      ((epsF_cut_bounds (cutLeft T e)).1 hnone).2
    set k : ℤ := ∑ v ∈ cutLeft T e, intB a v
    set F_L : ℤ := ∑ v ∈ cutLeft T e, epsF v
    have hfrac_pos : 0 < epsVal L * (F_L : ℚ) := mul_pos heps_pos (by exact_mod_cast hL_ge)
    have hfrac_lt : epsVal L * (F_L : ℚ) < 1 := heps_mul_lt F_L (by omega) hL_le
    rw [hdecomp]
    intro h0
    have hkeq : (-k : ℚ) = epsVal L * (F_L : ℚ) := by linarith
    have hk_gt : (0 : ℤ) < -k := by exact_mod_cast (hkeq ▸ hfrac_pos)
    have hk_lt : -k < (1 : ℤ) := by exact_mod_cast (hkeq ▸ hfrac_lt)
    omega

/-- Exact degree-positivity equivalence: `leftDeg T = a ↔ ∀ e ∈ T, 0 < cutFlow T (pertB a) e`. -/
lemma leftDeg_eq_iff_cutFlow_pos {a : L → ℕ} (hsum : ∑ i : L, a i ≤ Fintype.card R)
    {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree) :
    leftDeg T = a ↔ ∀ e ∈ T, 0 < cutFlow T (pertB a) e := by
  classical
  have heps_pos : (0 : ℚ) < epsVal L := by
    unfold epsVal
    exact inv_pos.mpr (by exact_mod_cast Nat.pow_pos (by omega : 0 < 2))
  have heps_bound : epsVal L * ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℚ) < 1 := by
    unfold epsVal
    rw [inv_mul_lt_iff₀ (by exact_mod_cast Nat.pow_pos (by omega : 0 < 2)), mul_one]
    have h1 : 2 ^ (Fintype.card L + 2) = 2 * 2 ^ (Fintype.card L + 1) := by ring
    have h2 : 1 ≤ 2 ^ (Fintype.card L + 1) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (show 2 ^ (Fintype.card L + 1) - 1 < 2 ^ (Fintype.card L + 2) by omega)
  have hparent_L : ∀ l : Option L,
      (Finset.univ.filter fun r : Option R => (l, r) ∈ T ∧ Sum.inr none ∉ cutLeft T (l, r)).card = 1 := by
    intro l
    obtain ⟨w, ⟨hadj, hreach⟩, huniq⟩ :=
      tree_incident_components_partition hT (Sum.inl l) (Sum.inr none) (by simp)
    cases w with
    | inl _ => exact False.elim hadj
    | inr r0 =>
      have hset : (Finset.univ.filter fun r : Option R => (l, r) ∈ T ∧ Sum.inr none ∉ cutLeft T (l, r)) = {r0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hrT, hnotL⟩
          have hR : Sum.inr none ∈ cutRight T (l, r) := by
            have hun := cutLeft_union_cutRight hT hrT
            have hmem : (Sum.inr none : Option L ⊕ Option R) ∈ cutLeft T (l, r) ∪ cutRight T (l, r) := by
              rw [hun]; exact Finset.mem_univ _
            exact (Finset.mem_union.mp hmem).resolve_left hnotL
          have hw := huniq (Sum.inr r) ⟨hrT, by rw [← bipGraph_erase T (l, r)]; exact (mem_cutRight T _ _).mp hR⟩
          exact Sum.inr.inj hw
        · rintro rfl
          refine ⟨hadj, fun hL => ?_⟩
          have hR : Sum.inr none ∈ cutRight T (l, r) := (mem_cutRight T _ _).mpr (by rw [bipGraph_erase T (l, r)]; exact hreach)
          exact Finset.disjoint_left.mp (cutLeft_disjoint_cutRight hT hadj) hL hR
      rw [hset, Finset.card_singleton]
  have hparent_R : ∀ j : R,
      (Finset.univ.filter fun l : Option L => (l, some j) ∈ T ∧ Sum.inr none ∈ cutLeft T (l, some j)).card = 1 := by
    intro j
    obtain ⟨w, ⟨hadj, hreach⟩, huniq⟩ :=
      tree_incident_components_partition hT (Sum.inr (some j)) (Sum.inr none) (by simp)
    cases w with
    | inr _ => exact False.elim hadj
    | inl l0 =>
      have hset : (Finset.univ.filter fun l : Option L => (l, some j) ∈ T ∧ Sum.inr none ∈ cutLeft T (l, some j)) = {l0} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hlT, hL⟩
          have hswap : s(Sum.inr (some j), Sum.inl l) = s(Sum.inl l, Sum.inr (some j)) := Sym2.eq_swap
          have hw := huniq (Sum.inl l) ⟨hlT, by rw [hswap, ← bipGraph_erase T (l, some j)]; exact (mem_cutLeft T _ _).mp hL⟩
          exact Sum.inl.inj hw
        · rintro rfl
          have hswap : s(Sum.inr (some j), Sum.inl l) = s(Sum.inl l, Sum.inr (some j)) := Sym2.eq_swap
          exact ⟨hadj, (mem_cutLeft T _ _).mpr (by rw [bipGraph_erase T (l, some j), ← hswap]; exact hreach)⟩
      rw [hset, Finset.card_singleton]
  let kStar : Option L × Option R → ℚ := fun e => if Sum.inr none ∈ cutLeft T e then 1 else 0
  have hsum_L_kStar : ∀ l : Option L,
      ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ T), kStar (l, r) =
        ((Finset.univ.filter (fun r : Option R => (l, r) ∈ T)).card - 1 : ℕ) := by
    intro l
    dsimp [kStar]
    rw [Finset.sum_boole]
    have hsplit : (Finset.univ.filter fun r : Option R => (l, r) ∈ T).card =
        ((Finset.univ.filter fun r : Option R => (l, r) ∈ T).filter fun r => Sum.inr none ∈ cutLeft T (l, r)).card +
        ((Finset.univ.filter fun r : Option R => (l, r) ∈ T).filter fun r => Sum.inr none ∉ cutLeft T (l, r)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
    have hneg : ((Finset.univ.filter fun r : Option R => (l, r) ∈ T).filter fun r => Sum.inr none ∉ cutLeft T (l, r)).card = 1 := by
      rw [Finset.filter_filter]; exact hparent_L l
    rw [hneg] at hsplit
    exact_mod_cast (show ((Finset.univ.filter fun r : Option R => (l, r) ∈ T).filter fun r =>
      Sum.inr none ∈ cutLeft T (l, r)).card = (Finset.univ.filter fun r : Option R => (l, r) ∈ T).card - 1 by omega)
  have hsum_R_kStar : ∀ r : Option R,
      ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T), kStar (l, r) = - (intB a (Sum.inr r) : ℚ) := by
    intro r
    cases r with
    | none =>
      simp only [intB, Int.cast_zero, neg_zero]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hlT : (l, none) ∈ T := (Finset.mem_filter.mp hl).2
      have hnot : Sum.inr none ∉ cutLeft T (l, none) :=
        Finset.disjoint_right.mp (cutLeft_disjoint_cutRight hT hlT) (inr_mem_cutRight T (l, none))
      simp [kStar, hnot]
    | some j =>
      simp only [intB, Int.cast_neg, Int.cast_one, neg_neg]
      dsimp [kStar]
      rw [Finset.sum_boole, Finset.filter_filter, hparent_R j]
      simp
  constructor
  · intro hdeg e he
    have hdeg_none : (Finset.univ.filter fun r : Option R => (none, r) ∈ T).card - 1 =
        Fintype.card R - ∑ i : L, a i := by
      have hTcard := hT.ncard_edgeSet_add_one
      rw [bipGraph_ncard_edgeSet, Nat.card_eq_fintype_card, Fintype.card_sum,
        Fintype.card_option, Fintype.card_option] at hTcard
      have hsum_deg : ∑ l : Option L, (Finset.univ.filter fun r : Option R => (l, r) ∈ T).card = T.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
        · intro ⟨l, r⟩ hp; rw [Finset.mem_sigma, Finset.mem_filter] at hp; exact hp.2.2
        · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ h; cases h; rfl
        · intro ⟨l, r⟩ he'; exact ⟨⟨l, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ l,
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, he'⟩⟩, rfl⟩
      rw [Fintype.sum_option] at hsum_deg
      have hge1 : ∀ l : Option L, 1 ≤ (Finset.univ.filter fun r : Option R => (l, r) ∈ T).card := fun l => by
        have h1 := hparent_L l
        have hsub : Finset.univ.filter (fun r => (l, r) ∈ T ∧ Sum.inr none ∉ cutLeft T (l, r)) ⊆
            Finset.univ.filter (fun r => (l, r) ∈ T) := fun r hr =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩
        have := Finset.card_le_card hsub; omega
      have hsum_some : ∑ i : L, (Finset.univ.filter fun r : Option R => (some i, r) ∈ T).card =
          (∑ i : L, a i) + Fintype.card L := by
        have h1 : ∑ i : L, (Finset.univ.filter fun r : Option R => (some i, r) ∈ T).card =
            ∑ i : L, (a i + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdi : leftDeg T i = a i := congr_fun hdeg i
          have hp := hge1 (some i)
          unfold leftDeg at hdi; omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have h0 := hge1 none
      omega
    have hk_eq : cutFlow T (fun v => (intB a v : ℚ)) e = kStar e := by
      symm
      refine eq_cutFlow_of_conserve hT (fun v => (intB a v : ℚ)) kStar (fun l => ?_) hsum_R_kStar he
      rw [hsum_L_kStar l]
      cases l with
      | none => simp [intB, hdeg_none]
      | some i =>
        have hdi : leftDeg T i = a i := congr_fun hdeg i
        simpa [intB, leftDeg] using congr_arg (Nat.cast (R := ℚ)) hdi
    have hdecomp : cutFlow T (pertB a) e =
        cutFlow T (fun v => (intB a v : ℚ)) e + epsVal L * ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) := by
      unfold cutFlow pertB
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum]
    rw [hdecomp, hk_eq]
    by_cases hnone : Sum.inr none ∈ cutLeft T e
    · simp only [kStar, hnone, ↓reduceIte]
      have hlow := ((epsF_cut_bounds (cutLeft T e)).2.2 hnone).1
      have hlowQ : -((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℚ) ≤ ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) := by
        exact_mod_cast hlow
      have hmul : -(epsVal L * ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℚ)) ≤
          epsVal L * ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) := by
        nlinarith [heps_pos]
      linarith
    · simp only [kStar, hnone, ↓reduceIte, zero_add]
      have hposF := (epsF_cut_bounds (cutLeft T e)).2.1 hnone ⟨e.1, inl_mem_cutLeft T e⟩
      exact mul_pos heps_pos (by exact_mod_cast hposF)
  · intro hpos
    have hk_ge : ∀ e ∈ T, kStar e ≤ cutFlow T (fun v => (intB a v : ℚ)) e := by
      intro e he
      have hpe := hpos e he
      have hdecomp : cutFlow T (pertB a) e =
          ((∑ v ∈ cutLeft T e, intB a v : ℤ) : ℚ) + epsVal L * ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) := by
        unfold cutFlow pertB
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum, Int.cast_sum]
      have hcf_int : cutFlow T (fun v => (intB a v : ℚ)) e = ((∑ v ∈ cutLeft T e, intB a v : ℤ) : ℚ) := by
        unfold cutFlow; rw [Int.cast_sum]
      rw [hcf_int]
      by_cases hnone : Sum.inr none ∈ cutLeft T e
      · simp only [kStar, hnone, ↓reduceIte]
        have hF_le0 := ((epsF_cut_bounds (cutLeft T e)).2.2 hnone).2
        have hFQ : epsVal L * ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos heps_pos.le (by exact_mod_cast hF_le0)
        have hk_pos : (0 : ℤ) < ∑ v ∈ cutLeft T e, intB a v := by
          exact_mod_cast (show (0 : ℚ) < ((∑ v ∈ cutLeft T e, intB a v : ℤ) : ℚ) by linarith)
        exact_mod_cast (show (1 : ℤ) ≤ ∑ v ∈ cutLeft T e, intB a v by omega)
      · simp only [kStar, hnone, ↓reduceIte]
        have hF_le := ((epsF_cut_bounds (cutLeft T e)).1 hnone).2
        have hFQ : epsVal L * ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) < 1 := by
          have : ((∑ v ∈ cutLeft T e, epsF v : ℤ) : ℚ) ≤ ((2 ^ (Fintype.card L + 1) - 1 : ℕ) : ℚ) := by
            exact_mod_cast hF_le
          nlinarith [heps_pos, heps_bound]
        have hk_gt : (-1 : ℤ) < ∑ v ∈ cutLeft T e, intB a v := by
          exact_mod_cast (show (-1 : ℚ) < ((∑ v ∈ cutLeft T e, intB a v : ℤ) : ℚ) by linarith)
        exact_mod_cast (show (0 : ℤ) ≤ ∑ v ∈ cutLeft T e, intB a v by omega)
    have hk_eq : ∀ e ∈ T, cutFlow T (fun v => (intB a v : ℚ)) e = kStar e := by
      intro e he
      have hR_eq : ∑ l ∈ Finset.univ.filter (fun l => (l, e.2) ∈ T),
          (cutFlow T (fun v => (intB a v : ℚ)) (l, e.2) - kStar (l, e.2)) = 0 := by
        rw [Finset.sum_sub_distrib, cutFlow_conserve_right hT _ (sum_intB_eq_zero hsum) e.2,
          hsum_R_kStar e.2, sub_self]
      have hterm0 : cutFlow T (fun v => (intB a v : ℚ)) (e.1, e.2) - kStar (e.1, e.2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l hl =>
          sub_nonneg.mpr (hk_ge (l, e.2) (Finset.mem_filter.mp hl).2)).mp hR_eq e.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, he⟩)
      linarith
    ext i
    have hL_eq : ∑ r ∈ Finset.univ.filter (fun r => (some i, r) ∈ T),
        cutFlow T (fun v => (intB a v : ℚ)) (some i, r) = (a i : ℚ) := by
      simpa [intB] using cutFlow_conserve_left hT _ (sum_intB_eq_zero hsum) (some i)
    have hL_kStar : ∑ r ∈ Finset.univ.filter (fun r => (some i, r) ∈ T),
        cutFlow T (fun v => (intB a v : ℚ)) (some i, r) = (leftDeg T i : ℚ) := by
      calc ∑ r ∈ Finset.univ.filter (fun r => (some i, r) ∈ T),
            cutFlow T (fun v => (intB a v : ℚ)) (some i, r)
          = ∑ r ∈ Finset.univ.filter (fun r => (some i, r) ∈ T), kStar (some i, r) :=
            Finset.sum_congr rfl fun r hr => hk_eq (some i, r) (Finset.mem_filter.mp hr).2
        _ = (leftDeg T i : ℚ) := by simpa [leftDeg] using hsum_L_kStar (some i)
    exact_mod_cast hL_kStar.symm.trans hL_eq

/-- Hall initial spanning tree `T₀ ⊆ extEdges adj` with `leftDeg T₀ = a` for any `a ∈ D(adj)`. -/
lemma exists_spanning_tree_with_leftDeg (adj : L → Finset R) {a : L → ℕ}
    (ha : a ∈ genDraconianFinset adj) :
    ∃ T ⊆ extEdges adj, (bipGraph T).IsTree ∧ leftDeg T = a := by
  classical
  rw [mem_genDraconianFinset] at ha
  have hhall : ∀ S : Finset (Σ i : L, Fin (a i)),
      S.card ≤ (S.biUnion fun u => adj u.1).card := by
    intro S
    let A : Finset L := S.image Sigma.fst
    calc S.card
        ≤ (A.sigma fun i => (Finset.univ : Finset (Fin (a i)))).card :=
          Finset.card_le_card fun u hu => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
      _ = ∑ i ∈ A, a i := by simp [Finset.card_sigma]
      _ ≤ (A.biUnion adj).card := ha A
      _ = (S.biUnion fun u => adj u.1).card := by
          congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_image, A]
          exact ⟨fun ⟨i, ⟨u, hu, heq⟩, hj⟩ => ⟨u, hu, heq ▸ hj⟩, fun ⟨u, hu, hj⟩ => ⟨u.1, ⟨u, hu, rfl⟩, hj⟩⟩
  obtain ⟨g, hginj, hgmem⟩ := Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun u : Σ i : L, Fin (a i) => adj u.1) |>.mp hhall
  let matchImg : Finset R := Finset.univ.image g
  let T : Finset (Option L × Option R) :=
    (Finset.univ.image fun l : Option L => (l, (none : Option R))) ∪
      ((Finset.univ : Finset (Σ i : L, Fin (a i))).image fun u => (some u.1, some (g u))) ∪
      ((Finset.univ \ matchImg).image fun j : R => ((none : Option L), some j))
  have hT_sub : T ⊆ extEdges adj := by
    intro ⟨l, r⟩ hmem
    simp only [T, extEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hmem ⊢
    rcases hmem with (⟨_, h⟩ | ⟨u, h⟩) | ⟨j, _, h⟩
    · cases h; cases l <;> rfl
    · cases h; simpa using hgmem u
    · cases h; rfl
  have hT_conn : (bipGraph T).Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have htoRoot : ∀ x : Option L ⊕ Option R, (bipGraph T).Reachable x (Sum.inr none) := by
      intro x
      cases x with
      | inl l => exact (show (bipGraph T).Adj (Sum.inl l) (Sum.inr none) by simp [bipGraph, T]).reachable
      | inr r =>
        cases r with
        | none => exact SimpleGraph.Reachable.refl _
        | some j =>
          by_cases hj : j ∈ matchImg
          · rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
            have h1 : (bipGraph T).Adj (Sum.inr (some (g u))) (Sum.inl (some u.1)) := by
              simp only [bipGraph, T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              left; right; exact ⟨u, rfl⟩
            have h2 : (bipGraph T).Adj (Sum.inl (some u.1)) (Sum.inr none) := by simp [bipGraph, T]
            exact h1.reachable.trans h2.reachable
          · have h1 : (bipGraph T).Adj (Sum.inr (some j)) (Sum.inl none) := by
              simp only [bipGraph, T, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
                Finset.mem_univ, true_and]
              right; exact ⟨j, hj, rfl⟩
            have h2 : (bipGraph T).Adj (Sum.inl none) (Sum.inr none) := by simp [bipGraph, T]
            exact h1.reachable.trans h2.reachable
    exact (htoRoot u).trans (htoRoot v).symm
  have hdisj12 : Disjoint (Finset.univ.image fun l : Option L => (l, (none : Option R)))
      ((Finset.univ : Finset (Σ i : L, Fin (a i))).image fun u => (some u.1, some (g u))) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hdisj123 : Disjoint ((Finset.univ.image fun l : Option L => (l, (none : Option R))) ∪
      ((Finset.univ : Finset (Σ i : L, Fin (a i))).image fun u => (some u.1, some (g u))))
      ((Finset.univ \ matchImg).image fun j : R => ((none : Option L), some j)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, Prod.mk.injEq,
      reduceCtorEq, and_false, false_and, exists_false, or_self] at h1
  have hT_card : T.card = Fintype.card L + Fintype.card R + 1 := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => hginj (Option.some.inj (Prod.mk.inj h).2)),
      Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj (Prod.mk.inj h).2)]
    have hmatch_card : matchImg.card = Fintype.card (Σ i : L, Fin (a i)) :=
      Finset.card_image_of_injective _ hginj
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_univ,
      Finset.card_univ, Fintype.card_option, hmatch_card]
    have hle : Fintype.card (Σ i : L, Fin (a i)) ≤ Fintype.card R := by
      rw [← hmatch_card]; exact Finset.card_le_univ _
    omega
  have hT_tree : (bipGraph T).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT_conn, ?_⟩
    rw [Nat.card_coe_set_eq, bipGraph_ncard_edgeSet, hT_card,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option]
    omega
  have hT_deg : leftDeg T = a := by
    ext i; unfold leftDeg
    have hset : (Finset.univ.filter fun r : Option R => (some i, r) ∈ T) =
        insert (none : Option R) ((Finset.univ : Finset (Fin (a i))).image fun r => some (g ⟨i, r⟩)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
        T, Finset.mem_union, Finset.mem_sdiff, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
        exists_false, or_false]
      constructor
      · rintro (⟨l, _, h2⟩ | ⟨⟨i', k⟩, h1, h2⟩)
        · left; exact h2.symm
        · right; cases Option.some.inj h1; exact ⟨k, h2⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · left; exact ⟨some i, rfl, rfl⟩
        · right; exact ⟨⟨i, k⟩, rfl, rfl⟩
    rw [hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun k1 k2 h => by
        have := hginj (Option.some.inj h); exact eq_of_heq (Sigma.mk.inj_iff.mp this).2)]
    simp
  exact ⟨T, hT_sub, hT_tree, hT_deg⟩

/-- `w`-regular spanning tree of `extEdges adj`. -/
def IsWRegularTree (adj : L → Finset R) (w : Option L × Option R → ℚ)
    (T : Finset (Option L × Option R)) : Prop :=
  T ⊆ extEdges adj ∧ (bipGraph T).IsTree ∧
    ∃ (u : Option L → ℚ) (v : Option R → ℚ),
      (∀ e ∈ T, u e.1 + v e.2 = w e) ∧ (∀ e ∈ extEdges adj, u e.1 + v e.2 ≤ w e)

/-- Existence and uniqueness of a `w`-regular spanning tree with left degree `a ∈ D(adj)`
via `Finset.exists_min_image` single cycle-swap contradiction and weak LP duality. -/
theorem existsUnique_wRegularTree (adj : L → Finset R) (idx : Option L × Option R ↪ ℕ)
    {a : L → ℕ} (ha : a ∈ genDraconianFinset adj) :
    ∃! T : Finset (Option L × Option R),
      IsWRegularTree adj (fun e => (3 : ℚ) ^ idx e) T ∧ leftDeg T = a := by
  classical
  let w : Option L × Option R → ℚ := fun e => (3 : ℚ) ^ idx e
  have hsum : ∑ i : L, a i ≤ Fintype.card R :=
    le_trans ((mem_genDraconianFinset adj a).mp ha Finset.univ) (Finset.card_le_univ _)
  let Fa : Finset (Finset (Option L × Option R)) :=
    (extEdges adj).powerset.filter fun T => (bipGraph T).IsTree ∧ leftDeg T = a
  have hFa_ne : Fa.Nonempty := by
    obtain ⟨T0, hsub0, htree0, hdeg0⟩ := exists_spanning_tree_with_leftDeg adj ha
    exact ⟨T0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub0, htree0, hdeg0⟩⟩
  let cost : Finset (Option L × Option R) → ℚ := fun T => ∑ e ∈ T, w e * cutFlow T (pertB a) e
  obtain ⟨Tmin, hTmin_mem, hTmin_le⟩ := Finset.exists_min_image Fa cost hFa_ne
  have hTmin_sub : Tmin ⊆ extEdges adj := Finset.mem_powerset.mp (Finset.mem_filter.mp hTmin_mem).1
  have hTmin_tree : (bipGraph Tmin).IsTree := (Finset.mem_filter.mp hTmin_mem).2.1
  have hTmin_deg : leftDeg Tmin = a := (Finset.mem_filter.mp hTmin_mem).2.2
  have hTmin_pos : ∀ e ∈ Tmin, 0 < cutFlow Tmin (pertB a) e :=
    (leftDeg_eq_iff_cutFlow_pos hsum hTmin_tree).mp hTmin_deg
  have hTmin_reg : IsWRegularTree adj w Tmin := by
    refine ⟨hTmin_sub, hTmin_tree, fun l => treePot hTmin_tree w (Sum.inl l),
      fun r => treePot hTmin_tree w (Sum.inr r), fun e he => treePot_add_eq hTmin_tree w he, ?_⟩
    intro e_in he_in
    by_cases hmem : e_in ∈ Tmin
    · exact le_of_eq (treePot_add_eq hTmin_tree w hmem)
    · by_contra hgt
      push Not at hgt
      set p := (hTmin_tree.existsUnique_path (Sum.inl e_in.1) (Sum.inr e_in.2)).choose
      have hp := (hTmin_tree.existsUnique_path (Sum.inl e_in.1) (Sum.inr e_in.2)).choose_spec.1
      let Bset : Finset (Option L × Option R) := Tmin.filter fun e => walkFlow 1 p e = -1
      have hBset_ne : Bset.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcons := walkFlow_conserve_left 1 p e_in.1
        simp only [↓reduceIte, reduceCtorEq, add_zero] at hcons
        have hnonneg : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r => (e_in.1, r) ∈ Tmin), walkFlow 1 p (e_in.1, r) := by
          refine Finset.sum_nonneg fun r hr => ?_
          rcases walkFlow_one_values_of_isTrail p hp.isTrail (e_in.1, r) with h0 | h1 | hm1
          · linarith
          · linarith
          · exfalso
            have hmemB : (e_in.1, r) ∈ Bset := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, hm1⟩
            rw [hempty] at hmemB; exact Finset.notMem_empty _ hmemB
        linarith
      obtain ⟨e_out, he_out_mem, he_out_min⟩ :=
        Finset.exists_min_image Bset (fun e => cutFlow Tmin (pertB a) e) hBset_ne
      have he_out_T : e_out ∈ Tmin := (Finset.mem_filter.mp he_out_mem).1
      have he_out_wf : walkFlow 1 p e_out = -1 := (Finset.mem_filter.mp he_out_mem).2
      have hθ_pos : 0 < cutFlow Tmin (pertB a) e_out := hTmin_pos e_out he_out_T
      set θ : ℚ := cutFlow Tmin (pertB a) e_out
      have h_on_path : s(Sum.inl e_out.1, Sum.inr e_out.2) ∈ p.edges := by
        by_contra hnot
        have h0 := walkFlow_eq_zero_of_not_mem_edges 1 p hnot
        linarith
      let T' : Finset (Option L × Option R) := insert e_in (Tmin.erase e_out)
      have hT'_tree : (bipGraph T').IsTree :=
        isTree_insert_erase_of_mem_path hTmin_tree hmem he_out_T h_on_path
      have hT'_sub : T' ⊆ extEdges adj := by
        intro e he; rw [Finset.mem_insert, Finset.mem_erase] at he
        rcases he with rfl | ⟨_, h2⟩
        · exact he_in
        · exact hTmin_sub h2
      let g' : Option L × Option R → ℚ := fun e =>
        if e = e_in then θ else cutFlow Tmin (pertB a) e + walkFlow θ p e
      have hg'_out : g' e_out = 0 := by
        have hne : e_out ≠ e_in := fun h => hmem (h ▸ he_out_T)
        simp only [g', hne, ↓reduceIte]
        rw [walkFlow_scale, he_out_wf]; ring
      have hg'_conserveL : ∀ l : Option L,
          ∑ r ∈ Finset.univ.filter (fun r : Option R => (l, r) ∈ T'), g' (l, r) =
            pertB (R := R) a (Sum.inl l) := by
        intro l
        have hsum_big : ∑ r ∈ Finset.univ.filter (fun r : Option R => (l, r) ∈ T'), g' (l, r) =
            ∑ r ∈ Finset.univ.filter (fun r : Option R => (l, r) ∈ insert e_in Tmin), g' (l, r) := by
          refine Finset.sum_subset ?_ ?_
          · intro r hr; rw [Finset.mem_filter] at hr ⊢
            refine ⟨Finset.mem_univ r, ?_⟩
            rw [Finset.mem_insert, Finset.mem_erase] at hr
            rcases hr.2 with rfl | ⟨_, hm⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hm
          · intro r hr hnot
            rw [Finset.mem_filter] at hr hnot
            have heq_out : (l, r) = e_out := by
              by_contra hne
              refine hnot ⟨Finset.mem_univ r, ?_⟩
              rw [Finset.mem_insert] at hr
              rcases hr.2 with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne, h2⟩))
            rw [heq_out]; exact hg'_out
        rw [hsum_big]
        have hstep : ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ insert e_in Tmin), g' (l, r) =
            (if l = e_in.1 then θ else 0) +
            ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ Tmin),
              (cutFlow Tmin (pertB a) (l, r) + walkFlow θ p (l, r)) := by
          by_cases hl : l = e_in.1
          · subst hl
            have hset : (Finset.univ.filter fun r => (e_in.1, r) ∈ insert e_in Tmin) =
                insert e_in.2 (Finset.univ.filter fun r => (e_in.1, r) ∈ Tmin) := by
              ext r; simp [Prod.ext_iff]
            have hnot : e_in.2 ∉ Finset.univ.filter (fun r => (e_in.1, r) ∈ Tmin) := by simp [hmem]
            rw [hset, Finset.sum_insert hnot]; simp only [↓reduceIte, g', Prod.mk.eta]
            congr 1
            refine Finset.sum_congr rfl fun r hr => ?_
            have hne : (e_in.1, r) ≠ e_in := fun h => hmem (h ▸ (Finset.mem_filter.mp hr).2)
            simp [hne]
          · simp only [hl, ↓reduceIte, zero_add]
            have hset : (Finset.univ.filter fun r => (l, r) ∈ insert e_in Tmin) =
                Finset.univ.filter fun r => (l, r) ∈ Tmin := by
              ext r; have hne : (l, r) ≠ e_in := fun h => hl (congr_arg Prod.fst h); simp [hne]
            rw [hset]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hne : (l, r) ≠ e_in := fun h => hl (congr_arg Prod.fst h)
            simp [g', hne]
        rw [hstep, Finset.sum_add_distrib, cutFlow_conserve_left hTmin_tree _ (sum_pertB_eq_zero hsum),
          walkFlow_conserve_left θ p l]
        by_cases hl : l = e_in.1
        · subst hl; simp
        · have hl' : e_in.1 ≠ l := Ne.symm hl; simp [hl, hl']
      have hg'_conserveR : ∀ r : Option R,
          ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T'), g' (l, r) = - pertB a (Sum.inr r) := by
        intro r
        have hsum_big : ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T'), g' (l, r) =
            ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ insert e_in Tmin), g' (l, r) := by
          refine Finset.sum_subset ?_ ?_
          · intro l hl; rw [Finset.mem_filter] at hl ⊢
            refine ⟨Finset.mem_univ l, ?_⟩
            rw [Finset.mem_insert, Finset.mem_erase] at hl
            rcases hl.2 with rfl | ⟨_, hm⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hm
          · intro l hl hnot
            rw [Finset.mem_filter] at hl hnot
            have heq_out : (l, r) = e_out := by
              by_contra hne
              refine hnot ⟨Finset.mem_univ l, ?_⟩
              rw [Finset.mem_insert] at hl
              rcases hl.2 with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne, h2⟩))
            rw [heq_out]; exact hg'_out
        rw [hsum_big]
        have hstep : ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ insert e_in Tmin), g' (l, r) =
            (if r = e_in.2 then θ else 0) +
            ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ Tmin),
              (cutFlow Tmin (pertB a) (l, r) + walkFlow θ p (l, r)) := by
          by_cases hr : r = e_in.2
          · subst hr
            have hset : (Finset.univ.filter fun l => (l, e_in.2) ∈ insert e_in Tmin) =
                insert e_in.1 (Finset.univ.filter fun l => (l, e_in.2) ∈ Tmin) := by
              ext l; simp [Prod.ext_iff]
            have hnot : e_in.1 ∉ Finset.univ.filter (fun l => (l, e_in.2) ∈ Tmin) := by simp [hmem]
            rw [hset, Finset.sum_insert hnot]; simp only [↓reduceIte, g', Prod.mk.eta]
            congr 1
            refine Finset.sum_congr rfl fun l hl => ?_
            have hne : (l, e_in.2) ≠ e_in := fun h => hmem (h ▸ (Finset.mem_filter.mp hl).2)
            simp [hne]
          · simp only [hr, ↓reduceIte, zero_add]
            have hset : (Finset.univ.filter fun l => (l, r) ∈ insert e_in Tmin) =
                Finset.univ.filter fun l => (l, r) ∈ Tmin := by
              ext l; have hne : (l, r) ≠ e_in := fun h => hr (congr_arg Prod.snd h); simp [hne]
            rw [hset]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hne : (l, r) ≠ e_in := fun h => hr (congr_arg Prod.snd h)
            simp [g', hne]
        rw [hstep, Finset.sum_add_distrib, cutFlow_conserve_right hTmin_tree _ (sum_pertB_eq_zero hsum),
          walkFlow_conserve_right θ p r]
        by_cases hr : r = e_in.2
        · subst hr; simp
        · have hr' : e_in.2 ≠ r := Ne.symm hr; simp [hr, hr']
      have hflow_T' : ∀ e ∈ T', cutFlow T' (pertB a) e = g' e := fun e he =>
        (eq_cutFlow_of_conserve hT'_tree (pertB a) g' hg'_conserveL hg'_conserveR he).symm
      have hT'_pos : ∀ e ∈ T', 0 < cutFlow T' (pertB a) e := by
        intro e he
        have hne0 := cutFlow_pertB_ne_zero hsum hT'_tree he
        rw [hflow_T' e he] at hne0 ⊢
        have hge0 : 0 ≤ g' e := by
          dsimp [g']
          split_ifs with heq
          · exact hθ_pos.le
          · have heT : e ∈ Tmin := Finset.mem_of_mem_erase ((Finset.mem_insert.mp he).resolve_left heq)
            rw [walkFlow_scale]
            rcases walkFlow_one_values_of_isTrail p hp.isTrail e with h0 | h1 | hm1
            · rw [h0]; linarith [hTmin_pos e heT]
            · rw [h1]; linarith [hTmin_pos e heT]
            · rw [hm1]
              have hle := he_out_min e (Finset.mem_filter.mpr ⟨heT, hm1⟩)
              linarith
        exact lt_of_le_of_ne hge0 hne0.symm
      have hT'_deg : leftDeg T' = a := (leftDeg_eq_iff_cutFlow_pos hsum hT'_tree).mpr hT'_pos
      have hT'_mem : T' ∈ Fa := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'_sub, hT'_tree, hT'_deg⟩
      have hcost_eq : cost T' = cost Tmin + θ * (w e_in - (treePot hTmin_tree w (Sum.inl e_in.1) +
          treePot hTmin_tree w (Sum.inr e_in.2))) := by
        dsimp [cost]
        have h1 : ∑ e ∈ T', w e * cutFlow T' (pertB a) e = ∑ e ∈ T', w e * g' e :=
          Finset.sum_congr rfl fun e he => by rw [hflow_T' e he]
        have h2 : ∑ e ∈ T', w e * g' e = ∑ e ∈ insert e_in Tmin, w e * g' e := by
          refine Finset.sum_subset ?_ ?_
          · intro e he; rw [Finset.mem_insert, Finset.mem_erase] at he
            rcases he with rfl | ⟨_, hm⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hm
          · intro e he hnot
            have heq : e = e_out := by
              by_contra hne
              refine hnot ?_
              rw [Finset.mem_insert] at he
              rcases he with rfl | hm
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hm⟩)
            rw [heq, hg'_out, mul_zero]
        rw [h1, h2, Finset.sum_insert hmem]
        have h3 : ∑ e ∈ Tmin, w e * g' e =
            (∑ e ∈ Tmin, w e * cutFlow Tmin (pertB a) e) + ∑ e ∈ Tmin, w e * walkFlow θ p e := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e he => ?_
          have hne : e ≠ e_in := fun h => hmem (h ▸ he)
          simp only [g', hne, ↓reduceIte]; ring
        rw [h3, walkFlow_weighted_sum w θ p]
        dsimp only
        rw [walkAltWeight_eq_treePot hTmin_tree w p]
        dsimp only
        simp only [g', ↓reduceIte]; ring
      have hle_min := hTmin_le T' hT'_mem
      nlinarith
  refine ⟨Tmin, ⟨hTmin_reg, hTmin_deg⟩, ?_⟩
  rintro T2 ⟨⟨hT2_sub, hT2_tree, u2, v2, hu2_eq, hu2_le⟩, hT2_deg⟩
  have hT2_pos : ∀ e ∈ T2, 0 < cutFlow T2 (pertB a) e :=
    (leftDeg_eq_iff_cutFlow_pos hsum hT2_tree).mp hT2_deg
  have hdual : ∀ (Ta Tb : Finset (Option L × Option R)) (hTa : (bipGraph Ta).IsTree)
      (hTb : (bipGraph Tb).IsTree) (u : Option L → ℚ) (v : Option R → ℚ),
      (∀ e ∈ Ta, u e.1 + v e.2 = w e) → (∀ e ∈ Tb, u e.1 + v e.2 ≤ w e) →
      (∀ e ∈ Tb, 0 < cutFlow Tb (pertB a) e) →
      cost Ta ≤ cost Tb ∧ (cost Ta = cost Tb → ∀ e ∈ Tb, u e.1 + v e.2 = w e) := by
    intro Ta Tb hTa hTb u v hEq hLe hPos
    have hpot_sum : ∀ (Tx : Finset (Option L × Option R)) (hTx : (bipGraph Tx).IsTree),
        ∑ e ∈ Tx, (u e.1 + v e.2) * cutFlow Tx (pertB a) e =
          (∑ l : Option L, u l * pertB (R := R) a (Sum.inl l)) +
          ∑ r : Option R, v r * (- pertB (R := R) a (Sum.inr r)) := by
      intro Tx hTx
      have hsplit : ∑ e ∈ Tx, (u e.1 + v e.2) * cutFlow Tx (pertB a) e =
          (∑ e ∈ Tx, u e.1 * cutFlow Tx (pertB a) e) + ∑ e ∈ Tx, v e.2 * cutFlow Tx (pertB a) e := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      congr 1
      · calc ∑ e ∈ Tx, u e.1 * cutFlow Tx (pertB a) e
            = ∑ l : Option L, ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ Tx),
                u l * cutFlow Tx (pertB a) (l, r) := by
                rw [Finset.sum_sigma']
                refine Finset.sum_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_ ?_
                · intro ⟨l, r⟩ he; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ l, Finset.mem_filter.mpr ⟨Finset.mem_univ r, he⟩⟩
                · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ h; cases h; rfl
                · intro ⟨l, r⟩ hp; rw [Finset.mem_sigma, Finset.mem_filter] at hp; exact ⟨(l, r), hp.2.2, rfl⟩
                · intro ⟨l, r⟩ _; rfl
          _ = ∑ l : Option L, u l * pertB (R := R) a (Sum.inl l) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [← Finset.mul_sum, cutFlow_conserve_left hTx _ (sum_pertB_eq_zero hsum)]
      · calc ∑ e ∈ Tx, v e.2 * cutFlow Tx (pertB a) e
            = ∑ r : Option R, ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ Tx),
                v r * cutFlow Tx (pertB a) (l, r) := by
                rw [Finset.sum_sigma']
                refine Finset.sum_bij (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_ ?_
                · intro ⟨l, r⟩ he; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ l, he⟩⟩
                · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ h; cases h; rfl
                · intro ⟨r, l⟩ hp; rw [Finset.mem_sigma, Finset.mem_filter] at hp; exact ⟨(l, r), hp.2.2, rfl⟩
                · intro ⟨l, r⟩ _; rfl
          _ = ∑ r : Option R, v r * (- pertB (R := R) a (Sum.inr r)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [← Finset.mul_sum, cutFlow_conserve_right hTx _ (sum_pertB_eq_zero hsum)]
    have hca : cost Ta = ∑ e ∈ Tb, (u e.1 + v e.2) * cutFlow Tb (pertB a) e := by
      dsimp [cost]
      rw [Finset.sum_congr rfl (fun e he => by rw [← hEq e he]), hpot_sum Ta hTa, ← hpot_sum Tb hTb]
    refine ⟨?_, ?_⟩
    · rw [hca]; exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hLe e he) (hPos e he).le
    · intro heq e he
      have hdiff : ∑ e' ∈ Tb, (w e' - (u e'.1 + v e'.2)) * cutFlow Tb (pertB a) e' = 0 := by
        have : ∑ e' ∈ Tb, (w e' - (u e'.1 + v e'.2)) * cutFlow Tb (pertB a) e' =
            cost Tb - ∑ e' ∈ Tb, (u e'.1 + v e'.2) * cutFlow Tb (pertB a) e' := by
          dsimp [cost]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, ← hca, heq, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' =>
        mul_nonneg (sub_nonneg.mpr (hLe e' he')) (hPos e' he').le).mp hdiff e he
      have h0 : w e - (u e.1 + v e.2) = 0 := (mul_eq_zero.mp hterm).resolve_right (ne_of_gt (hPos e he))
      linarith
  rcases hTmin_reg.2.2 with ⟨u1, v1, hu1_eq, hu1_le⟩
  have h12 := hdual Tmin T2 hTmin_tree hT2_tree u1 v1 hu1_eq (fun e he => hu1_le e (hT2_sub he)) hT2_pos
  have h21 := hdual T2 Tmin hT2_tree hTmin_tree u2 v2 hu2_eq (fun e he => hu2_le e (hTmin_sub he)) hTmin_pos
  have heq_cost : cost Tmin = cost T2 := le_antisymm h12.1 h21.1
  have hall_eq : ∀ e ∈ T2, u1 e.1 + v1 e.2 = w e := h12.2 heq_cost
  have hpot_diff : ∀ l r, u1 l + v1 r = treePot hTmin_tree w (Sum.inl l) + treePot hTmin_tree w (Sum.inr r) := by
    intro l r
    set p := (hTmin_tree.existsUnique_path (Sum.inl l) (Sum.inr r)).choose
    have hwal := walkAltWeight_eq_treePot hTmin_tree w p
    dsimp only at hwal
    rw [← hwal]
    have hind : ∀ {x y : Option L ⊕ Option R} (q : (bipGraph Tmin).Walk x y),
        walkAltWeight w q = match x, y with
          | Sum.inl l, Sum.inr r => u1 l + v1 r
          | Sum.inr r, Sum.inl l => v1 r + u1 l
          | Sum.inl l, Sum.inl l' => u1 l - u1 l'
          | Sum.inr r, Sum.inr r' => v1 r - v1 r' := by
      intro x y q
      induction q with
      | @nil u => cases u <;> simp [walkAltWeight]
      | @cons u v z hadj q' ih =>
        cases u <;> cases v
        · exact False.elim hadj
        · rename_i lx rx
          have := hu1_eq (lx, rx) hadj
          cases z <;> simp only [walkAltWeight] at ih ⊢ <;> linarith
        · rename_i rx lx
          have := hu1_eq (lx, rx) hadj
          cases z <;> simp only [walkAltWeight] at ih ⊢ <;> linarith
        · exact False.elim hadj
    exact (hind p).symm
  have hsub21 : T2 ⊆ Tmin := by
    intro e he2
    by_contra hnot
    have hneq := pow3_edge_ne_treePot_sum idx hTmin_tree hnot
    have heq := hall_eq e he2
    rw [hpot_diff e.1 e.2] at heq
    exact hneq heq.symm
  have hcard1 := hTmin_tree.ncard_edgeSet_add_one
  have hcard2 := hT2_tree.ncard_edgeSet_add_one
  rw [bipGraph_ncard_edgeSet] at hcard1 hcard2
  exact Finset.eq_of_subset_of_card_le hsub21 (by omega)

/-- Draconian Duality: `|D(H)| = |D(H*)|` for every finite bipartite graph `H`. -/
theorem card_genDraconian_eq_dual (adj : L → Finset R) :
    (genDraconianFinset adj).card =
      (genDraconianFinset fun j : R => Finset.univ.filter fun i : L => j ∈ adj i).card := by
  classical
  let adjDual : R → Finset L := fun j => Finset.univ.filter fun i => j ∈ adj i
  let idx : Option L × Option R ↪ ℕ :=
    (Fintype.equivFin (Option L × Option R)).toEmbedding.trans Fin.valEmbedding
  let idxDual : Option R × Option L ↪ ℕ := (Equiv.prodComm (Option R) (Option L)).toEmbedding.trans idx
  let w : Option L × Option R → ℚ := fun e => (3 : ℚ) ^ idx e
  let wDual : Option R × Option L → ℚ := fun e => (3 : ℚ) ^ idxDual e
  let RegL := (extEdges adj).powerset.filter fun T => IsWRegularTree adj w T
  let RegR := (extEdges adjDual).powerset.filter fun T => IsWRegularTree adjDual wDual T
  have hL : (genDraconianFinset adj).card = RegL.card := by
    refine (Finset.card_bij (fun T _ => leftDeg T) ?_ ?_ ?_).symm
    · intro T hT
      have hreg := (Finset.mem_filter.mp hT).2
      exact leftDeg_mem_genDraconian adj hreg.1 hreg.2.1
    · intro T1 hT1 T2 hT2 hdeg
      have hreg1 := (Finset.mem_filter.mp hT1).2
      have hreg2 := (Finset.mem_filter.mp hT2).2
      have ha : leftDeg T1 ∈ genDraconianFinset adj := leftDeg_mem_genDraconian adj hreg1.1 hreg1.2.1
      obtain ⟨T0, _, huniq⟩ := existsUnique_wRegularTree adj idx ha
      exact (huniq T1 ⟨hreg1, rfl⟩).trans (huniq T2 ⟨hreg2, hdeg.symm⟩).symm
    · intro a ha
      obtain ⟨T, ⟨hreg, hdeg⟩, _⟩ := existsUnique_wRegularTree adj idx ha
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hreg.1, hreg⟩, hdeg⟩
  have hR : (genDraconianFinset adjDual).card = RegR.card := by
    refine (Finset.card_bij (fun T _ => leftDeg T) ?_ ?_ ?_).symm
    · intro T hT
      have hreg := (Finset.mem_filter.mp hT).2
      exact leftDeg_mem_genDraconian adjDual hreg.1 hreg.2.1
    · intro T1 hT1 T2 hT2 hdeg
      have hreg1 := (Finset.mem_filter.mp hT1).2
      have hreg2 := (Finset.mem_filter.mp hT2).2
      have ha : leftDeg T1 ∈ genDraconianFinset adjDual := leftDeg_mem_genDraconian adjDual hreg1.1 hreg1.2.1
      obtain ⟨T0, _, huniq⟩ := existsUnique_wRegularTree adjDual idxDual ha
      exact (huniq T1 ⟨hreg1, rfl⟩).trans (huniq T2 ⟨hreg2, hdeg.symm⟩).symm
    · intro a ha
      obtain ⟨T, ⟨hreg, hdeg⟩, _⟩ := existsUnique_wRegularTree adjDual idxDual ha
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hreg.1, hreg⟩, hdeg⟩
  rw [hL, hR]
  have hswap_ext : ∀ e : Option L × Option R, e ∈ extEdges adj ↔ e.swap ∈ extEdges adjDual := by
    intro ⟨l, r⟩
    cases l <;> cases r <;> simp [extEdges, adjDual, Prod.swap]
  have hswap_iso : ∀ T : Finset (Option L × Option R),
      bipGraph T ≃g bipGraph (T.image Prod.swap) := fun T =>
    { toEquiv := Equiv.sumComm (Option L) (Option R)
      map_rel_iff' := by
        intro u v
        cases u <;> cases v <;> simp [bipGraph, Prod.swap] }
  refine Finset.card_bij (fun T _ => T.image Prod.swap) ?_ ?_ ?_
  · intro T hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, htree, u, v, hu_eq, hu_le⟩
    have hsub' : T.image Prod.swap ⊆ extEdges adjDual := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, heT, rfl⟩
      exact (hswap_ext e).mp (hsub heT)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hsub',
      (hswap_iso T).isTree_iff.mp htree, v, u, ?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_image.mp he' with ⟨⟨l, r⟩, heT, rfl⟩
      simpa [wDual, w, idxDual, Prod.swap, add_comm] using hu_eq (l, r) heT
    · intro ⟨r, l⟩ he'
      have he : (l, r) ∈ extEdges adj := (hswap_ext (l, r)).mpr he'
      simpa [wDual, w, idxDual, Prod.swap, add_comm] using hu_le (l, r) he
  · intro T1 _ T2 _ heq
    ext ⟨l, r⟩
    have h1 : (r, l) ∈ T1.image Prod.swap ↔ (r, l) ∈ T2.image Prod.swap := by rw [heq]
    simpa [Prod.swap] using h1
  · intro T' hT'
    rcases (Finset.mem_filter.mp hT').2 with ⟨hsub', htree', u', v', hu'_eq, hu'_le⟩
    let T := T'.image Prod.swap
    have himg : T.image Prod.swap = T' := by ext ⟨r, l⟩; simp [T, Prod.swap]
    have hsub : T ⊆ extEdges adj := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨r, l⟩, heT', rfl⟩
      exact (hswap_ext (l, r)).mpr (hsub' heT')
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsub,
      (hswap_iso T).isTree_iff.mpr (himg ▸ htree'), v', u', ?_, ?_⟩, himg⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨⟨r, l⟩, heT', rfl⟩
      simpa [wDual, w, idxDual, Prod.swap, add_comm] using hu'_eq (r, l) heT'
    · intro ⟨l, r⟩ he
      have he' : (r, l) ∈ extEdges adjDual := (hswap_ext (l, r)).mp he
      simpa [wDual, w, idxDual, Prod.swap, add_comm] using hu'_le (r, l) he'

end PostnikovDuality

/-! ### 5. Postnikov's Theorem 11.3 & Degree Bound (Module 2 Main Exports) -/

/-- **Postnikov's Theorem 11.3 (0 axioms):**
For every bipartite graph `G` and nonnegative integer weights `y`, `pgEhrhartPoly G y`
is the exact Ehrhart polynomial of the genuine real convex-hull polytope `minkowskiPolytope G y`. -/
theorem postnikov_ehrhart {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    IsEhrhartPoly (minkowskiPolytope G y) (pgEhrhartPoly G y) := by
  intro t
  rw [dilatedSet_minkowskiPolytope]
  have hlat := minkowskiLatticePoints_finite_and_card G (fun i => t * y i)
  refine ⟨hlat.1, ?_⟩
  unfold latticePointCount
  rw [dilatedSet_minkowskiPolytope]
  change (Set.ncard (minkowskiLatticePoints G (fun i => t * y i)) : ℚ) = (pgEhrhartPoly G y).eval (t : ℚ)
  rw [hlat.2]
  have hdual := (card_genDraconian_eq_dual
    (L := Σ i : Fin m, Fin (t * y i)) (R := Fin n) (fun u => G.neighbors u.1)).symm
  rw [hdual, card_cloned_draconian G (fun i => t * y i)]
  unfold pgEhrhartPoly
  change _ = (Polynomial.evalRingHom (t : ℚ)) _
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => (risingChoosePoly_eval_nat (y i) (a i) t).symm

/-- Exact degree bound: `natDegree (pgEhrhartPoly G y) ≤ n`. -/
theorem pgEhrhartPoly_natDegree_le {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    (pgEhrhartPoly G y).natDegree ≤ n := by
  unfold pgEhrhartPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  have hsum : ∑ i : Fin m, a i ≤ n := by
    have h1 := (Finset.mem_filter.mp ha).2 Finset.univ
    exact le_trans h1 (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
  unfold risingChoosePoly
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ r ∈ Finset.range (a i),
        (Polynomial.C (y i : ℚ) * Polynomial.X + Polynomial.C (r : ℚ)).natDegree
      ≤ ∑ _r ∈ Finset.range (a i), 1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp
    _ = a i := by simp

end

end PreorderFilter

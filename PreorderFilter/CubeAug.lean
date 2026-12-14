module

public import Mathlib.Tactic
public import PreorderFilter.Problem64

/-!
# Preorder-Filter Polytopes — Module 11: Positive Draconian Cube-Augmentation Law & `MainTheorem4Spec`

Proves the Positive Draconian Cube-Augmentation Law from `card_genDraconian_eq_dual`
via double Boolean Möbius inversion, establishes the exact `cubeAugGraph` magic polynomial
expansion, `n!`-integrality via `cyclePolyS`, unconditional `IsMagicPositive` for
$P_G(\mathbf{y}) + [0, 1]^n$, and assembles `mainTheorem4_proved : MainTheorem4Spec`.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Boolean Möbius Inversion & Positive Draconian Cube-Augmentation Law -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ S ∈ U.powerset.image (insert a), (-1 : ℤ) ^ S.card =
          - ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card := by
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hnot : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hnot, pow_succ]
          ring
        · intro S1 hS1 S2 hS2 hEq
          have h1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.mp hS1 h)
          have h2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.mp hS2 h)
          have := congrArg (fun T => T.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      rw [himg, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

lemma boolean_mobius_inversion {α : Type*} [DecidableEq α] (g : Finset α → ℤ) (B : Finset α) :
    ∑ B' ∈ B.powerset, (∑ B'' ∈ B'.powerset, (-1 : ℤ) ^ (B'.card - B''.card) * g B'') = g B := by
  have hswap : ∑ B' ∈ B.powerset, ∑ B'' ∈ B'.powerset, (-1 : ℤ) ^ (B'.card - B''.card) * g B'' =
      ∑ B'' ∈ B.powerset, g B'' * ∑ U ∈ (B \ B'').powerset, (-1 : ℤ) ^ U.card := by
    have h1 : ∀ B' ∈ B.powerset,
        ∑ B'' ∈ B'.powerset, (-1 : ℤ) ^ (B'.card - B''.card) * g B'' =
        ∑ B'' ∈ B.powerset, if B'' ⊆ B' then (-1 : ℤ) ^ (B'.card - B''.card) * g B'' else 0 := by
      intro B' hB'
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext B''
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hB'), h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B'' hB'' => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij' (fun B' _ => B' \ B'') (fun U _ => B'' ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro B' hB'
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB' ⊢
      exact Finset.sdiff_subset_sdiff hB'.1 (Finset.Subset.refl _)
    · intro U hU
      simp only [Finset.mem_powerset] at hU hB''
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hB'' (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro B' hB'
      simp only [Finset.mem_filter] at hB'
      exact Finset.union_sdiff_of_subset hB'.2
    · intro U hU
      simp only [Finset.mem_powerset] at hU
      have hdisj : Disjoint B'' U := Disjoint.mono_right hU disjoint_sdiff_self_right
      exact Finset.union_sdiff_cancel_left hdisj
    · intro B' hB'
      simp only [Finset.mem_filter] at hB'
      rw [Finset.card_sdiff_of_subset hB'.2, mul_comm]
  rw [hswap]
  have hsingle : ∀ B'' ∈ B.powerset,
      g B'' * (∑ U ∈ (B \ B'').powerset, (-1 : ℤ) ^ U.card) =
      if B'' = B then g B else 0 := fun B'' hB'' => by
    rw [sum_powerset_neg_one_pow]
    have hsub : B'' ⊆ B := Finset.mem_powerset.mp hB''
    by_cases hEq : B'' = B
    · subst hEq; simp
    · have hne : B \ B'' ≠ ∅ := by
        intro h0
        exact hEq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h0))
      simp [hne, hEq]
  rw [Finset.sum_congr rfl hsingle]
  simp

lemma boolean_mobius_unique {α : Type*} [DecidableEq α] (g h : Finset α → ℤ)
    (hg : ∀ S : Finset α, g S = ∑ T ∈ S.powerset, h T) (S : Finset α) :
    h S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * g T := by
  have h1 : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * g T =
      ∑ U ∈ S.powerset, h U * ∑ V ∈ (S \ U).powerset, (-1 : ℤ) ^ V.card := by
    simp_rw [hg, Finset.mul_sum]
    have hpad : ∀ T ∈ S.powerset,
        ∑ U ∈ T.powerset, (-1 : ℤ) ^ (S.card - T.card) * h U =
        ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * h U else 0 := by
      intro T hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun T _ => S \ T) (fun V _ => S \ V) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hT.2
    · intro V hV
      simp only [Finset.mem_powerset] at hV hU
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨hU hx, fun hxV => (Finset.mem_sdiff.mp (hV hxV)).2 hx⟩
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      exact Finset.sdiff_sdiff_eq_self hT.1
    · intro V hV
      simp only [Finset.mem_powerset] at hV
      exact Finset.sdiff_sdiff_eq_self (hV.trans Finset.sdiff_subset)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.card_sdiff_of_subset hT.1, mul_comm]
  rw [h1]
  have hsingle : ∀ U ∈ S.powerset,
      h U * (∑ V ∈ (S \ U).powerset, (-1 : ℤ) ^ V.card) =
      if U = S then h S else 0 := fun U hU => by
    rw [sum_powerset_neg_one_pow]
    have hsub : U ⊆ S := Finset.mem_powerset.mp hU
    by_cases hEq : U = S
    · subst hEq; simp
    · have hne : S \ U ≠ ∅ := fun h0 =>
        hEq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h0))
      simp [hne, hEq]
  rw [Finset.sum_congr rfl hsingle]
  simp

/-- Positive draconian sequences `D^+(adj) = {a ∈ D(adj) : ∀ i, 1 ≤ a i}`. -/
def posDraconianFinset {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (adj : L → Finset R) : Finset (L → ℕ) :=
  (genDraconianFinset adj).filter fun a => ∀ i : L, 1 ≤ a i

lemma posDraconianFinset_eq_empty_of_lt {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (adj : L → Finset R) (h : Fintype.card R < Fintype.card L) :
    posDraconianFinset adj = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at ha
  have h1 : Fintype.card L ≤ ∑ i : L, a i := by
    calc Fintype.card L = ∑ _i : L, 1 := by simp
      _ ≤ ∑ i : L, a i := Finset.sum_le_sum fun i _ => ha.2 i
  have h2 : ∑ i : L, a i ≤ Fintype.card R :=
    le_trans (ha.1 Finset.univ) (Finset.card_le_univ _)
  omega

lemma sigma_fun_apply_eq {α : Type*} {A1 A2 : Finset α} {f1 : A1 → ℕ} {f2 : A2 → ℕ}
    (h : (⟨A1, f1⟩ : Σ A : Finset α, A → ℕ) = ⟨A2, f2⟩) (u : α) (hu1 : u ∈ A1) (hu2 : u ∈ A2) :
    f1 ⟨u, hu1⟩ = f2 ⟨u, hu2⟩ := by
  cases h; rfl

lemma sigma_fun_ext {α : Type*} {A1 A2 : Finset α} {f1 : A1 → ℕ} {f2 : A2 → ℕ}
    (hA : A1 = A2) (hf : ∀ (u : α) (hu1 : u ∈ A1) (hu2 : u ∈ A2), f1 ⟨u, hu1⟩ = f2 ⟨u, hu2⟩) :
    (⟨A1, f1⟩ : Σ A : Finset α, A → ℕ) = ⟨A2, f2⟩ := by
  subst hA; congr; ext ⟨u, hu⟩; exact hf u hu hu

lemma card_genDraconian_eq_sum_posDraconian {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (adj : L → Finset R) :
    (genDraconianFinset adj).card =
      ∑ A ∈ (Finset.univ : Finset L).powerset,
        (posDraconianFinset (fun u : A => adj u.1)).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun a _ => ⟨Finset.univ.filter fun u : L => 1 ≤ a u, fun u => a u.1⟩) ?_ ?_ ?_
  · intro a ha
    rw [mem_genDraconianFinset] at ha
    rw [Finset.mem_sigma, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset]
    refine ⟨fun S => ?_, fun u => (Finset.mem_filter.mp u.2).2⟩
    let S' : Finset L := S.image Subtype.val
    have hsum : ∑ u ∈ S, a u.1 = ∑ u ∈ S', a u := by
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    have hbiU : S.biUnion (fun u : {x // x ∈ Finset.univ.filter fun u : L => 1 ≤ a u} => adj u.1) =
        S'.biUnion adj := by
      ext r; simp [S']
    rw [hsum, hbiU]
    exact ha S'
  · intro a1 _ a2 _ hEq
    have hA : (Finset.univ.filter fun u : L => 1 ≤ a1 u) =
        (Finset.univ.filter fun u : L => 1 ≤ a2 u) := congrArg Sigma.fst hEq
    ext u
    by_cases h1 : 1 ≤ a1 u
    · have hu1 : u ∈ Finset.univ.filter fun v : L => 1 ≤ a1 v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩
      have hu2 : u ∈ Finset.univ.filter fun v : L => 1 ≤ a2 v := hA ▸ hu1
      exact sigma_fun_apply_eq hEq u hu1 hu2
    · have h2 : ¬(1 ≤ a2 u) := by
        intro h2
        have hu2 : u ∈ Finset.univ.filter fun v : L => 1 ≤ a2 v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩
        have hu1 : u ∈ Finset.univ.filter fun v : L => 1 ≤ a1 v := hA.symm ▸ hu2
        exact h1 (Finset.mem_filter.mp hu1).2
      omega
  · rintro ⟨A, b⟩ hAb
    rw [Finset.mem_sigma, posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at hAb
    let a : L → ℕ := fun u => if h : u ∈ A then b ⟨u, h⟩ else 0
    have ha_mem : a ∈ genDraconianFinset adj := by
      rw [mem_genDraconianFinset]
      intro S
      let SA : Finset A := (S ∩ A).attach.image fun x => ⟨x.1, (Finset.mem_inter.mp x.2).2⟩
      have hsum : ∑ u ∈ S, a u = ∑ u ∈ SA, b u := by
        have h1 : ∑ u ∈ S, a u = ∑ u ∈ S ∩ A, a u :=
          (Finset.sum_subset Finset.inter_subset_left fun u hu hnot => by
            simp only [Finset.mem_inter] at hnot
            have : u ∉ A := fun h => hnot ⟨hu, h⟩
            simp [a, this]).symm
        rw [h1]
        refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_inter.mp hu).2⟩) ?_ ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_image]
          exact ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
        · intro u1 _ u2 _ h; exact congrArg Subtype.val h
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨u, hu⟩, _, rfl⟩
          exact ⟨u, hu, rfl⟩
        · intro u hu; simp [a, (Finset.mem_inter.mp hu).2]
      have hbiU : SA.biUnion (fun u : A => adj u.1) ⊆ S.biUnion adj := by
        intro r hr
        rcases Finset.mem_biUnion.mp hr with ⟨u, hu, hru⟩
        rcases Finset.mem_image.mp hu with ⟨⟨x, hx⟩, _, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).1, hru⟩
      rw [hsum]
      exact le_trans (hAb.2.1 SA) (Finset.card_le_card hbiU)
    have hsupp : (Finset.univ.filter fun u : L => 1 ≤ a u) = A := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
      by_cases hu : u ∈ A
      · simp [hu, hAb.2.2 ⟨u, hu⟩]
      · simp [hu]
    refine ⟨a, ha_mem, ?_⟩
    exact sigma_fun_ext hsupp fun u _ hu2 => by simp [a, hu2]

/-- Restricting right vertices to a subtype `B` preserves draconian and positive draconian sets. -/
lemma genDraconian_restrict_eq {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (adj : L → Finset R) (B : Finset R) :
    genDraconianFinset (fun u : L => Finset.univ.filter fun j : B => j.1 ∈ adj u) =
      genDraconianFinset (fun u : L => adj u ∩ B) := by
  ext a
  rw [mem_genDraconianFinset, mem_genDraconianFinset]
  refine forall_congr' fun S => ?_
  have hcard : (S.biUnion fun u : L => Finset.univ.filter fun j : B => j.1 ∈ adj u).card =
      (S.biUnion fun u : L => adj u ∩ B).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨u, hu, hju⟩
      rw [Finset.mem_filter] at hju
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_inter.mpr ⟨hju.2, j.2⟩⟩
    · intro j1 _ j2 _ h; exact Subtype.ext h
    · intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨u, hu, hru⟩
      rcases Finset.mem_inter.mp hru with ⟨h1, h2⟩
      exact ⟨⟨r, h2⟩, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩, rfl⟩
  rw [hcard]

/-- **Positive Draconian Cube-Augmentation Law:**
For every bipartite graph `adj : L → Finset R` and every `t : ℕ`,
$\sum_{T \subseteq R} t^{|T|} |D^+(\mathrm{adj} \setminus T)| = (t + 1)^{|R| - |L|} |D^+(\mathrm{adj})|$. -/
theorem posDraconian_cube_aug_law {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (adj : L → Finset R) (t : ℕ) :
    ∑ T ∈ (Finset.univ : Finset R).powerset,
      t ^ T.card * (posDraconianFinset (fun u : L => adj u \ T)).card =
    (t + 1) ^ (Fintype.card R - Fintype.card L) * (posDraconianFinset adj).card := by
  classical
  let D : Finset L → Finset R → ℤ := fun A B =>
    ((genDraconianFinset (fun u : A => Finset.univ.filter fun j : B => j.1 ∈ adj u.1)).card : ℤ)
  let Dp : Finset L → Finset R → ℤ := fun A B =>
    ((posDraconianFinset (fun u : A => Finset.univ.filter fun j : B => j.1 ∈ adj u.1)).card : ℤ)
  let Ds : Finset L → Finset R → ℤ := fun A B =>
    ((genDraconianFinset (fun j : B => Finset.univ.filter fun u : A => j.1 ∈ adj u.1)).card : ℤ)
  let Dsp : Finset L → Finset R → ℤ := fun A B =>
    ((posDraconianFinset (fun j : B => Finset.univ.filter fun u : A => j.1 ∈ adj u.1)).card : ℤ)
  have hdual : ∀ A B, D A B = Ds A B := fun A B => by
    dsimp [D, Ds]
    have h := card_genDraconian_eq_dual (fun u : A => Finset.univ.filter fun j : B => j.1 ∈ adj u.1)
    have hfilt : (fun j : B => Finset.univ.filter fun u : A => j ∈ Finset.univ.filter fun j' : B => j'.1 ∈ adj u.1) =
        (fun j : B => Finset.univ.filter fun u : A => j.1 ∈ adj u.1) := by
      ext j u; simp
    rw [hfilt] at h
    exact_mod_cast h
  -- Rewrite `D` and `Ds` via support decompositions on subsets `A` and `B`
  have hD_decomp : ∀ (B : Finset R) (A : Finset L), D A B = ∑ A' ∈ A.powerset, Dp A' B := by
    intro B A
    have h := card_genDraconian_eq_sum_posDraconian
      (fun u : A => Finset.univ.filter fun j : B => j.1 ∈ adj u.1)
    have hcast : D A B =
        ∑ S ∈ (Finset.univ : Finset A).powerset,
          ((posDraconianFinset (fun u : S => Finset.univ.filter fun j : B => j.1 ∈ adj u.1.1)).card : ℤ) := by
      change ((genDraconianFinset (fun u : A => Finset.univ.filter fun j : B => j.1 ∈ adj u.1)).card : ℤ) = _
      exact_mod_cast h
    rw [hcast]
    refine Finset.sum_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact u.2
    · intro S1 _ S2 _ hEq
      ext ⟨x, hx⟩
      have hmem : x ∈ S1.image Subtype.val ↔ x ∈ S2.image Subtype.val := by rw [hEq]
      simp only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hmem
      exact ⟨fun h1 => (hmem.mp ⟨hx, h1⟩).2, fun h2 => (hmem.mpr ⟨hx, h2⟩).2⟩
    · intro A' hA'
      have hsub : A' ⊆ A := Finset.mem_powerset.mp hA'
      refine ⟨Finset.univ.filter fun u : A => u.1 ∈ A', Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
    · intro S _
      change ((posDraconianFinset (fun u : S => Finset.univ.filter fun j : B => j.1 ∈ adj u.1.1)).card : ℤ) =
        ((posDraconianFinset (fun u : (S.image Subtype.val : Finset L) => Finset.univ.filter fun j : B => j.1 ∈ adj u.1)).card : ℤ)
      congr 1
      let e : S ≃ (S.image Subtype.val : Finset L) :=
        { toFun := fun u => ⟨u.1.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
          invFun := fun x => ⟨⟨x.1, by rcases Finset.mem_image.mp x.2 with ⟨u, _, hu⟩; exact hu ▸ u.2⟩,
            by
              rcases Finset.mem_image.mp x.2 with ⟨u, hu, hEq⟩
              have huEq : u = ⟨x.1, hEq ▸ u.2⟩ := Subtype.ext hEq
              exact huEq ▸ hu⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Finset.card_bij (fun a _ => fun x => a (e.symm x)) ?_ ?_ ?_
      · intro a ha
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at ha ⊢
        refine ⟨fun U => ?_, fun x => ha.2 (e.symm x)⟩
        let U' : Finset S := U.image e.symm
        have hsum : ∑ x ∈ U, a (e.symm x) = ∑ u ∈ U', a u := by
          rw [Finset.sum_image (fun x _ y _ h => e.symm.injective h)]
        have hbiU : (U.biUnion fun x : (S.image Subtype.val : Finset L) =>
            Finset.univ.filter fun j : B => j.1 ∈ adj x.1) =
            (U'.biUnion fun u : S => Finset.univ.filter fun j : B => j.1 ∈ adj u.1.1) := by
          ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_image]
          constructor
          · rintro ⟨x, hx, hj⟩; exact ⟨e.symm x, ⟨x, hx, rfl⟩, hj⟩
          · rintro ⟨u, ⟨x, hx, rfl⟩, hj⟩; exact ⟨x, hx, hj⟩
        rw [hsum, hbiU]; exact ha.1 U'
      · intro a1 _ a2 _ hEq
        ext u; have := congrFun hEq (e u); simpa using this
      · intro b hb
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at hb
        refine ⟨fun u => b (e u), ?_, by ext x; simp⟩
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset]
        refine ⟨fun U => ?_, fun u => hb.2 (e u)⟩
        let U' : Finset (S.image Subtype.val : Finset L) := U.image e
        have hsum : ∑ u ∈ U, b (e u) = ∑ x ∈ U', b x := by
          rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
        have hbiU : (U.biUnion fun u : S => Finset.univ.filter fun j : B => j.1 ∈ adj u.1.1) =
            (U'.biUnion fun x : (S.image Subtype.val : Finset L) =>
              Finset.univ.filter fun j : B => j.1 ∈ adj x.1) := by
          ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_image]
          constructor
          · rintro ⟨u, hu, hj⟩; exact ⟨e u, ⟨u, hu, rfl⟩, hj⟩
          · rintro ⟨x, ⟨u, hu, rfl⟩, hj⟩; exact ⟨u, hu, hj⟩
        rw [hsum, hbiU]; exact hb.1 U'
  have hDs_decomp : ∀ (A : Finset L) (B : Finset R), Ds A B = ∑ B' ∈ B.powerset, Dsp A B' := by
    intro A B
    have h := card_genDraconian_eq_sum_posDraconian
      (fun j : B => Finset.univ.filter fun u : A => j.1 ∈ adj u.1)
    have hcast : Ds A B =
        ∑ S ∈ (Finset.univ : Finset B).powerset,
          ((posDraconianFinset (fun j : S => Finset.univ.filter fun u : A => j.1.1 ∈ adj u.1)).card : ℤ) := by
      change ((genDraconianFinset (fun j : B => Finset.univ.filter fun u : A => j.1 ∈ adj u.1)).card : ℤ) = _
      exact_mod_cast h
    rw [hcast]
    refine Finset.sum_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact u.2
    · intro S1 _ S2 _ hEq
      ext ⟨x, hx⟩
      have hmem : x ∈ S1.image Subtype.val ↔ x ∈ S2.image Subtype.val := by rw [hEq]
      simp only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hmem
      exact ⟨fun h1 => (hmem.mp ⟨hx, h1⟩).2, fun h2 => (hmem.mpr ⟨hx, h2⟩).2⟩
    · intro B' hB'
      have hsub : B' ⊆ B := Finset.mem_powerset.mp hB'
      refine ⟨Finset.univ.filter fun j : B => j.1 ∈ B', Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ hj, fun hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
    · intro S _
      change ((posDraconianFinset (fun j : S => Finset.univ.filter fun u : A => j.1.1 ∈ adj u.1)).card : ℤ) =
        ((posDraconianFinset (fun j : (S.image Subtype.val : Finset R) => Finset.univ.filter fun u : A => j.1 ∈ adj u.1)).card : ℤ)
      congr 1
      let e : S ≃ (S.image Subtype.val : Finset R) :=
        { toFun := fun u => ⟨u.1.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
          invFun := fun x => ⟨⟨x.1, by rcases Finset.mem_image.mp x.2 with ⟨u, _, hu⟩; exact hu ▸ u.2⟩,
            by
              rcases Finset.mem_image.mp x.2 with ⟨u, hu, hEq⟩
              have huEq : u = ⟨x.1, hEq ▸ u.2⟩ := Subtype.ext hEq
              exact huEq ▸ hu⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Finset.card_bij (fun a _ => fun x => a (e.symm x)) ?_ ?_ ?_
      · intro a ha
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at ha ⊢
        refine ⟨fun U => ?_, fun x => ha.2 (e.symm x)⟩
        let U' : Finset S := U.image e.symm
        have hsum : ∑ x ∈ U, a (e.symm x) = ∑ u ∈ U', a u := by
          rw [Finset.sum_image (fun x _ y _ h => e.symm.injective h)]
        have hbiU : (U.biUnion fun x : (S.image Subtype.val : Finset R) =>
            Finset.univ.filter fun u : A => x.1 ∈ adj u.1) =
            (U'.biUnion fun j : S => Finset.univ.filter fun u : A => j.1.1 ∈ adj u.1) := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_image]
          constructor
          · rintro ⟨x, hx, hu⟩; exact ⟨e.symm x, ⟨x, hx, rfl⟩, hu⟩
          · rintro ⟨j, ⟨x, hx, rfl⟩, hu⟩; exact ⟨x, hx, hu⟩
        rw [hsum, hbiU]; exact ha.1 U'
      · intro a1 _ a2 _ hEq
        ext u; have := congrFun hEq (e u); simpa using this
      · intro b hb
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at hb
        refine ⟨fun u => b (e u), ?_, by ext x; simp⟩
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset]
        refine ⟨fun U => ?_, fun u => hb.2 (e u)⟩
        let U' : Finset (S.image Subtype.val : Finset R) := U.image e
        have hsum : ∑ u ∈ U, b (e u) = ∑ x ∈ U', b x := by
          rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
        have hbiU : (U.biUnion fun j : S => Finset.univ.filter fun u : A => j.1.1 ∈ adj u.1) =
            (U'.biUnion fun x : (S.image Subtype.val : Finset R) =>
              Finset.univ.filter fun u : A => x.1 ∈ adj u.1) := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_image]
          constructor
          · rintro ⟨j, hj, hu⟩; exact ⟨e j, ⟨j, hj, rfl⟩, hu⟩
          · rintro ⟨x, ⟨j, hj, rfl⟩, hu⟩; exact ⟨j, hj, hu⟩
        rw [hsum, hbiU]; exact hb.1 U'
  -- Define `α(B') := ∑ B'' ∈ B'.powerset, (-1)^(|B'| - |B''|) * Dp univ B''`
  let α : Finset R → ℤ := fun B' =>
    ∑ B'' ∈ B'.powerset, (-1 : ℤ) ^ (B'.card - B''.card) * Dp Finset.univ B''
  have hDp_sum_α : ∀ B : Finset R, Dp Finset.univ B = ∑ B' ∈ B.powerset, α B' := fun B =>
    (boolean_mobius_inversion (fun B'' => Dp Finset.univ B'') B).symm
  -- Primal vanishing: `B'.card < Fintype.card L → α B' = 0`
  have hα_lt : ∀ B' : Finset R, B'.card < Fintype.card L → α B' = 0 := by
    intro B' hlt
    dsimp [α]
    refine Finset.sum_eq_zero fun B'' hB'' => ?_
    have hcard_lt : Fintype.card B'' < Fintype.card (Finset.univ : Finset L) := by
      simp only [Fintype.card_coe, Finset.card_univ]
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hB'')) hlt
    have hempty := posDraconianFinset_eq_empty_of_lt
      (fun u : (Finset.univ : Finset L) => Finset.univ.filter fun j : B'' => j.1 ∈ adj u.1) hcard_lt
    have h0 : Dp Finset.univ B'' = 0 := by
      change ((posDraconianFinset (fun u : (Finset.univ : Finset L) =>
        Finset.univ.filter fun j : B'' => j.1 ∈ adj u.1)).card : ℤ) = 0
      rw [hempty]; rfl
    rw [h0, mul_zero]
  -- Dual formula for `α B'` and dual vanishing: `Fintype.card L < B'.card → α B' = 0`
  have hα_dual : ∀ B' : Finset R,
      α B' = ∑ A ∈ (Finset.univ : Finset L).powerset,
        (-1 : ℤ) ^ (Fintype.card L - A.card) * Dsp A B' := by
    intro B'
    have hDp_mob : ∀ B'' : Finset R,
        Dp Finset.univ B'' = ∑ A ∈ (Finset.univ : Finset L).powerset,
          (-1 : ℤ) ^ (Fintype.card L - A.card) * Ds A B'' := fun B'' => by
      have h := boolean_mobius_unique (fun A => D A B'') (fun A => Dp A B'') (hD_decomp B'') Finset.univ
      simp only [Finset.card_univ] at h
      rw [h]
      refine Finset.sum_congr rfl fun A _ => by rw [hdual]
    dsimp [α]
    simp_rw [hDp_mob, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hDsp_mob := boolean_mobius_unique (fun B'' => Ds A B'') (fun B'' => Dsp A B'') (hDs_decomp A) B'
    rw [hDsp_mob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B'' _ => by ring
  have hα_gt : ∀ B' : Finset R, Fintype.card L < B'.card → α B' = 0 := by
    intro B' hgt
    rw [hα_dual]
    refine Finset.sum_eq_zero fun A _ => ?_
    have hcard_lt : Fintype.card A < Fintype.card B' := by
      simp only [Fintype.card_coe]
      exact lt_of_le_of_lt (Finset.card_le_univ A) hgt
    have hempty := posDraconianFinset_eq_empty_of_lt
      (fun j : B' => Finset.univ.filter fun u : A => j.1 ∈ adj u.1) hcard_lt
    have h0 : Dsp A B' = 0 := by
      change ((posDraconianFinset (fun j : B' =>
        Finset.univ.filter fun u : A => j.1 ∈ adj u.1)).card : ℤ) = 0
      rw [hempty]; rfl
    rw [h0, mul_zero]
  -- Evaluate the weighted sum over `T ⊆ R` in `ℤ`
  have hint_eq : ∑ T ∈ (Finset.univ : Finset R).powerset,
      (t : ℤ) ^ T.card * Dp Finset.univ (Finset.univ \ T) =
      ((t : ℤ) + 1) ^ (Fintype.card R - Fintype.card L) * Dp Finset.univ Finset.univ := by
    simp_rw [hDp_sum_α, Finset.mul_sum]
    have hpad : ∀ T ∈ (Finset.univ : Finset R).powerset,
        ∑ B' ∈ (Finset.univ \ T).powerset, (t : ℤ) ^ T.card * α B' =
        ∑ B' ∈ (Finset.univ : Finset R).powerset,
          if B' ⊆ Finset.univ \ T then (t : ℤ) ^ T.card * α B' else 0 := by
      intro T _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext B'; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_univ, true_and]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    have hinner : ∀ B' ∈ (Finset.univ : Finset R).powerset,
        (∑ T ∈ (Finset.univ : Finset R).powerset,
          if B' ⊆ Finset.univ \ T then (t : ℤ) ^ T.card * α B' else 0) =
        ((t : ℤ) + 1) ^ (Fintype.card R - Fintype.card L) * α B' := fun B' _ => by
      by_cases hsz : B'.card = Fintype.card L
      · rw [← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset R).powerset.filter (fun T => B' ⊆ Finset.univ \ T) =
            (Finset.univ \ B').powerset := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          constructor
          · intro h x hxT; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hxB => (Finset.mem_sdiff.mp (h hxB)).2 hxT⟩
          · intro h x hxB; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hxT => (Finset.mem_sdiff.mp (h hxT)).2 hxB⟩
        rw [hfilt, ← Finset.sum_mul]
        have hbin : ∑ T ∈ (Finset.univ \ B').powerset, (t : ℤ) ^ T.card =
            ((t : ℤ) + 1) ^ (Finset.univ \ B').card := by
          have h := Finset.sum_powerset_apply_card (x := Finset.univ \ B') (fun k => (t : ℤ) ^ k)
          rw [h, add_pow]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hbin, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hsz]
      · have hzero : α B' = 0 := by
          rcases lt_or_gt_of_ne hsz with hlt | hgt
          · exact hα_lt B' hlt
          · exact hα_gt B' hgt
        simp [hzero]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  -- Bridge `Dp Finset.univ B` back to `(posDraconianFinset (fun u : L => adj u ∩ B)).card`
  have hDp_eq : ∀ B : Finset R,
      Dp Finset.univ B = ((posDraconianFinset (fun u : L => adj u ∩ B)).card : ℤ) := fun B => by
    change ((posDraconianFinset (fun u : (Finset.univ : Finset L) =>
      Finset.univ.filter fun j : B => j.1 ∈ adj u.1)).card : ℤ) = _
    congr 1
    have h1 := genDraconian_restrict_eq (fun u : (Finset.univ : Finset L) => adj u.1) B
    have hpos1 : (posDraconianFinset (fun u : (Finset.univ : Finset L) =>
        Finset.univ.filter fun j : B => j.1 ∈ adj u.1)).card =
        (posDraconianFinset (fun u : (Finset.univ : Finset L) => adj u.1 ∩ B)).card := by
      unfold posDraconianFinset; rw [h1]
    rw [hpos1]
    let e : (Finset.univ : Finset L) ≃ L := Equiv.subtypeUnivEquiv Finset.mem_univ
    refine Finset.card_bij (fun a _ => fun u : L => a (e.symm u)) ?_ ?_ ?_
    · intro a ha
      rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at ha ⊢
      refine ⟨fun S => ?_, fun u => ha.2 (e.symm u)⟩
      let S' : Finset (Finset.univ : Finset L) := S.image e.symm
      have hsum : ∑ u ∈ S, a (e.symm u) = ∑ u ∈ S', a u := by
        rw [Finset.sum_image (fun x _ y _ h => e.symm.injective h)]
      have hbiU : (S.biUnion fun u : L => adj u ∩ B) = (S'.biUnion fun u : (Finset.univ : Finset L) => adj u.1 ∩ B) := by
        ext r; simp only [Finset.mem_biUnion, S', Finset.mem_image]
        exact ⟨fun ⟨u, hu, hr⟩ => ⟨e.symm u, ⟨u, hu, rfl⟩, hr⟩,
          fun ⟨v, ⟨u, hu, hvu⟩, hr⟩ => ⟨u, hu, by rw [← hvu] at hr; exact hr⟩⟩
      rw [hsum, hbiU]; exact ha.1 S'
    · intro a1 _ a2 _ hEq
      ext u; have := congrFun hEq (e u); simpa using this
    · intro b hb
      rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at hb
      refine ⟨fun u => b (e u), ?_, by ext u; simp⟩
      rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset]
      refine ⟨fun S => ?_, fun u => hb.2 (e u)⟩
      let S' : Finset L := S.image e
      have hsum : ∑ u ∈ S, b (e u) = ∑ u ∈ S', b u := by
        rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
      have hbiU : (S.biUnion fun u : (Finset.univ : Finset L) => adj u.1 ∩ B) = (S'.biUnion fun u : L => adj u ∩ B) := by
        ext r; simp only [Finset.mem_biUnion, S', Finset.mem_image]
        exact ⟨fun ⟨u, hu, hr⟩ => ⟨e u, ⟨u, hu, rfl⟩, hr⟩,
          fun ⟨v, ⟨u, hu, hvu⟩, hr⟩ => ⟨u, hu, by rw [← hvu] at hr; exact hr⟩⟩
      rw [hsum, hbiU]; exact hb.1 S'
  have hRHS_eq : Dp Finset.univ Finset.univ = ((posDraconianFinset adj).card : ℤ) := by
    rw [hDp_eq]
    simp only [Finset.inter_univ]
  have hLHS_eq : ∀ T : Finset R,
      Dp Finset.univ (Finset.univ \ T) = ((posDraconianFinset (fun u : L => adj u \ T)).card : ℤ) := fun T => by
    rw [hDp_eq]
    have hsdiff : (fun u : L => adj u ∩ (Finset.univ \ T)) = (fun u : L => adj u \ T) := by
      ext u r; simp
    rw [hsdiff]
  simp_rw [hLHS_eq, hRHS_eq] at hint_eq
  exact_mod_cast hint_eq

/-! ### 2. Falling Binomial / `qPoly` Magic Inversion & Cloned Positive Draconian Counts -/

/-- Falling binomial polynomial $\binom{y X}{b} = \frac{1}{b!}\prod_{r=0}^{b-1}(y X - r) \in \mathbb{Q}[X]$. -/
noncomputable def fallingChoosePoly (y b : ℕ) : Polynomial ℚ :=
  C ((Nat.factorial b : ℚ)⁻¹) *
    ∏ r ∈ Finset.range b, (C (y : ℚ) * X - C (r : ℚ))

lemma fallingChoosePoly_natDegree_le (y b : ℕ) : (fallingChoosePoly y b).natDegree ≤ b := by
  unfold fallingChoosePoly
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ r ∈ Finset.range b, (C (y : ℚ) * X - C (r : ℚ)).natDegree
      ≤ ∑ _r ∈ Finset.range b, 1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
        exact le_trans Polynomial.natDegree_mul_le (by simp)
    _ = b := by simp

lemma magicPoly_fallingChoosePoly (y b : ℕ) :
    magicPoly b (fallingChoosePoly y b) = psiPoly y b := by
  unfold fallingChoosePoly psiPoly
  rw [magicPoly_C_mul]
  congr 1
  have h1 : b = ∑ _r ∈ Finset.range b, (1 : ℕ) := by simp
  conv_lhs => arg 1; rw [h1]
  rw [magicPoly_prod]
  · refine Finset.prod_congr rfl fun r _ => ?_
    have hlin : C (y : ℚ) * X - C (r : ℚ) = C (-(r : ℚ)) * X ^ 0 + C (y : ℚ) * X ^ 1 := by
      simp only [map_neg, pow_zero, mul_one, pow_one]; ring
    rw [hlin, magicPoly_add, magicPoly_monomial 1 0 _ (by omega),
      magicPoly_monomial 1 1 _ (by omega)]
    simp only [map_neg, pow_zero, mul_one, pow_one, Nat.sub_zero, Nat.sub_self]
    ring
  · intro r _
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    exact le_trans Polynomial.natDegree_mul_le (by simp)

lemma fallingChoosePoly_eval_nat (y b t : ℕ) :
    (fallingChoosePoly y b).eval (t : ℚ) = (Nat.choose (t * y) b : ℚ) := by
  unfold fallingChoosePoly
  change (Polynomial.evalRingHom (t : ℚ)) _ = _
  rw [map_mul, map_prod]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X]
  by_cases hle : b ≤ t * y
  · have hprod : ∏ r ∈ Finset.range b, ((y : ℚ) * (t : ℚ) - (r : ℚ)) =
        (Nat.descFactorial (t * y) b : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [Nat.cast_sub (by omega), Nat.cast_mul, mul_comm]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hfac : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    field_simp [hfac]
  · have hmem : t * y ∈ Finset.range b := Finset.mem_range.mpr (by omega)
    have hzero : ∏ r ∈ Finset.range b, ((y : ℚ) * (t : ℚ) - (r : ℚ)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      push_cast; ring
    rw [hzero, mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Inverse-magic building block polynomial $Q_k(X; y) = \sum_{b=1}^k \binom{k-1}{b-1}\binom{yX}{b}(X+1)^{k-b}$ ($Q_0 = 1$). -/
noncomputable def qPoly (y k : ℕ) : Polynomial ℚ :=
  if k = 0 then 1
  else ∑ b ∈ Finset.Icc 1 k,
    C (Nat.choose (k - 1) (b - 1) : ℚ) * fallingChoosePoly y b * (X + 1) ^ (k - b)

lemma magicPoly_X_add_one_pow (r : ℕ) : magicPoly r ((X + 1 : Polynomial ℚ) ^ r) = 1 := by
  have h1 : (X + 1 : Polynomial ℚ) ^ r = ∏ _i ∈ Finset.range r, (X + 1 : Polynomial ℚ) := by
    simp
  have hr : r = ∑ _i ∈ Finset.range r, (1 : ℕ) := by simp
  rw [h1]
  conv_lhs => arg 1; rw [hr]
  rw [magicPoly_prod]
  · have hone : magicPoly 1 (X + 1 : Polynomial ℚ) = 1 := by
      have hlin : (X + 1 : Polynomial ℚ) = C (1 : ℚ) * X ^ 0 + C (1 : ℚ) * X ^ 1 := by
        simp [add_comm]
      rw [hlin, magicPoly_add, magicPoly_monomial 1 0 1 (by omega),
        magicPoly_monomial 1 1 1 (by omega)]
      simp only [map_one, pow_zero, mul_one, pow_one, Nat.sub_zero, Nat.sub_self]
      ring
    simp [hone]
  · intro _ _
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))

lemma qPoly_natDegree_le (y k : ℕ) : (qPoly y k).natDegree ≤ k := by
  unfold qPoly
  split_ifs with hk
  · simp
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (C (Nat.choose (k - 1) (b - 1) : ℚ) * fallingChoosePoly y b).natDegree ≤ b := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact fallingChoosePoly_natDegree_le y b
    have h2 : ((X + 1 : Polynomial ℚ) ^ (k - b)).natDegree ≤ k - b := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have hd : (X + 1 : Polynomial ℚ).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      exact le_trans (Nat.mul_le_mul_left _ hd) (by omega)
    omega

lemma magicPoly_qPoly (y k : ℕ) : magicPoly k (qPoly y k) = thawinrakS y k := by
  unfold qPoly thawinrakS
  split_ifs with hk
  · subst hk
    have h1 : (1 : Polynomial ℚ) = C (1 : ℚ) * X ^ 0 := by simp
    rw [h1, magicPoly_monomial 0 0 1 le_rfl]
    simp
  · rw [magicPoly_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have hsum : k = b + (k - b) := by omega
    conv_lhs => arg 1; rw [hsum]
    rw [mul_assoc, magicPoly_C_mul]
    congr 1
    have hdeg2 : ((X + 1 : Polynomial ℚ) ^ (k - b)).natDegree ≤ k - b := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have hd : (X + 1 : Polynomial ℚ).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      exact le_trans (Nat.mul_le_mul_left _ hd) (by omega)
    rw [magicPoly_mul (fallingChoosePoly_natDegree_le y b) hdeg2,
      magicPoly_fallingChoosePoly, magicPoly_X_add_one_pow, mul_one]

/-- Positive compositions of `k` into `b` parts (`1 ≤ b ≤ k`) have count `Nat.choose (k - 1) (b - 1)`. -/
lemma card_pos_compositions (b k : ℕ) (hb : 1 ≤ b) (hbk : b ≤ k) :
    ((Fintype.piFinset fun _ : Fin b => Finset.Icc 1 k).filter
      fun x : Fin b → ℕ => ∑ r : Fin b, x r = k).card = Nat.choose (k - 1) (b - 1) := by
  have hbase := card_fin_sum_eq b (k - b)
  have hsym : Nat.choose (b + (k - b) - 1) (k - b) = Nat.choose (k - 1) (b - 1) := by
    rw [show b + (k - b) - 1 = k - 1 by omega, ← Nat.choose_symm (by omega : k - b ≤ k - 1),
      show k - 1 - (k - b) = b - 1 by omega]
  rw [hsym] at hbase
  rw [← hbase]
  refine Finset.card_bij (fun x _ => fun r : Fin b => x r - 1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    refine ⟨fun r => ?_, ?_⟩
    · have hle : ∑ s : Fin b, x s = k := hx.2
      have hother : b - 1 ≤ ∑ s ∈ Finset.univ.erase r, x s := by
        calc b - 1 = (Finset.univ.erase r).card := by simp [Finset.card_erase_of_mem]
          _ = ∑ _s ∈ Finset.univ.erase r, 1 := by simp
          _ ≤ ∑ s ∈ Finset.univ.erase r, x s := Finset.sum_le_sum fun s _ => (hx.1 s).1
      have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ r)
      omega
    · have hsum_add : (∑ r : Fin b, (x r - 1)) + b = ∑ r : Fin b, x r := by
        calc (∑ r : Fin b, (x r - 1)) + b
            = ∑ r : Fin b, ((x r - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
          _ = ∑ r : Fin b, x r := Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hx.1 r).1
      omega
  · intro x hx y hy hEq
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy
    ext r
    have h1 := congrFun hEq r
    have hx1 := (hx.1 r).1
    have hy1 := (hy.1 r).1
    omega
  · intro z hz
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hz
    refine ⟨fun r => z r + 1, ?_, by ext r; simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun r => ⟨by omega, by have := hz.1 r; omega⟩, ?_⟩
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hz.2]
    omega

/-- Cloned positive draconian sequence count `|D^+(G[b])|` grouped by vertex-sum vector `k ∈ D(G)`. -/
lemma card_cloned_posDraconian {m n : ℕ} (G : BipartiteGraph m n) (b : Fin m → ℕ) :
    (posDraconianFinset (L := Σ i : Fin m, Fin (b i)) (R := Fin n) (fun u => G.neighbors u.1)).card =
      ∑ k ∈ draconianFinset G, ∏ i : Fin m,
        if b i = 0 then (if k i = 0 then 1 else 0)
        else if b i ≤ k i then Nat.choose (k i - 1) (b i - 1) else 0 := by
  classical
  let fiber : (Fin m → ℕ) → Finset ((Σ i : Fin m, Fin (b i)) → ℕ) := fun k =>
    (posDraconianFinset (L := Σ i : Fin m, Fin (b i)) (R := Fin n) (fun u => G.neighbors u.1)).filter
      fun a => (fun i : Fin m => ∑ r : Fin (b i), a ⟨i, r⟩) = k
  have hpart : (posDraconianFinset (L := Σ i : Fin m, Fin (b i)) (R := Fin n) (fun u => G.neighbors u.1)).card =
      ∑ k ∈ draconianFinset G, (fiber k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      constructor
      · intro ha
        refine ⟨fun i => ∑ r : Fin (b i), a ⟨i, r⟩, ?_, ha, rfl⟩
        rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at ha
        simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        have hhall : ∀ S : Finset (Fin m), ∑ i ∈ S, (∑ r : Fin (b i), a ⟨i, r⟩) ≤ (S.biUnion G.neighbors).card := by
          intro S
          let U : Finset (Σ i : Fin m, Fin (b i)) := Finset.univ.filter fun u => u.1 ∈ S
          have hsum : ∑ u ∈ U, a u = ∑ i ∈ S, ∑ r : Fin (b i), a ⟨i, r⟩ := by
            have hU : U = S.sigma fun i => Finset.univ := by ext ⟨i, r⟩; simp [U]
            rw [hU, Finset.sum_sigma]
          have hbiU : U.biUnion (fun u => G.neighbors u.1) ⊆ S.biUnion G.neighbors := by
            intro j hj
            rcases Finset.mem_biUnion.mp hj with ⟨u, hu, hju⟩
            exact Finset.mem_biUnion.mpr ⟨u.1, (Finset.mem_filter.mp hu).2, hju⟩
          rw [← hsum]
          exact le_trans (ha.1 U) (Finset.card_le_card hbiU)
        refine ⟨fun i => ?_, hhall⟩
        have h1 := hhall {i}
        simp only [Finset.sum_singleton, Finset.singleton_biUnion] at h1
        have hle : (G.neighbors i).card ≤ n := le_trans (Finset.card_le_univ _) (by simp)
        omega
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro k1 _ k2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  let tupSet : ∀ i : Fin m, Finset (Fin (b i) → ℕ) := fun i =>
    (Fintype.piFinset fun _ : Fin (b i) => Finset.Icc 1 (k i)).filter
      fun x => ∑ r : Fin (b i), x r = k i
  have hfiber_card : (fiber k).card = (Fintype.piFinset tupSet).card := by
    refine Finset.card_bij (fun a _ => fun i r => a ⟨i, r⟩) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, posDraconianFinset, Finset.mem_filter] at ha
      rw [Fintype.mem_piFinset]
      intro i
      simp only [tupSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      have hsum_i : ∑ r : Fin (b i), a ⟨i, r⟩ = k i := congrFun ha.2 i
      refine ⟨fun r => ⟨ha.1.2 ⟨i, r⟩, ?_⟩, hsum_i⟩
      calc a ⟨i, r⟩ ≤ ∑ s : Fin (b i), a ⟨i, s⟩ :=
            Finset.single_le_sum (f := fun s : Fin (b i) => a ⟨i, s⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        _ = k i := hsum_i
    · intro a1 _ a2 _ hEq
      ext ⟨i, r⟩
      exact congrFun (congrFun hEq i) r
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨fun u => f u.1 u.2, ?_, rfl⟩
      rw [Finset.mem_filter, posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset]
      have hsum_f : ∀ i, ∑ r : Fin (b i), f i r = k i := fun i => (Finset.mem_filter.mp (hf i)).2
      have hpos_f : ∀ i r, 1 ≤ f i r := fun i r =>
        ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hf i)).1) r |> Finset.mem_Icc.mp).1
      refine ⟨⟨fun U => ?_, fun u => hpos_f u.1 u.2⟩, funext hsum_f⟩
      let S : Finset (Fin m) := U.image Sigma.fst
      let Ufull : Finset (Σ i : Fin m, Fin (b i)) :=
        S.sigma fun i => (Finset.univ : Finset (Fin (b i)))
      have hU_sub : U ⊆ Ufull := by
        intro u hu; rw [Finset.mem_sigma]; exact ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
      have hsum_le : ∑ u ∈ U, f u.1 u.2 ≤ ∑ i ∈ S, k i := by
        calc ∑ u ∈ U, f u.1 u.2
            ≤ ∑ u ∈ Ufull, f u.1 u.2 :=
              Finset.sum_le_sum_of_subset hU_sub
          _ = ∑ i ∈ S, ∑ r : Fin (b i), f i r :=
              Finset.sum_sigma S (fun i => (Finset.univ : Finset (Fin (b i)))) (fun u => f u.1 u.2)
          _ = ∑ i ∈ S, k i := Finset.sum_congr rfl fun i _ => hsum_f i
      have hbiU_eq : U.biUnion (fun u => G.neighbors u.1) = S.biUnion G.neighbors := by
        ext j; simp only [Finset.mem_biUnion, S, Finset.mem_image]
        exact ⟨fun ⟨u, hu, hj⟩ => ⟨u.1, ⟨u, hu, rfl⟩, hj⟩,
          fun ⟨i, ⟨u, hu, hui⟩, hj⟩ => ⟨u, hu, hui ▸ hj⟩⟩
      rw [hbiU_eq]
      exact le_trans hsum_le ((Finset.mem_filter.mp hk).2 S)
  rw [hfiber_card, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp [tupSet]
  by_cases hbi : b i = 0
  · rw [hbi]
    simp only [↓reduceIte]
    by_cases hki : k i = 0
    · rw [hki]
      simp only [↓reduceIte]
      have huniq : ((Fintype.piFinset fun _ : Fin 0 => Finset.Icc 1 0).filter
          fun x : Fin 0 → ℕ => ∑ r : Fin 0, x r = 0) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun r => r.elim0, fun _ => ⟨fun r => r.elim0, by simp⟩⟩
      rw [huniq, Finset.card_singleton]
    · simp only [hki, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; rw [Finset.mem_filter] at hx; simp at hx; exact hki hx.2.symm
  · simp only [hbi, ↓reduceIte]
    by_cases hle : b i ≤ k i
    · simp only [hle, ↓reduceIte]
      exact card_pos_compositions (b i) (k i) (by omega) hle
    · simp only [hle, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      have hge : b i ≤ ∑ r : Fin (b i), x r := by
        calc b i = ∑ _r : Fin (b i), 1 := by simp
          _ ≤ ∑ r : Fin (b i), x r := Finset.sum_le_sum fun r _ => (hx.1 r).1
      omega

/-! ### 3. Cube-Augmentation Ehrhart / Magic Expansion, Integrality & `MainTheorem4Spec` -/

lemma poly_eq_of_eval_nat_eq (p q : Polynomial ℚ)
    (h : ∀ t : ℕ, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range ((p - q).natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hS_card : S.card = (p - q).natDegree + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hS_le : S.val ≤ (p - q).roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨t, _, rfl⟩
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, h t, sub_self]
  have h1 : S.card ≤ (p - q).roots.card := Multiset.card_le_card hS_le
  have h2 : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

lemma pgEhrhartPoly_cubeAug_eval_lhs {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) (t : ℕ) :
    (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)).eval (t : ℚ) =
      ((∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
        t ^ T.card * (genDraconianFinset (L := Σ i : Fin m, Fin (t * y i)) (R := Fin n)
          (fun u => G.neighbors u.1 \ T)).card : ℕ) : ℚ) := by
  classical
  unfold pgEhrhartPoly
  change (Polynomial.evalRingHom (t : ℚ)) _ = _
  rw [map_sum]
  let Gdel : Finset (Fin n) → BipartiteGraph m n := fun T => ⟨fun i => G.neighbors i \ T⟩
  let sigSet : Finset (Σ T : Finset (Fin n), Fin m → ℕ) :=
    (Finset.univ : Finset (Fin n)).powerset.sigma fun T => draconianFinset (Gdel T)
  have hbij : ∑ a ∈ draconianFinset (cubeAugGraph G),
      (Polynomial.evalRingHom (t : ℚ)) (∏ u : Fin (m + n), risingChoosePoly (cubeAugWeight y u) (a u)) =
      ∑ p ∈ sigSet,
        ((t ^ p.1.card * ∏ i : Fin m, Nat.choose (t * y i + p.2 i - 1) (p.2 i) : ℕ) : ℚ) := by
    refine Finset.sum_bij
      (fun a _ => ⟨Finset.univ.filter fun j : Fin n => a (Fin.natAdd m j) = 1,
        fun i : Fin m => a (Fin.castAdd n i)⟩) ?_ ?_ ?_ ?_
    · intro a ha
      rw [draconianFinset, Finset.mem_filter] at ha
      rw [Finset.mem_sigma, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n => a (Fin.natAdd m j) = 1
      have haR_le : ∀ j : Fin n, a (Fin.natAdd m j) ≤ 1 := fun j => by
        have h1 := ha.2 {Fin.natAdd m j}
        simp only [Finset.sum_singleton, Finset.singleton_biUnion, cubeAugGraph,
          Fin.addCases_right, Finset.card_singleton] at h1
        exact h1
      have hhall : IsDraconian (Gdel T) (fun i => a (Fin.castAdd n i)) := by
        intro A
        let S : Finset (Fin (m + n)) :=
          A.image (Fin.castAdd n) ∪ T.image (Fin.natAdd m)
        have hdisj : Disjoint (A.image (Fin.castAdd n)) (T.image (Fin.natAdd m)) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hu2 with ⟨j, _, hEq⟩
          have := congrArg Fin.val hEq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        have hsumS : ∑ u ∈ S, a u = (∑ i ∈ A, a (Fin.castAdd n i)) + T.card := by
          dsimp [S]
          rw [Finset.sum_union hdisj,
            Finset.sum_image (fun x _ y _ h => Fin.castAdd_injective m n h),
            Finset.sum_image (fun x _ y _ h => Fin.natAdd_injective n m h)]
          congr 1
          calc ∑ j ∈ T, a (Fin.natAdd m j) = ∑ _j ∈ T, 1 :=
                Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
            _ = T.card := by simp
        have hbiU : S.biUnion (cubeAugGraph G).neighbors = A.biUnion G.neighbors ∪ T := by
          ext r; simp only [S, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨u, ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, hr⟩
            · left; simp only [cubeAugGraph, Fin.addCases_left] at hr; exact ⟨i, hi, hr⟩
            · right; simp only [cubeAugGraph, Fin.addCases_right, Finset.mem_singleton] at hr
              exact hr ▸ hj
          · rintro (⟨i, hi, hr⟩ | hr)
            · exact ⟨Fin.castAdd n i, Or.inl ⟨i, hi, rfl⟩, by simp [cubeAugGraph, hr]⟩
            · exact ⟨Fin.natAdd m r, Or.inr ⟨r, hr, rfl⟩, by simp [cubeAugGraph]⟩
        have hbiU_del : A.biUnion (Gdel T).neighbors = A.biUnion G.neighbors \ T := by
          ext r; simp only [Gdel, Finset.mem_biUnion, Finset.mem_sdiff]
          exact ⟨fun ⟨i, hi, hr1, hr2⟩ => ⟨⟨i, hi, hr1⟩, hr2⟩,
            fun ⟨⟨i, hi, hr1⟩, hr2⟩ => ⟨i, hi, hr1, hr2⟩⟩
        have hcard_union : (A.biUnion G.neighbors ∪ T).card =
            (A.biUnion G.neighbors \ T).card + T.card := by
          rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_left]
        have hS := ha.2 S
        rw [hsumS, hbiU, hcard_union, ← hbiU_del] at hS
        dsimp only; omega
      rw [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Finset.mem_range.mpr ?_, hhall⟩
      have h1 := hhall {i}
      simp only [Finset.sum_singleton, Finset.singleton_biUnion] at h1
      have hle : ((Gdel T).neighbors i).card ≤ n := le_trans (Finset.card_le_univ _) (by simp)
      dsimp only; omega
    · intro a1 ha1 a2 ha2 hEq
      have ha1_le : ∀ j : Fin n, a1 (Fin.natAdd m j) ≤ 1 := fun j => by
        have h1 := (Finset.mem_filter.mp ha1).2 {Fin.natAdd m j}
        simp only [Finset.sum_singleton, Finset.singleton_biUnion, cubeAugGraph,
          Fin.addCases_right, Finset.card_singleton] at h1
        exact h1
      have ha2_le : ∀ j : Fin n, a2 (Fin.natAdd m j) ≤ 1 := fun j => by
        have h1 := (Finset.mem_filter.mp ha2).2 {Fin.natAdd m j}
        simp only [Finset.sum_singleton, Finset.singleton_biUnion, cubeAugGraph,
          Fin.addCases_right, Finset.card_singleton] at h1
        exact h1
      have hT : (Finset.univ.filter fun j : Fin n => a1 (Fin.natAdd m j) = 1) =
          (Finset.univ.filter fun j : Fin n => a2 (Fin.natAdd m j) = 1) := congrArg Sigma.fst hEq
      have hL : (fun i : Fin m => a1 (Fin.castAdd n i)) =
          (fun i : Fin m => a2 (Fin.castAdd n i)) := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      ext u
      refine Fin.addCases (fun i => congrFun hL i) (fun j => ?_) u
      have h1 : a1 (Fin.natAdd m j) = 1 ↔ a2 (Fin.natAdd m j) = 1 := by
        have hm : j ∈ Finset.univ.filter (fun j : Fin n => a1 (Fin.natAdd m j) = 1) ↔
            j ∈ Finset.univ.filter (fun j : Fin n => a2 (Fin.natAdd m j) = 1) := by rw [hT]
        simpa using hm
      have hb1 := ha1_le j; have hb2 := ha2_le j
      omega
    · rintro ⟨T, aL⟩ hp
      rw [Finset.mem_sigma, Finset.mem_powerset, draconianFinset, Finset.mem_filter,
        Fintype.mem_piFinset] at hp
      let a : Fin (m + n) → ℕ := Fin.addCases aL fun j => if j ∈ T then 1 else 0
      have ha_drac : a ∈ draconianFinset (cubeAugGraph G) := by
        rw [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun u => Fin.addCases (fun i => by simpa [a] using hp.2.1 i) (fun j => by
            simp only [a, Fin.addCases_right, Finset.mem_range]
            split_ifs with h
            · have hpos : 0 < n := j.pos; omega
            · omega) u, fun S => ?_⟩
        let A : Finset (Fin m) := Finset.univ.filter fun i => Fin.castAdd n i ∈ S
        let B : Finset (Fin n) := Finset.univ.filter fun j => Fin.natAdd m j ∈ S
        have hS_eq : S = A.image (Fin.castAdd n) ∪ B.image (Fin.natAdd m) := by
          ext u
          refine Fin.addCases (fun i => ?_) (fun j => ?_) u
          · simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · intro h; left; exact ⟨i, h, rfl⟩
            · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
              · exact Fin.castAdd_injective m n hEq ▸ hi'
              · exfalso; have := congrArg Fin.val hEq; simp at this; omega
          · simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · intro h; right; exact ⟨j, h, rfl⟩
            · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
              · exfalso; have := congrArg Fin.val hEq; simp at this; omega
              · exact Fin.natAdd_injective n m hEq ▸ hj'
        have hdisj : Disjoint (A.image (Fin.castAdd n)) (B.image (Fin.natAdd m)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
          have := congrArg Fin.val hEq; simp at this; omega
        have hsumS : ∑ u ∈ S, a u = (∑ i ∈ A, aL i) + (B ∩ T).card := by
          rw [hS_eq, Finset.sum_union hdisj,
            Finset.sum_image (fun x _ y _ h => Fin.castAdd_injective m n h),
            Finset.sum_image (fun x _ y _ h => Fin.natAdd_injective n m h)]
          simp only [a, Fin.addCases_left, Fin.addCases_right]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_mem_eq_inter]
        have hbiU_sub : (A.biUnion G.neighbors \ T) ∪ (B ∩ T) ⊆ S.biUnion (cubeAugGraph G).neighbors := by
          intro r hr
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · rcases Finset.mem_sdiff.mp hr1 with ⟨hrU, _⟩
            rcases Finset.mem_biUnion.mp hrU with ⟨i, hi, hri⟩
            exact Finset.mem_biUnion.mpr ⟨Fin.castAdd n i, (Finset.mem_filter.mp hi).2, by
              simp [cubeAugGraph, hri]⟩
          · rcases Finset.mem_inter.mp hr2 with ⟨hrB, _⟩
            exact Finset.mem_biUnion.mpr ⟨Fin.natAdd m r, (Finset.mem_filter.mp hrB).2, by
              simp [cubeAugGraph]⟩
        have hdisj2 : Disjoint (A.biUnion G.neighbors \ T) (B ∩ T) :=
          Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left
        have hA := hp.2.2 A
        have hdel : A.biUnion (Gdel T).neighbors = A.biUnion G.neighbors \ T := by
          ext r; simp only [Gdel, Finset.mem_biUnion, Finset.mem_sdiff]
          exact ⟨fun ⟨i, hi, hr1, hr2⟩ => ⟨⟨i, hi, hr1⟩, hr2⟩,
            fun ⟨⟨i, hi, hr1⟩, hr2⟩ => ⟨i, hi, hr1, hr2⟩⟩
        rw [hdel] at hA
        rw [hsumS]
        calc (∑ i ∈ A, aL i) + (B ∩ T).card
            ≤ (A.biUnion G.neighbors \ T).card + (B ∩ T).card := Nat.add_le_add_right hA _
          _ = ((A.biUnion G.neighbors \ T) ∪ (B ∩ T)).card :=
              (Finset.card_union_of_disjoint hdisj2).symm
          _ ≤ (S.biUnion (cubeAugGraph G).neighbors).card := Finset.card_le_card hbiU_sub
      refine ⟨a, ha_drac, ?_⟩
      refine Sigma.ext ?_ ?_
      · ext j; simp [a]
      · apply heq_of_eq; ext i; simp [a]
    · intro a ha
      rw [draconianFinset, Finset.mem_filter] at ha
      have haR_le : ∀ j : Fin n, a (Fin.natAdd m j) ≤ 1 := fun j => by
        have h1 := ha.2 {Fin.natAdd m j}
        simp only [Finset.sum_singleton, Finset.singleton_biUnion, cubeAugGraph,
          Fin.addCases_right, Finset.card_singleton] at h1
        exact h1
      rw [Fin.prod_univ_add, map_mul, map_prod, map_prod]
      have hleft : ∏ i : Fin m, (Polynomial.evalRingHom (t : ℚ))
            (risingChoosePoly (cubeAugWeight y (Fin.castAdd n i)) (a (Fin.castAdd n i))) =
          ((∏ i : Fin m, Nat.choose (t * y i + a (Fin.castAdd n i) - 1) (a (Fin.castAdd n i)) : ℕ) : ℚ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [cubeAugWeight, Fin.addCases_left, Polynomial.coe_evalRingHom]
        exact risingChoosePoly_eval_nat (y i) (a (Fin.castAdd n i)) t
      have hright : ∏ j : Fin n, (Polynomial.evalRingHom (t : ℚ))
            (risingChoosePoly (cubeAugWeight y (Fin.natAdd m j)) (a (Fin.natAdd m j))) =
          ((t ^ (Finset.univ.filter fun j : Fin n => a (Fin.natAdd m j) = 1).card : ℕ) : ℚ) := by
        have hfac : ∀ j : Fin n, (Polynomial.evalRingHom (t : ℚ))
            (risingChoosePoly (cubeAugWeight y (Fin.natAdd m j)) (a (Fin.natAdd m j))) =
            if a (Fin.natAdd m j) = 1 then (t : ℚ) else 1 := fun j => by
          simp only [cubeAugWeight, Fin.addCases_right, Polynomial.coe_evalRingHom]
          have hle := haR_le j
          interval_cases h : a (Fin.natAdd m j)
          · simp [risingChoosePoly]
          · simp [risingChoosePoly]
        simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        push_cast; rfl
      rw [hleft, hright]
      push_cast; ring
  rw [hbij]
  dsimp only [sigSet]
  rw [Finset.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hcl := card_cloned_draconian (Gdel T) (fun i => t * y i)
  have hcast : ((genDraconianFinset (L := Σ i : Fin m, Fin (t * y i)) (R := Fin n)
      (fun u => G.neighbors u.1 \ T)).card : ℚ) =
      ∑ aL ∈ draconianFinset (Gdel T),
        ∏ i : Fin m, (Nat.choose (t * y i + aL i - 1) (aL i) : ℚ) := by
    exact_mod_cast hcl
  exact hcast.symm

lemma pgEhrhartPoly_cubeAug_eq {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y) =
      ∑ k ∈ draconianFinset G,
        (X + 1) ^ (n - ∑ i : Fin m, k i) * ∏ i : Fin m, qPoly (y i) (k i) := by
  classical
  refine poly_eq_of_eval_nat_eq _ _ fun t => ?_
  rw [pgEhrhartPoly_cubeAug_eval_lhs]
  let L_H := Σ i : Fin m, Fin (t * y i)
  -- Step 1: Support decomposition + Positive Draconian Cube-Augmentation Law
  have hstep1 : ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      t ^ T.card * (genDraconianFinset (L := L_H) (R := Fin n) (fun u => G.neighbors u.1 \ T)).card =
      ∑ S ∈ (Finset.univ : Finset L_H).powerset,
        (t + 1) ^ (n - S.card) * (posDraconianFinset (fun u : S => G.neighbors u.1.1)).card := by
    have hdec : ∀ T : Finset (Fin n),
        (genDraconianFinset (L := L_H) (R := Fin n) (fun u => G.neighbors u.1 \ T)).card =
        ∑ S ∈ (Finset.univ : Finset L_H).powerset,
          (posDraconianFinset (fun u : S => G.neighbors u.1.1 \ T)).card := fun T =>
      card_genDraconian_eq_sum_posDraconian (fun u : L_H => G.neighbors u.1 \ T)
    simp_rw [hdec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hlaw := posDraconian_cube_aug_law (L := S) (R := Fin n) (fun u : S => G.neighbors u.1.1) t
    simpa only [Fintype.card_fin, Fintype.card_coe] using hlaw
  -- Step 2: Group subsets `S ⊆ L_H` by fiber-cardinality profile `b : Fin m → ℕ`
  let prof : Finset L_H → (Fin m → ℕ) := fun S i =>
    (Finset.univ.filter fun r : Fin (t * y i) => (⟨i, r⟩ : L_H) ∈ S).card
  let M : Fin m → ℕ := fun i => max (t * y i) n
  let Bbox : Finset (Fin m → ℕ) := Fintype.piFinset fun i : Fin m => Finset.range (M i + 1)
  have hstep2 : ∑ S ∈ (Finset.univ : Finset L_H).powerset,
      (t + 1) ^ (n - S.card) * (posDraconianFinset (fun u : S => G.neighbors u.1.1)).card =
      ∑ b ∈ Bbox,
        (∏ i : Fin m, Nat.choose (t * y i) (b i)) *
          ((t + 1) ^ (n - ∑ i : Fin m, b i) *
            (posDraconianFinset (L := Σ i : Fin m, Fin (b i)) (R := Fin n)
              (fun u => G.neighbors u.1)).card) := by
    have hpart : (Finset.univ : Finset L_H).powerset =
        Bbox.biUnion fun b => (Finset.univ : Finset L_H).powerset.filter fun S => prof S = b := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_filter,
        true_and, true_iff]
      refine ⟨prof S, ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hle : prof S i ≤ t * y i := by
        dsimp [prof]; exact le_trans (Finset.card_le_univ _) (by simp)
      dsimp [M]; omega
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hS_val : ∀ S ∈ (Finset.univ : Finset L_H).powerset.filter fun S => prof S = b,
          (t + 1) ^ (n - S.card) * (posDraconianFinset (fun u : S => G.neighbors u.1.1)).card =
          (t + 1) ^ (n - ∑ i : Fin m, b i) *
            (posDraconianFinset (L := Σ i : Fin m, Fin (b i)) (R := Fin n)
              (fun u => G.neighbors u.1)).card := by
        intro S hS
        have hprof : prof S = b := (Finset.mem_filter.mp hS).2
        have hScard : S.card = ∑ i : Fin m, b i := by
          have hSfib : S = Finset.univ.biUnion fun i : Fin m =>
              (Finset.univ.filter fun r : Fin (t * y i) => (⟨i, r⟩ : L_H) ∈ S).image
                fun r => (⟨i, r⟩ : L_H) := by
            ext ⟨i, r⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_filter]
            exact ⟨fun h => ⟨i, r, h, rfl⟩, fun ⟨_, _, h, hEq⟩ => hEq ▸ h⟩
          rw [hSfib, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_image_of_injective _ (fun r1 r2 h => by cases h; rfl)]
            exact congrFun hprof i
          · intro i1 _ i2 _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro u h1 h2
            rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨r2, _, hEq⟩
            exact hne (congrArg Sigma.fst hEq).symm
        rw [hScard]
        congr 1
        let fib : ∀ i : Fin m, Finset (Fin (t * y i)) := fun i =>
          Finset.univ.filter fun r : Fin (t * y i) => (⟨i, r⟩ : L_H) ∈ S
        have hfib_card : ∀ i : Fin m, (fib i).card = b i := fun i => congrFun hprof i
        let eFib : ∀ i : Fin m, Fin (b i) ≃ {r : Fin (t * y i) // r ∈ fib i} := fun i =>
          ((fib i).orderIsoOfFin (hfib_card i)).toEquiv
        let e : (Σ i : Fin m, Fin (b i)) ≃ S :=
          { toFun := fun ⟨i, r⟩ => ⟨⟨i, (eFib i r).1⟩, (Finset.mem_filter.mp (eFib i r).2).2⟩
            invFun := fun ⟨⟨i, r⟩, hr⟩ => ⟨i, (eFib i).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩⟩
            left_inv := fun ⟨i, r⟩ => by simp
            right_inv := fun ⟨⟨i, r⟩, hr⟩ => by simp }
        refine Finset.card_bij (fun a _ => fun u => a (e u)) ?_ ?_ ?_
        · intro a ha
          rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at ha ⊢
          refine ⟨fun U => ?_, fun u => ha.2 (e u)⟩
          let U' : Finset S := U.image e
          have hsum : ∑ u ∈ U, a (e u) = ∑ v ∈ U', a v :=
            (Finset.sum_image (fun x _ y _ h => e.injective h)).symm
          have hbiU : U.biUnion (fun u => G.neighbors u.1) = U'.biUnion (fun v => G.neighbors v.1.1) := by
            ext j; simp only [Finset.mem_biUnion, U', Finset.mem_image]
            exact ⟨fun ⟨u, hu, hj⟩ => ⟨e u, ⟨u, hu, rfl⟩, hj⟩,
              fun ⟨v, ⟨u, hu, huv⟩, hj⟩ => ⟨u, hu, by rw [← huv] at hj; exact hj⟩⟩
          rw [hsum, hbiU]; exact ha.1 U'
        · intro a1 _ a2 _ hEq
          ext v; have := congrFun hEq (e.symm v); simpa using this
        · intro c hc
          rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset] at hc
          refine ⟨fun v => c (e.symm v), ?_, by ext u; simp⟩
          rw [posDraconianFinset, Finset.mem_filter, mem_genDraconianFinset]
          refine ⟨fun U => ?_, fun v => hc.2 (e.symm v)⟩
          let U' : Finset (Σ i : Fin m, Fin (b i)) := U.image e.symm
          have hsum : ∑ v ∈ U, c (e.symm v) = ∑ u ∈ U', c u :=
            (Finset.sum_image (fun x _ y _ h => e.symm.injective h)).symm
          have hbiU : U.biUnion (fun v => G.neighbors v.1.1) = U'.biUnion (fun u => G.neighbors u.1) := by
            ext j; simp only [Finset.mem_biUnion, U', Finset.mem_image]
            constructor
            · rintro ⟨v, hv, hj⟩
              refine ⟨e.symm v, ⟨v, hv, rfl⟩, ?_⟩
              rcases v with ⟨⟨i, r⟩, hr⟩; exact hj
            · rintro ⟨u, ⟨v, hv, huv⟩, hj⟩
              refine ⟨v, hv, ?_⟩
              rw [← huv] at hj; rcases v with ⟨⟨i, r⟩, hr⟩; exact hj
          rw [hsum, hbiU]; exact hc.1 U'
      rw [Finset.sum_congr rfl hS_val, Finset.sum_const, smul_eq_mul]
      congr 1
      let PSet : Finset (∀ i : Fin m, Finset (Fin (t * y i))) :=
        Fintype.piFinset fun i : Fin m => (Finset.univ : Finset (Fin (t * y i))).powersetCard (b i)
      have hcardP : ((Finset.univ : Finset L_H).powerset.filter fun S => prof S = b).card = PSet.card := by
        refine Finset.card_bij
          (fun S _ => fun i => Finset.univ.filter fun r : Fin (t * y i) => (⟨i, r⟩ : L_H) ∈ S) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter] at hS
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, congrFun hS.2 i⟩
        · intro S1 _ S2 _ hEq
          ext ⟨i, r⟩
          have hm := congrFun hEq i
          have h1 : r ∈ Finset.univ.filter (fun r : Fin (t * y i) => (⟨i, r⟩ : L_H) ∈ S1) ↔
              r ∈ Finset.univ.filter (fun r : Fin (t * y i) => (⟨i, r⟩ : L_H) ∈ S2) := by rw [hm]
          simpa using h1
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          let S : Finset L_H := Finset.univ.filter fun u : L_H => u.2 ∈ f u.1
          refine ⟨S, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.subset_univ _, funext fun i => ?_⟩
            dsimp [prof, S]
            have hfilt : (Finset.univ.filter fun r : Fin (t * y i) => r ∈ f i) = f i := by
              ext r; simp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfilt]
            exact (Finset.mem_powersetCard.mp (hf i)).2
          · ext i r; simp [S]
      rw [hcardP, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun i _ => by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Step 3: Substitute `card_cloned_posDraconian`, swap `∑ b` and `∑ k`, and factor `∏ i`
  rw [hstep1, hstep2]
  simp_rw [card_cloned_posDraconian, Finset.mul_sum]
  rw [Finset.sum_comm]
  change ((∑ k ∈ draconianFinset G, ∑ b ∈ Bbox, _ : ℕ) : ℚ) = (Polynomial.evalRingHom (t : ℚ)) _
  rw [map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_sum_le : ∑ i : Fin m, k i ≤ n :=
    le_trans ((Finset.mem_filter.mp hk).2 Finset.univ)
      (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
  have hk_le_M : ∀ i : Fin m, k i ≤ M i := fun i => by
    have h1 : k i ≤ n := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hk_sum_le
    dsimp [M]; omega
  rw [map_mul, map_pow, map_prod]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  let term : ∀ i : Fin m, ℕ → ℕ := fun i bi =>
    Nat.choose (t * y i) bi *
      (if bi = 0 then (if k i = 0 then 1 else 0)
       else if bi ≤ k i then Nat.choose (k i - 1) (bi - 1) * (t + 1) ^ (k i - bi) else 0)
  have hterm_eq : ∀ b ∈ Bbox,
      (∏ i : Fin m, Nat.choose (t * y i) (b i)) *
        ((t + 1) ^ (n - ∑ i : Fin m, b i) *
          ∏ i : Fin m,
            if b i = 0 then (if k i = 0 then 1 else 0)
            else if b i ≤ k i then Nat.choose (k i - 1) (b i - 1) else 0) =
      (t + 1) ^ (n - ∑ i : Fin m, k i) * ∏ i : Fin m, term i (b i) := fun b _ => by
    by_cases hvalid : ∀ i : Fin m, b i ≤ k i
    · have hsub_sum : ∑ i : Fin m, (k i - b i) = (∑ i : Fin m, k i) - (∑ i : Fin m, b i) := by
        have h1 : (∑ i : Fin m, (k i - b i)) + (∑ i : Fin m, b i) = ∑ i : Fin m, k i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hvalid i)
        omega
      have hb_le_k : ∑ i : Fin m, b i ≤ ∑ i : Fin m, k i := Finset.sum_le_sum fun i _ => hvalid i
      have hpow : (t + 1) ^ (n - ∑ i : Fin m, b i) =
          (t + 1) ^ (n - ∑ i : Fin m, k i) * ∏ i : Fin m, (t + 1) ^ (k i - b i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsub_sum,
          show (n - ∑ i : Fin m, k i) + ((∑ i : Fin m, k i) - ∑ i : Fin m, b i) =
            n - ∑ i : Fin m, b i by omega]
      rw [hpow]
      have hprod_comb : (∏ i : Fin m, Nat.choose (t * y i) (b i)) *
          ((∏ i : Fin m, (t + 1) ^ (k i - b i)) *
            ∏ i : Fin m,
              if b i = 0 then (if k i = 0 then 1 else 0)
              else if b i ≤ k i then Nat.choose (k i - 1) (b i - 1) else 0) =
          ∏ i : Fin m, term i (b i) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [term]
        by_cases hbi0 : b i = 0
        · simp only [hbi0, ↓reduceIte]
          by_cases hki0 : k i = 0
          · simp [hki0]
          · simp [hki0]
        · simp only [hbi0, hvalid i, ↓reduceIte]; ring
      calc (∏ i : Fin m, Nat.choose (t * y i) (b i)) *
            ((t + 1) ^ (n - ∑ i : Fin m, k i) * (∏ i : Fin m, (t + 1) ^ (k i - b i)) *
              ∏ i : Fin m,
                if b i = 0 then (if k i = 0 then 1 else 0)
                else if b i ≤ k i then Nat.choose (k i - 1) (b i - 1) else 0)
          = (t + 1) ^ (n - ∑ i : Fin m, k i) *
              ((∏ i : Fin m, Nat.choose (t * y i) (b i)) *
                ((∏ i : Fin m, (t + 1) ^ (k i - b i)) *
                  ∏ i : Fin m,
                    if b i = 0 then (if k i = 0 then 1 else 0)
                    else if b i ≤ k i then Nat.choose (k i - 1) (b i - 1) else 0)) := by ring
        _ = _ := by rw [hprod_comb]
    · push Not at hvalid
      rcases hvalid with ⟨i0, hi0⟩
      have hzero1 : (∏ i : Fin m,
          if b i = 0 then (if k i = 0 then 1 else 0)
          else if b i ≤ k i then Nat.choose (k i - 1) (b i - 1) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [show b i0 ≠ 0 by omega, show ¬(b i0 ≤ k i0) by omega])
      have hzero2 : (∏ i : Fin m, term i (b i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (by dsimp [term]; simp [show b i0 ≠ 0 by omega, show ¬(b i0 ≤ k i0) by omega])
      rw [hzero1, hzero2]; ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  have hpi : ∑ b ∈ Bbox, ∏ i : Fin m, term i (b i) =
      ∏ i : Fin m, ∑ bi ∈ Finset.range (M i + 1), term i bi :=
    (Finset.prod_univ_sum (fun i => Finset.range (M i + 1)) (fun i bi => term i bi)).symm
  rw [hpi, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold qPoly
  by_cases hki : k i = 0
  · simp only [hki, ↓reduceIte, Polynomial.eval_one]
    have hsum0 : ∑ bi ∈ Finset.range (M i + 1), term i bi = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [term, hki]
      · intro bi _ hne; simp [term, hki, hne]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    rw [hsum0, Nat.cast_one]
  · simp only [hki, ↓reduceIte]
    change ((∑ bi ∈ Finset.range (M i + 1), term i bi : ℕ) : ℚ) = (Polynomial.evalRingHom (t : ℚ)) _
    rw [map_sum]
    have hsub : Finset.Icc 1 (k i) ⊆ Finset.range (M i + 1) := by
      intro bi hbi; rw [Finset.mem_Icc] at hbi; rw [Finset.mem_range]; have := hk_le_M i; omega
    rw [← Finset.sum_subset hsub]
    · rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun bi hbi => ?_
      rw [Finset.mem_Icc] at hbi
      simp only [term, show bi ≠ 0 by omega, hbi.2, ↓reduceIte, map_mul, map_pow,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, fallingChoosePoly_eval_nat]
      push_cast; ring
    · intro bi _ hnot
      rw [Finset.mem_Icc] at hnot
      dsimp [term]
      by_cases hb0 : bi = 0
      · simp [hb0, hki]
      · simp [hb0, show ¬(bi ≤ k i) by omega]

lemma prod_factorial_dvd_factorial_sum {m : ℕ} (k : Fin m → ℕ) (n : ℕ)
    (hsum : ∑ i : Fin m, k i ≤ n) :
    (∏ i : Fin m, Nat.factorial (k i)) ∣ Nat.factorial n := by
  have hdvd_sum : ∀ (r : ℕ) (f : Fin r → ℕ),
      (∏ i : Fin r, Nat.factorial (f i)) ∣ Nat.factorial (∑ i : Fin r, f i) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro f
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 := ih (fun i => f i.castSucc)
      have h2 : Nat.factorial (∑ i : Fin r, f i.castSucc) * Nat.factorial (f (Fin.last r)) ∣
          Nat.factorial ((∑ i : Fin r, f i.castSucc) + f (Fin.last r)) := by
        refine ⟨Nat.choose ((∑ i : Fin r, f i.castSucc) + f (Fin.last r)) (∑ i : Fin r, f i.castSucc), ?_⟩
        have hch := Nat.choose_mul_factorial_mul_factorial
          (Nat.le_add_right (∑ i : Fin r, f i.castSucc) (f (Fin.last r)))
        rw [Nat.add_sub_cancel_left] at hch
        linarith
      exact dvd_trans (mul_dvd_mul_right h1 _) h2
  exact dvd_trans (hdvd_sum m k) (Nat.factorial_dvd_factorial hsum)

lemma coeff_nonneg_mul {p q : Polynomial ℚ}
    (hp : ∀ j, 0 ≤ p.coeff j) (hq : ∀ j, 0 ≤ q.coeff j) (j : ℕ) :
    0 ≤ (p * q).coeff j := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma cyclePolyS_coeff_nonneg (v k j : ℕ) : 0 ≤ (cyclePolyS v k).coeff j := by
  unfold cyclePolyS
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_nonneg fun π _ => ?_
  rw [Polynomial.lcoeff_apply]
  suffices h : ∀ (M : Multiset ℕ) (r : ℕ),
      0 ≤ (M.map fun c => C (v : ℚ) * ∑ i ∈ Finset.Icc 1 c, X ^ i).prod.coeff r from
    h (allCycleLengths π) j
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro r; simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | cons c M ih =>
    intro r
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine coeff_nonneg_mul (fun u => ?_) ih r
    rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
    refine mul_nonneg (Nat.cast_nonneg v) (Finset.sum_nonneg fun i _ => ?_)
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    split_ifs <;> norm_num

/-- Exact geometric Minkowski-sum equivalence $P_{G \sqcup I_n}(\mathbf{y}, \mathbf{1}) = P_G(\mathbf{y}) + [0, 1]^n$. -/
theorem minkowskiPolytope_cubeAug_eq {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    minkowskiPolytope (cubeAugGraph G) (cubeAugWeight y) =
      {x : Fin n → ℝ | ∃ p ∈ minkowskiPolytope G y, ∃ u : Fin n → ℝ,
        (∀ j : Fin n, 0 ≤ u j ∧ u j ≤ 1) ∧ x = p + u} := by
  ext x
  simp only [Set.mem_ofPred_eq, minkowskiPolytope]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨∑ i : Fin m, (y i : ℝ) • v (Fin.castAdd n i),
      ⟨fun i => v (Fin.castAdd n i), fun i => ?_, rfl⟩,
      ∑ j : Fin n, v (Fin.natAdd m j), ?_, ?_⟩
    · simpa [cubeAugGraph] using hv (Fin.castAdd n i)
    · intro j
      have hcoord : ∀ k : Fin n, (0 ≤ v (Fin.natAdd m k) j) ∧
          (j ≠ k → v (Fin.natAdd m k) j = 0) ∧ v (Fin.natAdd m k) k ≤ 1 := by
        intro k
        have h := (mem_coordSimplex_iff _ _).mp (by simpa [cubeAugGraph] using hv (Fin.natAdd m k))
        exact ⟨h.1 j, fun hne => h.2.1 j (by simpa using hne), by simpa using h.2.2⟩
      have hsum : (∑ k : Fin n, v (Fin.natAdd m k)) j = v (Fin.natAdd m j) j := by
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · intro k _ hkj; exact (hcoord k).2.1 (Ne.symm hkj)
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hsum]
      exact ⟨(hcoord j).1, (hcoord j).2.2⟩
    · rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [cubeAugWeight]
      · refine Finset.sum_congr rfl fun j _ => by simp [cubeAugWeight]
  · rintro ⟨p, ⟨v₁, hv₁, rfl⟩, u, hu, rfl⟩
    refine ⟨Fin.addCases v₁ (fun j : Fin n => Pi.single j (u j)), ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [cubeAugGraph] using hv₁ i
      · simp only [cubeAugGraph, Fin.addCases_right]
        rw [mem_coordSimplex_iff]
        refine ⟨fun r => ?_, fun r hr => ?_, ?_⟩
        · by_cases hrj : r = j
          · subst hrj; simp [(hu r).1]
          · simp [hrj]
        · have hrj : r ≠ j := by simpa using hr
          simp [hrj]
        · simpa using (hu j).2
    · rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [cubeAugWeight]
      · ext r
        rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp [cubeAugWeight]
        · intro j _ hjr; simp [cubeAugWeight, Ne.symm hjr]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot

/-- **Problem 6.4 (`P_G(y) + [0, 1]^n`):** Exact geometric Minkowski-sum equivalence, `S_k` magic
expansion, exact `n!`-integrality via `cyclePolyS`, and unconditional magic positivity of every
cube-augmented polytope. -/
theorem cubeAug_magicPoly_and_integrality {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    minkowskiPolytope (cubeAugGraph G) (cubeAugWeight y) =
      {x : Fin n → ℝ | ∃ p ∈ minkowskiPolytope G y, ∃ u : Fin n → ℝ,
        (∀ j : Fin n, 0 ≤ u j ∧ u j ≤ 1) ∧ x = p + u} ∧
    magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) =
      ∑ k ∈ draconianFinset G, ∏ i : Fin m, thawinrakS (y i) (k i) ∧
    C ((Nat.factorial n : ℕ) : ℚ) *
        magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) =
      ∑ k ∈ draconianFinset G,
        C (((Nat.factorial n / ∏ i : Fin m, Nat.factorial (k i)) : ℕ) : ℚ) *
          ∏ i : Fin m, cyclePolyS (y i) (k i) ∧
    IsMagicPositive n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) := by
  have hgeom := minkowskiPolytope_cubeAug_eq G y
  have hmag : magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) =
      ∑ k ∈ draconianFinset G, ∏ i : Fin m, thawinrakS (y i) (k i) := by
    rw [pgEhrhartPoly_cubeAug_eq, magicPoly_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_sum : ∑ i : Fin m, k i ≤ n :=
      le_trans ((Finset.mem_filter.mp hk).2 Finset.univ)
        (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
    have hn_eq : n = (n - ∑ i : Fin m, k i) + ∑ i : Fin m, k i := by omega
    have hdeg1 : ((X + 1 : Polynomial ℚ) ^ (n - ∑ i : Fin m, k i)).natDegree ≤ n - ∑ i : Fin m, k i := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have hd : (X + 1 : Polynomial ℚ).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      exact le_trans (Nat.mul_le_mul_left _ hd) (by omega)
    have hdeg2 : (∏ i : Fin m, qPoly (y i) (k i)).natDegree ≤ ∑ i : Fin m, k i :=
      le_trans (Polynomial.natDegree_prod_le _ _)
        (Finset.sum_le_sum fun i _ => qPoly_natDegree_le (y i) (k i))
    conv_lhs => arg 1; rw [hn_eq]
    rw [magicPoly_mul hdeg1 hdeg2, magicPoly_X_add_one_pow, one_mul,
      magicPoly_prod _ _ _ (fun i _ => qPoly_natDegree_le (y i) (k i))]
    exact Finset.prod_congr rfl fun i _ => magicPoly_qPoly (y i) (k i)
  have hint : C ((Nat.factorial n : ℕ) : ℚ) *
      magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y)) =
      ∑ k ∈ draconianFinset G,
        C (((Nat.factorial n / ∏ i : Fin m, Nat.factorial (k i)) : ℕ) : ℚ) *
          ∏ i : Fin m, cyclePolyS (y i) (k i) := by
    rw [hmag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_sum : ∑ i : Fin m, k i ≤ n :=
      le_trans ((Finset.mem_filter.mp hk).2 Finset.univ)
        (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
    have hdvd := prod_factorial_dvd_factorial_sum k n hk_sum
    have hfac_split : (Nat.factorial n : ℚ) =
        ((Nat.factorial n / ∏ i : Fin m, Nat.factorial (k i) : ℕ) : ℚ) *
          ((∏ i : Fin m, Nat.factorial (k i) : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hprod_S : ∏ i : Fin m, cyclePolyS (y i) (k i) =
        C ((∏ i : Fin m, Nat.factorial (k i) : ℕ) : ℚ) * ∏ i : Fin m, thawinrakS (y i) (k i) := by
      rw [Nat.cast_prod, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (cyclePolyS_eq_factorial_mul_thawinrakS (y i) (k i)).symm
    rw [hprod_S, ← mul_assoc, ← map_mul, ← hfac_split]
  refine ⟨hgeom, hmag, hint, fun j _ => ?_⟩
  have hfac_pos : (0 : ℚ) < (Nat.factorial n : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcoeff_nn : 0 ≤ (C ((Nat.factorial n : ℕ) : ℚ) *
      magicPoly n (pgEhrhartPoly (cubeAugGraph G) (cubeAugWeight y))).coeff j := by
    rw [hint, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    suffices h : ∀ (S : Finset (Fin m)) (r : ℕ), 0 ≤ (∏ i ∈ S, cyclePolyS (y i) (k i)).coeff r from
      h Finset.univ j
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro r; simp only [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
    | insert a S ha ih =>
      intro r; rw [Finset.prod_insert ha]
      exact coeff_nonneg_mul (cyclePolyS_coeff_nonneg (y a) (k a)) ih r
  rw [Polynomial.coeff_C_mul] at hcoeff_nn
  nlinarith

/-! ### 4. Main Theorem 4 Assembly -/

/-- Complete machine-verified proof of `MainTheorem4Spec`. -/
theorem mainTheorem4_proved : MainTheorem4Spec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hab
    exact ⟨rank2IndepHStarPoly_twoClass a b ha hab,
      rank2IndepHStarPoly_threeClass1 a b ha hab,
      rank2IndepHStarPoly_threeClass2 a b ha hab⟩
  · intro a b ha hab
    exact jacobiHypergeom_isRealRooted a b ha hab
  · exact c63_separation_4c
  · intro k hk
    exact cyclePolyT_eq_factorial_mul_thawinrakT k hk
  · intro v k
    exact cyclePolyS_eq_factorial_mul_thawinrakS v k
  · intro m n G y
    exact cubeAug_magicPoly_and_integrality G y

end

end PreorderFilter

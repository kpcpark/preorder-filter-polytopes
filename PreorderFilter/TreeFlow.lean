module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-!
# Preorder-Filter Polytopes — Module 1: Bipartite Spanning Trees, Cut-Sum Flows & Potentials

Clean `≤ 800L` helper submodule for `PreorderFilter/Postnikov.lean`:
- Bipartite spanning trees `bipGraph T` on `Option L ⊕ Option R`
- Cut-component partition `cutLeft` / `cutRight` and tree flow `cutFlow T b`
- Conservation and uniqueness of tree flows (`cutFlow_conserve_left`, `cutFlow_conserve_right`, `eq_cutFlow_of_conserve`)
- Walk alternating flows `walkFlow`, tree potentials `treePot`, cycle-swap spanning tree preservation
  (`isTree_insert_erase_of_mem_path`), and powers-of-3 non-degeneracy (`pow3_edge_ne_treePot_sum`).
-/

namespace PreorderFilter

@[expose] public section

open Finset

section TreeFlow

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Simple bipartite graph on `Option L ⊕ Option R` induced by a finite edge set `T`. -/
def bipGraph (T : Finset (Option L × Option R)) : SimpleGraph (Option L ⊕ Option R) where
  Adj u v :=
    match u, v with
    | Sum.inl l, Sum.inr r => (l, r) ∈ T
    | Sum.inr r, Sum.inl l => (l, r) ∈ T
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp at h ⊢ <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

instance bipGraph_decidableRel (T : Finset (Option L × Option R)) :
    DecidableRel (bipGraph T).Adj := fun u v => by
  cases u <;> cases v <;> dsimp [bipGraph] <;> infer_instance

omit [Fintype L] [Fintype R] in
lemma bipGraph_edgeSet_eq (T : Finset (Option L × Option R)) :
    (bipGraph T).edgeSet = (T.image (fun e => s(Sum.inl e.1, Sum.inr e.2)) : Set (Sym2 (Option L ⊕ Option R))) := by
  ext s
  induction s using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_image, Prod.exists]
    cases u <;> cases v
    · simp [bipGraph]
    · constructor
      · intro h; exact ⟨_, _, h, rfl⟩
      · rintro ⟨l, r, hmem, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · cases h1; cases h2; exact hmem
        · cases h1
    · constructor
      · intro h; exact ⟨_, _, h, Sym2.eq_swap⟩
      · rintro ⟨l, r, hmem, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        · cases h1; cases h2; exact hmem
    · simp [bipGraph]

omit [Fintype L] [Fintype R] in
lemma bipGraph_ncard_edgeSet (T : Finset (Option L × Option R)) :
    (bipGraph T).edgeSet.ncard = T.card := by
  rw [bipGraph_edgeSet_eq, Set.ncard_coe_finset]
  refine Finset.card_image_of_injective T fun e1 e2 h => ?_
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · cases h1

omit [Fintype L] [Fintype R] in
lemma bipGraph_erase (T : Finset (Option L × Option R)) (e : Option L × Option R) :
    bipGraph (T.erase e) = (bipGraph T).deleteEdges {s(Sum.inl e.1, Sum.inr e.2)} := by
  ext u v
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  cases u <;> cases v <;> simp only [bipGraph, Finset.mem_erase, false_and]
  · constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hmem, fun heq => hne ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · rintro ⟨hmem, hne⟩
      exact ⟨fun h => hne (by cases h; rfl), hmem⟩
  · constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hmem, fun heq => hne ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · cases h1
      · exact Prod.ext (Sum.inl.inj h2) (Sum.inr.inj h1)
    · rintro ⟨hmem, hne⟩
      exact ⟨fun h => hne (by cases h; exact Sym2.eq_swap), hmem⟩

omit [Fintype L] [Fintype R] in
lemma bipGraph_insert_erase (T : Finset (Option L × Option R)) (e_out e_in : Option L × Option R) :
    bipGraph (insert e_in (T.erase e_out)) =
      bipGraph (T.erase e_out) ⊔ SimpleGraph.edge (Sum.inl e_in.1) (Sum.inr e_in.2) := by
  ext u v
  cases u <;> cases v
  · simp [bipGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  · simp only [bipGraph, Finset.mem_insert, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun h => h.elim (fun heq => Or.inr ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩) Or.inl,
      fun h => h.elim Or.inr (fun ⟨h1, h2⟩ => Or.inl (Prod.ext h1 h2))⟩
  · simp only [bipGraph, Finset.mem_insert, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, false_or, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun h => h.elim (fun heq => Or.inr ⟨congr_arg Prod.snd heq, congr_arg Prod.fst heq⟩) Or.inl,
      fun h => h.elim Or.inr (fun ⟨h1, h2⟩ => Or.inl (Prod.ext h2 h1))⟩
  · simp [bipGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj]

noncomputable def cutLeft (T : Finset (Option L × Option R)) (e : Option L × Option R) :
    Finset (Option L ⊕ Option R) := by
  classical
  exact Finset.univ.filter fun v => (bipGraph (T.erase e)).Reachable (Sum.inl e.1) v

noncomputable def cutRight (T : Finset (Option L × Option R)) (e : Option L × Option R) :
    Finset (Option L ⊕ Option R) := by
  classical
  exact Finset.univ.filter fun v => (bipGraph (T.erase e)).Reachable (Sum.inr e.2) v

lemma mem_cutLeft (T : Finset (Option L × Option R)) (e : Option L × Option R) (v : Option L ⊕ Option R) :
    v ∈ cutLeft T e ↔ (bipGraph (T.erase e)).Reachable (Sum.inl e.1) v := by
  classical simp [cutLeft]

lemma mem_cutRight (T : Finset (Option L × Option R)) (e : Option L × Option R) (v : Option L ⊕ Option R) :
    v ∈ cutRight T e ↔ (bipGraph (T.erase e)).Reachable (Sum.inr e.2) v := by
  classical simp [cutRight]

lemma inl_mem_cutLeft (T : Finset (Option L × Option R)) (e : Option L × Option R) :
    Sum.inl e.1 ∈ cutLeft T e := (mem_cutLeft T e _).mpr (SimpleGraph.Reachable.refl _)

lemma inr_mem_cutRight (T : Finset (Option L × Option R)) (e : Option L × Option R) :
    Sum.inr e.2 ∈ cutRight T e := (mem_cutRight T e _).mpr (SimpleGraph.Reachable.refl _)

lemma cutLeft_disjoint_cutRight {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    {e : Option L × Option R} (he : e ∈ T) :
    Disjoint (cutLeft T e) (cutRight T e) := by
  rw [Finset.disjoint_left]
  intro v hvL hvR
  rw [mem_cutLeft] at hvL
  rw [mem_cutRight] at hvR
  have hbridge : (bipGraph T).IsBridge s(Sum.inl e.1, Sum.inr e.2) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic (by simpa [SimpleGraph.mem_edgeSet, bipGraph] using he)
  rw [SimpleGraph.isBridge_iff, ← bipGraph_erase] at hbridge
  exact hbridge (hvL.trans hvR.symm)

lemma cutLeft_union_cutRight {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    {e : Option L × Option R} (_he : e ∈ T) :
    cutLeft T e ∪ cutRight T e = Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_cutLeft, mem_cutRight, bipGraph_erase]
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path (Sum.inl e.1) v
  by_cases hmem : s(Sum.inl e.1, Sum.inr e.2) ∈ p.edges
  · right
    cases p with
    | nil => simp at hmem
    | @cons _ w _ hadj q =>
      have hw : w = Sum.inr e.2 := by
        by_contra hne
        have hmem_q : s(Sum.inl e.1, Sum.inr e.2) ∈ q.edges := by
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hq
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2.symm hne
            · cases h2
          · exact hq
        have hstart_in_q : Sum.inl e.1 ∈ q.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem_q
        exact (List.nodup_cons.mp hp.support_nodup).1 hstart_in_q
      subst hw
      rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
      refine ⟨q, ?_⟩
      have hnodup := hp.isTrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
  · left
    rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    exact ⟨p, hmem⟩

lemma cutLeft_edge_cross {T : Finset (Option L × Option R)} {e e' : Option L × Option R}
    (he' : e' ∈ T) (hne : e' ≠ e) :
    Sum.inl e'.1 ∈ cutLeft T e ↔ Sum.inr e'.2 ∈ cutLeft T e := by
  rw [mem_cutLeft, mem_cutLeft]
  have hadj : (bipGraph (T.erase e)).Adj (Sum.inl e'.1) (Sum.inr e'.2) :=
    Finset.mem_erase.mpr ⟨hne, he'⟩
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

noncomputable def cutFlow (T : Finset (Option L × Option R))
    (b : Option L ⊕ Option R → ℚ) (e : Option L × Option R) : ℚ :=
  ∑ v ∈ cutLeft T e, b v

omit [Fintype L] [Fintype R] in
lemma tree_incident_components_partition {T : Finset (Option L × Option R)}
    (hT : (bipGraph T).IsTree) (v₀ : Option L ⊕ Option R) :
    ∀ v : Option L ⊕ Option R, v ≠ v₀ →
      ∃! w : Option L ⊕ Option R,
        (bipGraph T).Adj v₀ w ∧ ((bipGraph T).deleteEdges {s(v₀, w)}).Reachable w v := by
  intro v hne
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path v₀ v
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj q =>
    refine ⟨w, ⟨hadj, ?_⟩, ?_⟩
    · rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
      have hnd := hp.isTrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact ⟨q, hnd.1⟩
    · rintro w' ⟨hadj', hreach'⟩
      obtain ⟨q', hq'path⟩ := hreach'.exists_isPath
      let q'T : (bipGraph T).Walk w' v := q'.mapLe (SimpleGraph.deleteEdges_le _)
      have hq'T_path : q'T.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simpa [q'T] using hq'path.support_nodup
      have hv0_not_mem : v₀ ∉ q'T.support := by
        intro hmem
        have hreach_v0 : ((bipGraph T).deleteEdges {s(v₀, w')}).Reachable w' v₀ := by
          have hmem' : v₀ ∈ q'.support := by simpa [q'T] using hmem
          exact (q'.takeUntil v₀ hmem').reachable
        have hbridge : (bipGraph T).IsBridge s(v₀, w') :=
          SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic hadj'
        exact SimpleGraph.isBridge_iff.mp hbridge hreach_v0.symm
      have hp' : (SimpleGraph.Walk.cons hadj' q'T).IsPath :=
        SimpleGraph.Walk.IsPath.cons hq'T_path hv0_not_mem
      have heq := huniq (SimpleGraph.Walk.cons hadj' q'T) hp'
      have hsnd := congr_arg SimpleGraph.Walk.snd heq
      simpa using hsnd

lemma cutFlow_conserve_left {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    (b : Option L ⊕ Option R → ℚ) (hbal : ∑ v : Option L ⊕ Option R, b v = 0) (l : Option L) :
    ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ T), cutFlow T b (l, r) = b (Sum.inl l) := by
  classical
  have hflip : ∀ r : Option R, (l, r) ∈ T → cutFlow T b (l, r) = - ∑ v ∈ cutRight T (l, r), b v := by
    intro r hr
    unfold cutFlow
    have hsum := Finset.sum_union (cutLeft_disjoint_cutRight hT hr) (f := b)
    rw [cutLeft_union_cutRight hT hr, hbal] at hsum
    linarith
  have hsum_neg : ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ T), cutFlow T b (l, r) =
      - ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ T), ∑ v ∈ cutRight T (l, r), b v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => hflip r (Finset.mem_filter.mp hr).2
  rw [hsum_neg]
  have hdisj : (Finset.univ.filter fun r : Option R => (l, r) ∈ T : Set (Option R)).PairwiseDisjoint
      (fun r => cutRight T (l, r)) := by
    intro r1 hr1 r2 hr2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : (bipGraph T).Adj (Sum.inl l) (Sum.inr r1) := (Finset.mem_filter.mp hr1).2
    have h2 : (bipGraph T).Adj (Sum.inl l) (Sum.inr r2) := (Finset.mem_filter.mp hr2).2
    have hvne : v ≠ Sum.inl l := by
      rintro rfl
      have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h1
      rw [SimpleGraph.isBridge_iff, ← bipGraph_erase T (l, r1)] at hbridge
      exact hbridge ((mem_cutRight T (l, r1) _).mp hv1).symm
    obtain ⟨w, _, huniq⟩ := tree_incident_components_partition hT (Sum.inl l) v hvne
    have hw1 : Sum.inr r1 = w := huniq (Sum.inr r1) ⟨h1, by rw [← bipGraph_erase T (l, r1)]; exact (mem_cutRight T _ _).mp hv1⟩
    have hw2 : Sum.inr r2 = w := huniq (Sum.inr r2) ⟨h2, by rw [← bipGraph_erase T (l, r2)]; exact (mem_cutRight T _ _).mp hv2⟩
    exact hne (Sum.inr.inj (hw1.trans hw2.symm))
  rw [← Finset.sum_biUnion hdisj]
  have hunion : (Finset.univ.filter fun r : Option R => (l, r) ∈ T).biUnion (fun r => cutRight T (l, r)) =
      Finset.univ.erase (Sum.inl l) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, mem_cutRight]
    constructor
    · rintro ⟨r, hr, hreach⟩ rfl
      have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
        (show (bipGraph T).Adj (Sum.inl l) (Sum.inr r) from hr)
      rw [SimpleGraph.isBridge_iff, ← bipGraph_erase T (l, r)] at hbridge
      exact hbridge hreach.symm
    · intro hvne
      obtain ⟨w, ⟨hadj, hreach⟩, _⟩ := tree_incident_components_partition hT (Sum.inl l) v hvne
      cases w with
      | inl l' => exact False.elim hadj
      | inr r => exact ⟨r, hadj, by rw [bipGraph_erase T (l, r)]; exact hreach⟩
  rw [hunion]
  have htot := Finset.add_sum_erase Finset.univ b (Finset.mem_univ (Sum.inl l))
  linarith

lemma cutFlow_conserve_right {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    (b : Option L ⊕ Option R → ℚ) (hbal : ∑ v : Option L ⊕ Option R, b v = 0) (r : Option R) :
    ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T), cutFlow T b (l, r) = - b (Sum.inr r) := by
  classical
  have hdisj : (Finset.univ.filter fun l : Option L => (l, r) ∈ T : Set (Option L)).PairwiseDisjoint
      (fun l => cutLeft T (l, r)) := by
    intro l1 hl1 l2 hl2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : (bipGraph T).Adj (Sum.inr r) (Sum.inl l1) := (Finset.mem_filter.mp hl1).2
    have h2 : (bipGraph T).Adj (Sum.inr r) (Sum.inl l2) := (Finset.mem_filter.mp hl2).2
    have hvne : v ≠ Sum.inr r := by
      rintro rfl
      have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h1.symm
      rw [SimpleGraph.isBridge_iff, ← bipGraph_erase T (l1, r)] at hbridge
      exact hbridge ((mem_cutLeft T (l1, r) _).mp hv1)
    obtain ⟨w, _, huniq⟩ := tree_incident_components_partition hT (Sum.inr r) v hvne
    have hswap1 : s(Sum.inr r, Sum.inl l1) = s(Sum.inl l1, Sum.inr r) := Sym2.eq_swap
    have hswap2 : s(Sum.inr r, Sum.inl l2) = s(Sum.inl l2, Sum.inr r) := Sym2.eq_swap
    have hw1 : Sum.inl l1 = w := huniq (Sum.inl l1)
      ⟨h1, by rw [hswap1, ← bipGraph_erase T (l1, r)]; exact (mem_cutLeft T _ _).mp hv1⟩
    have hw2 : Sum.inl l2 = w := huniq (Sum.inl l2)
      ⟨h2, by rw [hswap2, ← bipGraph_erase T (l2, r)]; exact (mem_cutLeft T _ _).mp hv2⟩
    exact hne (Sum.inl.inj (hw1.trans hw2.symm))
  dsimp [cutFlow]
  rw [← Finset.sum_biUnion hdisj]
  have hunion : (Finset.univ.filter fun l : Option L => (l, r) ∈ T).biUnion (fun l => cutLeft T (l, r)) =
      Finset.univ.erase (Sum.inr r) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, mem_cutLeft]
    constructor
    · rintro ⟨l, hl, hreach⟩ rfl
      have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
        (show (bipGraph T).Adj (Sum.inl l) (Sum.inr r) from hl)
      rw [SimpleGraph.isBridge_iff, ← bipGraph_erase T (l, r)] at hbridge
      exact hbridge hreach
    · intro hvne
      obtain ⟨w, ⟨hadj, hreach⟩, _⟩ := tree_incident_components_partition hT (Sum.inr r) v hvne
      cases w with
      | inr r' => exact False.elim hadj
      | inl l =>
        have hswap : s(Sum.inr r, Sum.inl l) = s(Sum.inl l, Sum.inr r) := Sym2.eq_swap
        exact ⟨l, hadj, by rw [bipGraph_erase T (l, r), ← hswap]; exact hreach⟩
  rw [hunion]
  have htot := Finset.add_sum_erase Finset.univ b (Finset.mem_univ (Sum.inr r))
  linarith

lemma eq_cutFlow_of_conserve {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    (b : Option L ⊕ Option R → ℚ) (g : Option L × Option R → ℚ)
    (hgL : ∀ l : Option L, ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ T), g (l, r) = b (Sum.inl l))
    (hgR : ∀ r : Option R, ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T), g (l, r) = - b (Sum.inr r))
    {e : Option L × Option R} (he : e ∈ T) :
    g e = cutFlow T b e := by
  classical
  unfold cutFlow
  have hsplit : ∑ v ∈ cutLeft T e, b v =
      (∑ l ∈ Finset.univ.filter (fun l => Sum.inl l ∈ cutLeft T e), b (Sum.inl l)) +
      (∑ r ∈ Finset.univ.filter (fun r => Sum.inr r ∈ cutLeft T e), b (Sum.inr r)) := by
    have h1 : ∑ v ∈ cutLeft T e, b v =
        ∑ v : Option L ⊕ Option R, if v ∈ cutLeft T e then b v else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, Fintype.sum_sum_type, Finset.sum_filter, Finset.sum_filter]
  rw [hsplit]
  have hL : ∑ l ∈ Finset.univ.filter (fun l => Sum.inl l ∈ cutLeft T e), b (Sum.inl l) =
      ∑ e' ∈ T.filter (fun e' => Sum.inl e'.1 ∈ cutLeft T e), g e' := by
    calc ∑ l ∈ Finset.univ.filter (fun l => Sum.inl l ∈ cutLeft T e), b (Sum.inl l)
        = ∑ l ∈ Finset.univ.filter (fun l => Sum.inl l ∈ cutLeft T e),
            ∑ r ∈ Finset.univ.filter (fun r => (l, r) ∈ T), g (l, r) :=
          Finset.sum_congr rfl fun l _ => (hgL l).symm
      _ = ∑ e' ∈ T.filter (fun e' => Sum.inl e'.1 ∈ cutLeft T e), g e' := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
          · intro ⟨l, r⟩ hp
            rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
            exact Finset.mem_filter.mpr ⟨hp.2.2, hp.1.2⟩
          · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ h; cases h; rfl
          · intro ⟨l, r⟩ he'
            rw [Finset.mem_filter] at he'
            exact ⟨⟨l, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1⟩⟩, rfl⟩
          · intro ⟨l, r⟩ _; rfl
  have hR : ∑ r ∈ Finset.univ.filter (fun r => Sum.inr r ∈ cutLeft T e), b (Sum.inr r) =
      - ∑ e' ∈ T.filter (fun e' => Sum.inr e'.2 ∈ cutLeft T e), g e' := by
    calc ∑ r ∈ Finset.univ.filter (fun r => Sum.inr r ∈ cutLeft T e), b (Sum.inr r)
        = ∑ r ∈ Finset.univ.filter (fun r => Sum.inr r ∈ cutLeft T e),
            - ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T), g (l, r) :=
          Finset.sum_congr rfl fun r _ => by linarith [hgR r]
      _ = - ∑ r ∈ Finset.univ.filter (fun r => Sum.inr r ∈ cutLeft T e),
            ∑ l ∈ Finset.univ.filter (fun l => (l, r) ∈ T), g (l, r) := by rw [Finset.sum_neg_distrib]
      _ = - ∑ e' ∈ T.filter (fun e' => Sum.inr e'.2 ∈ cutLeft T e), g e' := by
          congr 1
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro ⟨r, l⟩ hp
            rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
            exact Finset.mem_filter.mpr ⟨hp.2.2, hp.1.2⟩
          · intro ⟨r1, l1⟩ _ ⟨r2, l2⟩ _ h; cases h; rfl
          · intro ⟨l, r⟩ he'
            rw [Finset.mem_filter] at he'
            exact ⟨⟨r, l⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1⟩⟩, rfl⟩
          · intro ⟨r, l⟩ _; rfl
  rw [hL, hR]
  have hset_eq : T.filter (fun e' => Sum.inl e'.1 ∈ cutLeft T e) =
      insert e (T.filter fun e' => Sum.inr e'.2 ∈ cutLeft T e) := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases h : e' = e
    · subst h
      have hnotR : Sum.inr e'.2 ∉ cutLeft T e' :=
        Finset.disjoint_right.mp (cutLeft_disjoint_cutRight hT he) (inr_mem_cutRight T e')
      simp [he, inl_mem_cutLeft, hnotR]
    · constructor
      · rintro ⟨he'T, hL'⟩; right; exact ⟨he'T, (cutLeft_edge_cross he'T h).mp hL'⟩
      · rintro (rfl | ⟨he'T, hR'⟩)
        · exact absurd rfl h
        · exact ⟨he'T, (cutLeft_edge_cross he'T h).mpr hR'⟩
  have he_not_mem : e ∉ T.filter (fun e' => Sum.inr e'.2 ∈ cutLeft T e) := by
    rw [Finset.mem_filter]
    rintro ⟨_, hR'⟩
    exact Finset.disjoint_right.mp (cutLeft_disjoint_cutRight hT he) (inr_mem_cutRight T e) hR'
  rw [hset_eq, Finset.sum_insert he_not_mem]
  ring

/-! #### Walk Flows, Tree Potentials, Cycle-Swap Tree, and Powers-of-3 Non-Degeneracy -/

/-- Alternating signed flow along a walk `p` in `bipGraph T`: `-θ` on `L→R` steps, `+θ` on `R→L` steps. -/
def walkFlow {T : Finset (Option L × Option R)} (θ : ℚ) :
    ∀ {x y : Option L ⊕ Option R}, (bipGraph T).Walk x y → (Option L × Option R → ℚ)
  | _, _, .nil => 0
  | Sum.inl l, _, .cons (v := Sum.inr r) _ q =>
      fun e => (if e = (l, r) then -θ else 0) + walkFlow θ q e
  | Sum.inr r, _, .cons (v := Sum.inl l) _ q =>
      fun e => (if e = (l, r) then θ else 0) + walkFlow θ q e
  | Sum.inl _, _, .cons (v := Sum.inl _) h _ => False.elim h
  | Sum.inr _, _, .cons (v := Sum.inr _) h _ => False.elim h

/-- Alternating weight sum along a walk `p` in `bipGraph T`. -/
def walkAltWeight {T : Finset (Option L × Option R)} (w : Option L × Option R → ℚ) :
    ∀ {x y : Option L ⊕ Option R}, (bipGraph T).Walk x y → ℚ
  | _, _, .nil => 0
  | Sum.inl l, _, .cons (v := Sum.inr r) _ q => w (l, r) - walkAltWeight w q
  | Sum.inr r, _, .cons (v := Sum.inl l) _ q => w (l, r) - walkAltWeight w q
  | Sum.inl _, _, .cons (v := Sum.inl _) h _ => False.elim h
  | Sum.inr _, _, .cons (v := Sum.inr _) h _ => False.elim h

omit [Fintype L] [Fintype R] in
lemma walkFlow_eq_zero_of_not_mem_edges {T : Finset (Option L × Option R)} (θ : ℚ)
    {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) {e : Option L × Option R}
    (hnot : s(Sum.inl e.1, Sum.inr e.2) ∉ p.edges) :
    walkFlow θ p e = 0 := by
  induction p with
  | nil => rfl
  | @cons u v _ hadj q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    cases u <;> cases v
    · exact False.elim hadj
    · rename_i l r
      have hne : e ≠ (l, r) := fun h => hnot.1 (by cases h; rfl)
      simp [walkFlow, hne, ih hnot.2]
    · rename_i r l
      have hne : e ≠ (l, r) := fun h => hnot.1 (by cases h; exact Sym2.eq_swap)
      simp [walkFlow, hne, ih hnot.2]
    · exact False.elim hadj

omit [Fintype L] [Fintype R] in
lemma walkFlow_scale {T : Finset (Option L × Option R)} (θ : ℚ)
    {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) (e : Option L × Option R) :
    walkFlow θ p e = θ * walkFlow 1 p e := by
  induction p with
  | nil => simp [walkFlow]
  | @cons u v _ hadj q ih =>
    cases u <;> cases v
    · exact False.elim hadj
    · simp only [walkFlow, ih]; split_ifs <;> ring
    · simp only [walkFlow, ih]; split_ifs <;> ring
    · exact False.elim hadj

omit [Fintype L] [Fintype R] in
lemma walkFlow_one_values_of_isTrail {T : Finset (Option L × Option R)}
    {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) (hp : p.IsTrail) (e : Option L × Option R) :
    walkFlow 1 p e = 0 ∨ walkFlow 1 p e = 1 ∨ walkFlow 1 p e = -1 := by
  induction p with
  | nil => left; rfl
  | @cons u v _ hadj q ih =>
    have hnd := hp.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hq : q.IsTrail := SimpleGraph.Walk.IsTrail.mk hnd.2
    cases u <;> cases v
    · exact False.elim hadj
    · rename_i l r
      by_cases heq : e = (l, r)
      · subst heq
        have hq0 := walkFlow_eq_zero_of_not_mem_edges (e := (l, r)) 1 q hnd.1
        right; right; simp [walkFlow, hq0]
      · simpa [walkFlow, heq] using ih hq
    · rename_i r l
      by_cases heq : e = (l, r)
      · subst heq
        have hnot' : s(Sum.inl l, Sum.inr r) ∉ q.edges := by simpa [Sym2.eq_swap] using hnd.1
        have hq0 := walkFlow_eq_zero_of_not_mem_edges (e := (l, r)) 1 q hnot'
        right; left; simp [walkFlow, hq0]
      · simpa [walkFlow, heq] using ih hq
    · exact False.elim hadj

omit [Fintype L] in
lemma walkFlow_conserve_left {T : Finset (Option L × Option R)} (θ : ℚ)
    {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) (l₀ : Option L) :
    ∑ r ∈ Finset.univ.filter (fun r => (l₀, r) ∈ T), walkFlow θ p (l₀, r) =
      (if x = Sum.inl l₀ then -θ else 0) + (if y = Sum.inl l₀ then θ else 0) := by
  induction p with
  | nil => simp [walkFlow]; split_ifs <;> ring
  | @cons u v z hadj q ih =>
    cases u <;> cases v
    · exact False.elim hadj
    · rename_i l r
      simp only [walkFlow, Finset.sum_add_distrib, ih]
      have hsingle : ∑ r' ∈ Finset.univ.filter (fun r' => (l₀, r') ∈ T),
          (if (l₀, r') = (l, r) then -θ else 0) = if l₀ = l then -θ else 0 := by
        by_cases hl : l₀ = l
        · subst hl
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr']
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj⟩) h
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun r' _ => ?_
          simp [hl]
      rw [hsingle]
      by_cases hl : l₀ = l <;> simp [hl, Ne.symm]
    · rename_i r l
      simp only [walkFlow, Finset.sum_add_distrib, ih]
      have hsingle : ∑ r' ∈ Finset.univ.filter (fun r' => (l₀, r') ∈ T),
          (if (l₀, r') = (l, r) then θ else 0) = if l₀ = l then θ else 0 := by
        by_cases hl : l₀ = l
        · subst hl
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr']
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hadj⟩) h
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun r' _ => ?_
          simp [hl]
      rw [hsingle]
      by_cases hl : l₀ = l
      · subst hl; simp
      · have hl' : l ≠ l₀ := Ne.symm hl
        simp [hl, hl']
    · exact False.elim hadj

omit [Fintype R] in
lemma walkFlow_conserve_right {T : Finset (Option L × Option R)} (θ : ℚ)
    {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) (r₀ : Option R) :
    ∑ l ∈ Finset.univ.filter (fun l => (l, r₀) ∈ T), walkFlow θ p (l, r₀) =
      (if x = Sum.inr r₀ then θ else 0) + (if y = Sum.inr r₀ then -θ else 0) := by
  induction p with
  | nil => simp [walkFlow]; split_ifs <;> ring
  | @cons u v z hadj q ih =>
    cases u <;> cases v
    · exact False.elim hadj
    · rename_i l r
      simp only [walkFlow, Finset.sum_add_distrib, ih]
      have hsingle : ∑ l' ∈ Finset.univ.filter (fun l' => (l', r₀) ∈ T),
          (if (l', r₀) = (l, r) then -θ else 0) = if r₀ = r then -θ else 0 := by
        by_cases hr : r₀ = r
        · subst hr
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single l]
          · simp
          · intro l' _ hl'; simp [hl']
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hadj⟩) h
        · simp only [hr, ↓reduceIte]
          refine Finset.sum_eq_zero fun l' _ => ?_
          simp [hr]
      rw [hsingle]
      by_cases hr : r₀ = r
      · subst hr; simp
      · have hr' : r ≠ r₀ := Ne.symm hr
        simp [hr, hr']
    · rename_i r l
      simp only [walkFlow, Finset.sum_add_distrib, ih]
      have hsingle : ∑ l' ∈ Finset.univ.filter (fun l' => (l', r₀) ∈ T),
          (if (l', r₀) = (l, r) then θ else 0) = if r₀ = r then θ else 0 := by
        by_cases hr : r₀ = r
        · subst hr
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single l]
          · simp
          · intro l' _ hl'; simp [hl']
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hadj⟩) h
        · simp only [hr, ↓reduceIte]
          refine Finset.sum_eq_zero fun l' _ => ?_
          simp [hr]
      rw [hsingle]
      by_cases hr : r₀ = r
      · subst hr; simp
      · have hr' : r ≠ r₀ := Ne.symm hr
        simp [hr, hr']
    · exact False.elim hadj

omit [Fintype L] [Fintype R] in
lemma walkFlow_weighted_sum {T : Finset (Option L × Option R)} (w : Option L × Option R → ℚ)
    (θ : ℚ) {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) :
    ∑ e ∈ T, w e * walkFlow θ p e =
      match x with
      | Sum.inl _ => -θ * walkAltWeight w p
      | Sum.inr _ => θ * walkAltWeight w p := by
  induction p with
  | @nil u => cases u <;> simp [walkFlow, walkAltWeight]
  | @cons u v _ hadj q ih =>
    cases u <;> cases v
    · exact False.elim hadj
    · rename_i l r
      simp only [walkFlow, mul_add, Finset.sum_add_distrib, ih, walkAltWeight]
      have hsingle : ∑ e ∈ T, w e * (if e = (l, r) then -θ else 0) = -θ * w (l, r) := by
        rw [Finset.sum_eq_single (l, r)]
        · simp; ring
        · intro e _ hne; simp [hne]
        · intro h; exact absurd hadj h
      rw [hsingle]; ring
    · rename_i r l
      simp only [walkFlow, mul_add, Finset.sum_add_distrib, ih, walkAltWeight]
      have hsingle : ∑ e ∈ T, w e * (if e = (l, r) then θ else 0) = θ * w (l, r) := by
        rw [Finset.sum_eq_single (l, r)]
        · simp; ring
        · intro e _ hne; simp [hne]
        · intro h; exact absurd hadj h
      rw [hsingle]; ring
    · exact False.elim hadj

/-- Tree potential `pot(x) = walkAltWeight w (uniquePath x (Sum.inl none))`. -/
noncomputable def treePot {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    (w : Option L × Option R → ℚ) (x : Option L ⊕ Option R) : ℚ :=
  walkAltWeight w (hT.existsUnique_path x (Sum.inl none)).choose

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
lemma treePot_add_eq {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    (w : Option L × Option R → ℚ) {e : Option L × Option R} (he : e ∈ T) :
    treePot hT w (Sum.inl e.1) + treePot hT w (Sum.inr e.2) = w e := by
  rcases e with ⟨l, r⟩
  unfold treePot
  have hp_spec := (hT.existsUnique_path (Sum.inl l) (Sum.inl none)).choose_spec
  have hq_spec := (hT.existsUnique_path (Sum.inr r) (Sum.inl none)).choose_spec
  generalize hp_eq : (hT.existsUnique_path (Sum.inl l) (Sum.inl none)).choose = p at hp_spec ⊢
  generalize hq_eq : (hT.existsUnique_path (Sum.inr r) (Sum.inl none)).choose = q at hq_spec ⊢
  have hadj : (bipGraph T).Adj (Sum.inl l) (Sum.inr r) := he
  by_cases hmem : Sum.inr r ∈ p.support
  · cases p with
    | nil => simp at hmem
    | @cons _ v _ h1 p' =>
      have hv : v = Sum.inr r := by
        simpa using (hT.isAcyclic.eq_snd_of_adj_start hp_spec.1 hadj hmem).symm
      subst hv
      have hp'_path : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp_spec.1 |>.1
      have hp'_eq : p' = q := hq_spec.2 p' hp'_path
      subst hp'_eq
      simp [walkAltWeight]
  · have hq_cons : (SimpleGraph.Walk.cons hadj.symm p).IsPath :=
      SimpleGraph.Walk.IsPath.cons hp_spec.1 hmem
    have hq_eq' : SimpleGraph.Walk.cons hadj.symm p = q := hq_spec.2 _ hq_cons
    rw [← hq_eq']
    simp [walkAltWeight]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
lemma walkAltWeight_eq_treePot {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    (w : Option L × Option R → ℚ) {x y : Option L ⊕ Option R} (p : (bipGraph T).Walk x y) :
    walkAltWeight w p =
      match x, y with
      | Sum.inl _, Sum.inr _ => treePot hT w x + treePot hT w y
      | Sum.inr _, Sum.inl _ => treePot hT w x + treePot hT w y
      | Sum.inl _, Sum.inl _ => treePot hT w x - treePot hT w y
      | Sum.inr _, Sum.inr _ => treePot hT w x - treePot hT w y := by
  induction p with
  | @nil u => cases u <;> simp [walkAltWeight]
  | @cons u v z hadj q ih =>
    cases u <;> cases v
    · exact False.elim hadj
    · rename_i l r
      have hpot := treePot_add_eq hT w (e := (l, r)) hadj
      cases z <;> simp only [walkAltWeight] at ih ⊢ <;> linarith
    · rename_i r l
      have hpot := treePot_add_eq hT w (e := (l, r)) hadj
      cases z <;> simp only [walkAltWeight] at ih ⊢ <;> linarith
    · exact False.elim hadj

/-- Cycle-swap tree theorem: inserting `e_in ∉ T` and erasing any edge `e_out` on the unique
path in `T` between the endpoints of `e_in` produces a spanning tree. -/
lemma isTree_insert_erase_of_mem_path {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    {e_in e_out : Option L × Option R} (h_in : e_in ∉ T) (h_out : e_out ∈ T)
    (h_on_path : s(Sum.inl e_out.1, Sum.inr e_out.2) ∈
      (hT.existsUnique_path (Sum.inl e_in.1) (Sum.inr e_in.2)).choose.edges) :
    (bipGraph (insert e_in (T.erase e_out))).IsTree := by
  rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  have hnot_reach : ¬ (bipGraph (T.erase e_out)).Reachable (Sum.inl e_in.1) (Sum.inr e_in.2) := by
    intro hreach
    rw [bipGraph_erase, SimpleGraph.reachable_deleteEdges_iff_exists_walk] at hreach
    rcases hreach with ⟨w, hw_not⟩
    set hw_path := w.toPath
    have huniq := (hT.existsUnique_path (Sum.inl e_in.1) (Sum.inr e_in.2)).choose_spec.2
      hw_path.1 hw_path.2
    have hmem_toPath : s(Sum.inl e_out.1, Sum.inr e_out.2) ∈ hw_path.1.edges := by
      rwa [huniq]
    exact hw_not (SimpleGraph.Walk.edges_toPath_subset_edges w hmem_toPath)
  have hacyc_erase : (bipGraph (T.erase e_out)).IsAcyclic :=
    hT.isAcyclic.anti (by rw [bipGraph_erase]; exact SimpleGraph.deleteEdges_le _)
  refine ⟨?_, ?_⟩
  · rw [bipGraph_insert_erase]
    exact hacyc_erase.sup_edge_of_not_reachable hnot_reach
  · rw [bipGraph_ncard_edgeSet]
    have hnot_mem : e_in ∉ T.erase e_out := fun h => h_in (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_of_mem h_out]
    have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨e_out, h_out⟩
    have hcard := hT.ncard_edgeSet_add_one
    rw [bipGraph_ncard_edgeSet] at hcard
    omega

/-- Powers-of-3 distinctness: disjoint nonempty subsets of edges never have equal `3^idx` sums. -/
lemma pow3_sum_ne_of_disjoint {α : Type*} [DecidableEq α] (idx : α ↪ ℕ)
    (A B : Finset α) (hdisj : Disjoint A B) (hne : (A ∪ B).Nonempty) :
    (∑ e ∈ A, (3 : ℚ) ^ idx e) ≠ ∑ e ∈ B, (3 : ℚ) ^ idx e := by
  have hsum_lt : ∀ (K : ℕ) (S : Finset α), (∀ e ∈ S, idx e < K) → ∑ e ∈ S, 3 ^ idx e < 3 ^ K := by
    intro K S hlt
    have hsub : S.image idx ⊆ Finset.range K := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨e, heS, rfl⟩
      exact Finset.mem_range.mpr (hlt e heS)
    have h1 : ∑ e ∈ S, 3 ^ idx e = ∑ k ∈ S.image idx, 3 ^ k :=
      (Finset.sum_image (fun a _ b _ h => idx.injective h)).symm
    have h2 : ∑ k ∈ S.image idx, 3 ^ k ≤ ∑ k ∈ Finset.range K, 3 ^ k :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, 3 ^ k + 1 = 3 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ]; omega
    have h3 := hgeom K
    omega
  obtain ⟨e_max, he_mem, he_max⟩ := Finset.exists_max_image (A ∪ B) idx hne
  intro heq
  have hnat : ∑ e ∈ A, 3 ^ idx e = ∑ e ∈ B, 3 ^ idx e := by exact_mod_cast heq
  rw [Finset.mem_union] at he_mem
  rcases he_mem with hA | hB
  · have hB_lt : ∀ e ∈ B, idx e < idx e_max := fun e heB => by
      have hle := he_max e (Finset.mem_union_right A heB)
      have hne' : e ≠ e_max := fun h => Finset.disjoint_left.mp hdisj hA (h ▸ heB)
      exact lt_of_le_of_ne hle (fun h => hne' (idx.injective h))
    have h1 : 3 ^ idx e_max ≤ ∑ e ∈ A, 3 ^ idx e :=
      Finset.single_le_sum (f := fun e => 3 ^ idx e) (fun _ _ => Nat.zero_le _) hA
    have h2 : ∑ e ∈ B, 3 ^ idx e < 3 ^ idx e_max := hsum_lt (idx e_max) B hB_lt
    omega
  · have hA_lt : ∀ e ∈ A, idx e < idx e_max := fun e heA => by
      have hle := he_max e (Finset.mem_union_left B heA)
      have hne' : e ≠ e_max := fun h => Finset.disjoint_left.mp hdisj (h ▸ heA) hB
      exact lt_of_le_of_ne hle (fun h => hne' (idx.injective h))
    have h1 : 3 ^ idx e_max ≤ ∑ e ∈ B, 3 ^ idx e :=
      Finset.single_le_sum (f := fun e => 3 ^ idx e) (fun _ _ => Nat.zero_le _) hB
    have h2 : ∑ e ∈ A, 3 ^ idx e < 3 ^ idx e_max := hsum_lt (idx e_max) A hA_lt
    omega

omit [Fintype L] [Fintype R] in
lemma pow3_edge_ne_treePot_sum (idx : Option L × Option R ↪ ℕ)
    {T : Finset (Option L × Option R)} (hT : (bipGraph T).IsTree)
    {e_in : Option L × Option R} (h_in : e_in ∉ T) :
    (3 : ℚ) ^ idx e_in ≠
      treePot hT (fun e => (3 : ℚ) ^ idx e) (Sum.inl e_in.1) +
        treePot hT (fun e => (3 : ℚ) ^ idx e) (Sum.inr e_in.2) := by
  classical
  let w : Option L × Option R → ℚ := fun e => (3 : ℚ) ^ idx e
  set p := (hT.existsUnique_path (Sum.inl e_in.1) (Sum.inr e_in.2)).choose
  have hp := (hT.existsUnique_path (Sum.inl e_in.1) (Sum.inr e_in.2)).choose_spec.1
  have halt : walkAltWeight w p = treePot hT w (Sum.inl e_in.1) + treePot hT w (Sum.inr e_in.2) :=
    walkAltWeight_eq_treePot hT w p
  rw [← halt]
  have hwsum := walkFlow_weighted_sum w 1 p
  simp only [neg_mul, one_mul] at hwsum
  let A : Finset (Option L × Option R) := insert e_in (T.filter fun e => walkFlow 1 p e = 1)
  let B : Finset (Option L × Option R) := T.filter fun e => walkFlow 1 p e = -1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rw [Finset.mem_filter] at heB
    rw [Finset.mem_insert, Finset.mem_filter] at heA
    rcases heA with rfl | ⟨_, h1⟩
    · exact h_in heB.1
    · linarith
  have hne : (A ∪ B).Nonempty := ⟨e_in, Finset.mem_union_left B (Finset.mem_insert_self _ _)⟩
  intro heq
  have hdiff : w e_in + ∑ e ∈ T, w e * walkFlow 1 p e = 0 := by linarith
  have hsum_AB : ∑ e ∈ A, w e - ∑ e ∈ B, w e = w e_in + ∑ e ∈ T, w e * walkFlow 1 p e := by
    have hnotA : e_in ∉ T.filter (fun e => walkFlow 1 p e = 1) := fun h => h_in (Finset.mem_filter.mp h).1
    rw [Finset.sum_insert hnotA]
    have hpart : ∑ e ∈ T, w e * walkFlow 1 p e =
        (∑ e ∈ T.filter (fun e => walkFlow 1 p e = 1), w e) -
        (∑ e ∈ T.filter (fun e => walkFlow 1 p e = -1), w e) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases walkFlow_one_values_of_isTrail p hp.isTrail e with h0 | h1 | hm1
      · simp [h0]
      · simp [h1]; norm_num
      · simp [hm1]; norm_num
    rw [hpart]; ring
  have hAB : ∑ e ∈ A, w e = ∑ e ∈ B, w e := by linarith
  exact pow3_sum_ne_of_disjoint idx A B hdisj hne hAB

end TreeFlow

end

end PreorderFilter

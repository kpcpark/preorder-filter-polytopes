module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Tactic
public import PreorderFilter.Boundaries

/-!
# Preorder-Filter Polytopes — Module 10: Problem 6.4 Cycle-Colored Permutations

Proves the permutation cycle-coloring identities of `(4d)` (Module 11 `PreorderFilter/CubeAug.lean`
proves the Positive Draconian Cube-Augmentation Law and assembles `mainTheorem4_proved`):
1. Universal cycle-sum recurrence on `Equiv.Perm (Fin n)` via the orbit-embedding bijection
   `Σ j : Fin (n + 1), (Fin j ↪ Fin n) × Equiv.Perm (Fin (n - j)) ≃ Equiv.Perm (Fin (n + 1))`.
2. Exact cycle-colored permutation formulas:
   - `C (k!) * thawinrakS v k = cyclePolyS v k` (for all `v k : ℕ`) via 2nd-difference cancellation
     and the 3-term recurrence of `thawinrakS`.
   - `C ((k + 1)!) * thawinrakT k = cyclePolyT k` (for all `1 ≤ k`) via
     `(m + 2) * thawinrakT (m + 1) = X * ∑_{j=0}^m thawinrakS 1 j` and the sum-swap recurrence.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Universal Cycle-Sum Recurrence on `Equiv.Perm (Fin n)` -/

/-- Weighted cycle-length product summed over all permutations in `S_n`. -/
noncomputable def permCycleSum (f : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ π : Equiv.Perm (Fin n), ((allCycleLengths π).map f).prod

lemma allCycleLengths_zero (π : Equiv.Perm (Fin 0)) : allCycleLengths π = 0 := by
  have h1 : π = 1 := Subsingleton.elim _ _
  subst h1
  simp [allCycleLengths]

lemma permCycleSum_zero (f : ℕ → Polynomial ℚ) : permCycleSum f 0 = 1 := by
  unfold permCycleSum
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
  · simp [allCycleLengths_zero]
  · intro b _ hb; exact absurd (Subsingleton.elim b 1) hb
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orbit list `[Fin.last n, seq 0, ..., seq (j - 1)]` in `Fin (n + 1)` associated with
`seq : Fin j ↪ Fin n`. -/
def orbitList {n j : ℕ} (seq : Fin j ↪ Fin n) : List (Fin (n + 1)) :=
  Fin.last n :: List.ofFn (fun k : Fin j => (seq k).castSucc)

lemma orbitList_nodup {n j : ℕ} (seq : Fin j ↪ Fin n) : (orbitList seq).Nodup := by
  unfold orbitList
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_ofFn, not_exists]
    intro k hk
    exact Fin.castSucc_ne_last (seq k) hk
  · rw [List.nodup_ofFn]
    exact Fin.castSucc_injective n |>.comp seq.injective

lemma orbitList_length {n j : ℕ} (seq : Fin j ↪ Fin n) : (orbitList seq).length = j + 1 := by
  simp [orbitList]

/-- Complement subset of `Fin (n + 1)` outside `orbitList seq`. -/
def orbitCompl {n j : ℕ} (seq : Fin j ↪ Fin n) : Finset (Fin (n + 1)) :=
  Finset.univ \ (orbitList seq).toFinset

lemma orbitCompl_card {n j : ℕ} (hj : j ≤ n) (seq : Fin j ↪ Fin n) :
    (orbitCompl seq).card = n - j := by
  unfold orbitCompl
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup (orbitList_nodup seq), orbitList_length]
  omega

/-- Canonical transport of `τ : Equiv.Perm (Fin (n - j))` to a permutation of `Fin (n + 1)`
supported on `orbitCompl seq`. -/
noncomputable def liftComplPerm {n j : ℕ} (hj : j ≤ n) (seq : Fin j ↪ Fin n)
    (τ : Equiv.Perm (Fin (n - j))) : Equiv.Perm (Fin (n + 1)) :=
  τ.extendDomain ((orbitCompl seq).orderIsoOfFin (orbitCompl_card hj seq)).toEquiv

lemma liftComplPerm_apply_of_mem_orbit {n j : ℕ} (hj : j ≤ n) (seq : Fin j ↪ Fin n)
    (τ : Equiv.Perm (Fin (n - j))) {x : Fin (n + 1)} (hx : x ∈ orbitList seq) :
    liftComplPerm hj seq τ x = x := by
  unfold liftComplPerm
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [orbitCompl, hx])

lemma formPerm_disjoint_liftComplPerm {n j : ℕ} (hj : j ≤ n) (seq : Fin j ↪ Fin n)
    (τ : Equiv.Perm (Fin (n - j))) :
    Equiv.Perm.Disjoint (orbitList seq).formPerm (liftComplPerm hj seq τ) := by
  intro x
  by_cases hx : x ∈ orbitList seq
  · right; exact liftComplPerm_apply_of_mem_orbit hj seq τ hx
  · left; exact List.formPerm_apply_of_notMem hx

lemma allCycleLengths_orbit_mul {n j : ℕ} (hj : j ≤ n) (seq : Fin j ↪ Fin n)
    (τ : Equiv.Perm (Fin (n - j))) :
    allCycleLengths ((orbitList seq).formPerm * liftComplPerm hj seq τ) =
      (j + 1) ::ₘ allCycleLengths τ := by
  have hτ_ct : (liftComplPerm hj seq τ).cycleType = τ.cycleType := by
    unfold liftComplPerm
    exact Equiv.Perm.cycleType_extendDomain _
  have hτ_sum_le : τ.cycleType.sum ≤ n - j := by
    rw [Equiv.Perm.sum_cycleType]
    calc τ.support.card ≤ Fintype.card (Fin (n - j)) := Finset.card_le_univ _
      _ = n - j := Fintype.card_fin _
  cases j with
  | zero =>
    have hfp : (orbitList seq).formPerm = 1 := by
      unfold orbitList
      simp
    rw [hfp, one_mul]
    unfold allCycleLengths
    rw [hτ_ct]
    have hsub : n + 1 - τ.cycleType.sum = (n - 0 - τ.cycleType.sum) + 1 := by omega
    rw [hsub, Multiset.replicate_succ, Multiset.add_cons]
  | succ j' =>
    have hnodup := orbitList_nodup seq
    have hlen : (orbitList seq).length = j' + 2 := orbitList_length seq
    have hcyc : (orbitList seq).formPerm.IsCycle :=
      List.isCycle_formPerm hnodup (by omega)
    have hsupp : (orbitList seq).formPerm.support = (orbitList seq).toFinset :=
      List.support_formPerm_of_nodup _ hnodup (by
        intro x hx; have := congrArg List.length hx; simp [hlen] at this)
    have hct_fp : (orbitList seq).formPerm.cycleType = {j' + 2} := by
      rw [hcyc.cycleType, hsupp, List.toFinset_card_of_nodup hnodup, hlen]
    have hct_mul : ((orbitList seq).formPerm * liftComplPerm hj seq τ).cycleType =
        (j' + 2) ::ₘ τ.cycleType := by
      rw [(formPerm_disjoint_liftComplPerm hj seq τ).cycleType_mul, hct_fp, hτ_ct]
      simp
    unfold allCycleLengths
    rw [hct_mul, Multiset.sum_cons]
    have hsub : n + 1 - (j' + 2 + τ.cycleType.sum) = n - (j' + 1) - τ.cycleType.sum := by omega
    rw [hsub, Multiset.cons_add]

lemma formPerm_iterate_last {n j : ℕ} (seq : Fin j ↪ Fin n) :
    (∀ k : Fin j, (orbitList seq).formPerm^[k.val + 1] (Fin.last n) = (seq k).castSucc) ∧
    (orbitList seq).formPerm^[j + 1] (Fin.last n) = Fin.last n := by
  have hnodup := orbitList_nodup seq
  have hlen : (orbitList seq).length = j + 1 := orbitList_length seq
  have hget0 : (orbitList seq)[0]'(by omega) = Fin.last n := rfl
  have hget_succ : ∀ k : Fin j, (orbitList seq)[k.val + 1]'(by omega) = (seq k).castSucc := by
    intro k; simp [orbitList]
  have hiter : ∀ m : ℕ, m ≤ j + 1 →
      (orbitList seq).formPerm^[m] (Fin.last n) = (orbitList seq)[m % (j + 1)]'(by
        rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
    intro m hm
    induction m with
    | zero => simp [hget0]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hmlt : m < (orbitList seq).length := by omega
      have hmod : m % (j + 1) = m := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [List.formPerm_apply_getElem _ hnodup m hmlt]
      congr 1
      rw [hlen]
  refine ⟨fun k => ?_, ?_⟩
  · have h := hiter (k.val + 1) (by omega)
    have hmod : (k.val + 1) % (j + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at h
    rw [h, hget_succ k]
  · have h := hiter (j + 1) le_rfl
    have hmod : (j + 1) % (j + 1) = 0 := Nat.mod_self _
    simp only [hmod] at h
    rw [h, hget0]

/-- **Universal cycle-sum recurrence** on `Equiv.Perm (Fin (n + 1))`. -/
theorem permCycleSum_succ (f : ℕ → Polynomial ℚ) (n : ℕ) :
    permCycleSum f (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        C (Nat.descFactorial n j : ℚ) * f (j + 1) * permCycleSum f (n - j) := by
  classical
  let Dom := Σ j : Fin (n + 1), (Fin j.val ↪ Fin n) × Equiv.Perm (Fin (n - j.val))
  let Φ : Dom → Equiv.Perm (Fin (n + 1)) := fun ⟨j, seq, τ⟩ =>
    (orbitList seq).formPerm * liftComplPerm (Nat.lt_succ_iff.mp j.isLt) seq τ
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · -- Injectivity: recover `j`, `seq`, then `τ` from orbit of `Fin.last n`
      rintro ⟨j1, seq1, τ1⟩ ⟨j2, seq2, τ2⟩ hEq
      have hit : ∀ (j : Fin (n + 1)) (seq : Fin j.val ↪ Fin n) (τ : Equiv.Perm (Fin (n - j.val)))
          (m : ℕ), m ≤ j.val + 1 →
          (Φ ⟨j, seq, τ⟩)^[m] (Fin.last n) = (orbitList seq).formPerm^[m] (Fin.last n) := by
        intro j seq τ m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          dsimp [Φ]
          have hmem : (orbitList seq).formPerm^[m] (Fin.last n) ∈ orbitList seq := by
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp [orbitList]
            · have hlt : m - 1 < j.val := by omega
              have hval := (formPerm_iterate_last seq).1 ⟨m - 1, hlt⟩
              rw [show m - 1 + 1 = m by omega] at hval
              rw [hval]
              simp [orbitList]
          rw [liftComplPerm_apply_of_mem_orbit _ _ _ hmem]
      have hj_eq : j1 = j2 := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := (formPerm_iterate_last seq1).2
          have h2 := (formPerm_iterate_last seq2).1 ⟨j1.val, hlt⟩
          have hcomp : (Φ ⟨j1, seq1, τ1⟩)^[j1.val + 1] (Fin.last n) =
              (Φ ⟨j2, seq2, τ2⟩)^[j1.val + 1] (Fin.last n) := by rw [hEq]
          rw [hit j1 seq1 τ1 (j1.val + 1) le_rfl, hit j2 seq2 τ2 (j1.val + 1) (by omega),
            h1, h2] at hcomp
          exact Fin.castSucc_ne_last (seq2 ⟨j1.val, hlt⟩) hcomp.symm
        · have h1 := (formPerm_iterate_last seq2).2
          have h2 := (formPerm_iterate_last seq1).1 ⟨j2.val, hgt⟩
          have hcomp : (Φ ⟨j1, seq1, τ1⟩)^[j2.val + 1] (Fin.last n) =
              (Φ ⟨j2, seq2, τ2⟩)^[j2.val + 1] (Fin.last n) := by rw [hEq]
          rw [hit j1 seq1 τ1 (j2.val + 1) (by omega), hit j2 seq2 τ2 (j2.val + 1) le_rfl,
            h1, h2] at hcomp
          exact Fin.castSucc_ne_last (seq1 ⟨j2.val, hgt⟩) hcomp
      subst hj_eq
      have hseq_eq : seq1 = seq2 := by
        ext k
        have hcomp : (Φ ⟨j1, seq1, τ1⟩)^[k.val + 1] (Fin.last n) =
            (Φ ⟨j1, seq2, τ2⟩)^[k.val + 1] (Fin.last n) := by rw [hEq]
        rw [hit j1 seq1 τ1 (k.val + 1) (by omega), hit j1 seq2 τ2 (k.val + 1) (by omega),
          (formPerm_iterate_last seq1).1 k, (formPerm_iterate_last seq2).1 k] at hcomp
        exact congrArg Fin.val (Fin.castSucc_injective n hcomp)
      subst hseq_eq
      have hlift_eq : liftComplPerm (Nat.lt_succ_iff.mp j1.isLt) seq1 τ1 =
          liftComplPerm (Nat.lt_succ_iff.mp j1.isLt) seq1 τ2 :=
        mul_left_cancel hEq
      have hτ_eq : τ1 = τ2 := by
        refine Equiv.ext fun x => ?_
        have he := Equiv.congr_fun hlift_eq
          (((orbitCompl seq1).orderIsoOfFin (orbitCompl_card (Nat.lt_succ_iff.mp j1.isLt) seq1)).toEquiv x).val
        unfold liftComplPerm at he
        rw [Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image] at he
        exact (((orbitCompl seq1).orderIsoOfFin (orbitCompl_card (Nat.lt_succ_iff.mp j1.isLt) seq1)).toEquiv).injective
          (Subtype.ext he)
      subst hτ_eq
      rfl
    · -- Surjectivity: extract minimal period of `Fin.last n` under `π`
      intro π
      have hper : Fin.last n ∈ Function.periodicPts π := by
        have hord : 0 < orderOf π := orderOf_pos π
        refine ⟨orderOf π, hord, ?_⟩
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl
      let c : ℕ := Function.minimalPeriod π (Fin.last n)
      have hc_pos : 0 < c := Function.minimalPeriod_pos_of_mem_periodicPts hper
      have hc_inj : Set.InjOn (fun k => π^[k] (Fin.last n)) (Finset.range c : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
      have hc_le : c ≤ n + 1 := by
        have hcard := Finset.card_image_of_injOn (s := Finset.range c) hc_inj
        calc c = (Finset.range c).card := (Finset.card_range c).symm
          _ = ((Finset.range c).image fun k => π^[k] (Fin.last n)).card := hcard.symm
          _ ≤ Fintype.card (Fin (n + 1)) := Finset.card_le_univ _
          _ = n + 1 := Fintype.card_fin _
      let j : Fin (n + 1) := ⟨c - 1, by omega⟩
      have hne_last : ∀ k : Fin j.val, π^[k.val + 1] (Fin.last n) ≠ Fin.last n := by
        intro k hk
        have h0 : (0 : ℕ) ∈ (Finset.range c : Set ℕ) := by simp [hc_pos]
        have hk' : k.val + 1 ∈ (Finset.range c : Set ℕ) := by simp [j]; omega
        have heq := hc_inj hk' h0 (by simpa using hk)
        omega
      let seq : Fin j.val ↪ Fin n :=
        ⟨fun k => (π^[k.val + 1] (Fin.last n)).castPred (hne_last k), by
          intro k1 k2 hk
          have hcast : π^[k1.val + 1] (Fin.last n) = π^[k2.val + 1] (Fin.last n) := by
            have := congrArg Fin.castSucc hk
            simpa only [Fin.castSucc_castPred] using this
          have hk1' : k1.val + 1 ∈ (Finset.range c : Set ℕ) := by simp [j]; omega
          have hk2' : k2.val + 1 ∈ (Finset.range c : Set ℕ) := by simp [j]; omega
          have := hc_inj hk1' hk2' hcast
          exact Fin.ext (by omega)⟩
      let ρ : Equiv.Perm (Fin (n + 1)) := (orbitList seq).formPerm⁻¹ * π
      have hfp_agree : ∀ x ∈ orbitList seq, (orbitList seq).formPerm x = π x := by
        intro x hx
        have hget := formPerm_iterate_last seq
        simp only [orbitList, List.mem_cons, List.mem_ofFn] at hx
        rcases hx with rfl | ⟨k, rfl⟩
        · by_cases hj0 : j.val = 0
          · have hc1 : c = 1 := by dsimp [j] at hj0; omega
            have hfix : π (Fin.last n) = Fin.last n := by
              have := Function.iterate_minimalPeriod (f := π) (x := Fin.last n)
              simpa [c, hc1] using this
            have h1 := hget.2
            simp only [hj0, zero_add, Function.iterate_one] at h1
            rw [h1, hfix]
          · have h1 := hget.1 ⟨0, by omega⟩
            simp only [zero_add, Function.iterate_one] at h1
            rw [h1]
            change ((π^[1] (Fin.last n)).castPred (hne_last ⟨0, by omega⟩)).castSucc = π (Fin.last n)
            rw [Fin.castSucc_castPred, Function.iterate_one]
        · have hseq_val : (seq k).castSucc = π^[k.val + 1] (Fin.last n) := by
            change ((π^[k.val + 1] (Fin.last n)).castPred (hne_last k)).castSucc = _
            exact Fin.castSucc_castPred _ _
          by_cases hlast : k.val + 1 < j.val
          · have h1 := hget.1 k
            have h2 := hget.1 ⟨k.val + 1, hlast⟩
            have hseq_next : (seq ⟨k.val + 1, hlast⟩).castSucc = π^[k.val + 2] (Fin.last n) := by
              change ((π^[k.val + 2] (Fin.last n)).castPred (hne_last ⟨k.val + 1, hlast⟩)).castSucc = _
              exact Fin.castSucc_castPred _ _
            calc (orbitList seq).formPerm (seq k).castSucc
                = (orbitList seq).formPerm^[k.val + 2] (Fin.last n) := by
                  rw [Function.iterate_succ_apply', h1]
              _ = (seq ⟨k.val + 1, hlast⟩).castSucc := h2
              _ = π^[k.val + 2] (Fin.last n) := hseq_next
              _ = π (seq k).castSucc := by rw [Function.iterate_succ_apply', hseq_val]
          · have hk_end : k.val + 1 = j.val := by omega
            have h1 := hget.1 k
            have h2 := hget.2
            have hstep : (orbitList seq).formPerm (seq k).castSucc =
                (orbitList seq).formPerm^[k.val + 2] (Fin.last n) := by
              rw [Function.iterate_succ_apply', h1]
            calc (orbitList seq).formPerm (seq k).castSucc
                = (orbitList seq).formPerm^[k.val + 2] (Fin.last n) := hstep
              _ = (orbitList seq).formPerm^[j.val + 1] (Fin.last n) := by
                  rw [show k.val + 2 = j.val + 1 by omega]
              _ = Fin.last n := h2
              _ = π^[c] (Fin.last n) := (Function.iterate_minimalPeriod (f := π) (x := Fin.last n)).symm
              _ = π (seq k).castSucc := by
                  rw [show c = (k.val + 1) + 1 by dsimp [j] at hk_end; omega,
                    Function.iterate_succ_apply', hseq_val]
      have hρ_fix : ∀ x ∈ orbitList seq, ρ x = x := by
        intro x hx
        change ((orbitList seq).formPerm)⁻¹ (π x) = x
        rw [← hfp_agree x hx]
        exact Equiv.symm_apply_apply _ _
      have hρ_mem : ∀ x : Fin (n + 1), ρ x ∈ orbitCompl seq ↔ x ∈ orbitCompl seq := by
        intro x
        simp only [orbitCompl, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · intro hρx hx
          rw [hρ_fix x hx] at hρx
          exact hρx hx
        · intro hx hρx
          have h1 : ρ (ρ x) = ρ x := hρ_fix (ρ x) hρx
          have h2 : ρ x = x := ρ.injective h1
          rw [h2] at hρx
          exact hx hρx
      let ρSub : Equiv.Perm {x : Fin (n + 1) // x ∈ orbitCompl seq} :=
        Equiv.Perm.subtypePerm ρ hρ_mem
      let e : Fin (n - j.val) ≃ {x : Fin (n + 1) // x ∈ orbitCompl seq} :=
        ((orbitCompl seq).orderIsoOfFin (orbitCompl_card (Nat.lt_succ_iff.mp j.isLt) seq)).toEquiv
      let τ : Equiv.Perm (Fin (n - j.val)) := Equiv.permCongr e.symm ρSub
      refine ⟨⟨j, seq, τ⟩, ?_⟩
      dsimp [Φ]
      have hlift : liftComplPerm (Nat.lt_succ_iff.mp j.isLt) seq τ = ρ := by
        refine Equiv.ext fun x => ?_
        unfold liftComplPerm
        by_cases hx : x ∈ orbitCompl seq
        · have hx' : x = (e (e.symm ⟨x, hx⟩)).val :=
            congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩).symm
          have h1 : (τ.extendDomain e) (e (e.symm ⟨x, hx⟩)).val = (e (τ (e.symm ⟨x, hx⟩))).val :=
            Equiv.Perm.extendDomain_apply_image τ e (e.symm ⟨x, hx⟩)
          have h2 : τ (e.symm ⟨x, hx⟩) = e.symm (ρSub ⟨x, hx⟩) := by
            simp only [τ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
          change (τ.extendDomain e) x = ρ x
          rw [hx', h1, h2, e.apply_symm_apply, ← hx']
          rfl
        · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
          have hmem : x ∈ orbitList seq := by
            simp [orbitCompl] at hx; exact hx
          exact (hρ_fix x hmem).symm
      rw [hlift]
      simp [ρ]
  unfold permCycleSum
  rw [← Fintype.sum_equiv (Equiv.ofBijective Φ hΦ_bij)
    (fun d => ((allCycleLengths (Φ d)).map f).prod)
    (fun π => ((allCycleLengths π).map f).prod) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_bij (fun (j : Fin (n + 1)) _ => j.val)
    (fun j _ => Finset.mem_range.mpr j.isLt)
    (fun j1 _ j2 _ h => Fin.ext h)
    (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ => ?_)
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  dsimp only [Φ]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ seq : Fin j.val ↪ Fin n,
      ∑ τ : Equiv.Perm (Fin (n - j.val)),
        ((allCycleLengths ((orbitList seq).formPerm * liftComplPerm hj seq τ)).map f).prod =
      f (j.val + 1) * permCycleSum f (n - j.val) := fun seq => by
    unfold permCycleSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [allCycleLengths_orbit_mul hj seq τ, Multiset.map_cons, Multiset.prod_cons]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← Polynomial.C_eq_natCast, mul_assoc]
  rfl

/-! ### 2. Exact Cycle-Colored Permutation Formulas for `S_k` and `T_k` -/

/-- Cycle weight polynomial $f_S(v, c) = v \sum_{j=1}^c X^j$. -/
noncomputable def cycleWeightS (v c : ℕ) : Polynomial ℚ :=
  C (v : ℚ) * ∑ j ∈ Finset.Icc 1 c, X ^ j

/-- Cycle weight polynomial $f_H(c) = \sum_{j=0}^c X^j$. -/
noncomputable def cycleWeightH (c : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (c + 1), X ^ j

lemma cyclePolyS_eq_permCycleSum (v k : ℕ) :
    cyclePolyS v k = permCycleSum (cycleWeightS v) k := rfl

lemma cyclePolyT_eq_permCycleSum (k : ℕ) :
    cyclePolyT k = C (k : ℚ) * X * permCycleSum cycleWeightH (k - 1) := rfl

lemma psiPoly_succ (v b : ℕ) :
    C ((b + 1 : ℕ) : ℚ) * psiPoly v (b + 1) =
      (C (v : ℚ) * X - C (b : ℚ) * (1 - X)) * psiPoly v b := by
  unfold psiPoly
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul]
  have hb : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  calc C ((b + 1 : ℕ) : ℚ) * (C ((b + 1 : ℕ) : ℚ)⁻¹ * C ((Nat.factorial b : ℚ)⁻¹) *
        ((∏ r ∈ Finset.range b, (C (v : ℚ) * X - C (r : ℚ) * (1 - X))) *
          (C (v : ℚ) * X - C (b : ℚ) * (1 - X))))
      = (C (((b + 1 : ℕ) : ℚ) * ((b + 1 : ℕ) : ℚ)⁻¹)) *
          ((C (v : ℚ) * X - C (b : ℚ) * (1 - X)) *
            (C ((Nat.factorial b : ℚ)⁻¹) *
              ∏ r ∈ Finset.range b, (C (v : ℚ) * X - C (r : ℚ) * (1 - X)))) := by
        rw [map_mul]; ring
    _ = _ := by rw [mul_inv_cancel₀ hb, map_one, one_mul]

/-- Three-term recurrence for Thawinrak's `S_k(w; v)` (`k ≥ 2`). -/
lemma thawinrakS_three_term (v k : ℕ) (hk : 2 ≤ k) :
    C (k : ℚ) * thawinrakS v k =
      (C ((k - 1 : ℕ) : ℚ) + C ((k - 1 + v : ℕ) : ℚ) * X) * thawinrakS v (k - 1) -
        C ((k - 2 : ℕ) : ℚ) * X * thawinrakS v (k - 2) := by
  have hk_ne : k ≠ 0 := by omega
  have hkm1_ne : k - 1 ≠ 0 := by omega
  have hS_k : thawinrakS v k = ∑ b ∈ Finset.Icc 1 k, C (Nat.choose (k - 1) (b - 1) : ℚ) * psiPoly v b := by
    simp [thawinrakS, hk_ne]
  have hS_km1 : thawinrakS v (k - 1) =
      ∑ b ∈ Finset.Icc 1 (k - 1), C (Nat.choose (k - 2) (b - 1) : ℚ) * psiPoly v b := by
    simp [thawinrakS, hkm1_ne, show k - 1 - 1 = k - 2 by omega]
  have hvw_psi : ∀ b : ℕ, C (v : ℚ) * X * psiPoly v b =
      C ((b + 1 : ℕ) : ℚ) * psiPoly v (b + 1) + C (b : ℚ) * (1 - X) * psiPoly v b := fun b => by
    have h := psiPoly_succ v b
    calc C (v : ℚ) * X * psiPoly v b
        = (C (v : ℚ) * X - C (b : ℚ) * (1 - X)) * psiPoly v b +
            C (b : ℚ) * (1 - X) * psiPoly v b := by ring
      _ = C ((b + 1 : ℕ) : ℚ) * psiPoly v (b + 1) + C (b : ℚ) * (1 - X) * psiPoly v b := by
        rw [← h]
  have hvwS : C (v : ℚ) * X * thawinrakS v (k - 1) =
      (∑ b ∈ Finset.Icc 2 k, C ((b * Nat.choose (k - 2) (b - 2) : ℕ) : ℚ) * psiPoly v b) +
      (1 - X) * ∑ b ∈ Finset.Icc 1 (k - 1), C ((b * Nat.choose (k - 2) (b - 1) : ℕ) : ℚ) * psiPoly v b := by
    rw [hS_km1, Finset.mul_sum]
    have hsplit : ∑ b ∈ Finset.Icc 1 (k - 1),
        C (v : ℚ) * X * (C (Nat.choose (k - 2) (b - 1) : ℚ) * psiPoly v b) =
        (∑ b ∈ Finset.Icc 1 (k - 1),
          C (Nat.choose (k - 2) (b - 1) : ℚ) * (C ((b + 1 : ℕ) : ℚ) * psiPoly v (b + 1))) +
        (∑ b ∈ Finset.Icc 1 (k - 1),
          (1 - X) * (C ((b * Nat.choose (k - 2) (b - 1) : ℕ) : ℚ) * psiPoly v b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc C (v : ℚ) * X * (C (Nat.choose (k - 2) (b - 1) : ℚ) * psiPoly v b)
          = C (Nat.choose (k - 2) (b - 1) : ℚ) * (C (v : ℚ) * X * psiPoly v b) := by ring
        _ = C (Nat.choose (k - 2) (b - 1) : ℚ) *
              (C ((b + 1 : ℕ) : ℚ) * psiPoly v (b + 1) + C (b : ℚ) * (1 - X) * psiPoly v b) := by
            rw [hvw_psi b]
        _ = _ := by rw [Nat.cast_mul, map_mul]; ring
    rw [hsplit, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij' (fun b _ => b + 1) (fun d _ => d - 1)
      (fun b hb => by rw [Finset.mem_Icc] at hb ⊢; omega)
      (fun d hd => by rw [Finset.mem_Icc] at hd ⊢; omega)
      (fun b _ => by omega)
      (fun d hd => by rw [Finset.mem_Icc] at hd; omega)
      (fun b hb => by
        rw [Finset.mem_Icc] at hb
        rw [show b + 1 - 2 = b - 1 by omega, Nat.cast_mul, map_mul]; ring)
  -- Express every term as a sum over `b ∈ Finset.Icc 1 k` of `coeff * psiPoly v b`
  have hS_km2 : C ((k - 2 : ℕ) : ℚ) * thawinrakS v (k - 2) =
      ∑ b ∈ Finset.Icc 1 k,
        C (((k - 2) * Nat.choose (k - 3) (b - 1) : ℕ) : ℚ) * psiPoly v b := by
    by_cases hk2 : k = 2
    · subst hk2; simp
    · have hkm2_ne : k - 2 ≠ 0 := by omega
      simp only [thawinrakS, hkm2_ne, ↓reduceIte, show k - 2 - 1 = k - 3 by omega, Finset.mul_sum]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 2 ≤ k))
        fun b hb hnot => ?_).trans (Finset.sum_congr rfl fun b _ => ?_)
      · rw [Finset.mem_Icc] at hb hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : k - 3 < b - 1)]
        simp
      · rw [Nat.cast_mul, map_mul]; ring
  have hsum_k : C (k : ℚ) * thawinrakS v k =
      ∑ b ∈ Finset.Icc 1 k, C ((k * Nat.choose (k - 1) (b - 1) : ℕ) : ℚ) * psiPoly v b := by
    rw [hS_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [Nat.cast_mul, map_mul]; ring
  have hsum_km1 : thawinrakS v (k - 1) =
      ∑ b ∈ Finset.Icc 1 k, C (Nat.choose (k - 2) (b - 1) : ℚ) * psiPoly v b := by
    rw [hS_km1]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 1 ≤ k)) fun b hb hnot => ?_
    rw [Finset.mem_Icc] at hb hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : k - 2 < b - 1), Nat.cast_zero, map_zero, zero_mul]
  have hsum_b1 : ∑ b ∈ Finset.Icc 1 (k - 1), C ((b * Nat.choose (k - 2) (b - 1) : ℕ) : ℚ) * psiPoly v b =
      ∑ b ∈ Finset.Icc 1 k, C ((b * Nat.choose (k - 2) (b - 1) : ℕ) : ℚ) * psiPoly v b := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 1 ≤ k)) fun b hb hnot => ?_
    rw [Finset.mem_Icc] at hb hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : k - 2 < b - 1), mul_zero, Nat.cast_zero,
      map_zero, zero_mul]
  have hsum_b2 : ∑ b ∈ Finset.Icc 2 k, C ((b * Nat.choose (k - 2) (b - 2) : ℕ) : ℚ) * psiPoly v b =
      ∑ b ∈ Finset.Icc 1 k,
        (if b = 1 then 0 else C ((b * Nat.choose (k - 2) (b - 2) : ℕ) : ℚ)) * psiPoly v b := by
    have h1 : ∑ b ∈ Finset.Icc 2 k, C ((b * Nat.choose (k - 2) (b - 2) : ℕ) : ℚ) * psiPoly v b =
        ∑ b ∈ Finset.Icc 2 k,
          (if b = 1 then 0 else C ((b * Nat.choose (k - 2) (b - 2) : ℕ) : ℚ)) * psiPoly v b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_Icc] at hb
      simp [show b ≠ 1 by omega]
    rw [h1]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2)) fun b hb hnot => ?_
    rw [Finset.mem_Icc] at hb hnot
    simp [show b = 1 by omega]
  rw [hsum_b1, hsum_b2] at hvwS
  have hchoose_absorb : ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      r * Nat.choose n r = n * Nat.choose (n - 1) (r - 1) := fun n r hr hrn => by
    have h1 := Nat.choose_mul_factorial_mul_factorial hrn
    have h2 := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ n - 1 by omega)
    rw [show n - 1 - (r - 1) = n - r by omega] at h2
    have hr_fac : Nat.factorial r = r * Nat.factorial (r - 1) := by
      cases r with | zero => omega | succ r' => simp [Nat.factorial_succ]
    have hn_fac : Nat.factorial n = n * Nat.factorial (n - 1) := by
      cases n with | zero => omega | succ n' => simp [Nat.factorial_succ]
    have hmul : (r * Nat.choose n r) * (Nat.factorial (r - 1) * Nat.factorial (n - r)) =
        (n * Nat.choose (n - 1) (r - 1)) * (Nat.factorial (r - 1) * Nat.factorial (n - r)) := by
      calc (r * Nat.choose n r) * (Nat.factorial (r - 1) * Nat.factorial (n - r))
          = Nat.choose n r * (r * Nat.factorial (r - 1)) * Nat.factorial (n - r) := by ring
        _ = Nat.choose n r * Nat.factorial r * Nat.factorial (n - r) := by rw [← hr_fac]
        _ = Nat.factorial n := h1
        _ = n * Nat.factorial (n - 1) := hn_fac
        _ = n * (Nat.choose (n - 1) (r - 1) * Nat.factorial (r - 1) * Nat.factorial (n - r)) := by rw [h2]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
  have htarget : C (k : ℚ) * thawinrakS v k -
      (C ((k - 1 : ℕ) : ℚ) + C ((k - 1 + v : ℕ) : ℚ) * X) * thawinrakS v (k - 1) +
        C ((k - 2 : ℕ) : ℚ) * X * thawinrakS v (k - 2) = 0 := by
    have hlin : C (k : ℚ) * thawinrakS v k -
        (C ((k - 1 : ℕ) : ℚ) + C ((k - 1 + v : ℕ) : ℚ) * X) * thawinrakS v (k - 1) +
          C ((k - 2 : ℕ) : ℚ) * X * thawinrakS v (k - 2) =
        C (k : ℚ) * thawinrakS v k -
          C ((k - 1 : ℕ) : ℚ) * (1 + X) * thawinrakS v (k - 1) -
          C (v : ℚ) * X * thawinrakS v (k - 1) +
          X * (C ((k - 2 : ℕ) : ℚ) * thawinrakS v (k - 2)) := by
      rw [Nat.cast_add, map_add]; ring
    rw [hlin, hsum_k, hvwS, hsum_km1, hS_km2]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have hconst : (k : ℚ) * (Nat.choose (k - 1) (b - 1) : ℚ) -
        ((k - 1 : ℕ) : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) -
        (if b = 1 then 0 else (b : ℚ) * (Nat.choose (k - 2) (b - 2) : ℚ)) -
        (b : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) = 0 := by
      have hpas : Nat.choose (k - 1) (b - 1) =
          (if b = 1 then 0 else Nat.choose (k - 2) (b - 2)) + Nat.choose (k - 2) (b - 1) := by
        cases b with
        | zero => omega
        | succ b' =>
          cases b' with
          | zero => simp
          | succ b'' =>
            simp only [show b'' + 1 + 1 ≠ 1 by omega, ↓reduceIte,
              show b'' + 1 + 1 - 1 = b'' + 1 by omega, show b'' + 1 + 1 - 2 = b'' by omega]
            have hkm1 : k - 1 = (k - 2) + 1 := by omega
            rw [hkm1, Nat.choose_succ_succ]
      have hident : (k - b) * Nat.choose (k - 1) (b - 1) = (k - 1) * Nat.choose (k - 2) (b - 1) := by
        by_cases hbk : b = k
        · subst hbk
          simp [Nat.choose_eq_zero_of_lt (by omega : b - 2 < b - 1)]
        · have hsym1 : Nat.choose (k - 1) (b - 1) = Nat.choose (k - 1) (k - b) := by
            rw [← Nat.choose_symm (by omega : b - 1 ≤ k - 1), show k - 1 - (b - 1) = k - b by omega]
          have hsym2 : Nat.choose (k - 2) (b - 1) = Nat.choose (k - 2) (k - b - 1) := by
            rw [← Nat.choose_symm (by omega : b - 1 ≤ k - 2), show k - 2 - (b - 1) = k - b - 1 by omega]
          rw [hsym1, hsym2]
          simpa [show k - 1 - 1 = k - 2 by omega] using
            hchoose_absorb (k - 1) (k - b) (by omega) (by omega)
      have hpas_q : (Nat.choose (k - 1) (b - 1) : ℚ) =
          (if b = 1 then 0 else (Nat.choose (k - 2) (b - 2) : ℚ)) + (Nat.choose (k - 2) (b - 1) : ℚ) := by
        split_ifs at hpas ⊢ <;> exact_mod_cast hpas
      have hident_q : ((k : ℚ) - (b : ℚ)) * (Nat.choose (k - 1) (b - 1) : ℚ) =
          ((k - 1 : ℕ) : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) := by
        have hkb : ((k - b : ℕ) : ℚ) = (k : ℚ) - (b : ℚ) := Nat.cast_sub hb.2
        rw [← hkb]
        exact_mod_cast hident
      by_cases hb1 : b = 1
      · subst hb1
        simp only [↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
          sub_zero]
        have hkm1_q : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      · simp only [hb1, ↓reduceIte] at hpas_q ⊢
        have hmul_b : (b : ℚ) * (Nat.choose (k - 1) (b - 1) : ℚ) =
            (b : ℚ) * (Nat.choose (k - 2) (b - 2) : ℚ) + (b : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) := by
          rw [hpas_q]; ring
        linarith
    have hXpart : -((k - 1 : ℕ) : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) +
        (b : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) +
        ((k - 2 : ℕ) : ℚ) * (Nat.choose (k - 3) (b - 1) : ℚ) = 0 := by
      by_cases hbk1 : k - 1 ≤ b
      · by_cases hbk2 : b = k - 1
        · subst hbk2
          by_cases hk2 : k = 2
          · subst hk2; norm_num
          · have hz : Nat.choose (k - 3) (k - 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hz]; simp
        · have hz1 : Nat.choose (k - 2) (b - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hz2 : Nat.choose (k - 3) (b - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hz1, hz2]; ring
      · have hident2 : (k - 1 - b) * Nat.choose (k - 2) (b - 1) =
            (k - 2) * Nat.choose (k - 3) (b - 1) := by
          have hsym1 : Nat.choose (k - 2) (b - 1) = Nat.choose (k - 2) (k - 1 - b) := by
            rw [← Nat.choose_symm (by omega : b - 1 ≤ k - 2), show k - 2 - (b - 1) = k - 1 - b by omega]
          have hsym2 : Nat.choose (k - 3) (b - 1) = Nat.choose (k - 3) (k - 1 - b - 1) := by
            rw [← Nat.choose_symm (by omega : b - 1 ≤ k - 3), show k - 3 - (b - 1) = k - 1 - b - 1 by omega]
          rw [hsym1, hsym2]
          simpa [show k - 2 - 1 = k - 3 by omega] using
            hchoose_absorb (k - 2) (k - 1 - b) (by omega) (by omega)
        have hident2_q : (((k - 1 : ℕ) : ℚ) - (b : ℚ)) * (Nat.choose (k - 2) (b - 1) : ℚ) =
            ((k - 2 : ℕ) : ℚ) * (Nat.choose (k - 3) (b - 1) : ℚ) := by
          have hsub : ((k - 1 - b : ℕ) : ℚ) = ((k - 1 : ℕ) : ℚ) - (b : ℚ) := Nat.cast_sub (by omega)
          rw [← hsub]
          exact_mod_cast hident2
        linarith
    have hfactor :
        C ((k * Nat.choose (k - 1) (b - 1) : ℕ) : ℚ) * psiPoly v b -
        C ((k - 1 : ℕ) : ℚ) * (1 + X) * (C (Nat.choose (k - 2) (b - 1) : ℚ) * psiPoly v b) -
        ((if b = 1 then 0 else C ((b * Nat.choose (k - 2) (b - 2) : ℕ) : ℚ)) * psiPoly v b +
          (1 - X) * (C ((b * Nat.choose (k - 2) (b - 1) : ℕ) : ℚ) * psiPoly v b)) +
        X * (C (((k - 2) * Nat.choose (k - 3) (b - 1) : ℕ) : ℚ) * psiPoly v b) =
        (C ((k : ℚ) * (Nat.choose (k - 1) (b - 1) : ℚ) -
            ((k - 1 : ℕ) : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) -
            (if b = 1 then 0 else (b : ℚ) * (Nat.choose (k - 2) (b - 2) : ℚ)) -
            (b : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ)) +
          C (-((k - 1 : ℕ) : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) +
            (b : ℚ) * (Nat.choose (k - 2) (b - 1) : ℚ) +
            ((k - 2 : ℕ) : ℚ) * (Nat.choose (k - 3) (b - 1) : ℚ)) * X) * psiPoly v b := by
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte, Nat.cast_mul, map_mul, map_sub, map_add, map_neg, map_zero]
        ring
      · simp only [hb1, ↓reduceIte, Nat.cast_mul, map_mul, map_sub, map_add, map_neg]
        ring
    rw [hfactor, hconst, hXpart]
    simp
  calc C (k : ℚ) * thawinrakS v k
      = (C (k : ℚ) * thawinrakS v k -
          (C ((k - 1 : ℕ) : ℚ) + C ((k - 1 + v : ℕ) : ℚ) * X) * thawinrakS v (k - 1) +
            C ((k - 2 : ℕ) : ℚ) * X * thawinrakS v (k - 2)) +
          ((C ((k - 1 : ℕ) : ℚ) + C ((k - 1 + v : ℕ) : ℚ) * X) * thawinrakS v (k - 1) -
            C ((k - 2 : ℕ) : ℚ) * X * thawinrakS v (k - 2)) := by ring
    _ = _ := by rw [htarget, zero_add]

/-- Normalized cycle polynomial $s_k = \frac{1}{k!} \mathrm{cyclePolyS}(v, k)$. -/
noncomputable def normCycleS (v k : ℕ) : Polynomial ℚ :=
  C ((Nat.factorial k : ℚ)⁻¹) * cyclePolyS v k

lemma normCycleS_conv (v n : ℕ) :
    C ((n + 1 : ℕ) : ℚ) * normCycleS v (n + 1) =
      ∑ j ∈ Finset.range (n + 1), cycleWeightS v (j + 1) * normCycleS v (n - j) := by
  unfold normCycleS
  rw [cyclePolyS_eq_permCycleSum, permCycleSum_succ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hdesc : Nat.descFactorial n j * Nat.factorial (n - j) = Nat.factorial n := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n by omega)
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    linarith
  have hfac_n1 : (Nat.factorial (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hq : ((n + 1 : ℕ) : ℚ) * (Nat.factorial (n + 1) : ℚ)⁻¹ * (Nat.descFactorial n j : ℚ) =
      (Nat.factorial (n - j) : ℚ)⁻¹ := by
    have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hne2 : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne3 : (Nat.factorial (n - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdesc_q : (Nat.descFactorial n j : ℚ) * (Nat.factorial (n - j) : ℚ) = (Nat.factorial n : ℚ) := by
      exact_mod_cast hdesc
    rw [hfac_n1]
    field_simp [hne1, hne2, hne3]
    linarith
  calc C ((n + 1 : ℕ) : ℚ) * (C (Nat.factorial (n + 1) : ℚ)⁻¹ *
        (C (Nat.descFactorial n j : ℚ) * cycleWeightS v (j + 1) * permCycleSum (cycleWeightS v) (n - j)))
      = C (((n + 1 : ℕ) : ℚ) * (Nat.factorial (n + 1) : ℚ)⁻¹ * (Nat.descFactorial n j : ℚ)) *
          cycleWeightS v (j + 1) * cyclePolyS v (n - j) := by
        simp only [map_mul, cyclePolyS_eq_permCycleSum]; ring
    _ = C (Nat.factorial (n - j) : ℚ)⁻¹ * cycleWeightS v (j + 1) * cyclePolyS v (n - j) := by
        rw [hq]
    _ = cycleWeightS v (j + 1) * (C (Nat.factorial (n - j) : ℚ)⁻¹ * cyclePolyS v (n - j)) := by
        ring

lemma one_sub_X_mul_cycleWeightS (v c : ℕ) :
    (1 - X) * cycleWeightS v c = C (v : ℚ) * (X - X ^ (c + 1)) := by
  unfold cycleWeightS
  have hgeom : (1 - X) * (∑ j ∈ Finset.Icc 1 c, (X : Polynomial ℚ) ^ j) = X - X ^ (c + 1) := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ c + 1), mul_add, ih]
      ring
  calc (1 - X) * (C (v : ℚ) * ∑ j ∈ Finset.Icc 1 c, X ^ j)
      = C (v : ℚ) * ((1 - X) * ∑ j ∈ Finset.Icc 1 c, X ^ j) := by ring
    _ = C (v : ℚ) * (X - X ^ (c + 1)) := by rw [hgeom]

/-- **Problem 6.4 (`S_k`):** Exact cycle-colored permutation identity
$k!\, S_k(w; v) = \sum_{\pi \in S_k} \prod_{c \in \operatorname{cyc}(\pi)} v \sum_{j=1}^c w^j$. -/
theorem cyclePolyS_eq_factorial_mul_thawinrakS (v k : ℕ) :
    C ((Nat.factorial k : ℕ) : ℚ) * thawinrakS v k = cyclePolyS v k := by
  have hnorm : ∀ m : ℕ, normCycleS v m = thawinrakS v m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 =>
        unfold normCycleS thawinrakS
        rw [cyclePolyS_eq_permCycleSum, permCycleSum_zero]
        simp
      | 1 =>
        have h1 := normCycleS_conv v 0
        have h0 : normCycleS v 0 = 1 := ih 0 (by omega)
        simp only [zero_add, Nat.cast_one, map_one, one_mul, Finset.range_one,
          Finset.sum_singleton, Nat.sub_zero, h0, mul_one] at h1
        rw [h1]
        unfold cycleWeightS thawinrakS psiPoly
        simp
      | 2 =>
        have h2 := normCycleS_conv v 1
        have h0 : normCycleS v 0 = 1 := ih 0 (by omega)
        have h1 : normCycleS v 1 = C (v : ℚ) * X := by
          rw [ih 1 (by omega)]; unfold thawinrakS psiPoly; simp
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.sub_self, h0, h1, cycleWeightS] at h2
        have hS2 : C (2 : ℚ) * thawinrakS v 2 =
            C (v : ℚ) * X * (C (v : ℚ) * X) + C (v : ℚ) * (X + X ^ 2) := by
          unfold thawinrakS psiPoly
          have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
          simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, hIcc12, Finset.sum_pair (by decide : 1 ≠ 2),
            Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
          have h2inv : (C (2 : ℚ) : Polynomial ℚ) * C (1 / 2) = 1 := by
            rw [← map_mul]; norm_num
          have hc2 : (C (2 : ℚ) : Polynomial ℚ) = 2 := map_ofNat C 2
          norm_num [Nat.choose, Nat.factorial]
          calc (C (2 : ℚ) : Polynomial ℚ) *
                ((v : Polynomial ℚ) * X + C (1 / 2) * ((v : Polynomial ℚ) * X * ((v : Polynomial ℚ) * X - (1 - X))))
              = (C (2 : ℚ) : Polynomial ℚ) * ((v : Polynomial ℚ) * X) +
                ((C (2 : ℚ) : Polynomial ℚ) * C (1 / 2)) * ((v : Polynomial ℚ) * X * ((v : Polynomial ℚ) * X - (1 - X))) := by
                ring
            _ = 2 * ((v : Polynomial ℚ) * X) + 1 * ((v : Polynomial ℚ) * X * ((v : Polynomial ℚ) * X - (1 - X))) := by
                rw [h2inv, hc2]
            _ = _ := by ring
        have heq2 : C (2 : ℚ) * normCycleS v 2 = C (2 : ℚ) * thawinrakS v 2 := by
          rw [hS2]
          simpa [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), mul_one] using h2
        exact mul_left_cancel₀ (by norm_num : (C (2 : ℚ) : Polynomial ℚ) ≠ 0) heq2
      | m' + 3 =>
        let A : ℕ → Polynomial ℚ := fun r => ∑ i ∈ Finset.range (r + 1), normCycleS v i
        let B : ℕ → Polynomial ℚ := fun r =>
          ∑ j ∈ Finset.range (r + 1), X ^ (j + 2) * normCycleS v (r - j)
        have hL : ∀ r : ℕ, (1 - X) * (C ((r + 1 : ℕ) : ℚ) * normCycleS v (r + 1)) =
            C (v : ℚ) * X * A r - C (v : ℚ) * B r := fun r => by
          rw [normCycleS_conv, Finset.mul_sum]
          have hrew : ∑ j ∈ Finset.range (r + 1),
              (1 - X) * (cycleWeightS v (j + 1) * normCycleS v (r - j)) =
              (∑ j ∈ Finset.range (r + 1), C (v : ℚ) * X * normCycleS v (r - j)) -
              (∑ j ∈ Finset.range (r + 1), C (v : ℚ) * (X ^ (j + 2) * normCycleS v (r - j))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, one_sub_X_mul_cycleWeightS]
            ring
          rw [hrew, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          congr 1
          dsimp [A]
          refine Finset.sum_bij' (fun j _ => r - j) (fun i _ => r - i)
            (fun j hj => by rw [Finset.mem_range] at hj ⊢; omega)
            (fun i hi => by rw [Finset.mem_range] at hi ⊢; omega)
            (fun j hj => by rw [Finset.mem_range] at hj; omega)
            (fun i hi => by rw [Finset.mem_range] at hi; omega)
            (fun _ _ => rfl)
        have hA_diff : ∀ r : ℕ, A (r + 1) - A r = normCycleS v (r + 1) := fun r => by
          dsimp [A]; rw [Finset.sum_range_succ]; ring
        have hB_diff : ∀ r : ℕ, B (r + 1) - X * B r = X ^ 2 * normCycleS v (r + 1) := fun r => by
          dsimp [B]
          rw [Finset.sum_range_succ', Finset.mul_sum]
          simp only [zero_add, Nat.sub_zero, Nat.succ_sub_succ]
          have htail : ∑ j ∈ Finset.range (r + 1), X ^ (j + 1 + 2) * normCycleS v (r - j) =
              ∑ j ∈ Finset.range (r + 1), X * (X ^ (j + 2) * normCycleS v (r - j)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [htail]; ring
        have hL2 := hL (m' + 2)
        have hL1 := hL (m' + 1)
        have hL0 := hL m'
        have hcomb : (1 - X) * (C ((m' + 3 : ℕ) : ℚ) * normCycleS v (m' + 3) -
            (1 + X) * (C ((m' + 2 : ℕ) : ℚ) * normCycleS v (m' + 2)) +
            X * (C ((m' + 1 : ℕ) : ℚ) * normCycleS v (m' + 1))) =
            (1 - X) * (C (v : ℚ) * X * normCycleS v (m' + 2)) := by
          calc (1 - X) * (C ((m' + 3 : ℕ) : ℚ) * normCycleS v (m' + 3) -
                (1 + X) * (C ((m' + 2 : ℕ) : ℚ) * normCycleS v (m' + 2)) +
                X * (C ((m' + 1 : ℕ) : ℚ) * normCycleS v (m' + 1)))
              = (1 - X) * (C ((m' + 3 : ℕ) : ℚ) * normCycleS v (m' + 3)) -
                (1 + X) * ((1 - X) * (C ((m' + 2 : ℕ) : ℚ) * normCycleS v (m' + 2))) +
                X * ((1 - X) * (C ((m' + 1 : ℕ) : ℚ) * normCycleS v (m' + 1))) := by ring
            _ = (C (v : ℚ) * X * A (m' + 2) - C (v : ℚ) * B (m' + 2)) -
                (1 + X) * (C (v : ℚ) * X * A (m' + 1) - C (v : ℚ) * B (m' + 1)) +
                X * (C (v : ℚ) * X * A m' - C (v : ℚ) * B m') := by rw [hL2, hL1, hL0]
            _ = C (v : ℚ) * X * ((A (m' + 2) - A (m' + 1)) - X * (A (m' + 1) - A m')) -
                C (v : ℚ) * ((B (m' + 2) - X * B (m' + 1)) - (B (m' + 1) - X * B m')) := by ring
            _ = C (v : ℚ) * X * (normCycleS v (m' + 2) - X * normCycleS v (m' + 1)) -
                C (v : ℚ) * (X ^ 2 * normCycleS v (m' + 2) - X ^ 2 * normCycleS v (m' + 1)) := by
                rw [hA_diff (m' + 1), hA_diff m', hB_diff (m' + 1), hB_diff m']
            _ = (1 - X) * (C (v : ℚ) * X * normCycleS v (m' + 2)) := by ring
        have h1mX : (1 - X : Polynomial ℚ) ≠ 0 := by
          intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
        have hrec := mul_left_cancel₀ h1mX hcomb
        have hSrec := thawinrakS_three_term v (m' + 3) (by omega)
        simp only [show m' + 3 - 1 = m' + 2 by omega, show m' + 3 - 2 = m' + 1 by omega] at hSrec
        rw [ih (m' + 2) (by omega), ih (m' + 1) (by omega)] at hrec
        have hEq : C ((m' + 3 : ℕ) : ℚ) * normCycleS v (m' + 3) =
            C ((m' + 3 : ℕ) : ℚ) * thawinrakS v (m' + 3) := by
          rw [hSrec]
          have hcast : C ((m' + 2 + v : ℕ) : ℚ) = C ((m' + 2 : ℕ) : ℚ) + C (v : ℚ) := by
            rw [Nat.cast_add, map_add]
          rw [hcast]
          calc C ((m' + 3 : ℕ) : ℚ) * normCycleS v (m' + 3)
              = (C ((m' + 3 : ℕ) : ℚ) * normCycleS v (m' + 3) -
                  (1 + X) * (C ((m' + 2 : ℕ) : ℚ) * thawinrakS v (m' + 2)) +
                  X * (C ((m' + 1 : ℕ) : ℚ) * thawinrakS v (m' + 1))) +
                (1 + X) * (C ((m' + 2 : ℕ) : ℚ) * thawinrakS v (m' + 2)) -
                X * (C ((m' + 1 : ℕ) : ℚ) * thawinrakS v (m' + 1)) := by ring
            _ = C (v : ℚ) * X * thawinrakS v (m' + 2) +
                (1 + X) * (C ((m' + 2 : ℕ) : ℚ) * thawinrakS v (m' + 2)) -
                X * (C ((m' + 1 : ℕ) : ℚ) * thawinrakS v (m' + 1)) := by rw [hrec]
            _ = _ := by ring
        exact mul_left_cancel₀ (by
          rw [ne_eq, Polynomial.C_eq_zero]; exact Nat.cast_ne_zero.mpr (by omega)) hEq
  have h := hnorm k
  unfold normCycleS at h
  have hfac_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc C ((Nat.factorial k : ℕ) : ℚ) * thawinrakS v k
      = C ((Nat.factorial k : ℕ) : ℚ) * (C (Nat.factorial k : ℚ)⁻¹ * cyclePolyS v k) := by rw [← h]
    _ = C ((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ)⁻¹) * cyclePolyS v k := by
        rw [map_mul]; ring
    _ = cyclePolyS v k := by rw [mul_inv_cancel₀ hfac_ne, map_one, one_mul]

lemma phiPoly_succ_eq_psiPoly (d : ℕ) :
    C ((d + 1 : ℕ) : ℚ) * phiPoly (d + 1) = psiPoly 1 d := by
  unfold phiPoly psiPoly
  have hd_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul]
  have hprod : ∏ r ∈ Finset.Ico 1 (d + 1), (C (r : ℚ) * X - C ((r - 1 : ℕ) : ℚ)) =
      ∏ r ∈ Finset.range d, (C ((1 : ℕ) : ℚ) * X - C (r : ℚ) * (1 - X)) := by
    refine Finset.prod_bij' (fun r _ => r - 1) (fun r _ => r + 1)
      (fun r hr => by rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega)
      (fun r hr => by rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega)
      (fun r hr => by rw [Finset.mem_Ico] at hr; omega)
      (fun r _ => by omega)
      (fun r hr => by
        rw [Finset.mem_Ico] at hr
        have hrcast : (r : ℚ) = ((r - 1 : ℕ) : ℚ) + 1 := by
          exact_mod_cast (show r = (r - 1) + 1 by omega)
        rw [hrcast, Nat.cast_one, map_add, map_one]; ring)
  rw [hprod]
  calc C ((d + 1 : ℕ) : ℚ) * (C ((d + 1 : ℕ) : ℚ)⁻¹ * C (Nat.factorial d : ℚ)⁻¹ *
        ∏ r ∈ Finset.range d, (C ((1 : ℕ) : ℚ) * X - C (r : ℚ) * (1 - X)))
      = C (((d + 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ)⁻¹) *
          (C (Nat.factorial d : ℚ)⁻¹ *
            ∏ r ∈ Finset.range d, (C ((1 : ℕ) : ℚ) * X - C (r : ℚ) * (1 - X))) := by
        rw [map_mul]; ring
    _ = _ := by rw [mul_inv_cancel₀ hd_ne, map_one, one_mul]

lemma thawinrakT_sum_thawinrakS (m : ℕ) :
    C ((m + 2 : ℕ) : ℚ) * thawinrakT (m + 1) =
      X * ∑ j ∈ Finset.range (m + 1), thawinrakS 1 j := by
  induction m with
  | zero =>
    unfold thawinrakT thawinrakS phiPoly
    have hIco12 : Finset.Ico 1 2 = {1} := by decide
    simp only [Nat.reduceAdd, zero_add, Nat.sub_self, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, map_one, one_mul, hIco12, Finset.prod_singleton,
      Nat.cast_zero, map_zero, sub_zero, Finset.range_one, ↓reduceIte, mul_one,
      Nat.factorial_two, Nat.cast_ofNat]
    rw [← mul_assoc, ← map_mul]
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : C ((m + 3 : ℕ) : ℚ) * thawinrakT (m + 2) -
        C ((m + 2 : ℕ) : ℚ) * thawinrakT (m + 1) = X * thawinrakS 1 (m + 1) := by
      have hXpsi : ∀ b : ℕ, X * psiPoly 1 b =
          psiPoly 1 (b + 1) + C ((b : ℚ) / ((b + 1 : ℕ) : ℚ)) * psiPoly 1 b := fun b => by
        have h := psiPoly_succ 1 b
        simp only [Nat.cast_one] at h
        have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
        have hlin : C ((b + 1 : ℕ) : ℚ) * (X * psiPoly 1 b) =
            C ((b + 1 : ℕ) : ℚ) * (psiPoly 1 (b + 1) + C ((b : ℚ) / ((b + 1 : ℕ) : ℚ)) * psiPoly 1 b) := by
          calc C ((b + 1 : ℕ) : ℚ) * (X * psiPoly 1 b)
              = (C (1 : ℚ) * X - C (b : ℚ) * (1 - X)) * psiPoly 1 b + C (b : ℚ) * psiPoly 1 b := by
                rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
            _ = C ((b + 1 : ℕ) : ℚ) * psiPoly 1 (b + 1) + C (b : ℚ) * psiPoly 1 b := by rw [← h]
            _ = C ((b + 1 : ℕ) : ℚ) * (psiPoly 1 (b + 1) +
                  C ((b : ℚ) / ((b + 1 : ℕ) : ℚ)) * psiPoly 1 b) := by
                rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hb1]
        exact mul_left_cancel₀ (by rw [ne_eq, Polynomial.C_eq_zero]; exact hb1) hlin
      have hphi_eq : ∀ d : ℕ, phiPoly (d + 1) = C (((d + 1 : ℕ) : ℚ)⁻¹) * psiPoly 1 d := fun d => by
        have h := phiPoly_succ_eq_psiPoly d
        have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        calc phiPoly (d + 1)
            = C (((d + 1 : ℕ) : ℚ)⁻¹ * ((d + 1 : ℕ) : ℚ)) * phiPoly (d + 1) := by
              rw [inv_mul_cancel₀ hd1, map_one, one_mul]
          _ = C (((d + 1 : ℕ) : ℚ)⁻¹) * (C ((d + 1 : ℕ) : ℚ) * phiPoly (d + 1)) := by
              rw [map_mul, mul_assoc]
          _ = C (((d + 1 : ℕ) : ℚ)⁻¹) * psiPoly 1 d := by rw [h]
      have hRHS : X * thawinrakS 1 (m + 1) =
          ∑ d ∈ Finset.Icc 1 (m + 2),
            C ((if d = 1 then (0 : ℚ) else (Nat.choose m (d - 2) : ℚ)) +
              (Nat.choose m (d - 1) : ℚ) * ((d : ℚ) / ((d + 1 : ℕ) : ℚ))) * psiPoly 1 d := by
        simp only [thawinrakS, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Finset.mul_sum]
        have hsplit : ∑ b ∈ Finset.Icc 1 (m + 1),
            X * (C (Nat.choose m (b - 1) : ℚ) * psiPoly 1 b) =
            (∑ b ∈ Finset.Icc 1 (m + 1), C (Nat.choose m (b - 1) : ℚ) * psiPoly 1 (b + 1)) +
            (∑ b ∈ Finset.Icc 1 (m + 1),
              C ((Nat.choose m (b - 1) : ℚ) * ((b : ℚ) / ((b + 1 : ℕ) : ℚ))) * psiPoly 1 b) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          calc X * (C (Nat.choose m (b - 1) : ℚ) * psiPoly 1 b)
              = C (Nat.choose m (b - 1) : ℚ) * (X * psiPoly 1 b) := by ring
            _ = C (Nat.choose m (b - 1) : ℚ) *
                  (psiPoly 1 (b + 1) + C ((b : ℚ) / ((b + 1 : ℕ) : ℚ)) * psiPoly 1 b) := by
                rw [hXpsi b]
            _ = _ := by rw [map_mul]; ring
        rw [hsplit]
        have hs1 : ∑ b ∈ Finset.Icc 1 (m + 1), C (Nat.choose m (b - 1) : ℚ) * psiPoly 1 (b + 1) =
            ∑ d ∈ Finset.Icc 1 (m + 2),
              C (if d = 1 then (0 : ℚ) else (Nat.choose m (d - 2) : ℚ)) * psiPoly 1 d := by
          have hshift : ∑ b ∈ Finset.Icc 1 (m + 1), C (Nat.choose m (b - 1) : ℚ) * psiPoly 1 (b + 1) =
              ∑ d ∈ Finset.Icc 2 (m + 2),
                C (if d = 1 then (0 : ℚ) else (Nat.choose m (d - 2) : ℚ)) * psiPoly 1 d := by
            refine Finset.sum_bij' (fun b _ => b + 1) (fun d _ => d - 1)
              (fun b hb => by rw [Finset.mem_Icc] at hb ⊢; omega)
              (fun d hd => by rw [Finset.mem_Icc] at hd ⊢; omega)
              (fun _ _ => by omega)
              (fun d hd => by rw [Finset.mem_Icc] at hd; omega)
              (fun b hb => by
                rw [Finset.mem_Icc] at hb
                simp [show b ≠ 0 by omega, show b + 1 - 2 = b - 1 by omega])
          rw [hshift]
          refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2)) fun d hd hnot => ?_
          rw [Finset.mem_Icc] at hd hnot
          simp [show d = 1 by omega]
        have hs2 : ∑ b ∈ Finset.Icc 1 (m + 1),
            C ((Nat.choose m (b - 1) : ℚ) * ((b : ℚ) / ((b + 1 : ℕ) : ℚ))) * psiPoly 1 b =
            ∑ d ∈ Finset.Icc 1 (m + 2),
              C ((Nat.choose m (d - 1) : ℚ) * ((d : ℚ) / ((d + 1 : ℕ) : ℚ))) * psiPoly 1 d := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m + 1 ≤ m + 2))
            fun d hd hnot => ?_
          rw [Finset.mem_Icc] at hd hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : m < d - 1)]
          simp
        rw [hs1, hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => by rw [map_add]; ring
      have hLHS : C ((m + 3 : ℕ) : ℚ) * thawinrakT (m + 2) -
          C ((m + 2 : ℕ) : ℚ) * thawinrakT (m + 1) =
          ∑ d ∈ Finset.Icc 1 (m + 2),
            C ((((m + 3 : ℕ) : ℚ) * (Nat.choose (m + 1) (d - 1) : ℚ) -
              ((m + 2 : ℕ) : ℚ) * (Nat.choose m (d - 1) : ℚ)) / ((d + 1 : ℕ) : ℚ)) * psiPoly 1 d := by
        unfold thawinrakT
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, Finset.mul_sum]
        have hpad : ∑ d ∈ Finset.Icc 1 (m + 1),
            C ((m + 2 : ℕ) : ℚ) * (C (Nat.choose m (d - 1) : ℚ) * phiPoly (d + 1)) =
            ∑ d ∈ Finset.Icc 1 (m + 2),
              C ((m + 2 : ℕ) : ℚ) * (C (Nat.choose m (d - 1) : ℚ) * phiPoly (d + 1)) := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m + 1 ≤ m + 2))
            fun d hd hnot => ?_
          rw [Finset.mem_Icc] at hd hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : m < d - 1)]
          simp
        rw [hpad, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hphi_eq d, div_eq_mul_inv, map_mul, map_sub, map_mul, map_mul]
        ring
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      congr 1
      have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      apply congrArg C
      rw [div_eq_iff hd1]
      by_cases hd_eq1 : d = 1
      · subst hd_eq1
        simp only [↓reduceIte, zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          mul_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat]
        push_cast; ring
      · simp only [hd_eq1, ↓reduceIte]
        have hpas : Nat.choose (m + 1) (d - 1) = Nat.choose m (d - 2) + Nat.choose m (d - 1) := by
          have hd_arg : d - 1 = (d - 2) + 1 := by omega
          rw [hd_arg, Nat.choose_succ_succ]
        have hmul_id : (m + 2 - d) * Nat.choose m (d - 2) = (d - 1) * Nat.choose m (d - 1) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ m + 1 by omega)
          by_cases hdm : d - 1 ≤ m
          · have h2 := Nat.choose_mul_factorial_mul_factorial hdm
            have h3 := Nat.choose_mul_factorial_mul_factorial (show d - 2 ≤ m by omega)
            have hf1 : Nat.factorial (d - 1) = (d - 1) * Nat.factorial (d - 2) := by
              have : d - 1 = (d - 2) + 1 := by omega
              rw [this, Nat.factorial_succ]
            have hf2 : Nat.factorial (m - (d - 2)) = (m + 2 - d) * Nat.factorial (m - (d - 1)) := by
              have : m - (d - 2) = (m - (d - 1)) + 1 := by omega
              rw [this, Nat.factorial_succ]
              congr 1; omega
            have hmul : ((m + 2 - d) * Nat.choose m (d - 2)) *
                (Nat.factorial (d - 2) * Nat.factorial (m - (d - 1))) =
                ((d - 1) * Nat.choose m (d - 1)) *
                (Nat.factorial (d - 2) * Nat.factorial (m - (d - 1))) := by
              calc ((m + 2 - d) * Nat.choose m (d - 2)) *
                    (Nat.factorial (d - 2) * Nat.factorial (m - (d - 1)))
                  = Nat.choose m (d - 2) * Nat.factorial (d - 2) *
                      ((m + 2 - d) * Nat.factorial (m - (d - 1))) := by ring
                _ = Nat.choose m (d - 2) * Nat.factorial (d - 2) * Nat.factorial (m - (d - 2)) := by
                    rw [← hf2]
                _ = Nat.factorial m := h3
                _ = Nat.choose m (d - 1) * Nat.factorial (d - 1) * Nat.factorial (m - (d - 1)) := h2.symm
                _ = Nat.choose m (d - 1) * ((d - 1) * Nat.factorial (d - 2)) *
                      Nat.factorial (m - (d - 1)) := by rw [hf1]
                _ = _ := by ring
            exact Nat.eq_of_mul_eq_mul_right
              (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
          · have hdeq : d = m + 2 := by omega
            subst hdeq
            simp
        have hpas_q : (Nat.choose (m + 1) (d - 1) : ℚ) =
            (Nat.choose m (d - 2) : ℚ) + (Nat.choose m (d - 1) : ℚ) := by exact_mod_cast hpas
        have hmul_q : (((m + 2 : ℕ) : ℚ) - (d : ℚ)) * (Nat.choose m (d - 2) : ℚ) =
            ((d : ℚ) - 1) * (Nat.choose m (d - 1) : ℚ) := by
          have hs1 : ((m + 2 - d : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) - (d : ℚ) := Nat.cast_sub hd.2
          have hs2 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
            rw [Nat.cast_sub hd.1, Nat.cast_one]
          rw [← hs1, ← hs2]
          exact_mod_cast hmul_id
        rw [hpas_q]
        field_simp [hd1]
        push_cast at hmul_q ⊢
        linarith
    calc C ((m + 3 : ℕ) : ℚ) * thawinrakT (m + 2)
        = C ((m + 2 : ℕ) : ℚ) * thawinrakT (m + 1) +
            (C ((m + 3 : ℕ) : ℚ) * thawinrakT (m + 2) - C ((m + 2 : ℕ) : ℚ) * thawinrakT (m + 1)) := by
          ring
      _ = _ := by rw [hstep]

/-- **Problem 6.4 (`T_k`):** Exact cycle-colored permutation identity
$(k + 1)!\, T_k(w) = k w \sum_{\pi \in S_{k-1}} \prod_{c \in \operatorname{cyc}(\pi)} \sum_{j=0}^c w^j$. -/
theorem cyclePolyT_eq_factorial_mul_thawinrakT (k : ℕ) (hk : 1 ≤ k) :
    C ((Nat.factorial (k + 1) : ℕ) : ℚ) * thawinrakT k = cyclePolyT k := by
  let hNorm : ℕ → Polynomial ℚ := fun m => C (Nat.factorial m : ℚ)⁻¹ * permCycleSum cycleWeightH m
  let pSum : ℕ → Polynomial ℚ := fun m => ∑ j ∈ Finset.range (m + 1), normCycleS 1 j
  have hnorm_eq : ∀ m : ℕ, hNorm m = pSum m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        dsimp [hNorm, pSum, normCycleS]
        simp only [Finset.sum_singleton]
        rw [permCycleSum_zero, cyclePolyS_eq_permCycleSum, permCycleSum_zero]
        simp
      | succ m =>
        have hh_rec : C ((m + 1 : ℕ) : ℚ) * hNorm (m + 1) =
            ∑ j ∈ Finset.range (m + 1), cycleWeightH (j + 1) * hNorm (m - j) := by
          dsimp [hNorm]
          rw [permCycleSum_succ, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hdesc : Nat.descFactorial m j * Nat.factorial (m - j) = Nat.factorial m := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            linarith
          have hfac_m1 : (Nat.factorial (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * (Nat.factorial m : ℚ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hq : ((m + 1 : ℕ) : ℚ) * (Nat.factorial (m + 1) : ℚ)⁻¹ * (Nat.descFactorial m j : ℚ) =
              (Nat.factorial (m - j) : ℚ)⁻¹ := by
            have hne1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have hne2 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            have hne3 : (Nat.factorial (m - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hdesc_q : (Nat.descFactorial m j : ℚ) * (Nat.factorial (m - j) : ℚ) = (Nat.factorial m : ℚ) := by
              exact_mod_cast hdesc
            rw [hfac_m1]; field_simp [hne1, hne2, hne3]; linarith
          calc C ((m + 1 : ℕ) : ℚ) * (C (Nat.factorial (m + 1) : ℚ)⁻¹ *
                (C (Nat.descFactorial m j : ℚ) * cycleWeightH (j + 1) * permCycleSum cycleWeightH (m - j)))
              = C (((m + 1 : ℕ) : ℚ) * (Nat.factorial (m + 1) : ℚ)⁻¹ * (Nat.descFactorial m j : ℚ)) *
                  cycleWeightH (j + 1) * permCycleSum cycleWeightH (m - j) := by
                simp only [map_mul]; ring
            _ = _ := by rw [hq]; ring
        have hweight : ∀ c : ℕ, cycleWeightH c = 1 + cycleWeightS 1 c := fun c => by
          unfold cycleWeightH cycleWeightS
          rw [Finset.sum_range_succ', pow_zero, Nat.cast_one, map_one, one_mul, add_comm]
          congr 1
          refine Finset.sum_bij' (fun i _ => i + 1) (fun j _ => j - 1)
            (fun i hi => by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
            (fun j hj => by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
            (fun _ _ => by omega)
            (fun j hj => by rw [Finset.mem_Icc] at hj; omega)
            (fun _ _ => rfl)
        have hIH : ∑ j ∈ Finset.range (m + 1), cycleWeightH (j + 1) * hNorm (m - j) =
            ∑ j ∈ Finset.range (m + 1), (1 + cycleWeightS 1 (j + 1)) * pSum (m - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [hweight, ih (m - j) (by omega)]
        rw [hIH] at hh_rec
        have hsplit : ∑ j ∈ Finset.range (m + 1), (1 + cycleWeightS 1 (j + 1)) * pSum (m - j) =
            (∑ r ∈ Finset.range (m + 1), pSum r) +
            ∑ j ∈ Finset.range (m + 1), cycleWeightS 1 (j + 1) * pSum (m - j) := by
          have h1 : ∑ j ∈ Finset.range (m + 1), (1 + cycleWeightS 1 (j + 1)) * pSum (m - j) =
              (∑ j ∈ Finset.range (m + 1), pSum (m - j)) +
              ∑ j ∈ Finset.range (m + 1), cycleWeightS 1 (j + 1) * pSum (m - j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          congr 1
          refine Finset.sum_bij' (fun j _ => m - j) (fun r _ => m - r)
            (fun j hj => by rw [Finset.mem_range] at hj ⊢; omega)
            (fun r hr => by rw [Finset.mem_range] at hr ⊢; omega)
            (fun j hj => by rw [Finset.mem_range] at hj; omega)
            (fun r hr => by rw [Finset.mem_range] at hr; omega)
            (fun _ _ => rfl)
        have hpart1 : ∑ r ∈ Finset.range (m + 1), pSum r =
            ∑ q ∈ Finset.range (m + 1), C ((m + 1 - q : ℕ) : ℚ) * normCycleS 1 q := by
          dsimp [pSum]
          have htri : ∑ r ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (r + 1), normCycleS 1 q =
              ∑ r ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
                if q ≤ r then normCycleS 1 q else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.mem_range] at hr
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext q; simp only [Finset.mem_range, Finset.mem_filter]; omega
          rw [htri, Finset.sum_comm]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_range] at hq
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
          congr 2
          have hfilt : (Finset.range (m + 1)).filter (fun r => q ≤ r) = Finset.Ico q (m + 1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]
        have hpart2 : ∑ j ∈ Finset.range (m + 1), cycleWeightS 1 (j + 1) * pSum (m - j) =
            ∑ q ∈ Finset.range (m + 1), C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1) := by
          have hconv : ∀ q ∈ Finset.range (m + 1),
              C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1) =
              ∑ j ∈ Finset.range (m + 1),
                if j ≤ q then cycleWeightS 1 (j + 1) * normCycleS 1 (q - j) else 0 := fun q hq => by
            rw [Finset.mem_range] at hq
            rw [normCycleS_conv 1 q, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
          rw [Finset.sum_congr rfl hconv, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          dsimp [pSum]
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_bij' (fun i _ => i + j) (fun q _ => q - j)
            (fun i hi => by rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_range]; omega)
            (fun q hq => by rw [Finset.mem_filter, Finset.mem_range] at hq; rw [Finset.mem_range]; omega)
            (fun _ _ => by omega)
            (fun q hq => by rw [Finset.mem_filter] at hq; omega)
            (fun i _ => by simp)
        rw [hsplit, hpart1, hpart2] at hh_rec
        have hcomb : (∑ q ∈ Finset.range (m + 1), C ((m + 1 - q : ℕ) : ℚ) * normCycleS 1 q) +
            (∑ q ∈ Finset.range (m + 1), C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1)) =
            C ((m + 1 : ℕ) : ℚ) * pSum (m + 1) := by
          dsimp [pSum]
          rw [Finset.sum_range_succ' (fun q => C ((m + 1 - q : ℕ) : ℚ) * normCycleS 1 q),
            Finset.sum_range_succ (fun q => C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1)),
            Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
          simp only [Nat.sub_zero]
          have hmid : (∑ q ∈ Finset.range m, C ((m + 1 - (q + 1) : ℕ) : ℚ) * normCycleS 1 (q + 1)) +
              (∑ q ∈ Finset.range m, C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1)) =
              ∑ q ∈ Finset.range m, C ((m + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q hq => ?_
            rw [Finset.mem_range] at hq
            have hadd : ((m + 1 - (q + 1) : ℕ) : ℚ) + ((q + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
              exact_mod_cast (show m + 1 - (q + 1) + (q + 1) = m + 1 by omega)
            rw [← add_mul, ← map_add, hadd]
          calc (∑ q ∈ Finset.range m, C ((m + 1 - (q + 1) : ℕ) : ℚ) * normCycleS 1 (q + 1)) +
                C ((m + 1 : ℕ) : ℚ) * normCycleS 1 0 +
                ((∑ q ∈ Finset.range m, C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1)) +
                  C ((m + 1 : ℕ) : ℚ) * normCycleS 1 (m + 1))
              = ((∑ q ∈ Finset.range m, C ((m + 1 - (q + 1) : ℕ) : ℚ) * normCycleS 1 (q + 1)) +
                  (∑ q ∈ Finset.range m, C ((q + 1 : ℕ) : ℚ) * normCycleS 1 (q + 1))) +
                C ((m + 1 : ℕ) : ℚ) * normCycleS 1 0 +
                C ((m + 1 : ℕ) : ℚ) * normCycleS 1 (m + 1) := by ring
            _ = _ := by rw [hmid]; ring
        rw [hcomb] at hh_rec
        exact mul_left_cancel₀ (by
          rw [ne_eq, Polynomial.C_eq_zero]; exact Nat.cast_ne_zero.mpr (by omega)) hh_rec
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := thawinrakT_sum_thawinrakS m
  have h2 := hnorm_eq m
  have hp_eq : pSum m = ∑ j ∈ Finset.range (m + 1), thawinrakS 1 j := by
    dsimp [pSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold normCycleS
    rw [← cyclePolyS_eq_factorial_mul_thawinrakS 1 j]
    have hne : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  rw [hp_eq] at h2
  have hperm : permCycleSum cycleWeightH m =
      C ((Nat.factorial m : ℕ) : ℚ) * ∑ j ∈ Finset.range (m + 1), thawinrakS 1 j := by
    dsimp [hNorm] at h2
    have hne : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc permCycleSum cycleWeightH m
        = C ((Nat.factorial m : ℚ) * (Nat.factorial m : ℚ)⁻¹) * permCycleSum cycleWeightH m := by
          rw [mul_inv_cancel₀ hne, map_one, one_mul]
      _ = C ((Nat.factorial m : ℕ) : ℚ) * (C (Nat.factorial m : ℚ)⁻¹ * permCycleSum cycleWeightH m) := by
          rw [map_mul, mul_assoc]
      _ = _ := by rw [h2]
  rw [cyclePolyT_eq_permCycleSum, Nat.add_sub_cancel, hperm]
  have hfac : (Nat.factorial (m + 1 + 1) : ℚ) =
      ((m + 2 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) * (Nat.factorial m : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  calc C ((Nat.factorial (m + 1 + 1) : ℕ) : ℚ) * thawinrakT (m + 1)
      = C ((m + 1 : ℕ) : ℚ) * C ((Nat.factorial m : ℕ) : ℚ) *
          (C ((m + 2 : ℕ) : ℚ) * thawinrakT (m + 1)) := by
        rw [hfac, map_mul, map_mul]; ring
    _ = C ((m + 1 : ℕ) : ℚ) * C ((Nat.factorial m : ℕ) : ℚ) *
          (X * ∑ j ∈ Finset.range (m + 1), thawinrakS 1 j) := by rw [h1]
    _ = _ := by ring

end

end PreorderFilter

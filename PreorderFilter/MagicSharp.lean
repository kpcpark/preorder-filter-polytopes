module

public import Mathlib.Tactic
public import PreorderFilter.MagicShadows

/-!
# Preorder-Filter Polytopes — Module 5: Sharp Threshold (`n ≤ 3` Positive, `n = 4, 5` `c_{n-1} ≥ 0`)

Proves the complete `MainTheorem2Spec`:
1. Polymatroid-rank invariance `pgEhrhartPoly_eq_of_pgRankFn_eq` and right-coordinate permutation
   invariance `pgEhrhartPoly_perm_right`, collapsing arbitrary `(m, G, y)` (dropping `I_i = ∅`
   and merging duplicate neighborhoods) onto canonical `2^n - 1` subset families.
2. Complete positive proof of `IsMagicPositive n (pgEhrhartPoly G y)` for all `n ∈ {1, 2, 3}`,
   arbitrary `m`, and arbitrary positive integer weights `y ≥ 1` (reducing `n = 3` via matching
   bases and $S_3$-symmetry to the 15 canonical Hall orbits with nonnegative monomial shifts).
3. Complete nonnegativity of `c_{n-1}(P_G)` for all `n ∈ {2, 3, 4, 5}` (`m = n, y = 1, 1 ∈ P_G`),
   via exact bitmask shadow reduction (`25` sorted shadow tuples for `n = 4`, `371` for `n = 5`,
   `396` total) verified by pure kernel `decide` (0 `native_decide`).
4. Sharpness witness `C_6^(3)` with `1 ∈ P_{C_6^(3)}` and `c_5(P_{C_6^(3)}) = -1`.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Rank-Function Invariance, Coordinate Permutation Invariance, and `n = 1, 2` -/

/-- Two rational polynomials agreeing on all natural numbers are equal. -/
lemma poly_eq_of_nat_eval_eq (p q : Polynomial ℚ)
    (h : ∀ t : ℕ, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  by_contra hne
  have hr : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hroot : ∀ t : ℕ, (t : ℚ) ∈ (p - q).roots.toFinset := fun t => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h t, sub_self]
  let S : Finset ℚ := (Finset.range ((p - q).roots.toFinset.card + 1)).image (Nat.cast : ℕ → ℚ)
  have hsub : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hroot t
  have hcard : S.card = (p - q).roots.toFinset.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle := Finset.card_le_card hsub
  omega

/-- Any two bipartite-graph weight pairs with the same polymatroid rank function have identical
Postnikov Ehrhart polynomials (automatically dropping `I_i = ∅` and merging duplicate `I_i`). -/
theorem pgEhrhartPoly_eq_of_pgRankFn_eq {m1 m2 n : ℕ}
    (G1 : BipartiteGraph m1 n) (y1 : Fin m1 → ℕ)
    (G2 : BipartiteGraph m2 n) (y2 : Fin m2 → ℕ)
    (h : ∀ S : Finset (Fin n), pgRankFn G1 y1 S = pgRankFn G2 y2 S) :
    pgEhrhartPoly G1 y1 = pgEhrhartPoly G2 y2 := by
  have hpm : pgPolymatroid G1 y1 = pgPolymatroid G2 y2 := by
    unfold pgPolymatroid
    congr 1
    funext S
    exact h S
  have hP : minkowskiPolytope G1 y1 = minkowskiPolytope G2 y2 := by
    rw [minkowskiPolytope_eq_polymatroidPolytope, minkowskiPolytope_eq_polymatroidPolytope, hpm]
  refine poly_eq_of_nat_eval_eq _ _ fun t => ?_
  have h1 := (postnikov_ehrhart G1 y1 t).2
  have h2 := (postnikov_ehrhart G2 y2 t).2
  rw [hP] at h1
  linarith

/-- Relabeling the right vertices of `G` by a permutation `σ : Equiv.Perm (Fin n)` preserves
`draconianFinset` verbatim and therefore preserves `pgEhrhartPoly`. -/
theorem pgEhrhartPoly_perm_right {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    pgEhrhartPoly ⟨fun i => (G.neighbors i).map σ.toEmbedding⟩ y = pgEhrhartPoly G y := by
  unfold pgEhrhartPoly
  have hD : draconianFinset (⟨fun i => (G.neighbors i).map σ.toEmbedding⟩ : BipartiteGraph m n) =
      draconianFinset G := by
    ext a
    simp only [draconianFinset, Finset.mem_filter]
    refine and_congr_right fun _ => forall_congr' fun U => ?_
    have hbi : U.biUnion (fun i => (G.neighbors i).map σ.toEmbedding) =
        (U.biUnion G.neighbors).map σ.toEmbedding := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨i, hi, x, hx, rfl⟩; exact ⟨x, ⟨i, hi, hx⟩, rfl⟩
      · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩; exact ⟨i, hi, x, hx, rfl⟩
    rw [hbi, Finset.card_map]
  rw [hD]

/-- Complete positive proof of `Conjecture 6.1` for `n = 1` (arbitrary `m` and `y ≥ 1`). -/
theorem magicPositive_n1 {m : ℕ} (G : BipartiteGraph m 1) (y : Fin m → ℕ)
    (h1 : MinkowskiPolytopeContainsOne G) (hy : ∀ i, 1 ≤ y i) :
    IsMagicPositive 1 (pgEhrhartPoly G y) := by
  intro k hk
  rw [Finset.mem_range] at hk
  interval_cases k
  · rw [(magicPoly_coeff_zero_and_one G y).1]; norm_num
  · exact magicPoly_coeff_one_nonneg G y h1 hy

/-- Canonical 3-subset bipartite graph on `Fin 2`: `{0}, {1}, {0, 1}`. -/
def canonG2 : BipartiteGraph 3 2 where
  neighbors
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {0, 1}

lemma canonG2_neighbors_inj : Function.Injective canonG2.neighbors := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

lemma canonG2_neighbors_surj (S : Finset (Fin 2)) (hS : S.Nonempty) :
    ∃ k : Fin 3, canonG2.neighbors k = S := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · refine ⟨2, ?_⟩; ext x; fin_cases x <;> simp [canonG2, h0, h1]
  · refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp [canonG2, h0, h1]
  · refine ⟨1, ?_⟩; ext x; fin_cases x <;> simp [canonG2, h0, h1]
  · rcases hS with ⟨x, hx⟩; fin_cases x <;> contradiction

lemma collapse_n2 {m : ℕ} (G : BipartiteGraph m 2) (y : Fin m → ℕ) :
    let w : Fin 3 → ℕ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG2.neighbors k), y i
    ∀ S : Finset (Fin 2), pgRankFn G y S = pgRankFn canonG2 w S := by
  intro w S
  unfold pgRankFn
  have hpart :
      ∑ i : Fin m, (if (G.neighbors i ∩ S).Nonempty then y i else 0) =
      ∑ k : Fin 3, ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG2.neighbors k),
        (if (G.neighbors i ∩ S).Nonempty then y i else 0) := by
    let nonEmptyI := Finset.univ.filter fun i : Fin m => (G.neighbors i).Nonempty
    have hdrop : ∑ i : Fin m, (if (G.neighbors i ∩ S).Nonempty then y i else 0) =
        ∑ i ∈ nonEmptyI, (if (G.neighbors i ∩ S).Nonempty then y i else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hne : (G.neighbors i).Nonempty
      · simp [hne]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    rw [hdrop]
    have hbij_fib :
        ∑ k : Fin 3, ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG2.neighbors k),
          (if (G.neighbors i ∩ S).Nonempty then y i else 0) =
        ∑ k : Fin 3, ∑ i ∈ nonEmptyI.filter (fun i : Fin m => G.neighbors i = canonG2.neighbors k),
          (if (G.neighbors i ∩ S).Nonempty then y i else 0) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [nonEmptyI, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq; refine ⟨?_, heq⟩; rw [heq]; fin_cases k <;> decide
      · exact fun h => h.2
    rw [hbij_fib]
    have hfib_sum := Finset.sum_fiberwise_of_maps_to
      (s := nonEmptyI) (t := (Finset.univ : Finset (Fin 3)))
      (g := fun i => if h : (G.neighbors i).Nonempty then
        Classical.choose (canonG2_neighbors_surj (G.neighbors i) h) else 0)
      (fun _ _ => Finset.mem_univ _)
      (fun i => if (G.neighbors i ∩ S).Nonempty then y i else 0)
    rw [← hfib_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, nonEmptyI, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hne, hch⟩
      simp only [hne, ↓reduceDIte] at hch
      refine ⟨hne, ?_⟩
      rw [← hch, Classical.choose_spec (canonG2_neighbors_surj (G.neighbors i) hne)]
    · intro ⟨hne, heq⟩
      refine ⟨hne, ?_⟩
      simp only [hne, ↓reduceDIte]
      exact canonG2_neighbors_inj (by rw [Classical.choose_spec (canonG2_neighbors_surj (G.neighbors i) hne), heq])
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hhit : (canonG2.neighbors k ∩ S).Nonempty
  · simp only [hhit, ↓reduceIte, w]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]; simp [hhit]
  · simp only [hhit, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]; simp [hhit]

lemma canonG2_draconian_iff (a : Fin 3 → ℕ) :
    IsDraconian canonG2 a ↔ a 0 ≤ 1 ∧ a 1 ≤ 1 ∧ a 0 + a 1 + a 2 ≤ 2 := by
  constructor
  · intro hD
    have h0 := hD {0}; have h1 := hD {1}; have hall := hD Finset.univ
    simp only [Finset.sum_singleton, Finset.singleton_biUnion, Fin.sum_univ_three] at h0 h1 hall
    have hc0 : (canonG2.neighbors 0).card = 1 := by decide
    have hc1 : (canonG2.neighbors 1).card = 1 := by decide
    have hcu : (Finset.univ.biUnion canonG2.neighbors).card ≤ 2 := by
      simpa using Finset.card_le_univ (Finset.univ.biUnion canonG2.neighbors)
    omega
  · rintro ⟨h0, h1, hall⟩ U
    have hUsub : ∑ i ∈ U, a i ≤ (U.biUnion canonG2.neighbors).card := by
      have hcard_cases : (U.biUnion canonG2.neighbors).card = 0 ∨
          (U.biUnion canonG2.neighbors).card = 1 ∨
          (U.biUnion canonG2.neighbors).card = 2 := by
        have hle : (U.biUnion canonG2.neighbors).card ≤ 2 := by
          simpa using Finset.card_le_univ (U.biUnion canonG2.neighbors)
        omega
      rcases hcard_cases with hc0 | hc1 | hc2
      · rw [hc0]
        have hU0 : U = ∅ := by
          by_contra hne
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨i, hi⟩
          have hne_i : (canonG2.neighbors i).Nonempty := by fin_cases i <;> decide
          rcases hne_i with ⟨r, hr⟩
          have : r ∈ U.biUnion canonG2.neighbors := Finset.mem_biUnion.mpr ⟨i, hi, hr⟩
          have hpos : 0 < (U.biUnion canonG2.neighbors).card := Finset.card_pos.mpr ⟨r, this⟩
          omega
        simp [hU0]
      · rw [hc1]
        have h2_not : (2 : Fin 3) ∉ U := by
          intro h2
          have hsub2 : canonG2.neighbors 2 ⊆ U.biUnion canonG2.neighbors := fun r hr =>
            Finset.mem_biUnion.mpr ⟨2, h2, hr⟩
          have : 2 ≤ (U.biUnion canonG2.neighbors).card := by
            have hc2' : (canonG2.neighbors 2).card = 2 := by decide
            have hle := Finset.card_le_card hsub2
            rw [hc2'] at hle; exact hle
          omega
        have hnot01 : ¬ ((0 : Fin 3) ∈ U ∧ (1 : Fin 3) ∈ U) := by
          rintro ⟨h0U, h1U⟩
          have h0m : (0 : Fin 2) ∈ U.biUnion canonG2.neighbors :=
            Finset.mem_biUnion.mpr ⟨0, h0U, by decide⟩
          have h1m : (1 : Fin 2) ∈ U.biUnion canonG2.neighbors :=
            Finset.mem_biUnion.mpr ⟨1, h1U, by decide⟩
          have hsub01 : ({0, 1} : Finset (Fin 2)) ⊆ U.biUnion canonG2.neighbors := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub01
          rw [Finset.card_pair (by decide)] at this; omega
        by_cases h0U : (0 : Fin 3) ∈ U
        · have hU_eq : U = {0} := by
            ext i; fin_cases i
            · simp [h0U]
            · simp [show (1 : Fin 3) ∉ U from fun h1U => hnot01 ⟨h0U, h1U⟩]
            · simp [h2_not]
          rw [hU_eq, Finset.sum_singleton]; exact h0
        · by_cases h1U : (1 : Fin 3) ∈ U
          · have hU_eq : U = {1} := by
              ext i; fin_cases i
              · simp [h0U]
              · simp [h1U]
              · simp [h2_not]
            rw [hU_eq, Finset.sum_singleton]; exact h1
          · have hU_eq : U = ∅ := by
              ext i; fin_cases i <;> simp [h0U, h1U, h2_not]
            simp [hU_eq]
      · rw [hc2]
        calc ∑ i ∈ U, a i ≤ ∑ i : Fin 3, a i :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = a 0 + a 1 + a 2 := Fin.sum_univ_three a
          _ ≤ 2 := hall
    exact hUsub

lemma risingMagicFactor_two (y : ℕ) :
    risingMagicFactor y 2 =
      C ((2 : ℚ)⁻¹ * (y : ℚ)) * X + C ((2 : ℚ)⁻¹ * ((y : ℚ) * ((y : ℚ) - 1))) * X ^ 2 := by
  unfold risingMagicFactor
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero, map_zero,
    zero_add, map_one, map_mul, map_sub]
  ring

lemma canonG2_coeff_two (w : Fin 3 → ℕ) :
    2 * (magicPoly 2 (pgEhrhartPoly canonG2 w)).coeff 2 =
      2 * (w 0 : ℚ) * (w 1 : ℚ) + 2 * (w 0 : ℚ) * (w 2 : ℚ) - 2 * (w 0 : ℚ) +
      2 * (w 1 : ℚ) * (w 2 : ℚ) - 2 * (w 1 : ℚ) + (w 2 : ℚ) ^ 2 - 3 * (w 2 : ℚ) + 2 := by
  let L : List (Fin 3 → ℕ) :=
    [vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 1,
     vec3 1 1 0, vec3 1 0 1, vec3 0 1 1, vec3 0 0 2]
  have hD : draconianFinset canonG2 = L.toFinset := by
    ext a
    simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro ⟨_, hDrac⟩
      rcases (canonG2_draconian_iff a).mp hDrac with ⟨h0, h1, hall⟩
      have h2 : a 2 ≤ 2 := by omega
      have hcase : (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0) ∨
          (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 0) ∨ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1) ∨
          (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 0) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 1) ∨
          (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1) ∨ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 2) := by omega
      rcases hcase with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
          ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; right; left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; right; right; left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; right; right; right; left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; right; right; right; right; left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
      · right; right; right; right; right; right; right; ext i; fin_cases i <;> simp [vec3, e0, e1, e2]
    · intro hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun i => by fin_cases i <;> decide, (canonG2_draconian_iff _).mpr (by decide)⟩
  rw [magicPoly_pgEhrhartPoly, hD]
  have hnodup : L.Nodup := by decide
  rw [List.sum_toFinset _ hnodup]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_three, Fin.prod_univ_three, vec3, risingMagicFactor_zero, risingMagicFactor_one,
    risingMagicFactor_two]
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul]
  have htwo : C ((2 : ℚ)⁻¹) * (2 : Polynomial ℚ) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul]; norm_num
  have hpoly :
      (1 - X : Polynomial ℚ) ^ 2 +
      ((1 - X) * (C (w 0 : ℚ) * X) +
      ((1 - X) * (C (w 1 : ℚ) * X) +
      ((1 - X) * (C (w 2 : ℚ) * X) +
      (C (w 0 : ℚ) * X * (C (w 1 : ℚ) * X) +
      (C (w 0 : ℚ) * X * (C (w 2 : ℚ) * X) +
      (C (w 1 : ℚ) * X * (C (w 2 : ℚ) * X) +
      (C ((2 : ℚ)⁻¹ * (w 2 : ℚ)) * X +
        C ((2 : ℚ)⁻¹ * ((w 2 : ℚ) * ((w 2 : ℚ) - 1))) * X ^ 2))))))) =
      C (1 : ℚ) +
      C ((w 0 : ℚ) + (w 1 : ℚ) + (2 : ℚ)⁻¹ * 3 * (w 2 : ℚ) - 2) * X +
      C ((w 0 : ℚ) * (w 1 : ℚ) + (w 0 : ℚ) * (w 2 : ℚ) - (w 0 : ℚ) +
          (w 1 : ℚ) * (w 2 : ℚ) - (w 1 : ℚ) + (2 : ℚ)⁻¹ * (w 2 : ℚ) ^ 2 -
          (2 : ℚ)⁻¹ * 3 * (w 2 : ℚ) + 1) * X ^ 2 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    linear_combination -C (w 2 : ℚ) * (X - X ^ 2) * htwo
  rw [hpoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]
  norm_num; ring

/-- Complete positive proof of `Conjecture 6.1` for `n = 2` (arbitrary `m` and `y ≥ 1`). -/
theorem magicPositive_n2 {m : ℕ} (G : BipartiteGraph m 2) (y : Fin m → ℕ)
    (h1 : MinkowskiPolytopeContainsOne G) (hy : ∀ i, 1 ≤ y i) :
    IsMagicPositive 2 (pgEhrhartPoly G y) := by
  intro k hk
  rw [Finset.mem_range] at hk
  interval_cases k
  · rw [(magicPoly_coeff_zero_and_one G y).1]; norm_num
  · exact magicPoly_coeff_one_nonneg G y h1 hy
  · let w : Fin 3 → ℕ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG2.neighbors k), y i
    rw [pgEhrhartPoly_eq_of_pgRankFn_eq G y canonG2 w (collapse_n2 G y)]
    -- Extract a 2-vertex matching base `v ≤ w` with `v0 + v1 + v2 = 2` and Hall inequalities.
    rcases (minkowskiPolytopeContainsOne_iff_exists_matching G).mp h1 with ⟨f, hfinj, hfmem⟩
    let y0 : Fin m → ℕ := fun i => if i ∈ Finset.univ.image f then 1 else 0
    let v : Fin 3 → ℕ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG2.neighbors k), y0 i
    have hv_le : ∀ k : Fin 3, v k ≤ w k := fun k =>
      Finset.sum_le_sum fun i _ => by dsimp only [y0]; split_ifs <;> [exact hy i; exact Nat.zero_le _]
    have hrank_v : ∀ S : Finset (Fin 2), S.card ≤ pgRankFn canonG2 v S := by
      intro S
      rw [← collapse_n2 G y0 S]
      unfold pgRankFn
      calc S.card = ∑ _j ∈ S, (1 : ℕ) := by simp
        _ ≤ ∑ j ∈ S, (if (G.neighbors (f j) ∩ S).Nonempty then y0 (f j) else 0) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : (G.neighbors (f j) ∩ S).Nonempty := ⟨j, Finset.mem_inter.mpr ⟨hfmem j, hj⟩⟩
            have himg : f j ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j)
            simp only [hne, ↓reduceIte, y0, himg, le_refl]
        _ = ∑ i ∈ S.image f, (if (G.neighbors i ∩ S).Nonempty then y0 i else 0) :=
            (Finset.sum_image (f := fun i => if (G.neighbors i ∩ S).Nonempty then y0 i else 0)
              fun _ _ _ _ h => hfinj h).symm
        _ ≤ ∑ i : Fin m, (if (G.neighbors i ∩ S).Nonempty then y0 i else 0) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hv0 : 1 ≤ v 0 + v 2 := by
      have h := hrank_v {0}
      simp only [pgRankFn, Fin.sum_univ_three, Finset.card_singleton] at h
      have c0 : (canonG2.neighbors 0 ∩ {0}).Nonempty := by decide
      have c1 : ¬ (canonG2.neighbors 1 ∩ {0}).Nonempty := by decide
      have c2 : (canonG2.neighbors 2 ∩ {0}).Nonempty := by decide
      simp only [c0, c1, c2, ↓reduceIte] at h; omega
    have hv1 : 1 ≤ v 1 + v 2 := by
      have h := hrank_v {1}
      simp only [pgRankFn, Fin.sum_univ_three, Finset.card_singleton] at h
      have c0 : ¬ (canonG2.neighbors 0 ∩ {1}).Nonempty := by decide
      have c1 : (canonG2.neighbors 1 ∩ {1}).Nonempty := by decide
      have c2 : (canonG2.neighbors 2 ∩ {1}).Nonempty := by decide
      simp only [c0, c1, c2, ↓reduceIte] at h; omega
    have hvsum : v 0 + v 1 + v 2 = 2 := by
      have h := collapse_n2 G y0 Finset.univ
      change pgRankFn G y0 Finset.univ = pgRankFn canonG2 v Finset.univ at h
      have hr1 : pgRankFn canonG2 v Finset.univ = v 0 + v 1 + v 2 := by
        simp only [pgRankFn, Fin.sum_univ_three, Finset.inter_univ]
        have c0 : (canonG2.neighbors 0).Nonempty := by decide
        have c1 : (canonG2.neighbors 1).Nonempty := by decide
        have c2 : (canonG2.neighbors 2).Nonempty := by decide
        simp [c0, c1, c2]
      have hr2 : pgRankFn G y0 Finset.univ = 2 := by
        unfold pgRankFn
        calc ∑ i : Fin m, (if (G.neighbors i ∩ Finset.univ).Nonempty then y0 i else 0)
            = ∑ i ∈ Finset.univ.image f, (if (G.neighbors i ∩ Finset.univ).Nonempty then y0 i else 0) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp only [y0, hi, ↓reduceIte, ite_self]
          _ = ∑ j : Fin 2, (if (G.neighbors (f j) ∩ Finset.univ).Nonempty then y0 (f j) else 0) :=
              Finset.sum_image (f := fun i => if (G.neighbors i ∩ Finset.univ).Nonempty then y0 i else 0)
                fun _ _ _ _ h => hfinj h
          _ = ∑ _j : Fin 2, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : (G.neighbors (f j) ∩ Finset.univ).Nonempty := ⟨j, by simp [hfmem j]⟩
              have himg : f j ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j)
              simp only [hne, ↓reduceIte, y0, himg]
          _ = 2 := by simp
      omega
    have hw_decomp : ∀ k : Fin 3, (w k : ℚ) = (v k : ℚ) + ((w k - v k : ℕ) : ℚ) := fun k => by
      have := hv_le k; exact_mod_cast (Nat.add_sub_of_le this).symm
    have h2c2 := canonG2_coeff_two w
    rw [hw_decomp 0, hw_decomp 1, hw_decomp 2] at h2c2
    set e0 : ℚ := ((w 0 - v 0 : ℕ) : ℚ)
    set e1 : ℚ := ((w 1 - v 1 : ℕ) : ℚ)
    set e2 : ℚ := ((w 2 - v 2 : ℕ) : ℚ)
    have he0 : 0 ≤ e0 := Nat.cast_nonneg _
    have he1 : 0 ≤ e1 := Nat.cast_nonneg _
    have he2 : 0 ≤ e2 := Nat.cast_nonneg _
    have hcase : (v 0 = 1 ∧ v 1 = 1 ∧ v 2 = 0) ∨ (v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 1) ∨
        (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 2) := by omega
    rcases hcase with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
      · rw [a0, a1, a2] at h2c2; push_cast at h2c2; nlinarith

/-! ### 2. Complete Positive Proof for `n = 3` via `Deg3Poly7` & 15 $S_3$-Orbits -/

/-- Canonical 7-subset bipartite graph on `Fin 3`:
`{0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}`. -/
def canonG3 : BipartiteGraph 7 3 where
  neighbors
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {2}
    | ⟨3, _⟩ => {0, 1}
    | ⟨4, _⟩ => {0, 2}
    | ⟨5, _⟩ => {1, 2}
    | ⟨6, _⟩ => {0, 1, 2}

lemma canonG3_neighbors_inj : Function.Injective canonG3.neighbors := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

lemma canonG3_neighbors_surj (S : Finset (Fin 3)) (hS : S.Nonempty) :
    ∃ k : Fin 7, canonG3.neighbors k = S := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
  · refine ⟨6, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · refine ⟨3, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · refine ⟨4, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · refine ⟨0, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · refine ⟨5, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · refine ⟨1, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · refine ⟨2, ?_⟩; ext x; fin_cases x <;> simp [canonG3, h0, h1, h2]
  · rcases hS with ⟨x, hx⟩; fin_cases x <;> contradiction

lemma collapse_n3 {m : ℕ} (G : BipartiteGraph m 3) (y : Fin m → ℕ) :
    let w : Fin 7 → ℕ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG3.neighbors k), y i
    ∀ S : Finset (Fin 3), pgRankFn G y S = pgRankFn canonG3 w S := by
  intro w S
  unfold pgRankFn
  have hpart :
      ∑ i : Fin m, (if (G.neighbors i ∩ S).Nonempty then y i else 0) =
      ∑ k : Fin 7, ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG3.neighbors k),
        (if (G.neighbors i ∩ S).Nonempty then y i else 0) := by
    let nonEmptyI := Finset.univ.filter fun i : Fin m => (G.neighbors i).Nonempty
    have hdrop : ∑ i : Fin m, (if (G.neighbors i ∩ S).Nonempty then y i else 0) =
        ∑ i ∈ nonEmptyI, (if (G.neighbors i ∩ S).Nonempty then y i else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hne : (G.neighbors i).Nonempty
      · simp [hne]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    rw [hdrop]
    have hbij_fib :
        ∑ k : Fin 7, ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG3.neighbors k),
          (if (G.neighbors i ∩ S).Nonempty then y i else 0) =
        ∑ k : Fin 7, ∑ i ∈ nonEmptyI.filter (fun i : Fin m => G.neighbors i = canonG3.neighbors k),
          (if (G.neighbors i ∩ S).Nonempty then y i else 0) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [nonEmptyI, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq; refine ⟨?_, heq⟩; rw [heq]; fin_cases k <;> decide
      · exact fun h => h.2
    rw [hbij_fib]
    have hfib_sum := Finset.sum_fiberwise_of_maps_to
      (s := nonEmptyI) (t := (Finset.univ : Finset (Fin 7)))
      (g := fun i => if h : (G.neighbors i).Nonempty then
        Classical.choose (canonG3_neighbors_surj (G.neighbors i) h) else 0)
      (fun _ _ => Finset.mem_univ _)
      (fun i => if (G.neighbors i ∩ S).Nonempty then y i else 0)
    rw [← hfib_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, nonEmptyI, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hne, hch⟩
      simp only [hne, ↓reduceDIte] at hch
      refine ⟨hne, ?_⟩
      rw [← hch, Classical.choose_spec (canonG3_neighbors_surj (G.neighbors i) hne)]
    · intro ⟨hne, heq⟩
      refine ⟨hne, ?_⟩
      simp only [hne, ↓reduceDIte]
      exact canonG3_neighbors_inj (by rw [Classical.choose_spec (canonG3_neighbors_surj (G.neighbors i) hne), heq])
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hhit : (canonG3.neighbors k ∩ S).Nonempty
  · simp only [hhit, ↓reduceIte, w]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]; simp [hhit]
  · simp only [hhit, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]; simp [hhit]

def vec7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Fin 7 → ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6

def isDrac3 (a : Fin 7 → ℕ) : Bool :=
  decide (a 0 ≤ 1 ∧ a 1 ≤ 1 ∧ a 2 ≤ 1 ∧
    a 0 + a 1 + a 3 ≤ 2 ∧ a 0 + a 2 + a 4 ≤ 2 ∧ a 1 + a 2 + a 5 ≤ 2 ∧
    a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 ≤ 3)

lemma canonG3_draconian_iff (a : Fin 7 → ℕ) :
    IsDraconian canonG3 a ↔ isDrac3 a = true := by
  simp only [isDrac3, decide_eq_true_eq]
  have hsum7 : ∑ i : Fin 7, a i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 := by
    simp [Fin.sum_univ_succ]; ring
  constructor
  · intro hD
    have h0 := hD {0}; have h1 := hD {1}; have h2 := hD {2}
    have h01 := hD {0, 1, 3}; have h02 := hD {0, 2, 4}; have h12 := hD {1, 2, 5}
    have hall := hD Finset.univ
    have hc0 : (({0} : Finset (Fin 7)).biUnion canonG3.neighbors).card = 1 := by decide
    have hc1 : (({1} : Finset (Fin 7)).biUnion canonG3.neighbors).card = 1 := by decide
    have hc2 : (({2} : Finset (Fin 7)).biUnion canonG3.neighbors).card = 1 := by decide
    have hc01 : (({0, 1, 3} : Finset (Fin 7)).biUnion canonG3.neighbors).card = 2 := by decide
    have hc02 : (({0, 2, 4} : Finset (Fin 7)).biUnion canonG3.neighbors).card = 2 := by decide
    have hc12 : (({1, 2, 5} : Finset (Fin 7)).biUnion canonG3.neighbors).card = 2 := by decide
    have hcu : (Finset.univ.biUnion canonG3.neighbors).card = 3 := by decide
    rw [hc0, Finset.sum_singleton] at h0
    rw [hc1, Finset.sum_singleton] at h1
    rw [hc2, Finset.sum_singleton] at h2
    rw [hc01, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h01
    rw [hc02, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h02
    rw [hc12, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h12
    rw [hcu, hsum7] at hall
    omega
  · rintro ⟨h0, h1, h2, h01, h02, h12, hall⟩ U
    set S := U.biUnion canonG3.neighbors
    have hmem_sub : ∀ k ∈ U, canonG3.neighbors k ⊆ S := fun k hk r hr =>
      Finset.mem_biUnion.mpr ⟨k, hk, hr⟩
    by_cases m0 : (0 : Fin 3) ∈ S <;> by_cases m1 : (1 : Fin 3) ∈ S <;> by_cases m2 : (2 : Fin 3) ∈ S
    · have hcard : S.card = 3 := by
        have : S = Finset.univ := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i : Fin 7, a i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 := hsum7
        _ ≤ 3 := hall
    · have hcard : S.card = 2 := by
        have : S = {0, 1} := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      have hUsub : U ⊆ {0, 1, 3} := fun k hk => by
        have hs := hmem_sub k hk
        fin_cases k <;> (first | decide | exact absurd (hs (by decide)) m2)
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i ∈ ({0, 1, 3} : Finset (Fin 7)), a i :=
            Finset.sum_le_sum_of_subset hUsub
        _ = a 0 + (a 1 + a 3) := by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        _ ≤ 2 := by omega
    · have hcard : S.card = 2 := by
        have : S = {0, 2} := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      have hUsub : U ⊆ {0, 2, 4} := fun k hk => by
        have hs := hmem_sub k hk
        fin_cases k <;> (first | decide | exact absurd (hs (by decide)) m1)
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i ∈ ({0, 2, 4} : Finset (Fin 7)), a i :=
            Finset.sum_le_sum_of_subset hUsub
        _ = a 0 + (a 2 + a 4) := by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        _ ≤ 2 := by omega
    · have hcard : S.card = 1 := by
        have : S = {0} := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      have hUsub : U ⊆ {0} := fun k hk => by
        have hs := hmem_sub k hk
        fin_cases k <;>
          (first | decide | exact absurd (hs (by decide)) m1 | exact absurd (hs (by decide)) m2)
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i ∈ ({0} : Finset (Fin 7)), a i := Finset.sum_le_sum_of_subset hUsub
        _ = a 0 := Finset.sum_singleton _ _
        _ ≤ 1 := h0
    · have hcard : S.card = 2 := by
        have : S = {1, 2} := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      have hUsub : U ⊆ {1, 2, 5} := fun k hk => by
        have hs := hmem_sub k hk
        fin_cases k <;> (first | decide | exact absurd (hs (by decide)) m0)
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i ∈ ({1, 2, 5} : Finset (Fin 7)), a i :=
            Finset.sum_le_sum_of_subset hUsub
        _ = a 1 + (a 2 + a 5) := by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        _ ≤ 2 := by omega
    · have hcard : S.card = 1 := by
        have : S = {1} := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      have hUsub : U ⊆ {1} := fun k hk => by
        have hs := hmem_sub k hk
        fin_cases k <;> simp only [Finset.mem_singleton] <;>
          first | rfl | exact absurd (hs (by decide)) m0 | exact absurd (hs (by decide)) m2
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i ∈ ({1} : Finset (Fin 7)), a i := Finset.sum_le_sum_of_subset hUsub
        _ = a 1 := Finset.sum_singleton _ _
        _ ≤ 1 := h1
    · have hcard : S.card = 1 := by
        have : S = {2} := by ext x; fin_cases x <;> simp [m0, m1, m2]
        rw [this]; decide
      have hUsub : U ⊆ {2} := fun k hk => by
        have hs := hmem_sub k hk
        fin_cases k <;> simp only [Finset.mem_singleton] <;>
          first | rfl | exact absurd (hs (by decide)) m0 | exact absurd (hs (by decide)) m1
      rw [hcard]
      calc ∑ i ∈ U, a i ≤ ∑ i ∈ ({2} : Finset (Fin 7)), a i := Finset.sum_le_sum_of_subset hUsub
        _ = a 2 := Finset.sum_singleton _ _
        _ ≤ 1 := h2
    · have hU0 : U = ∅ := by
        ext k; simp only [Finset.notMem_empty, iff_false]
        intro hk; have hs := hmem_sub k hk
        fin_cases k <;>
          first | exact absurd (hs (by decide)) m0 | exact absurd (hs (by decide)) m1
                | exact absurd (hs (by decide)) m2
      simp [hU0]

/-- Generator for the 84 draconian vectors of `canonG3`. -/
def dracList3Gen : List (Fin 7 → ℕ) :=
  ((List.range 2).flatMap fun a0 =>
   (List.range 2).flatMap fun a1 =>
   (List.range 2).flatMap fun a2 =>
   (List.range (3 - a0 - a1)).flatMap fun a3 =>
   (List.range (3 - a0 - a2)).flatMap fun a4 =>
   (List.range (3 - a1 - a2)).flatMap fun a5 =>
   (List.range (4 - a0 - a1 - a2 - a3 - a4 - a5)).map fun a6 =>
     vec7 a0 a1 a2 a3 a4 a5 a6).filter isDrac3

/-- Materialized 84-element literal list of all draconian vectors of `canonG3` (zero `flatMap` overhead). -/
def dracList3 : List (Fin 7 → ℕ) :=
  [vec7 0 0 0 0 0 0 0, vec7 0 0 0 0 0 0 1, vec7 0 0 0 0 0 0 2, vec7 0 0 0 0 0 0 3,
   vec7 0 0 0 0 0 1 0, vec7 0 0 0 0 0 1 1, vec7 0 0 0 0 0 1 2, vec7 0 0 0 0 0 2 0,
   vec7 0 0 0 0 0 2 1, vec7 0 0 0 0 1 0 0, vec7 0 0 0 0 1 0 1, vec7 0 0 0 0 1 0 2,
   vec7 0 0 0 0 1 1 0, vec7 0 0 0 0 1 1 1, vec7 0 0 0 0 1 2 0, vec7 0 0 0 0 2 0 0,
   vec7 0 0 0 0 2 0 1, vec7 0 0 0 0 2 1 0, vec7 0 0 0 1 0 0 0, vec7 0 0 0 1 0 0 1,
   vec7 0 0 0 1 0 0 2, vec7 0 0 0 1 0 1 0, vec7 0 0 0 1 0 1 1, vec7 0 0 0 1 0 2 0,
   vec7 0 0 0 1 1 0 0, vec7 0 0 0 1 1 0 1, vec7 0 0 0 1 1 1 0, vec7 0 0 0 1 2 0 0,
   vec7 0 0 0 2 0 0 0, vec7 0 0 0 2 0 0 1, vec7 0 0 0 2 0 1 0, vec7 0 0 0 2 1 0 0,
   vec7 0 0 1 0 0 0 0, vec7 0 0 1 0 0 0 1, vec7 0 0 1 0 0 0 2, vec7 0 0 1 0 0 1 0,
   vec7 0 0 1 0 0 1 1, vec7 0 0 1 0 1 0 0, vec7 0 0 1 0 1 0 1, vec7 0 0 1 0 1 1 0,
   vec7 0 0 1 1 0 0 0, vec7 0 0 1 1 0 0 1, vec7 0 0 1 1 0 1 0, vec7 0 0 1 1 1 0 0,
   vec7 0 0 1 2 0 0 0, vec7 0 1 0 0 0 0 0, vec7 0 1 0 0 0 0 1, vec7 0 1 0 0 0 0 2,
   vec7 0 1 0 0 0 1 0, vec7 0 1 0 0 0 1 1, vec7 0 1 0 0 1 0 0, vec7 0 1 0 0 1 0 1,
   vec7 0 1 0 0 1 1 0, vec7 0 1 0 0 2 0 0, vec7 0 1 0 1 0 0 0, vec7 0 1 0 1 0 0 1,
   vec7 0 1 0 1 0 1 0, vec7 0 1 0 1 1 0 0, vec7 0 1 1 0 0 0 0, vec7 0 1 1 0 0 0 1,
   vec7 0 1 1 0 1 0 0, vec7 0 1 1 1 0 0 0, vec7 1 0 0 0 0 0 0, vec7 1 0 0 0 0 0 1,
   vec7 1 0 0 0 0 0 2, vec7 1 0 0 0 0 1 0, vec7 1 0 0 0 0 1 1, vec7 1 0 0 0 0 2 0,
   vec7 1 0 0 0 1 0 0, vec7 1 0 0 0 1 0 1, vec7 1 0 0 0 1 1 0, vec7 1 0 0 1 0 0 0,
   vec7 1 0 0 1 0 0 1, vec7 1 0 0 1 0 1 0, vec7 1 0 0 1 1 0 0, vec7 1 0 1 0 0 0 0,
   vec7 1 0 1 0 0 0 1, vec7 1 0 1 0 0 1 0, vec7 1 0 1 1 0 0 0, vec7 1 1 0 0 0 0 0,
   vec7 1 1 0 0 0 0 1, vec7 1 1 0 0 0 1 0, vec7 1 1 0 0 1 0 0, vec7 1 1 1 0 0 0 0]

lemma dracList3_eq_gen : dracList3 = dracList3Gen := by decide

lemma dracList3_nodup : dracList3.Nodup := by decide

lemma draconianFinset_canonG3_eq : draconianFinset canonG3 = dracList3.toFinset := by
  rw [dracList3_eq_gen]
  ext a
  simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    List.mem_toFinset, dracList3Gen, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro ⟨_, hD⟩
    have hbool : isDrac3 a = true := (canonG3_draconian_iff a).mp hD
    have hcond := of_decide_eq_true hbool
    refine ⟨?_, hbool⟩
    refine ⟨a 0, by omega, a 1, by omega, a 2, by omega, a 3, by omega,
      a 4, by omega, a 5, by omega, a 6, by omega, ?_⟩
    ext i; fin_cases i <;> rfl
  · rintro ⟨_, hbool⟩
    have hcond := of_decide_eq_true hbool
    refine ⟨fun i => ?_, (canonG3_draconian_iff a).mpr hbool⟩
    have hle : a i ≤ a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 := by
      have h1 : a i ≤ ∑ j : Fin 7, a j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ∑ j : Fin 7, a j = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 := by
        simp [Fin.sum_univ_succ]; ring
      omega
    omega

/-- Degree-`≤ 3` 7-variable integer polynomial in canonical upper-triangular form (`i ≤ j ≤ k`). -/
structure Deg3Poly7 where
  c0 : ℤ
  c1 : Fin 7 → ℤ
  c2 : Fin 7 → Fin 7 → ℤ
  c3 : Fin 7 → Fin 7 → Fin 7 → ℤ

def Deg3Poly7.zero : Deg3Poly7 := ⟨0, fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
def Deg3Poly7.const (c : ℤ) : Deg3Poly7 := ⟨c, fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
def Deg3Poly7.add (P Q : Deg3Poly7) : Deg3Poly7 :=
  ⟨P.c0 + Q.c0, fun i => P.c1 i + Q.c1 i, fun i j => P.c2 i j + Q.c2 i j,
    fun i j k => P.c3 i j k + Q.c3 i j k⟩
def Deg3Poly7.scale (s : ℤ) (P : Deg3Poly7) : Deg3Poly7 :=
  ⟨s * P.c0, fun i => s * P.c1 i, fun i j => s * P.c2 i j, fun i j k => s * P.c3 i j k⟩

/-- O(1)-per-entry multiplication by variable `x_idx` (valid when `P.c3 = 0`). -/
def Deg3Poly7.mulVar (idx : Fin 7) (P : Deg3Poly7) : Deg3Poly7 where
  c0 := 0
  c1 a := if a = idx then P.c0 else 0
  c2 a b := (if a = idx then P.c1 b else 0) + (if b = idx ∧ b ≠ a then P.c1 a else 0)
  c3 a b c :=
    (if a = idx then P.c2 b c else 0) +
    (if b = idx ∧ b ≠ a then P.c2 a c else 0) +
    (if c = idx ∧ c ≠ a ∧ c ≠ b then P.c2 a b else 0)

def Deg3Poly7.eval (P : Deg3Poly7) (w : Fin 7 → ℚ) : ℚ :=
  (P.c0 : ℚ) +
  (∑ i : Fin 7, (P.c1 i : ℚ) * w i) +
  (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * w i * w j) +
  (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
    (P.c3 i j k : ℚ) * w i * w j * w k)

def Deg3Poly7.Nonneg (P : Deg3Poly7) : Prop :=
  0 ≤ P.c0 ∧ (∀ i : Fin 7, 0 ≤ P.c1 i) ∧
  (∀ i j : Fin 7, i ≤ j → 0 ≤ P.c2 i j) ∧
  (∀ i j k : Fin 7, i ≤ j → j ≤ k → 0 ≤ P.c3 i j k)

instance (P : Deg3Poly7) : Decidable P.Nonneg := by
  unfold Deg3Poly7.Nonneg; infer_instance

/-- Canonical upper-triangular equivalence of two `Deg3Poly7`s (decidable on 120 entries). -/
def Deg3Poly7.EqTri (P Q : Deg3Poly7) : Prop :=
  P.c0 = Q.c0 ∧ (∀ i : Fin 7, P.c1 i = Q.c1 i) ∧
  (∀ i j : Fin 7, i ≤ j → P.c2 i j = Q.c2 i j) ∧
  (∀ i j k : Fin 7, i ≤ j → j ≤ k → P.c3 i j k = Q.c3 i j k)

instance (P Q : Deg3Poly7) : Decidable (Deg3Poly7.EqTri P Q) := by
  unfold Deg3Poly7.EqTri; infer_instance

lemma Deg3Poly7.eval_eq_of_eqTri {P Q : Deg3Poly7} (h : P.EqTri Q) (w : Fin 7 → ℚ) :
    P.eval w = Q.eval w := by
  rcases h with ⟨h0, h1, h2, h3⟩
  unfold Deg3Poly7.eval
  rw [h0]
  congr 1; congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [h1 i]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [h2 i j (Finset.mem_filter.mp hj).2]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => ?_
    rw [h3 i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2]

lemma Deg3Poly7.eval_nonneg {P : Deg3Poly7} (hP : P.Nonneg) (e : Fin 7 → ℕ) :
    0 ≤ P.eval (fun i => (e i : ℚ)) := by
  rcases hP with ⟨h0, h1, h2, h3⟩
  unfold Deg3Poly7.eval
  have s0 : (0 : ℚ) ≤ (P.c0 : ℚ) := by exact_mod_cast h0
  have s1 : (0 : ℚ) ≤ ∑ i : Fin 7, (P.c1 i : ℚ) * (e i : ℚ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast h1 i) (Nat.cast_nonneg _)
  have s2 : (0 : ℚ) ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·),
      (P.c2 i j : ℚ) * (e i : ℚ) * (e j : ℚ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (by exact_mod_cast h2 i j (Finset.mem_filter.mp hj).2)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have s3 : (0 : ℚ) ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·),
      ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (e i : ℚ) * (e j : ℚ) * (e k : ℚ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk =>
      mul_nonneg (mul_nonneg (mul_nonneg (by
        exact_mod_cast h3 i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- O(28)-per-entry Taylor shift `P(v + e)` preserving canonical upper-triangular form. -/
def Deg3Poly7.shift (v : Fin 7 → ℕ) (P : Deg3Poly7) : Deg3Poly7 where
  c0 := P.c0
    + (∑ i : Fin 7, P.c1 i * (v i : ℤ))
    + (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), P.c2 i j * (v i : ℤ) * (v j : ℤ))
    + (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        P.c3 i j k * (v i : ℤ) * (v j : ℤ) * (v k : ℤ))
  c1 r := P.c1 r
    + (∑ j ∈ Finset.univ.filter (r ≤ ·), P.c2 r j * (v j : ℤ))
    + (∑ i ∈ Finset.univ.filter (· ≤ r), P.c2 i r * (v i : ℤ))
    + (∑ j ∈ Finset.univ.filter (r ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        P.c3 r j k * (v j : ℤ) * (v k : ℤ))
    + (∑ i ∈ Finset.univ.filter (· ≤ r), ∑ k ∈ Finset.univ.filter (r ≤ ·),
        P.c3 i r k * (v i : ℤ) * (v k : ℤ))
    + (∑ i ∈ Finset.univ.filter (· ≤ r), ∑ j ∈ Finset.univ.filter (fun j => i ≤ j ∧ j ≤ r),
        P.c3 i j r * (v i : ℤ) * (v j : ℤ))
  c2 r s := P.c2 r s
    + (∑ k ∈ Finset.univ.filter (s ≤ ·), P.c3 r s k * (v k : ℤ))
    + (∑ j ∈ Finset.univ.filter (fun j => r ≤ j ∧ j ≤ s), P.c3 r j s * (v j : ℤ))
    + (∑ i ∈ Finset.univ.filter (· ≤ r), P.c3 i r s * (v i : ℤ))
  c3 r s t := P.c3 r s t

lemma Deg3Poly7.eval_zero (w : Fin 7 → ℚ) : Deg3Poly7.zero.eval w = 0 := by
  simp [Deg3Poly7.eval, Deg3Poly7.zero]

lemma Deg3Poly7.eval_const (c : ℤ) (w : Fin 7 → ℚ) : (Deg3Poly7.const c).eval w = (c : ℚ) := by
  simp [Deg3Poly7.eval, Deg3Poly7.const]

lemma Deg3Poly7.eval_add (P Q : Deg3Poly7) (w : Fin 7 → ℚ) :
    (P.add Q).eval w = P.eval w + Q.eval w := by
  unfold Deg3Poly7.eval Deg3Poly7.add
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

lemma Deg3Poly7.eval_scale (s : ℤ) (P : Deg3Poly7) (w : Fin 7 → ℚ) :
    (P.scale s).eval w = (s : ℚ) * P.eval w := by
  unfold Deg3Poly7.eval Deg3Poly7.scale
  simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma Deg3Poly7.eval_mulVar (idx : Fin 7) (P : Deg3Poly7)
    (h3 : ∀ i j k : Fin 7, i ≤ j → j ≤ k → P.c3 i j k = 0) (w : Fin 7 → ℚ) :
    (P.mulVar idx).eval w = w idx * P.eval w := by
  unfold Deg3Poly7.eval Deg3Poly7.mulVar
  have hc3_zero : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·),
      ∑ k ∈ Finset.univ.filter (j ≤ ·), (P.c3 i j k : ℚ) * w i * w j * w k) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => by
      rw [h3 i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2]; simp
  have h1 : (∑ a : Fin 7, ((if a = idx then P.c0 else 0 : ℤ) : ℚ) * w a) = w idx * (P.c0 : ℚ) := by
    rw [Finset.sum_eq_single idx]
    · simp [mul_comm]
    · intro a _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have h2 : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·),
        (((if a = idx then P.c1 b else 0) + (if b = idx ∧ b ≠ a then P.c1 a else 0) : ℤ) : ℚ) * w a * w b) =
      w idx * ∑ i : Fin 7, (P.c1 i : ℚ) * w i := by
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
    have ha : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·),
        ((if a = idx then P.c1 b else 0 : ℤ) : ℚ) * w a * w b) =
        w idx * ∑ b ∈ Finset.univ.filter (idx ≤ ·), (P.c1 b : ℚ) * w b := by
      rw [Finset.sum_eq_single idx, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun b _ => by simp; ring
      · intro a _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have hb : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·),
        ((if b = idx ∧ b ≠ a then P.c1 a else 0 : ℤ) : ℚ) * w a * w b) =
        w idx * ∑ a ∈ Finset.univ.filter (fun a => ¬ idx ≤ a), (P.c1 a : ℚ) * w a := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hle : idx ≤ a
      · simp only [hle, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hab := (Finset.mem_filter.mp hb).2
        have : ¬ (b = idx ∧ b ≠ a) := by
          rintro ⟨rfl, hne⟩; exact hne (le_antisymm hle hab)
        simp [this]
      · have halt : a < idx := lt_of_not_ge hle
        simp only [hle, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single idx]
        · simp [ne_of_gt halt]; ring
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_of_lt halt⟩) h
    rw [ha, hb, ← mul_add, Finset.sum_filter_add_sum_filter_not]
  have h3s : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·), ∑ c ∈ Finset.univ.filter (b ≤ ·),
        (((if a = idx then P.c2 b c else 0) +
          (if b = idx ∧ b ≠ a then P.c2 a c else 0) +
          (if c = idx ∧ c ≠ a ∧ c ≠ b then P.c2 a b else 0) : ℤ) : ℚ) * w a * w b * w c) =
      w idx * ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * w i * w j := by
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·), ∑ c ∈ Finset.univ.filter (b ≤ ·),
        ((if a = idx then P.c2 b c else 0 : ℤ) : ℚ) * w a * w b * w c) =
        w idx * ∑ i ∈ Finset.univ.filter (idx ≤ ·), ∑ j ∈ Finset.univ.filter (i ≤ ·),
          (P.c2 i j : ℚ) * w i * w j := by
      rw [Finset.sum_eq_single idx, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp; ring
      · intro a _ hne
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have hs2 : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·), ∑ c ∈ Finset.univ.filter (b ≤ ·),
        ((if b = idx ∧ b ≠ a then P.c2 a c else 0 : ℤ) : ℚ) * w a * w b * w c) =
        w idx * ∑ i ∈ Finset.univ.filter (fun i => ¬ idx ≤ i),
          ∑ j ∈ (Finset.univ.filter (i ≤ ·)).filter (idx ≤ ·), (P.c2 i j : ℚ) * w i * w j := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hle : idx ≤ a
      · simp only [hle, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c _ => ?_
        have hab := (Finset.mem_filter.mp hb).2
        have : ¬ (b = idx ∧ b ≠ a) := by
          rintro ⟨rfl, hne⟩; exact hne (le_antisymm hle hab)
        simp [this]
      · have halt : a < idx := lt_of_not_ge hle
        simp only [hle, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single idx, Finset.mul_sum]
        · refine Finset.sum_congr ?_ fun c _ => by simp [ne_of_gt halt]; ring
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨le_trans (le_of_lt halt) h, h⟩, fun h => h.2⟩
        · intro b _ hne; exact Finset.sum_eq_zero fun c _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_of_lt halt⟩) h
    have hs3 : (∑ a : Fin 7, ∑ b ∈ Finset.univ.filter (a ≤ ·), ∑ c ∈ Finset.univ.filter (b ≤ ·),
        ((if c = idx ∧ c ≠ a ∧ c ≠ b then P.c2 a b else 0 : ℤ) : ℚ) * w a * w b * w c) =
        w idx * ∑ i ∈ Finset.univ.filter (fun i => ¬ idx ≤ i),
          ∑ j ∈ (Finset.univ.filter (i ≤ ·)).filter (fun j => ¬ idx ≤ j),
            (P.c2 i j : ℚ) * w i * w j := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hle : idx ≤ a
      · simp only [hle, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
        have hab := (Finset.mem_filter.mp hb).2
        have hbc := (Finset.mem_filter.mp hc).2
        have : ¬ (c = idx ∧ c ≠ a ∧ c ≠ b) := by
          rintro ⟨rfl, hnea, _⟩; exact hnea (le_antisymm hle (le_trans hab hbc))
        simp [this]
      · have halt : a < idx := lt_of_not_ge hle
        simp only [hle, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
        symm; rw [Finset.sum_filter]; symm
        refine Finset.sum_congr rfl fun b hb => ?_
        by_cases hleb : idx ≤ b
        · simp only [hleb, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun c hc => ?_
          have hbc := (Finset.mem_filter.mp hc).2
          have : ¬ (c = idx ∧ c ≠ a ∧ c ≠ b) := by
            rintro ⟨rfl, _, hneb⟩; exact hneb (le_antisymm hleb hbc)
          simp [this]
        · have hblt : b < idx := lt_of_not_ge hleb
          simp only [hleb, not_false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single idx]
          · simp [ne_of_gt halt, ne_of_gt hblt]; ring
          · intro c _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_of_lt hblt⟩) h
    rw [hs1, hs2, hs3, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    have hcomb : ∀ i : Fin 7,
        (∑ j ∈ (Finset.univ.filter (i ≤ ·)).filter (idx ≤ ·), (P.c2 i j : ℚ) * w i * w j) +
        (∑ j ∈ (Finset.univ.filter (i ≤ ·)).filter (fun j => ¬ idx ≤ j), (P.c2 i j : ℚ) * w i * w j) =
        ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * w i * w j := fun i =>
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [Finset.sum_congr rfl fun i _ => hcomb i, ← mul_add, Finset.sum_filter_add_sum_filter_not]
  rw [hc3_zero, h1, h2, h3s]; simp only [Int.cast_zero, zero_add, add_zero]; ring

lemma Deg3Poly7.eval_shift (v : Fin 7 → ℕ) (P : Deg3Poly7) (e : Fin 7 → ℚ) :
    (P.shift v).eval e = P.eval (fun i => (v i : ℚ) + e i) := by
  unfold Deg3Poly7.eval Deg3Poly7.shift
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  -- Reindex each shifted cross-sum back into the canonical upper-triangular `(i ≤ j ≤ k)` order.
  have h2_rev : (∑ r : Fin 7, (∑ i ∈ Finset.univ.filter (· ≤ r), (P.c2 i r : ℚ) * (v i : ℚ)) * e r) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * (v i : ℚ) * e j := by
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs <;> simp
  have h3_100 : (∑ r : Fin 7, (∑ j ∈ Finset.univ.filter (r ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 r j k : ℚ) * (v j : ℚ) * (v k : ℚ)) * e r) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * (v j : ℚ) * (v k : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hite : ∀ (p : Prop) [Decidable p] (f : Fin 7 → ℚ),
      (if p then ∑ x : Fin 7, f x else 0) = ∑ x : Fin 7, if p then f x else 0 := by
    intro p _ f; split_ifs <;> simp
  have h3_010 : (∑ r : Fin 7, (∑ i ∈ Finset.univ.filter (· ≤ r), ∑ k ∈ Finset.univ.filter (r ≤ ·),
        (P.c3 i r k : ℚ) * (v i : ℚ) * (v k : ℚ)) * e r) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * e j * (v k : ℚ) := by
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    · simp [hij]
  have h3_001 : (∑ r : Fin 7, (∑ i ∈ Finset.univ.filter (· ≤ r),
        ∑ j ∈ Finset.univ.filter (fun j => i ≤ j ∧ j ≤ r),
          (P.c3 i j r : ℚ) * (v i : ℚ) * (v j : ℚ)) * e r) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * (v j : ℚ) * e k := by
    simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul, hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hij : i ≤ j <;> by_cases hjk : j ≤ k
    · simp [hij, hjk, le_trans hij hjk]
    · simp [hij, hjk]
    · simp [hij, hjk]
    · simp [hij, hjk]
  have h3_110 : (∑ r : Fin 7, ∑ s ∈ Finset.univ.filter (r ≤ ·),
        (∑ k ∈ Finset.univ.filter (s ≤ ·), (P.c3 r s k : ℚ) * (v k : ℚ)) * e r * e s) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * e j * (v k : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3_101 : (∑ r : Fin 7, ∑ s ∈ Finset.univ.filter (r ≤ ·),
        (∑ j ∈ Finset.univ.filter (fun j => r ≤ j ∧ j ≤ s), (P.c3 r j s : ℚ) * (v j : ℚ)) * e r * e s) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * (v j : ℚ) * e k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul, hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hij : i ≤ j <;> by_cases hjk : j ≤ k
    · simp only [hij, hjk, le_trans hij hjk, and_self, ↓reduceIte]; ring
    · simp [hij, hjk]
    · simp [hij, hjk]
    · simp [hij, hjk]
  have h3_011 : (∑ r : Fin 7, ∑ s ∈ Finset.univ.filter (r ≤ ·),
        (∑ i ∈ Finset.univ.filter (· ≤ r), (P.c3 i r s : ℚ) * (v i : ℚ)) * e r * e s) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * e j * e k := by
    simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul, hite]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hij : i ≤ j <;> by_cases hjk : j ≤ k
    · simp only [hij, hjk, ↓reduceIte]
    · simp [hij, hjk]
    · simp [hij, hjk]
    · simp [hij, hjk]
  have h2_fwd : (∑ r : Fin 7, (∑ j ∈ Finset.univ.filter (r ≤ ·), (P.c2 r j : ℚ) * (v j : ℚ)) * e r) =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * e i * (v j : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1_exp : (∑ i : Fin 7, (P.c1 i : ℚ) * ((v i : ℚ) + e i)) =
      (∑ i : Fin 7, (P.c1 i : ℚ) * (v i : ℚ)) + ∑ i : Fin 7, (P.c1 i : ℚ) * e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2_exp : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·),
        (P.c2 i j : ℚ) * ((v i : ℚ) + e i) * ((v j : ℚ) + e j)) =
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * (v i : ℚ) * (v j : ℚ)) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * e i * (v j : ℚ)) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * (v i : ℚ) * e j) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), (P.c2 i j : ℚ) * e i * e j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3_exp : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * ((v i : ℚ) + e i) * ((v j : ℚ) + e j) * ((v k : ℚ) + e k)) =
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * (v j : ℚ) * (v k : ℚ)) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * (v j : ℚ) * (v k : ℚ)) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * e j * (v k : ℚ)) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * (v j : ℚ) * e k) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * e j * (v k : ℚ)) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * (v j : ℚ) * e k) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * (v i : ℚ) * e j * e k) +
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (i ≤ ·), ∑ k ∈ Finset.univ.filter (j ≤ ·),
        (P.c3 i j k : ℚ) * e i * e j * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [h1_exp, h2_exp, h3_exp]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h2_fwd, h2_rev, h3_100, h3_010, h3_001, h3_110, h3_101, h3_011]
  ring

/-- Polynomial in `X` of degree `≤ 3` with `Deg3Poly7` coefficients. -/
abbrev PolyX3 := Fin 4 → Deg3Poly7

def PolyX3.zero : PolyX3 := fun _ => Deg3Poly7.zero
def PolyX3.one : PolyX3 := fun d => if d.val = 0 then Deg3Poly7.const 1 else Deg3Poly7.zero
def PolyX3.add (P Q : PolyX3) : PolyX3 := fun d => (P d).add (Q d)
def PolyX3.scale (s : ℤ) (P : PolyX3) : PolyX3 := fun d => (P d).scale s

def PolyX3.mulOneSubX (Q : PolyX3) : PolyX3
  | ⟨0, _⟩ => Q 0
  | ⟨1, _⟩ => (Q 1).add ((Q 0).scale (-1))
  | ⟨2, _⟩ => (Q 2).add ((Q 1).scale (-1))
  | ⟨3, _⟩ => (Q 3).add ((Q 2).scale (-1))

def PolyX3.mulLin (idx : Fin 7) (r : ℕ) (Q : PolyX3) : PolyX3
  | ⟨0, _⟩ => (Q 0).scale (r : ℤ)
  | ⟨1, _⟩ => ((Q 1).scale (r : ℤ)).add (((Q 0).mulVar idx).add ((Q 0).scale (-(r : ℤ))))
  | ⟨2, _⟩ => ((Q 2).scale (r : ℤ)).add (((Q 1).mulVar idx).add ((Q 1).scale (-(r : ℤ))))
  | ⟨3, _⟩ => ((Q 3).scale (r : ℤ)).add (((Q 2).mulVar idx).add ((Q 2).scale (-(r : ℤ))))

noncomputable def evalPolyX3 (Q : PolyX3) (w : Fin 7 → ℚ) : Polynomial ℚ :=
  ∑ d : Fin 4, C ((Q d).eval w) * X ^ d.val

def Deg3Poly7.DegXLe (dx : ℕ) (P : Deg3Poly7) : Prop :=
  (dx = 0 → ∀ i, P.c1 i = 0) ∧
  (dx ≤ 1 → ∀ i j, i ≤ j → P.c2 i j = 0) ∧
  (dx ≤ 2 → ∀ i j k, i ≤ j → j ≤ k → P.c3 i j k = 0)

def PolyX3.Valid (dx dX : ℕ) (Q : PolyX3) : Prop :=
  (∀ d : Fin 4, (Q d).DegXLe dx) ∧ (∀ d : Fin 4, dX < d.val → (Q d).EqTri Deg3Poly7.zero)

lemma Deg3Poly7.degXLe_zero (dx : ℕ) : Deg3Poly7.zero.DegXLe dx :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

lemma Deg3Poly7.degXLe_const (c : ℤ) (dx : ℕ) : (Deg3Poly7.const c).DegXLe dx :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

lemma Deg3Poly7.degXLe_add {dx : ℕ} {P Q : Deg3Poly7}
    (hP : P.DegXLe dx) (hQ : Q.DegXLe dx) : (P.add Q).DegXLe dx :=
  ⟨fun h i => by simp [Deg3Poly7.add, hP.1 h i, hQ.1 h i],
   fun h i j hij => by simp [Deg3Poly7.add, hP.2.1 h i j hij, hQ.2.1 h i j hij],
   fun h i j k hij hjk => by simp [Deg3Poly7.add, hP.2.2 h i j k hij hjk, hQ.2.2 h i j k hij hjk]⟩

lemma Deg3Poly7.degXLe_scale {dx : ℕ} (s : ℤ) {P : Deg3Poly7}
    (hP : P.DegXLe dx) : (P.scale s).DegXLe dx :=
  ⟨fun h i => by simp [Deg3Poly7.scale, hP.1 h i],
   fun h i j hij => by simp [Deg3Poly7.scale, hP.2.1 h i j hij],
   fun h i j k hij hjk => by simp [Deg3Poly7.scale, hP.2.2 h i j k hij hjk]⟩

lemma Deg3Poly7.degXLe_mono {dx1 dx2 : ℕ} (hle : dx1 ≤ dx2) {P : Deg3Poly7}
    (hP : P.DegXLe dx1) : P.DegXLe dx2 :=
  ⟨fun h => hP.1 (by omega), fun h => hP.2.1 (by omega), fun h => hP.2.2 (by omega)⟩

lemma Deg3Poly7.degXLe_mulVar {dx : ℕ} (idx : Fin 7) {P : Deg3Poly7}
    (hP : P.DegXLe dx) : (P.mulVar idx).DegXLe (dx + 1) :=
  ⟨fun h => by omega,
   fun h a b _ => by
     have hdx0 : dx = 0 := by omega
     simp [Deg3Poly7.mulVar, hP.1 hdx0],
   fun h a b c hab hbc => by
     have hdx1 : dx ≤ 1 := by omega
     simp [Deg3Poly7.mulVar, hP.2.1 hdx1 b c hbc, hP.2.1 hdx1 a c (le_trans hab hbc),
       hP.2.1 hdx1 a b hab]⟩

lemma Deg3Poly7.eqTri_add_zero {P Q : Deg3Poly7} (hP : P.EqTri Deg3Poly7.zero)
    (hQ : Q.EqTri Deg3Poly7.zero) : (P.add Q).EqTri Deg3Poly7.zero :=
  ⟨by simp [Deg3Poly7.add, Deg3Poly7.zero, hP.1, hQ.1],
   fun i => by simp [Deg3Poly7.add, Deg3Poly7.zero, hP.2.1 i, hQ.2.1 i],
   fun i j hij => by simp [Deg3Poly7.add, Deg3Poly7.zero, hP.2.2.1 i j hij, hQ.2.2.1 i j hij],
   fun i j k hij hjk => by
     simp [Deg3Poly7.add, Deg3Poly7.zero, hP.2.2.2 i j k hij hjk, hQ.2.2.2 i j k hij hjk]⟩

lemma Deg3Poly7.eqTri_scale_zero (s : ℤ) {P : Deg3Poly7} (hP : P.EqTri Deg3Poly7.zero) :
    (P.scale s).EqTri Deg3Poly7.zero :=
  ⟨by simp [Deg3Poly7.scale, Deg3Poly7.zero, hP.1],
   fun i => by simp [Deg3Poly7.scale, Deg3Poly7.zero, hP.2.1 i],
   fun i j hij => by simp [Deg3Poly7.scale, Deg3Poly7.zero, hP.2.2.1 i j hij],
   fun i j k hij hjk => by simp [Deg3Poly7.scale, Deg3Poly7.zero, hP.2.2.2 i j k hij hjk]⟩

lemma Deg3Poly7.eqTri_mulVar_zero (idx : Fin 7) {P : Deg3Poly7} (hP : P.EqTri Deg3Poly7.zero) :
    (P.mulVar idx).EqTri Deg3Poly7.zero :=
  ⟨rfl,
   fun a => by simp [Deg3Poly7.mulVar, Deg3Poly7.zero, hP.1],
   fun a b _ => by simp [Deg3Poly7.mulVar, Deg3Poly7.zero, hP.2.1],
   fun a b c hab hbc => by
     simp [Deg3Poly7.mulVar, Deg3Poly7.zero, hP.2.2.1 b c hbc,
       hP.2.2.1 a c (le_trans hab hbc), hP.2.2.1 a b hab]⟩

lemma evalPolyX3_zero (w : Fin 7 → ℚ) : evalPolyX3 PolyX3.zero w = 0 := by
  simp [evalPolyX3, PolyX3.zero, Deg3Poly7.eval_zero]

lemma evalPolyX3_one (w : Fin 7 → ℚ) : evalPolyX3 PolyX3.one w = 1 := by
  simp [evalPolyX3, PolyX3.one, Fin.sum_univ_four, Deg3Poly7.eval_const, Deg3Poly7.eval_zero]

lemma evalPolyX3_add (P Q : PolyX3) (w : Fin 7 → ℚ) :
    evalPolyX3 (PolyX3.add P Q) w = evalPolyX3 P w + evalPolyX3 Q w := by
  unfold evalPolyX3 PolyX3.add
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [Deg3Poly7.eval_add, map_add]; ring

lemma evalPolyX3_scale (s : ℤ) (P : PolyX3) (w : Fin 7 → ℚ) :
    evalPolyX3 (PolyX3.scale s P) w = C (s : ℚ) * evalPolyX3 P w := by
  unfold evalPolyX3 PolyX3.scale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by rw [Deg3Poly7.eval_scale, map_mul]; ring

lemma polyX3_mulOneSubX_spec {dx dX : ℕ} {Q : PolyX3} (hQ : Q.Valid dx dX) (hdX : dX ≤ 2) :
    (Q.mulOneSubX).Valid dx (dX + 1) ∧
    ∀ w : Fin 7 → ℚ, evalPolyX3 Q.mulOneSubX w = (1 - X) * evalPolyX3 Q w := by
  constructor
  · refine ⟨fun d => ?_, fun d hd => ?_⟩
    · fin_cases d
      · exact hQ.1 0
      · exact Deg3Poly7.degXLe_add (hQ.1 1) (Deg3Poly7.degXLe_scale (-1) (hQ.1 0))
      · exact Deg3Poly7.degXLe_add (hQ.1 2) (Deg3Poly7.degXLe_scale (-1) (hQ.1 1))
      · exact Deg3Poly7.degXLe_add (hQ.1 3) (Deg3Poly7.degXLe_scale (-1) (hQ.1 2))
    · fin_cases d <;> dsimp only at hd
      · omega
      · exact Deg3Poly7.eqTri_add_zero (hQ.2 1 (by omega)) (Deg3Poly7.eqTri_scale_zero _ (hQ.2 0 (by omega)))
      · exact Deg3Poly7.eqTri_add_zero (hQ.2 2 (by omega)) (Deg3Poly7.eqTri_scale_zero _ (hQ.2 1 (by omega)))
      · exact Deg3Poly7.eqTri_add_zero (hQ.2 3 (by omega)) (Deg3Poly7.eqTri_scale_zero _ (hQ.2 2 (by omega)))
  · intro w
    have hq3 : (Q 3).eval w = 0 := by
      rw [Deg3Poly7.eval_eq_of_eqTri (hQ.2 3 (by omega)) w, Deg3Poly7.eval_zero]
    unfold evalPolyX3
    simp only [Fin.sum_univ_four, PolyX3.mulOneSubX, Deg3Poly7.eval_add, Deg3Poly7.eval_scale,
      hq3, Int.cast_neg, Int.cast_one, map_add, map_mul, map_neg, map_one, map_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    rw [hv3]; ring

lemma polyX3_mulLin_spec {dx dX : ℕ} (idx : Fin 7) (r : ℕ) {Q : PolyX3}
    (hQ : Q.Valid dx dX) (hdx : dx ≤ 2) (hdX : dX ≤ 2) :
    (Q.mulLin idx r).Valid (dx + 1) (dX + 1) ∧
    ∀ w : Fin 7 → ℚ, evalPolyX3 (Q.mulLin idx r) w =
      (C (r : ℚ) + C (w idx - (r : ℚ)) * X) * evalPolyX3 Q w := by
  constructor
  · refine ⟨fun d => ?_, fun d hd => ?_⟩
    · fin_cases d
      · exact Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 0))
      · exact Deg3Poly7.degXLe_add
          (Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 1)))
          (Deg3Poly7.degXLe_add (Deg3Poly7.degXLe_mulVar idx (hQ.1 0))
            (Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 0))))
      · exact Deg3Poly7.degXLe_add
          (Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 2)))
          (Deg3Poly7.degXLe_add (Deg3Poly7.degXLe_mulVar idx (hQ.1 1))
            (Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 1))))
      · exact Deg3Poly7.degXLe_add
          (Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 3)))
          (Deg3Poly7.degXLe_add (Deg3Poly7.degXLe_mulVar idx (hQ.1 2))
            (Deg3Poly7.degXLe_mono (Nat.le_succ dx) (Deg3Poly7.degXLe_scale _ (hQ.1 2))))
    · fin_cases d <;> dsimp only at hd
      · omega
      · exact Deg3Poly7.eqTri_add_zero (Deg3Poly7.eqTri_scale_zero _ (hQ.2 1 (by omega)))
          (Deg3Poly7.eqTri_add_zero (Deg3Poly7.eqTri_mulVar_zero idx (hQ.2 0 (by omega)))
            (Deg3Poly7.eqTri_scale_zero _ (hQ.2 0 (by omega))))
      · exact Deg3Poly7.eqTri_add_zero (Deg3Poly7.eqTri_scale_zero _ (hQ.2 2 (by omega)))
          (Deg3Poly7.eqTri_add_zero (Deg3Poly7.eqTri_mulVar_zero idx (hQ.2 1 (by omega)))
            (Deg3Poly7.eqTri_scale_zero _ (hQ.2 1 (by omega))))
      · exact Deg3Poly7.eqTri_add_zero (Deg3Poly7.eqTri_scale_zero _ (hQ.2 3 (by omega)))
          (Deg3Poly7.eqTri_add_zero (Deg3Poly7.eqTri_mulVar_zero idx (hQ.2 2 (by omega)))
            (Deg3Poly7.eqTri_scale_zero _ (hQ.2 2 (by omega))))
  · intro w
    have hq3 : (Q 3).eval w = 0 := by
      rw [Deg3Poly7.eval_eq_of_eqTri (hQ.2 3 (by omega)) w, Deg3Poly7.eval_zero]
    unfold evalPolyX3
    simp only [Fin.sum_univ_four, PolyX3.mulLin, Deg3Poly7.eval_add, Deg3Poly7.eval_scale,
      Deg3Poly7.eval_mulVar idx (Q 0) ((hQ.1 0).2.2 hdx) w,
      Deg3Poly7.eval_mulVar idx (Q 1) ((hQ.1 1).2.2 hdx) w,
      Deg3Poly7.eval_mulVar idx (Q 2) ((hQ.1 2).2.2 hdx) w,
      hq3, Int.cast_neg, Int.cast_natCast, map_add, map_sub, map_mul, map_neg, map_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    rw [hv3]; ring

def applyOneSubX : ℕ → PolyX3 → PolyX3
  | 0, Q => Q
  | k + 1, Q => PolyX3.mulOneSubX (applyOneSubX k Q)

def applyRising (idx : Fin 7) : ℕ → PolyX3 → PolyX3
  | 0, Q => Q
  | k + 1, Q => PolyX3.mulLin idx k (applyRising idx k Q)

lemma applyOneSubX_spec (k : ℕ) {dx dX : ℕ} {Q : PolyX3} (hQ : Q.Valid dx dX) (h : dX + k ≤ 3) :
    (applyOneSubX k Q).Valid dx (dX + k) ∧
    ∀ w : Fin 7 → ℚ, evalPolyX3 (applyOneSubX k Q) w = (1 - X) ^ k * evalPolyX3 Q w := by
  induction k with
  | zero => exact ⟨hQ, fun _ => by simp [applyOneSubX]⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hV, hE⟩
    rcases polyX3_mulOneSubX_spec hV (by omega) with ⟨hV', hE'⟩
    refine ⟨?_, fun w => ?_⟩
    · rw [applyOneSubX]; simpa [Nat.add_assoc] using hV'
    · rw [applyOneSubX, hE', hE, pow_succ]; ring

lemma applyRising_spec (idx : Fin 7) (k : ℕ) {dx dX : ℕ} {Q : PolyX3}
    (hQ : Q.Valid dx dX) (hx : dx + k ≤ 3) (hX : dX + k ≤ 3) :
    (applyRising idx k Q).Valid (dx + k) (dX + k) ∧
    ∀ w : Fin 7 → ℚ, evalPolyX3 (applyRising idx k Q) w =
      (∏ r ∈ Finset.range k, (C (r : ℚ) + C (w idx - (r : ℚ)) * X)) * evalPolyX3 Q w := by
  induction k with
  | zero => exact ⟨hQ, fun _ => by simp [applyRising]⟩
  | succ k ih =>
    rcases ih (by omega) (by omega) with ⟨hV, hE⟩
    rcases polyX3_mulLin_spec idx k hV (by omega) (by omega) with ⟨hV', hE'⟩
    refine ⟨?_, fun w => ?_⟩
    · rw [applyRising]; simpa [Nat.add_assoc] using hV'
    · rw [applyRising, hE', hE, Finset.prod_range_succ]; ring

/-- Computes `6 * (1 - X)^(3 - ∑ a_i) * ∏ i, risingMagicFactor (x_i) (a_i)` as a `PolyX3`. -/
def termPolyX3 (a : Fin 7 → ℕ) : PolyX3 :=
  let s := a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6
  let denom := (a 0).factorial * (a 1).factorial * (a 2).factorial *
    (a 3).factorial * (a 4).factorial * (a 5).factorial * (a 6).factorial
  let Q0 := applyOneSubX (3 - s) PolyX3.one
  let Q1 := applyRising 0 (a 0) Q0
  let Q2 := applyRising 1 (a 1) Q1
  let Q3 := applyRising 2 (a 2) Q2
  let Q4 := applyRising 3 (a 3) Q3
  let Q5 := applyRising 4 (a 4) Q4
  let Q6 := applyRising 5 (a 5) Q5
  let Q7 := applyRising 6 (a 6) Q6
  PolyX3.scale ((6 / denom : ℕ) : ℤ) Q7

lemma termPolyX3_eval (a : Fin 7 → ℕ) (ha : isDrac3 a = true) (w : Fin 7 → ℕ) :
    evalPolyX3 (termPolyX3 a) (fun i => (w i : ℚ)) =
      C (6 : ℚ) * ((1 - X) ^ (3 - ∑ i : Fin 7, a i) *
        ∏ i : Fin 7, risingMagicFactor (w i) (a i)) := by
  have hcond := of_decide_eq_true ha
  have hsum_eq : ∑ i : Fin 7, a i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 := by
    simp [Fin.sum_univ_succ]; ring
  have hs_le : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 ≤ 3 := by omega
  have hV_one : PolyX3.one.Valid 0 0 := by
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · fin_cases d
      · exact Deg3Poly7.degXLe_const 1 0
      · exact Deg3Poly7.degXLe_zero 0
      · exact Deg3Poly7.degXLe_zero 0
      · exact Deg3Poly7.degXLe_zero 0
    · fin_cases d <;> dsimp only at hd
      · omega
      · exact ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  set s := a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6
  rcases applyOneSubX_spec (3 - s) hV_one (by omega) with ⟨hV0, hE0⟩
  rcases applyRising_spec 0 (a 0) hV0 (by omega) (by omega) with ⟨hV1, hE1⟩
  rcases applyRising_spec 1 (a 1) hV1 (by omega) (by omega) with ⟨hV2, hE2⟩
  rcases applyRising_spec 2 (a 2) hV2 (by omega) (by omega) with ⟨hV3, hE3⟩
  rcases applyRising_spec 3 (a 3) hV3 (by omega) (by omega) with ⟨hV4, hE4⟩
  rcases applyRising_spec 4 (a 4) hV4 (by omega) (by omega) with ⟨hV5, hE5⟩
  rcases applyRising_spec 5 (a 5) hV5 (by omega) (by omega) with ⟨hV6, hE6⟩
  rcases applyRising_spec 6 (a 6) hV6 (by omega) (by omega) with ⟨_, hE7⟩
  unfold termPolyX3
  dsimp only
  rw [evalPolyX3_scale, hE7, hE6, hE5, hE4, hE3, hE2, hE1, hE0, evalPolyX3_one, mul_one]
  set denom := (a 0).factorial * (a 1).factorial * (a 2).factorial *
    (a 3).factorial * (a 4).factorial * (a 5).factorial * (a 6).factorial
  have hdenom_eq : denom = ∏ i : Fin 7, (a i).factorial := by
    dsimp only [denom]
    have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    ring
  have hdvd : denom ∣ 6 := by
    rw [hdenom_eq]
    by_cases hex : ∃ i0 : Fin 7, 2 ≤ a i0
    · rcases hex with ⟨i0, hi0⟩
      have hother : ∀ j : Fin 7, j ≠ i0 → a j ≤ 1 := by
        intro j hj
        have hpair : a i0 + a j ≤ ∑ i : Fin 7, a i := by
          have := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({i0, j} : Finset (Fin 7)))
          rw [Finset.sum_pair hj.symm] at this; exact this
        omega
      have hprod_eq : ∏ i : Fin 7, (a i).factorial = (a i0).factorial := by
        rw [Finset.prod_eq_single i0]
        · intro j _ hj; have := hother j hj; interval_cases (a j) <;> rfl
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hprod_eq]
      have hle3 : a i0 ≤ 3 := by
        have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        omega
      interval_cases (a i0) <;> decide
    · push Not at hex
      have hprod1 : ∏ i : Fin 7, (a i).factorial = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        have := hex i; interval_cases (a i) <;> rfl
      rw [hprod1]; decide
  have hdenom_pos : (denom : ℚ) ≠ 0 := by
    have : 0 < denom := by
      rw [hdenom_eq]; exact Finset.prod_pos fun i _ => Nat.factorial_pos _
    exact_mod_cast Nat.ne_of_gt this
  have hq_eq : (((6 / denom : ℕ) : ℤ) : ℚ) = (6 : ℚ) * (denom : ℚ)⁻¹ := by
    rw [Int.cast_natCast, eq_mul_inv_iff_mul_eq₀ hdenom_pos]
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [hq_eq, hsum_eq]
  have hprod_rmf : ∏ i : Fin 7, risingMagicFactor (w i) (a i) =
      risingMagicFactor (w 0) (a 0) * risingMagicFactor (w 1) (a 1) *
      risingMagicFactor (w 2) (a 2) * risingMagicFactor (w 3) (a 3) *
      risingMagicFactor (w 4) (a 4) * risingMagicFactor (w 5) (a 5) *
      risingMagicFactor (w 6) (a 6) := by
    have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    ring
  rw [hprod_rmf]
  unfold risingMagicFactor
  have hinv_prod : C ((denom : ℚ)⁻¹) =
      C (((a 0).factorial : ℚ)⁻¹) * C (((a 1).factorial : ℚ)⁻¹) * C (((a 2).factorial : ℚ)⁻¹) *
      C (((a 3).factorial : ℚ)⁻¹) * C (((a 4).factorial : ℚ)⁻¹) * C (((a 5).factorial : ℚ)⁻¹) *
      C (((a 6).factorial : ℚ)⁻¹) := by
    dsimp only [denom]
    push_cast
    simp only [mul_inv, map_mul]
  rw [map_mul, hinv_prod]
  ring

/-- 8-way unrolled direct sum (depth `≤ 11` on `dracList3`, zero `List.map` thunks). -/
def sumBy8 {α : Type} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | [x0] => f x0
  | [x0, x1] => f x0 + f x1
  | [x0, x1, x2] => (f x0 + f x1) + f x2
  | [x0, x1, x2, x3] => (f x0 + f x1) + (f x2 + f x3)
  | [x0, x1, x2, x3, x4] => ((f x0 + f x1) + (f x2 + f x3)) + f x4
  | [x0, x1, x2, x3, x4, x5] => ((f x0 + f x1) + (f x2 + f x3)) + (f x4 + f x5)
  | [x0, x1, x2, x3, x4, x5, x6] => ((f x0 + f x1) + (f x2 + f x3)) + ((f x4 + f x5) + f x6)
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
      (((f x0 + f x1) + (f x2 + f x3)) + ((f x4 + f x5) + (f x6 + f x7))) + sumBy8 f rest

lemma sumBy8_eq {α : Type} (f : α → ℤ) (L : List α) : sumBy8 f L = (L.map f).sum := by
  match L with
  | [] => simp [sumBy8]
  | [x0] => simp [sumBy8]
  | [x0, x1] => simp [sumBy8]
  | [x0, x1, x2] => simp [sumBy8]; ring
  | [x0, x1, x2, x3] => simp [sumBy8]; ring
  | [x0, x1, x2, x3, x4] => simp [sumBy8]; ring
  | [x0, x1, x2, x3, x4, x5] => simp [sumBy8]; ring
  | [x0, x1, x2, x3, x4, x5, x6] => simp [sumBy8]; ring
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
    rw [sumBy8, sumBy8_eq f rest]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- Flat depth-`≤ 11` list-summed `PolyX3` avoiding stack/closure blowup during kernel `decide`. -/
def sumPolyX3 (L : List (Fin 7 → ℕ)) : PolyX3 := fun d =>
  { c0 := sumBy8 (fun a => (termPolyX3 a d).c0) L
    c1 := fun i => sumBy8 (fun a => (termPolyX3 a d).c1 i) L
    c2 := fun i j => sumBy8 (fun a => (termPolyX3 a d).c2 i j) L
    c3 := fun i j k => sumBy8 (fun a => (termPolyX3 a d).c3 i j k) L }

lemma evalPolyX3_sumPolyX3 (L : List (Fin 7 → ℕ)) (w : Fin 7 → ℚ) :
    evalPolyX3 (sumPolyX3 L) w = (L.map fun a => evalPolyX3 (termPolyX3 a) w).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have h0 : sumPolyX3 [] = PolyX3.zero := rfl
    rw [h0, evalPolyX3_zero]
  | cons a t ih =>
    have hcons : sumPolyX3 (a :: t) = PolyX3.add (termPolyX3 a) (sumPolyX3 t) := by
      funext d
      unfold sumPolyX3 PolyX3.add Deg3Poly7.add
      simp only [sumBy8_eq, List.map_cons, List.sum_cons]
    rw [hcons, evalPolyX3_add, ih, List.map_cons, List.sum_cons]

def totalPolyX3 : PolyX3 := sumPolyX3 dracList3

lemma totalPolyX3_eval (w : Fin 7 → ℕ) :
    evalPolyX3 totalPolyX3 (fun i => (w i : ℚ)) =
      C (6 : ℚ) * magicPoly 3 (pgEhrhartPoly canonG3 w) := by
  rw [totalPolyX3, evalPolyX3_sumPolyX3, magicPoly_pgEhrhartPoly,
    draconianFinset_canonG3_eq, List.sum_toFinset _ dracList3_nodup, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have his : isDrac3 a = true := by
    rw [dracList3_eq_gen, dracList3Gen, List.mem_filter] at ha; exact ha.2
  exact termPolyX3_eval a his w

/-- Explicit O(1) canonical table for `6 * c_2(P_{canonG3}(w))`. -/
def c2Entry3 (i j : Fin 7) : ℤ :=
  if i ≤ j then
    match i.val, j.val with
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 1, 5 | 2, 4 | 2, 5 => 6
    | 0, 5 | 0, 6 | 1, 4 | 1, 6 | 2, 3 | 2, 6 => 9
    | 3, 3 | 4, 4 | 5, 5 => 3
    | 3, 4 | 3, 5 | 3, 6 | 4, 5 | 4, 6 | 5, 6 => 12
    | 6, 6 => 6
    | _, _ => 0
  else 0

/-- Explicit O(1) canonical table for the cubic volume part of `6 * c_3(P_{canonG3}(w))`. -/
def c3Entry3 (i j k : Fin 7) : ℤ :=
  if i ≤ j ∧ j ≤ k then
    let a : Fin 7 → ℕ := fun r =>
      (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)
    if isDrac3 a then
      if i = j ∧ j = k then 1 else if i = j ∨ j = k then 3 else 6
    else 0
  else 0

def poly6c2_explicit : Deg3Poly7 where
  c0 := 18
  c1 | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => -12
     | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => -18
     | ⟨6, _⟩ => -22
  c2 := c2Entry3
  c3 _ _ _ := 0

def poly6c3_explicit : Deg3Poly7 where
  c0 := -6
  c1 | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 6
     | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 9
     | ⟨6, _⟩ => 11
  c2 i j := -(c2Entry3 i j)
  c3 := c3Entry3

private lemma totalPolyX3_2_eq_c012 :
    (totalPolyX3 2).c0 = poly6c2_explicit.c0 ∧
    (∀ i : Fin 7, (totalPolyX3 2).c1 i = poly6c2_explicit.c1 i) ∧
    (∀ i j : Fin 7, i ≤ j → (totalPolyX3 2).c2 i j = poly6c2_explicit.c2 i j) :=
  ⟨by decide, by decide, by decide⟩

private lemma totalPolyX3_2_eq_c3 :
    ∀ i j k : Fin 7, i ≤ j → j ≤ k → (totalPolyX3 2).c3 i j k = poly6c2_explicit.c3 i j k := by
  decide

private lemma totalPolyX3_3_eq_c012 :
    (totalPolyX3 3).c0 = poly6c3_explicit.c0 ∧
    (∀ i : Fin 7, (totalPolyX3 3).c1 i = poly6c3_explicit.c1 i) ∧
    (∀ i j : Fin 7, i ≤ j → (totalPolyX3 3).c2 i j = poly6c3_explicit.c2 i j) :=
  ⟨by decide, by decide, by decide⟩

private lemma totalPolyX3_3_eq_c3_lo :
    ∀ i j k : Fin 7, i.val ≤ 1 → i ≤ j → j ≤ k →
      (totalPolyX3 3).c3 i j k = poly6c3_explicit.c3 i j k := by
  decide

private lemma totalPolyX3_3_eq_c3_hi :
    ∀ i j k : Fin 7, 2 ≤ i.val → i ≤ j → j ≤ k →
      (totalPolyX3 3).c3 i j k = poly6c3_explicit.c3 i j k := by
  decide

lemma totalPolyX3_eq_explicit :
    (totalPolyX3 2).EqTri poly6c2_explicit ∧ (totalPolyX3 3).EqTri poly6c3_explicit :=
  ⟨⟨totalPolyX3_2_eq_c012.1, totalPolyX3_2_eq_c012.2.1, totalPolyX3_2_eq_c012.2.2, totalPolyX3_2_eq_c3⟩,
   ⟨totalPolyX3_3_eq_c012.1, totalPolyX3_3_eq_c012.2.1, totalPolyX3_3_eq_c012.2.2, fun i j k hij hjk => by
     by_cases hi : i.val ≤ 1
     · exact totalPolyX3_3_eq_c3_lo i j k hi hij hjk
     · exact totalPolyX3_3_eq_c3_hi i j k (by omega) hij hjk⟩⟩

/-- The 15 canonical $S_3$-orbit representatives of minimal Hall bases (`∑ v_i = 3`) for `n = 3`. -/
def orbitReps3 : List (Fin 7 → ℕ) :=
  [vec7 0 0 0 0 0 0 3, vec7 0 0 0 0 0 1 2, vec7 0 0 0 0 0 2 1,
   vec7 0 0 0 0 1 1 1, vec7 0 0 0 0 1 2 0, vec7 0 0 0 1 1 1 0,
   vec7 0 0 1 0 0 0 2, vec7 0 0 1 0 0 1 1, vec7 0 0 1 0 1 1 0,
   vec7 0 0 1 1 0 0 1, vec7 0 0 1 1 0 1 0, vec7 0 0 1 2 0 0 0,
   vec7 0 1 1 0 0 0 1, vec7 0 1 1 0 1 0 0, vec7 1 1 1 0 0 0 0]

/-- Action of `σ ∈ S_3` on the 7 nonempty subsets of `Fin 3` (`canonG3`). -/
def perm7Fun (σ : Equiv.Perm (Fin 3)) (k : Fin 7) : Fin 7 :=
  let S := (canonG3.neighbors k).map σ.toEmbedding
  if (0 : Fin 3) ∈ S then
    if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then 6 else 3
    else if (2 : Fin 3) ∈ S then 4 else 0
  else if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then 5 else 1
  else 2

lemma canonG3_neighbors_perm7 (σ : Equiv.Perm (Fin 3)) (k : Fin 7) :
    canonG3.neighbors (perm7Fun σ k) = (canonG3.neighbors k).map σ.toEmbedding := by
  revert σ k; decide

lemma perm7Fun_bijective (σ : Equiv.Perm (Fin 3)) : Function.Bijective (perm7Fun σ) := by
  have hinv : ∀ k : Fin 7, perm7Fun σ.symm (perm7Fun σ k) = k := by
    revert σ; decide
  have hinv2 : ∀ k : Fin 7, perm7Fun σ (perm7Fun σ.symm k) = k := by
    revert σ; decide
  exact ⟨Function.LeftInverse.injective hinv, Function.RightInverse.surjective hinv2⟩

lemma canonG3_perm_eq (σ : Equiv.Perm (Fin 3)) (w : Fin 7 → ℕ) :
    pgEhrhartPoly canonG3 (fun k => w (perm7Fun σ k)) = pgEhrhartPoly canonG3 w := by
  let Gσ : BipartiteGraph 7 3 := ⟨fun i => (canonG3.neighbors i).map σ.symm.toEmbedding⟩
  rw [← pgEhrhartPoly_perm_right canonG3 w σ.symm]
  refine pgEhrhartPoly_eq_of_pgRankFn_eq canonG3 (fun k => w (perm7Fun σ k)) Gσ w fun S => ?_
  unfold pgRankFn
  let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (perm7Fun σ) (perm7Fun_bijective σ)
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hek : e k = perm7Fun σ k := rfl
  have h1 : Gσ.neighbors (e k) = canonG3.neighbors k := by
    dsimp only [Gσ]
    rw [hek, ← canonG3_neighbors_perm7 σ.symm (perm7Fun σ k)]
    have hinv : perm7Fun σ.symm (perm7Fun σ k) = k := by revert σ k; decide
    rw [hinv]
  rw [h1, hek]

def isHallBase3 (v : Fin 7 → ℕ) : Bool :=
  decide (1 ≤ v 0 + v 3 + v 4 + v 6 ∧ 1 ≤ v 1 + v 3 + v 5 + v 6 ∧ 1 ≤ v 2 + v 4 + v 5 + v 6 ∧
    2 ≤ v 0 + v 1 + v 3 + v 4 + v 5 + v 6 ∧ 2 ≤ v 0 + v 2 + v 3 + v 4 + v 5 + v 6 ∧
    2 ≤ v 1 + v 2 + v 3 + v 4 + v 5 + v 6 ∧ v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 = 3)

/-- Compact 84-candidate (`∑ v_i = 3`) enumeration filtered to the exact 51 minimal Hall bases. -/
def hallBases3 : List (Fin 7 → ℕ) :=
  ((List.range 4).flatMap fun a0 =>
   (List.range (4 - a0)).flatMap fun a1 =>
   (List.range (4 - a0 - a1)).flatMap fun a2 =>
   (List.range (4 - a0 - a1 - a2)).flatMap fun a3 =>
   (List.range (4 - a0 - a1 - a2 - a3)).flatMap fun a4 =>
   (List.range (4 - a0 - a1 - a2 - a3 - a4)).map fun a5 =>
     vec7 a0 a1 a2 a3 a4 a5 (3 - a0 - a1 - a2 - a3 - a4 - a5)).filter isHallBase3

/-- All 51 minimal Hall bases for `n = 3` lie in the $S_3$-orbits of the 15 canonical representatives. -/
lemma hallBases3_orbit_cover :
    ∀ v ∈ hallBases3, ∃ σ : Equiv.Perm (Fin 3), ∃ orb ∈ orbitReps3,
      ∀ k : Fin 7, v (perm7Fun σ k) = orb k := by
  decide

/-- Every one of the 15 $S_3$-orbit shifts has purely nonnegative monomial coefficients in `6*c_2` and `6*c_3`. -/
lemma orbitReps3_nonneg :
    ∀ orb ∈ orbitReps3,
      (poly6c2_explicit.shift orb).Nonneg ∧ (poly6c3_explicit.shift orb).Nonneg := by
  decide

/-- Complete positive proof of `Conjecture 6.1` for `n = 3` (arbitrary `m` and `y ≥ 1`). -/
theorem magicPositive_n3 {m : ℕ} (G : BipartiteGraph m 3) (y : Fin m → ℕ)
    (h1 : MinkowskiPolytopeContainsOne G) (hy : ∀ i, 1 ≤ y i) :
    IsMagicPositive 3 (pgEhrhartPoly G y) := by
  -- Shared reduction of `(G, y)` to `canonG3` with weights `w`, Hall base `v ≤ w`, and `S_3`-orbit `orb`.
  let w : Fin 7 → ℕ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG3.neighbors k), y i
  rcases (minkowskiPolytopeContainsOne_iff_exists_matching G).mp h1 with ⟨f, hfinj, hfmem⟩
  let y0 : Fin m → ℕ := fun i => if i ∈ Finset.univ.image f then 1 else 0
  let v : Fin 7 → ℕ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => G.neighbors i = canonG3.neighbors k), y0 i
  have hv_le : ∀ j : Fin 7, v j ≤ w j := fun j =>
    Finset.sum_le_sum fun i _ => by dsimp only [y0]; split_ifs <;> [exact hy i; exact Nat.zero_le _]
  have hrank_v : ∀ S : Finset (Fin 3), S.card ≤ pgRankFn canonG3 v S := by
    intro S; rw [← collapse_n3 G y0 S]; unfold pgRankFn
    calc S.card = ∑ _j ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ S, (if (G.neighbors (f j) ∩ S).Nonempty then y0 (f j) else 0) :=
          Finset.sum_le_sum fun j hj => by
            have hne : (G.neighbors (f j) ∩ S).Nonempty := ⟨j, Finset.mem_inter.mpr ⟨hfmem j, hj⟩⟩
            have himg : f j ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j)
            simp only [hne, ↓reduceIte, y0, himg, le_refl]
      _ = ∑ i ∈ S.image f, (if (G.neighbors i ∩ S).Nonempty then y0 i else 0) :=
          (Finset.sum_image (f := fun i => if (G.neighbors i ∩ S).Nonempty then y0 i else 0)
            fun _ _ _ _ h => hfinj h).symm
      _ ≤ ∑ i : Fin m, (if (G.neighbors i ∩ S).Nonempty then y0 i else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hv_sum : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 = 3 := by
    have h := collapse_n3 G y0 Finset.univ
    change pgRankFn G y0 Finset.univ = pgRankFn canonG3 v Finset.univ at h
    have hr1 : pgRankFn canonG3 v Finset.univ = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 := by
      unfold pgRankFn
      have hite1 : ∑ i : Fin 7, (if (canonG3.neighbors i ∩ Finset.univ).Nonempty then v i else 0) =
          ∑ i : Fin 7, v i := Finset.sum_congr rfl fun i _ => by
        have hne : (canonG3.neighbors i ∩ Finset.univ).Nonempty := by fin_cases i <;> decide
        simp only [hne, ↓reduceIte]
      rw [hite1]; simp [Fin.sum_univ_succ]; ring
    have hr2 : pgRankFn G y0 Finset.univ = 3 := by
      unfold pgRankFn
      calc ∑ i : Fin m, (if (G.neighbors i ∩ Finset.univ).Nonempty then y0 i else 0)
          = ∑ i ∈ Finset.univ.image f, (if (G.neighbors i ∩ Finset.univ).Nonempty then y0 i else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [y0, hi, ↓reduceIte, ite_self]
        _ = ∑ j : Fin 3, (if (G.neighbors (f j) ∩ Finset.univ).Nonempty then y0 (f j) else 0) :=
            Finset.sum_image (f := fun i => if (G.neighbors i ∩ Finset.univ).Nonempty then y0 i else 0)
              fun _ _ _ _ h => hfinj h
        _ = ∑ _j : Fin 3, (1 : ℕ) := Finset.sum_congr rfl fun j _ => by
            have hne : (G.neighbors (f j) ∩ Finset.univ).Nonempty := ⟨j, by simp [hfmem j]⟩
            have himg : f j ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j)
            simp only [hne, ↓reduceIte, y0, himg]
        _ = 3 := by simp
    omega
  have hv_mem : v ∈ hallBases3 := by
    have hb : isHallBase3 v = true := by
      simp only [isHallBase3, decide_eq_true_eq]
      have r0 := hrank_v {0}; have r1 := hrank_v {1}; have r2 := hrank_v {2}
      have r01 := hrank_v {0, 1}; have r02 := hrank_v {0, 2}; have r12 := hrank_v {1, 2}
      have hcalc : ∀ S : Finset (Fin 3), pgRankFn canonG3 v S =
          (if (canonG3.neighbors 0 ∩ S).Nonempty then v 0 else 0) +
          (if (canonG3.neighbors 1 ∩ S).Nonempty then v 1 else 0) +
          (if (canonG3.neighbors 2 ∩ S).Nonempty then v 2 else 0) +
          (if (canonG3.neighbors 3 ∩ S).Nonempty then v 3 else 0) +
          (if (canonG3.neighbors 4 ∩ S).Nonempty then v 4 else 0) +
          (if (canonG3.neighbors 5 ∩ S).Nonempty then v 5 else 0) +
          (if (canonG3.neighbors 6 ∩ S).Nonempty then v 6 else 0) := fun S => by
        unfold pgRankFn; simp [Fin.sum_univ_succ]; ring
      rw [hcalc] at r0 r1 r2 r01 r02 r12
      norm_num [canonG3] at r0 r1 r2 r01 r02 r12
      omega
    rw [hallBases3, List.mem_filter]
    refine ⟨?_, hb⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨v 0, by omega, v 1, by omega, v 2, by omega, v 3, by omega,
      v 4, by omega, v 5, by omega, ?_⟩
    ext i; fin_cases i <;> simp [vec7]; omega
  rcases hallBases3_orbit_cover v hv_mem with ⟨σ, orb, horb_mem, horb_eq⟩
  let e : Fin 7 → ℕ := fun j => w (perm7Fun σ j) - orb j
  have hshift : (fun j : Fin 7 => ((w (perm7Fun σ j) : ℕ) : ℚ)) =
      fun j => (orb j : ℚ) + (e j : ℚ) := by
    ext j
    have hle : orb j ≤ w (perm7Fun σ j) := by rw [← horb_eq j]; exact hv_le (perm7Fun σ j)
    exact_mod_cast (Nat.add_sub_of_le hle).symm
  have hcoeff_eq : ∀ d : Fin 4,
      6 * (magicPoly 3 (pgEhrhartPoly canonG3 (fun j => w (perm7Fun σ j)))).coeff d.val =
      (totalPolyX3 d).eval (fun j => ((w (perm7Fun σ j) : ℕ) : ℚ)) := fun d => by
    have hpoly := congrArg (fun p => p.coeff d.val) (totalPolyX3_eval (fun j => w (perm7Fun σ j)))
    rw [Polynomial.coeff_C_mul] at hpoly
    rw [← hpoly]
    unfold evalPolyX3
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hne
      have hne' : d.val ≠ b.val := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ d) h
  intro k hk
  rw [Finset.mem_range] at hk
  interval_cases k
  · rw [(magicPoly_coeff_zero_and_one G y).1]; norm_num
  · exact magicPoly_coeff_one_nonneg G y h1 hy
  · rw [pgEhrhartPoly_eq_of_pgRankFn_eq G y canonG3 w (collapse_n3 G y), ← canonG3_perm_eq σ w]
    have h2 := hcoeff_eq 2
    rw [Deg3Poly7.eval_eq_of_eqTri totalPolyX3_eq_explicit.1] at h2
    have hnn := Deg3Poly7.eval_nonneg (orbitReps3_nonneg orb horb_mem).1 e
    rw [Deg3Poly7.eval_shift, ← hshift, ← h2] at hnn
    change 0 ≤ 6 * (magicPoly 3 (pgEhrhartPoly canonG3 fun j => w (perm7Fun σ j))).coeff 2 at hnn
    linarith
  · rw [pgEhrhartPoly_eq_of_pgRankFn_eq G y canonG3 w (collapse_n3 G y), ← canonG3_perm_eq σ w]
    have h3 := hcoeff_eq 3
    rw [Deg3Poly7.eval_eq_of_eqTri totalPolyX3_eq_explicit.2] at h3
    have hnn := Deg3Poly7.eval_nonneg (orbitReps3_nonneg orb horb_mem).2 e
    rw [Deg3Poly7.eval_shift, ← hshift, ← h3] at hnn
    change 0 ≤ 6 * (magicPoly 3 (pgEhrhartPoly canonG3 fun j => w (perm7Fun σ j))).coeff 3 at hnn
    linarith

/-! ### 3. Main Theorem 2 Assembly (Combining `n ≤ 3` Above with `n = 4, 5` from `PreorderFilter.MagicShadows`) -/

/-- Complete machine-verified proof of `MainTheorem2Spec`. -/
theorem mainTheorem2_proved : MainTheorem2Spec := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n G y hn1 hn3 h1 hy
    interval_cases n
    · exact magicPositive_n1 G y h1 hy
    · exact magicPositive_n2 G y h1 hy
    · exact magicPositive_n3 G y h1 hy
  · intro n G hn2 hn5 h1
    interval_cases n
    · exact magicPositive_n2 G (fun _ => 1) h1 (fun _ => le_rfl) 1 (by decide)
    · exact magicPositive_n3 G (fun _ => 1) h1 (fun _ => le_rfl) 2 (by decide)
    · exact cNm1_nonneg_n4 G h1
    · exact cNm1_nonneg_n5 G h1
  · refine ⟨circulantGraph_containsOne 6 3 (by omega), ?_⟩
    have h := circulantGraph_cNm1 (n := 6) (k := 3) (by omega) (by omega)
    have hc : Nat.choose 4 2 = 6 := by decide
    norm_num only [Nat.reduceSub, hc] at h
    exact h

end

end PreorderFilter

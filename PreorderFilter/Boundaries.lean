module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic
public import PreorderFilter.LaguerreDisproof
public import PreorderFilter.MagicDisproof
public import PreorderFilter.MagicSharp

/-!
# Preorder-Filter Polytopes — Module 9: Exact `c ≤ 2` `J`-Formulas, Rodrigues Real-Rootedness, 6D Separation & Non-Vacuity

Proves parts `(4a)`, `(4b)`, `(4c)` of `MainTheorem4Spec` together with all five
concrete kernel witnesses of `NonVacuitySpec` (`NV1`–`NV5`):
1. `(4a)`: Exact `c = 0, 1, 2` `J`-polynomial formulas for `rank2IndepHStarPoly` via
   Chu–Vandermonde and Pascal identities.
2. `(4b)`: Unconditional real-rootedness `IsRealRooted (jacobiHypergeom a b)` for all
   `1 ≤ a ≤ b` via Rodrigues' formula, iterated Rolle's theorem on `(-1, 0)`, and the
   monotone Möbius pullback `t_i = r_i / (1 + r_i)`.
3. `(4c)`: Explicit 6D separation inside `1 ∈ P_G`: `C_6^(3)` fails magic positivity
   (`c_5 = -1`) yet `h*(P_{C_6^(3)}, t) = 1 + 659t + 9567t^2 + 20651t^3 + 8506t^4 + 456t^5`
   is real-rooted via 5 strict rational sign changes + IVT.
4. `NonVacuitySpec` (`NV1`–`NV5`): Concrete kernel witnesses.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. `(4a)` Exact `c = 0, 1, 2` Rank-2 Independence `J`-Polynomial Formulas -/

lemma twoClassMap_classSize (a b : ℕ) :
    rank2ClassSize (twoClassMap a b) 0 = a ∧
    rank2ClassSize (twoClassMap a b) 1 = b := by
  refine ⟨?_, ?_⟩
  · unfold rank2ClassSize
    have hcard : (Finset.univ.filter fun i : Fin (a + b) => twoClassMap a b i = 0).card =
        (Finset.range a).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h0 := hi.2
        dsimp [twoClassMap] at h0
        rw [Finset.mem_range]
        split_ifs at h0 with h1
        · exact h1
        · exact absurd h0 (by decide)
      · intro i _ j _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [twoClassMap, hk]⟩
    rw [hcard, Finset.card_range]
  · unfold rank2ClassSize
    have hcard : (Finset.univ.filter fun i : Fin (a + b) => twoClassMap a b i = 1).card =
        (Finset.range b).card := by
      refine Finset.card_bij (fun i _ => i.val - a) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h0 := hi.2
        dsimp [twoClassMap] at h0
        rw [Finset.mem_range]
        split_ifs at h0 with h1
        · exact absurd h0 (by decide)
        · omega
      · intro i hi j hj h
        rw [Finset.mem_filter] at hi hj
        have hi0 := hi.2; have hj0 := hj.2
        dsimp [twoClassMap] at hi0 hj0
        split_ifs at hi0 with h1
        · exact absurd hi0 (by decide)
        · split_ifs at hj0 with h2
          · exact absurd hj0 (by decide)
          · exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨a + k, by omega⟩, ?_, by simp⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [twoClassMap, show ¬(a + k < a) by omega]⟩
    rw [hcard, Finset.card_range]

lemma coeff_sum_C_mul_X_pow (N : ℕ) (f : ℕ → ℚ) (r : ℕ) :
    (∑ k ∈ Finset.range N, C (f k) * X ^ k).coeff r = if r < N then f r else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

lemma chu_vandermonde_two_mul (A B r : ℕ) :
    Nat.choose (A + B) (2 * r) =
      (∑ i ∈ Finset.range (r + 1), Nat.choose A i * Nat.choose B (2 * r - i)) +
      (∑ i ∈ Finset.range r, Nat.choose A (2 * r - i) * Nat.choose B i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => Nat.choose A u * Nat.choose B v)]
  have hsplit : (2 * r).succ = (r + 1) + r := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  refine Finset.sum_bij' (fun k _ => r - 1 - k) (fun i _ => r - 1 - i)
    (fun k hk => by rw [Finset.mem_range] at hk ⊢; omega)
    (fun i hi => by rw [Finset.mem_range] at hi ⊢; omega)
    (fun k hk => by rw [Finset.mem_range] at hk; omega)
    (fun i hi => by rw [Finset.mem_range] at hi; omega)
    (fun k hk => by
      rw [Finset.mem_range] at hk
      have h1 : r + 1 + k = 2 * r - (r - 1 - k) := by omega
      have h2 : 2 * r - (r + 1 + k) = r - 1 - k := by omega
      rw [h2, h1])

lemma choose_add_succ_two_mul_eq (a b r : ℕ) :
    Nat.choose (a + b + 1) (2 * r) =
      Nat.choose a r * Nat.choose b r +
      rank2BadCoeff (a + b) a r +
      rank2BadCoeff (a + b) b r := by
  have hcv := chu_vandermonde_two_mul (a + 1) b r
  have hsum_eq : a + 1 + b = a + b + 1 := by omega
  rw [hsum_eq] at hcv
  have hbad_a : rank2BadCoeff (a + b) a r =
      ∑ i ∈ Finset.range r, Nat.choose (a + 1) (2 * r - i) * Nat.choose b i := by
    unfold rank2BadCoeff
    simp
  have hbad_b : rank2BadCoeff (a + b) b r =
      ∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose (b + 1) (2 * r - i) := by
    unfold rank2BadCoeff
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcv, hbad_a, hbad_b]
  have hmain : ∑ i ∈ Finset.range (r + 1), Nat.choose (a + 1) i * Nat.choose b (2 * r - i) =
      Nat.choose a r * Nat.choose b r +
      ∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose (b + 1) (2 * r - i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    have hpas_a : ∑ i ∈ Finset.range r, Nat.choose (a + 1) (i + 1) * Nat.choose b (2 * r - (i + 1)) =
        (∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose b (2 * r - 1 - i)) +
        (∑ i ∈ Finset.range r, Nat.choose a (i + 1) * Nat.choose b (2 * r - (i + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ, add_mul, show 2 * r - (i + 1) = 2 * r - 1 - i by omega]
    rw [hpas_a]
    have hshift : Nat.choose b (2 * r) +
        ∑ i ∈ Finset.range r, Nat.choose a (i + 1) * Nat.choose b (2 * r - (i + 1)) =
        (∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose b (2 * r - i)) +
        Nat.choose a r * Nat.choose b r := by
      have h1 := Finset.sum_range_succ' (fun i => Nat.choose a i * Nat.choose b (2 * r - i)) r
      have h2 := Finset.sum_range_succ (fun i => Nat.choose a i * Nat.choose b (2 * r - i)) r
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero] at h1
      rw [show 2 * r - r = r by omega] at h2
      linarith
    have hpas_b : ∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose (b + 1) (2 * r - i) =
        (∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose b (2 * r - 1 - i)) +
        (∑ i ∈ Finset.range r, Nat.choose a i * Nat.choose b (2 * r - i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have harg : 2 * r - i = (2 * r - 1 - i) + 1 := by omega
      conv_lhs => rw [harg, Nat.choose_succ_succ]
      rw [mul_add]
      have harg2 : (2 * r - 1 - i).succ = 2 * r - i := by omega
      rw [harg2]
    linarith
  linarith

lemma rank2IndepHStarPoly_twoClass (a b : ℕ) (_ha : 1 ≤ a) (_hab : a ≤ b) :
    rank2IndepHStarPoly (twoClassMap a b) = jacobiHypergeom a b := by
  ext r
  unfold rank2IndepHStarPoly jacobiHypergeom
  rw [coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
  have hcs := twoClassMap_classSize a b
  by_cases hr1 : r < a + 1
  · have hr2 : r < a + b + 1 := by omega
    simp only [hr1, hr2, ↓reduceIte]
    unfold rank2IndepHStarCoeff
    rw [Fin.sum_univ_two, hcs.1, hcs.2]
    have h := choose_add_succ_two_mul_eq a b r
    have hq : (Nat.choose (a + b + 1) (2 * r) : ℚ) =
        ((Nat.choose a r * Nat.choose b r : ℕ) : ℚ) +
        (rank2BadCoeff (a + b) a r : ℚ) +
        (rank2BadCoeff (a + b) b r : ℚ) := by exact_mod_cast h
    unfold rank2BadCoeff at hq
    push_cast at hq ⊢
    linarith
  · simp only [hr1, ↓reduceIte]
    by_cases hr2 : r < a + b + 1
    · simp only [hr2, ↓reduceIte]
      unfold rank2IndepHStarCoeff
      rw [Fin.sum_univ_two, hcs.1, hcs.2]
      have h := choose_add_succ_two_mul_eq a b r
      have hzero : Nat.choose a r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, zero_mul, zero_add] at h
      have hq : (Nat.choose (a + b + 1) (2 * r) : ℚ) =
          (rank2BadCoeff (a + b) a r : ℚ) + (rank2BadCoeff (a + b) b r : ℚ) := by exact_mod_cast h
      unfold rank2BadCoeff at hq
      push_cast at hq ⊢
      linarith
    · simp only [hr2, ↓reduceIte]

lemma rank2IndepHStarPoly_threeClass1 (a b : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) :
    rank2IndepHStarPoly (threeClassMap 1 a b) = jacobiHypergeom (a + 1) (b + 1) - X := by
  have hcoeff : ∀ r : ℕ, rank2IndepHStarCoeff (threeClassMap 1 a b) r =
      ((Nat.choose (a + 1) r * Nat.choose (b + 1) r : ℕ) : ℚ) - (if r = 1 then 1 else 0) := by
    intro r
    unfold rank2IndepHStarCoeff
    have hcs := threeClassMap_classSize 1 a b
    rw [Fin.sum_univ_three, hcs.1, hcs.2.1, hcs.2.2]
    have hcv := chu_vandermonde_two_mul (a + 1) (b + 1) r
    have hsum1 : a + 1 + (b + 1) = 1 + a + b + 1 := by omega
    rw [hsum1] at hcv
    rw [Finset.sum_range_succ] at hcv
    rw [show 2 * r - r = r by omega] at hcv
    have h1 : (∑ i ∈ Finset.range r, (Nat.choose (1 + 1) (2 * r - i) : ℚ) *
        (Nat.choose (1 + a + b - 1) i : ℚ)) = if r = 1 then 1 else 0 := by
      have hnat : rank2BadCoeff (1 + a + b) 1 r = if r = 1 then 1 else 0 := rank2BadCoeff_one _ r
      have hq : (rank2BadCoeff (1 + a + b) 1 r : ℚ) = if r = 1 then 1 else 0 := by
        split_ifs at hnat ⊢ <;> exact_mod_cast hnat
      unfold rank2BadCoeff at hq
      push_cast at hq
      simpa [Nat.cast_add] using hq
    have ha_sum : ∑ i ∈ Finset.range r, Nat.choose (a + 1) (2 * r - i) * Nat.choose (1 + a + b - a) i =
        ∑ i ∈ Finset.range r, Nat.choose (a + 1) (2 * r - i) * Nat.choose (b + 1) i := by
      refine Finset.sum_congr rfl fun i _ => by rw [show 1 + a + b - a = b + 1 by omega]
    have hb_sum : ∑ i ∈ Finset.range r, Nat.choose (b + 1) (2 * r - i) * Nat.choose (1 + a + b - b) i =
        ∑ i ∈ Finset.range r, Nat.choose (a + 1) i * Nat.choose (b + 1) (2 * r - i) := by
      refine Finset.sum_congr rfl fun i _ => by
        rw [show 1 + a + b - b = a + 1 by omega, mul_comm]
    have hq : (Nat.choose (1 + a + b + 1) (2 * r) : ℚ) =
        (∑ i ∈ Finset.range r, (Nat.choose (a + 1) i : ℚ) * (Nat.choose (b + 1) (2 * r - i) : ℚ)) +
        ((Nat.choose (a + 1) r * Nat.choose (b + 1) r : ℕ) : ℚ) +
        (∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (b + 1) i : ℚ)) := by
      exact_mod_cast hcv
    have haq : (∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (1 + a + b - a) i : ℚ)) =
        ∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (b + 1) i : ℚ) := by
      exact_mod_cast ha_sum
    have hbq : (∑ i ∈ Finset.range r, (Nat.choose (b + 1) (2 * r - i) : ℚ) * (Nat.choose (1 + a + b - b) i : ℚ)) =
        ∑ i ∈ Finset.range r, (Nat.choose (a + 1) i : ℚ) * (Nat.choose (b + 1) (2 * r - i) : ℚ) := by
      exact_mod_cast hb_sum
    rw [h1, haq, hbq, hq]
    ring
  ext r
  unfold rank2IndepHStarPoly jacobiHypergeom
  rw [Polynomial.coeff_sub, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow, Polynomial.coeff_X]
  by_cases hr1 : r < a + 1 + 1
  · have hr2 : r < 1 + a + b + 1 := by omega
    simp only [hr1, hr2, ↓reduceIte]
    rw [hcoeff r]
    by_cases h1 : r = 1
    · subst h1; norm_num
    · simp [h1, show 1 ≠ r by omega]
  · simp only [hr1, ↓reduceIte]
    have hzero : Nat.choose (a + 1) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hr_ne1 : r ≠ 1 := by omega
    by_cases hr2 : r < 1 + a + b + 1
    · simp only [hr2, ↓reduceIte, hcoeff r, hzero, hr_ne1, zero_mul, Nat.cast_zero,
        show 1 ≠ r by omega, sub_zero]
    · simp only [hr2, ↓reduceIte, show 1 ≠ r by omega]
      ring

lemma rank2BadCoeff_two (n r : ℕ) (_hn : 2 ≤ n) :
    rank2BadCoeff n 2 r =
      if r = 1 then 3 else if r = 2 then n - 2 else 0 := by
  unfold rank2BadCoeff
  by_cases hr1 : r = 1
  · subst hr1; simp
  · by_cases hr2 : r = 2
    · subst hr2
      simp [Finset.sum_range_succ]
    · simp only [hr1, hr2, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hgt : 3 < 2 * r - i := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]

lemma choose_add_three_two_mul_eq (A B r : ℕ) :
    Nat.choose (A + B + 1) (2 * r) + (if r = 0 then 0 else Nat.choose A (r - 1) * Nat.choose B (r - 1)) =
      Nat.choose (A + 1) r * Nat.choose (B + 1) r +
      (∑ i ∈ Finset.range r, Nat.choose A (2 * r - i) * Nat.choose (B + 1) i) +
      (∑ i ∈ Finset.range r, Nat.choose B (2 * r - i) * Nat.choose (A + 1) i) := by
  cases r with
  | zero => simp
  | succ r' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hcv := chu_vandermonde_two_mul A (B + 1) (r' + 1)
    rw [show A + (B + 1) = A + B + 1 by omega] at hcv
    rw [hcv]
    have hsumB : ∑ i ∈ Finset.range (r' + 1), Nat.choose B (2 * (r' + 1) - i) * Nat.choose (A + 1) i =
        (∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose (B + 1) (2 * (r' + 1) - u)) -
        Nat.choose A r' * Nat.choose B (r' + 1) := by
      have hadd : (∑ i ∈ Finset.range (r' + 1), Nat.choose B (2 * (r' + 1) - i) * Nat.choose (A + 1) i) +
          Nat.choose A r' * Nat.choose B (r' + 1) =
          ∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose (B + 1) (2 * (r' + 1) - u) := by
        have h1 : ∑ i ∈ Finset.range (r' + 1), Nat.choose B (2 * (r' + 1) - i) * Nat.choose (A + 1) i =
            (∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose B (2 * (r' + 1) - u)) +
            (∑ u ∈ Finset.range r', Nat.choose A u * Nat.choose B (2 * (r' + 1) - 1 - u)) := by
          rw [Finset.sum_range_succ' (fun i => Nat.choose B (2 * (r' + 1) - i) * Nat.choose (A + 1) i)]
          rw [Finset.sum_range_succ' (fun u => Nat.choose A u * Nat.choose B (2 * (r' + 1) - u))]
          simp only [Nat.choose_zero_right, mul_one, one_mul, Nat.sub_zero]
          have htail : ∑ u ∈ Finset.range r', Nat.choose B (2 * (r' + 1) - (u + 1)) * Nat.choose (A + 1) (u + 1) =
              (∑ u ∈ Finset.range r', Nat.choose A (u + 1) * Nat.choose B (2 * (r' + 1) - (u + 1))) +
              (∑ u ∈ Finset.range r', Nat.choose A u * Nat.choose B (2 * (r' + 1) - 1 - u)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Nat.choose_succ_succ, show 2 * (r' + 1) - (u + 1) = 2 * (r' + 1) - 1 - u by omega]
            ring
          rw [htail]; ring
        have h2 : (∑ u ∈ Finset.range r', Nat.choose A u * Nat.choose B (2 * (r' + 1) - 1 - u)) +
            Nat.choose A r' * Nat.choose B (r' + 1) =
            ∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose B (2 * (r' + 1) - 1 - u) := by
          rw [Finset.sum_range_succ, show 2 * (r' + 1) - 1 - r' = r' + 1 by omega]
        have h3 : ∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose (B + 1) (2 * (r' + 1) - u) =
            (∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose B (2 * (r' + 1) - 1 - u)) +
            (∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose B (2 * (r' + 1) - u)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mem_range] at hu
          have harg : 2 * (r' + 1) - u = (2 * (r' + 1) - 1 - u) + 1 := by omega
          conv_lhs => rw [harg, Nat.choose_succ_succ]
          rw [mul_add, show (2 * (r' + 1) - 1 - u).succ = 2 * (r' + 1) - u by omega]
        linarith
      omega
    have hlast : ∑ i ∈ Finset.range (r' + 1 + 1), Nat.choose A i * Nat.choose (B + 1) (2 * (r' + 1) - i) =
        (∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose (B + 1) (2 * (r' + 1) - u)) +
        Nat.choose A (r' + 1) * Nat.choose (B + 1) (r' + 1) := by
      rw [Finset.sum_range_succ, show 2 * (r' + 1) - (r' + 1) = r' + 1 by omega]
    have hpas_top : Nat.choose (A + 1) (r' + 1) * Nat.choose (B + 1) (r' + 1) =
        Nat.choose A (r' + 1) * Nat.choose (B + 1) (r' + 1) +
        Nat.choose A r' * Nat.choose B (r' + 1) +
        Nat.choose A r' * Nat.choose B r' := by
      rw [Nat.choose_succ_succ A r', add_mul]
      conv_lhs => arg 1; rw [Nat.choose_succ_succ B r', mul_add]
      ring
    have hle : Nat.choose A r' * Nat.choose B (r' + 1) ≤
        ∑ u ∈ Finset.range (r' + 1), Nat.choose A u * Nat.choose (B + 1) (2 * (r' + 1) - u) := by
      rw [Finset.sum_range_succ]
      have harg2 : Nat.choose B (r' + 1) ≤ Nat.choose (B + 1) (2 * (r' + 1) - r') := by
        rw [show 2 * (r' + 1) - r' = (r' + 1) + 1 by omega, Nat.choose_succ_succ]
        omega
      exact le_trans (Nat.mul_le_mul_left _ harg2) (Nat.le_add_left _ _)
    omega

lemma rank2IndepHStarPoly_threeClass2 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    rank2IndepHStarPoly (threeClassMap 2 a b) =
      jacobiHypergeom (a + 2) (b + 2) - X * jacobiHypergeom (a + 1) (b + 1) -
        C 3 * X - C ((a + b : ℕ) : ℚ) * X ^ 2 := by
  have hcoeff : ∀ r : ℕ, rank2IndepHStarCoeff (threeClassMap 2 a b) r =
      ((Nat.choose (a + 2) r * Nat.choose (b + 2) r : ℕ) : ℚ) -
      (if r = 0 then 0 else ((Nat.choose (a + 1) (r - 1) * Nat.choose (b + 1) (r - 1) : ℕ) : ℚ)) -
      (if r = 1 then 3 else 0) -
      (if r = 2 then ((a + b : ℕ) : ℚ) else 0) := by
    intro r
    unfold rank2IndepHStarCoeff
    have hcs := threeClassMap_classSize 2 a b
    rw [Fin.sum_univ_three, hcs.1, hcs.2.1, hcs.2.2]
    have hbad2 : (∑ i ∈ Finset.range r, (Nat.choose (2 + 1) (2 * r - i) : ℚ) *
        (Nat.choose (2 + a + b - 2) i : ℚ)) =
        (if r = 1 then 3 else 0) + (if r = 2 then ((a + b : ℕ) : ℚ) else 0) := by
      have hnat := rank2BadCoeff_two (2 + a + b) r (by omega)
      rw [show 2 + a + b - 2 = a + b by omega] at hnat
      have hq : (rank2BadCoeff (2 + a + b) 2 r : ℚ) =
          (if r = 1 then 3 else 0) + (if r = 2 then ((a + b : ℕ) : ℚ) else 0) := by
        by_cases h1 : r = 1
        · subst h1; simp [hnat]
        · by_cases h2 : r = 2
          · subst h2; simp [hnat]
          · simp [h1, h2, hnat]
      unfold rank2BadCoeff at hq
      push_cast at hq
      simpa [Nat.cast_add] using hq
    have hid := choose_add_three_two_mul_eq (a + 1) (b + 1) r
    rw [show a + 1 + (b + 1) + 1 = 2 + a + b + 1 by omega] at hid
    have hq : (Nat.choose (2 + a + b + 1) (2 * r) : ℚ) +
        (if r = 0 then 0 else ((Nat.choose (a + 1) (r - 1) * Nat.choose (b + 1) (r - 1) : ℕ) : ℚ)) =
        ((Nat.choose (a + 2) r * Nat.choose (b + 2) r : ℕ) : ℚ) +
        (∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (b + 2) i : ℚ)) +
        (∑ i ∈ Finset.range r, (Nat.choose (b + 1) (2 * r - i) : ℚ) * (Nat.choose (a + 2) i : ℚ)) := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [hr0, ↓reduceIte] at hid ⊢
        exact_mod_cast hid
    have ha_eq : (∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (2 + a + b - a) i : ℚ)) =
        ∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (b + 2) i : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => by rw [show 2 + a + b - a = b + 2 by omega]
    have hb_eq : (∑ i ∈ Finset.range r, (Nat.choose (b + 1) (2 * r - i) : ℚ) * (Nat.choose (2 + a + b - b) i : ℚ)) =
        ∑ i ∈ Finset.range r, (Nat.choose (b + 1) (2 * r - i) : ℚ) * (Nat.choose (a + 2) i : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => by rw [show 2 + a + b - b = a + 2 by omega]
    rw [hbad2, ha_eq, hb_eq]
    linarith
  ext r
  unfold rank2IndepHStarPoly jacobiHypergeom
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
    coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul_X_pow]
  have hgoal_rhs : (if r < a + 2 + 1 then
      ((Nat.choose (a + 2) r * Nat.choose (b + 2) r : ℕ) : ℚ) else 0) =
      ((Nat.choose (a + 2) r * Nat.choose (b + 2) r : ℕ) : ℚ) := by
    split_ifs with hr
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : a + 2 < r)]; simp
  cases r with
  | zero =>
    simp only [Nat.zero_lt_succ, ↓reduceIte, hcoeff 0, Polynomial.coeff_X_mul_zero]
    norm_num
  | succ r' =>
    rw [Polynomial.coeff_X_mul, coeff_sum_C_mul_X_pow, hgoal_rhs]
    have hcoeff_r := hcoeff (r' + 1)
    have hterm : (if r' < a + 1 + 1 then
        ((Nat.choose (a + 1) r' * Nat.choose (b + 1) r' : ℕ) : ℚ) else 0) =
        ((Nat.choose (a + 1) r' * Nat.choose (b + 1) r' : ℕ) : ℚ) := by
      split_ifs with h
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega : a + 1 < r')]; simp
    rw [hterm]
    by_cases hr_lt : r' + 1 < 2 + a + b + 1
    · simp only [hr_lt, ↓reduceIte, hcoeff_r, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      by_cases h1' : r' = 0
      · subst h1'; norm_num
      · by_cases h2' : r' = 1
        · subst h2'; norm_num
        · simp [h1', show r' + 1 ≠ 2 by omega]
    · simp only [hr_lt, ↓reduceIte]
      have hz1 : Nat.choose (a + 2) (r' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hz2 : Nat.choose (a + 1) r' = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz1, hz2, show r' ≠ 0 by omega, show r' ≠ 1 by omega]

/-! ### 2. `(4b)` Universal `c = 0` Real-Rootedness via Rodrigues + Rolle + Möbius Pullback -/

/-- General real-rootedness criterion: any nonzero rational polynomial of degree `≤ d`
whose real embedding has `d` distinct real roots is real-rooted (`IsRealRooted`). -/
theorem isRealRooted_of_distinct_real_roots (p : Polynomial ℚ) (d : ℕ)
    (hp_ne : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (t : Fin d → ℝ) (ht_inj : Function.Injective t)
    (hroots : ∀ i : Fin d, (p.map (algebraMap ℚ ℝ)).eval (t i) = 0) :
    IsRealRooted p := by
  refine ⟨hp_ne, fun z hz => ?_⟩
  let pC : Polynomial ℂ := p.map (algebraMap ℚ ℂ)
  have hpC_ne : pC ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp_ne
  have hpC_deg : pC.natDegree ≤ d := Polynomial.natDegree_map_le.trans hdeg
  let S : Finset ℂ := Finset.univ.image fun i : Fin d => (t i : ℂ)
  have hS_card : S.card = d := by
    have hinj : Function.Injective (fun i : Fin d => (t i : ℂ)) :=
      Complex.ofReal_injective.comp ht_inj
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hS_sub : S.val ≤ pC.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro w hw
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hw) with ⟨i, _, rfl⟩
    rw [Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def]
    have hmap : pC = (p.map (algebraMap ℚ ℝ)).map Complex.ofRealHom := by
      dsimp [pC]
      rw [Polynomial.map_map]
      rfl
    rw [hmap]
    change ((p.map (algebraMap ℚ ℝ)).map Complex.ofRealHom).eval (Complex.ofRealHom (t i)) = 0
    rw [Polynomial.eval_map_apply, hroots i, map_zero]
  have hcard_le : pC.roots.card ≤ S.val.card := by
    calc pC.roots.card ≤ pC.natDegree := Polynomial.card_roots' pC
      _ ≤ d := hpC_deg
      _ = S.val.card := hS_card.symm
  have hroots_eq : S.val = pC.roots := Multiset.eq_of_le_of_card_le hS_sub hcard_le
  have hz_mem : z ∈ pC.roots := by
    rw [Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz
    exact hz
  rw [← hroots_eq] at hz_mem
  rcases Finset.mem_image.mp (Finset.mem_def.mpr hz_mem) with ⟨i, _, rfl⟩
  exact Complex.ofReal_im (t i)

lemma iterate_derivative_mul_leibniz (f g : Polynomial ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (f * g) =
      ∑ j ∈ Finset.range (k + 1),
        C (Nat.choose k j : ℝ) * (Polynomial.derivative^[k - j] f) * (Polynomial.derivative^[j] g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∑ j ∈ Finset.range (k + 1),
        Polynomial.derivative (C (Nat.choose k j : ℝ) *
          Polynomial.derivative^[k - j] f * Polynomial.derivative^[j] g) =
        (∑ j ∈ Finset.range (k + 1),
          C (Nat.choose k j : ℝ) * Polynomial.derivative^[k + 1 - j] f * Polynomial.derivative^[j] g) +
        (∑ j ∈ Finset.range (k + 1),
          C (Nat.choose k j : ℝ) * Polynomial.derivative^[k - j] f * Polynomial.derivative^[j + 1] g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul]
      rw [show k + 1 - j = (k - j) + 1 by omega]
      simp only [Function.iterate_succ_apply']
      ring
    rw [hstep]
    rw [Finset.sum_range_succ' (fun j => C (Nat.choose k j : ℝ) *
        Polynomial.derivative^[k + 1 - j] f * Polynomial.derivative^[j] g)]
    rw [Finset.sum_range_succ (fun j => C (Nat.choose k j : ℝ) *
        Polynomial.derivative^[k - j] f * Polynomial.derivative^[j + 1] g)]
    rw [Finset.sum_range_succ' (fun j => C (Nat.choose (k + 1) j : ℝ) *
        Polynomial.derivative^[k + 1 - j] f * Polynomial.derivative^[j] g)]
    rw [Finset.sum_range_succ (fun j => C (Nat.choose (k + 1) (j + 1) : ℝ) *
        Polynomial.derivative^[k + 1 - (j + 1)] f * Polynomial.derivative^[j + 1] g)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Function.iterate_zero_apply, Nat.cast_one, map_one, one_mul]
    have hmid : (∑ j ∈ Finset.range k,
        C (Nat.choose k (j + 1) : ℝ) * Polynomial.derivative^[k + 1 - (j + 1)] f * Polynomial.derivative^[j + 1] g) +
        (∑ j ∈ Finset.range k,
          C (Nat.choose k j : ℝ) * Polynomial.derivative^[k - j] f * Polynomial.derivative^[j + 1] g) =
        ∑ j ∈ Finset.range k,
          C (Nat.choose (k + 1) (j + 1) : ℝ) * Polynomial.derivative^[k + 1 - (j + 1)] f *
            Polynomial.derivative^[j + 1] g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, map_add, show k + 1 - (j + 1) = k - j by omega]
      ring
    rw [← hmid]; ring

lemma iterate_derivative_linear_pow (c : ℝ) (n m : ℕ) :
    Polynomial.derivative^[m] ((X + C c) ^ n) =
      C (Nat.descFactorial n m : ℝ) * (X + C c) ^ (n - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
    by_cases h : m < n
    · have hsub : n - m = (n - (m + 1)) + 1 := by omega
      rw [hsub, Polynomial.derivative_pow]
      simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
        add_zero, mul_one, Nat.add_sub_cancel]
      rw [Nat.descFactorial_succ, Nat.cast_mul, map_mul, hsub]
      ring
    · have hzero : n - m = 0 := by omega
      rw [hzero, pow_zero, Polynomial.derivative_one, mul_zero]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < m + 1)]
      simp

lemma rodrigues_eval_endpoints (a b k : ℕ) (hab : a ≤ b) (hk : k < a) :
    (Polynomial.derivative^[k] (X ^ a * (1 + X) ^ b : Polynomial ℝ)).eval 0 = 0 ∧
    (Polynomial.derivative^[k] (X ^ a * (1 + X) ^ b : Polynomial ℝ)).eval (-1) = 0 := by
  have h1 : (1 + X : Polynomial ℝ) = X + C (1 : ℝ) := by simp [add_comm]
  have h0 : (X : Polynomial ℝ) = X + C (0 : ℝ) := by simp
  rw [iterate_derivative_mul_leibniz]
  refine ⟨?_, ?_⟩
  · change (Polynomial.evalRingHom (0 : ℝ)) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [h0, iterate_derivative_linear_pow 0 a (k - j)]
    simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, add_zero]
    rw [zero_pow (by omega : a - (k - j) ≠ 0)]
    ring
  · change (Polynomial.evalRingHom (-1 : ℝ)) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [h1, iterate_derivative_linear_pow 1 b j]
    simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    rw [show (-1 : ℝ) + 1 = 0 by norm_num, zero_pow (by omega : b - j ≠ 0)]
    ring

lemma rodrigues_jacobi_identity (a b : ℕ) (_hab : a ≤ b) :
    Polynomial.derivative^[a] (X ^ a * (1 + X) ^ b : Polynomial ℝ) =
      C (Nat.factorial a : ℝ) *
        ∑ j ∈ Finset.range (a + 1),
          C ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ) * X ^ j * (1 + X) ^ (b - j) := by
  rw [iterate_derivative_mul_leibniz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h0 : (X : Polynomial ℝ) = X + C (0 : ℝ) := by simp
  have h1 : (1 + X : Polynomial ℝ) = X + C (1 : ℝ) := by simp [add_comm]
  rw [h0, iterate_derivative_linear_pow 0 a (a - j), ← h0]
  rw [h1, iterate_derivative_linear_pow 1 b j, ← h1]
  rw [show a - (a - j) = j by omega]
  have hdesc : Nat.descFactorial a (a - j) * Nat.descFactorial b j =
      Nat.factorial a * Nat.choose b j := by
    have h1' : Nat.descFactorial b j = Nat.choose b j * Nat.factorial j := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h2' : Nat.descFactorial a (a - j) * Nat.factorial j = Nat.factorial a := by
      have h3 := Nat.choose_mul_factorial_mul_factorial (show a - j ≤ a by omega)
      rw [show a - (a - j) = j by omega] at h3
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      linarith
    calc Nat.descFactorial a (a - j) * Nat.descFactorial b j
        = (Nat.descFactorial a (a - j) * Nat.factorial j) * Nat.choose b j := by rw [h1']; ring
      _ = Nat.factorial a * Nat.choose b j := by rw [h2']
  have hq : (Nat.choose a j : ℝ) * (Nat.descFactorial a (a - j) : ℝ) * (Nat.descFactorial b j : ℝ) =
      (Nat.factorial a : ℝ) * ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ) := by
    have : Nat.choose a j * Nat.descFactorial a (a - j) * Nat.descFactorial b j =
        Nat.factorial a * (Nat.choose a j * Nat.choose b j) := by rw [mul_assoc, hdesc]; ring
    exact_mod_cast this
  calc C (Nat.choose a j : ℝ) * (C (Nat.descFactorial a (a - j) : ℝ) * X ^ j) *
        (C (Nat.descFactorial b j : ℝ) * (1 + X) ^ (b - j))
      = C ((Nat.choose a j : ℝ) * (Nat.descFactorial a (a - j) : ℝ) *
          (Nat.descFactorial b j : ℝ)) * X ^ j * (1 + X) ^ (b - j) := by
        simp only [map_mul]; ring
    _ = C ((Nat.factorial a : ℝ) * ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ)) *
          X ^ j * (1 + X) ^ (b - j) := by rw [hq]
    _ = C (Nat.factorial a : ℝ) *
          (C ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ) * X ^ j * (1 + X) ^ (b - j)) := by
        simp only [map_mul]; ring

lemma iterated_rolle_roots (a b k : ℕ) (hab : a ≤ b) (hk : k ≤ a) :
    ∃ r : Fin k → ℝ, StrictMono r ∧
      (∀ i : Fin k, -1 < r i ∧ r i < 0) ∧
      (∀ i : Fin k, (Polynomial.derivative^[k] (X ^ a * (1 + X) ^ b : Polynomial ℝ)).eval (r i) = 0) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨r, hr_mono, hr_Ioo, hr_zero⟩ := ih (by omega)
    let P : Polynomial ℝ := Polynomial.derivative^[k] (X ^ a * (1 + X) ^ b : Polynomial ℝ)
    have hEnd := rodrigues_eval_endpoints a b k hab (by omega)
    let s : Fin (k + 2) → ℝ := fun i =>
      if h0 : i.val = 0 then -1
      else if h1 : i.val ≤ k then r ⟨i.val - 1, by omega⟩
      else 0
    have hs_mono : StrictMono s := by
      intro i j hij
      dsimp [s]
      split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
      · omega
      · exact (hr_Ioo _).1
      · norm_num
      · omega
      · exact hr_mono (show (⟨i.val - 1, by omega⟩ : Fin k) < ⟨j.val - 1, by omega⟩ by
          exact Fin.mk_lt_mk.mpr (by omega))
      · exact (hr_Ioo _).2
      · omega
      · omega
      · omega
    have hs_zero : ∀ i : Fin (k + 2), P.eval (s i) = 0 := by
      intro i
      dsimp [s]
      split_ifs with h0 h1
      · exact hEnd.2
      · exact hr_zero _
      · exact hEnd.1
    have hex : ∀ i : Fin (k + 1),
        ∃ c : ℝ, s i.castSucc < c ∧ c < s i.succ ∧ (Polynomial.derivative P).eval c = 0 := by
      intro i
      have hlt : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc (s i.castSucc) (s i.succ)) :=
        P.continuous.continuousOn
      have hderiv : ∀ x ∈ Set.Ioo (s i.castSucc) (s i.succ),
          HasDerivAt (fun y => P.eval y) ((Polynomial.derivative P).eval x) x :=
        fun x _ => P.hasDerivAt x
      have heq : P.eval (s i.castSucc) = P.eval (s i.succ) := by
        rw [hs_zero, hs_zero]
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_hasDerivAt_eq_zero hlt hcont heq hderiv
      exact ⟨c, hc_mem.1, hc_mem.2, hc_deriv⟩
    choose c hc_gt hc_lt hc_zero using hex
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i j hij
      have hle : s i.succ ≤ s j.castSucc :=
        hs_mono.monotone (show i.succ ≤ j.castSucc by
          exact Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hij))
      linarith [hc_lt i, hc_gt j]
    · intro i
      have hlo : -1 ≤ s i.castSucc := by
        have h0 : s 0 = -1 := by simp [s]
        rw [← h0]; exact hs_mono.monotone (Fin.zero_le _)
      have hhi : s i.succ ≤ 0 := by
        have hlast : s (Fin.last (k + 1)) = 0 := by simp [s]
        rw [← hlast]; exact hs_mono.monotone (Fin.le_last _)
      exact ⟨by linarith [hc_gt i], by linarith [hc_lt i]⟩
    · intro i
      rw [Function.iterate_succ_apply']
      exact hc_zero i

/-- **(4b):** Unconditional real-rootedness of the Jacobi/hypergeometric polynomial
$J_{a, b}(t) = \sum_{j=0}^a \binom{a}{j}\binom{b}{j} t^j$ for all $1 \le a \le b$. -/
theorem jacobiHypergeom_isRealRooted (a b : ℕ) (_ha : 1 ≤ a) (hab : a ≤ b) :
    IsRealRooted (jacobiHypergeom a b) := by
  have hcoeff_top : (jacobiHypergeom a b).coeff a = (Nat.choose b a : ℚ) := by
    unfold jacobiHypergeom
    rw [coeff_sum_C_mul_X_pow]
    simp [Nat.choose_self]
  have htop_pos : (0 : ℚ) < (Nat.choose b a : ℚ) := by
    exact_mod_cast Nat.choose_pos hab
  have hp_ne : jacobiHypergeom a b ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_top; linarith
  have hdeg : (jacobiHypergeom a b).natDegree ≤ a := by
    unfold jacobiHypergeom
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
  obtain ⟨r, hr_mono, hr_Ioo, hr_zero⟩ := iterated_rolle_roots a b a hab le_rfl
  let t : Fin a → ℝ := fun i => r i / (1 + r i)
  have ht_mono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have h1i : 0 < 1 + r i := by linarith [(hr_Ioo i).1]
    have h1j : 0 < 1 + r j := by linarith [(hr_Ioo j).1]
    have hlt : r i < r j := hr_mono hij
    rw [div_lt_div_iff₀ h1i h1j]
    nlinarith
  have ht_roots : ∀ i : Fin a, ((jacobiHypergeom a b).map (algebraMap ℚ ℝ)).eval (t i) = 0 := by
    intro i
    have h1i : 0 < 1 + r i := by linarith [(hr_Ioo i).1]
    have h1i_ne : (1 + r i : ℝ) ≠ 0 := ne_of_gt h1i
    have hrod := congrArg (Polynomial.eval (r i)) (rodrigues_jacobi_identity a b hab)
    rw [hr_zero i, Polynomial.eval_mul, Polynomial.eval_C] at hrod
    have hfact_ne : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hsum0 : (∑ j ∈ Finset.range (a + 1),
        C ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ) * X ^ j * (1 + X) ^ (b - j)).eval (r i) = 0 := by
      rcases mul_eq_zero.mp hrod.symm with h | h
      · exact absurd h hfact_ne
      · exact h
    have heval_rel : (∑ j ∈ Finset.range (a + 1),
        C ((Nat.choose a j * Nat.choose b j : ℕ) : ℝ) * X ^ j * (1 + X) ^ (b - j)).eval (r i) =
        (1 + r i) ^ b * ((jacobiHypergeom a b).map (algebraMap ℚ ℝ)).eval (t i) := by
      unfold jacobiHypergeom
      rw [Polynomial.map_sum]
      change (Polynomial.evalRingHom (r i)) _ = (1 + r i) ^ b * (Polynomial.evalRingHom (t i)) _
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_natCast,
        map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_one, map_natCast]
      dsimp [t]
      rw [div_pow]
      have hpow : (1 + r i) ^ b = (1 + r i) ^ j * (1 + r i) ^ (b - j) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow]
      field_simp [h1i_ne]
    rw [heval_rel] at hsum0
    rcases mul_eq_zero.mp hsum0 with h | h
    · exact absurd h (pow_ne_zero b h1i_ne)
    · exact h
  exact isRealRooted_of_distinct_real_roots (jacobiHypergeom a b) a hp_ne hdeg t ht_mono.injective ht_roots

/-! ### 3. `(4c)` Explicit 6D Magic-vs-Real-Rooted Separation on `C_6^(3)` -/

/-- Fast computable draconian predicate for `C_6^(3)`. -/
def isFastC63 (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
  decide (a0 ≤ 3 ∧ a1 ≤ 3 ∧ a2 ≤ 3 ∧ a3 ≤ 3 ∧ a4 ≤ 3 ∧ a5 ≤ 3 ∧
    a0 + a1 + a2 + a3 + a4 + a5 ≤ 6 ∧
    a0 + a1 ≤ 4 ∧ a1 + a2 ≤ 4 ∧ a2 + a3 ≤ 4 ∧ a3 + a4 ≤ 4 ∧ a4 + a5 ≤ 4 ∧ a5 + a0 ≤ 4 ∧
    a0 + a1 + a2 ≤ 5 ∧ a1 + a2 + a3 ≤ 5 ∧ a2 + a3 + a4 ≤ 5 ∧
    a3 + a4 + a5 ≤ 5 ∧ a4 + a5 + a0 ≤ 5 ∧ a5 + a0 + a1 ≤ 5)

lemma c63_subset_classify : ∀ S : Finset (Fin 6),
    (S.biUnion (circulantGraph 6 3).neighbors).card = 6 ∨
    S = ∅ ∨
    (∃ i : Fin 6, S = {i} ∧ (S.biUnion (circulantGraph 6 3).neighbors).card = 3) ∨
    (∃ i : Fin 6, S = {i, i + 1} ∧ (S.biUnion (circulantGraph 6 3).neighbors).card = 4) ∨
    (∃ i : Fin 6, S = {i, i + 2} ∧ (S.biUnion (circulantGraph 6 3).neighbors).card = 5) ∨
    (∃ i : Fin 6, S = {i, i + 1, i + 2} ∧ (S.biUnion (circulantGraph 6 3).neighbors).card = 5) := by
  decide

lemma c63_small_cards :
    (∀ i : Fin 6, (({i} : Finset (Fin 6)).biUnion (circulantGraph 6 3).neighbors).card = 3) ∧
    (∀ i : Fin 6, (({i, i + 1} : Finset (Fin 6)).biUnion (circulantGraph 6 3).neighbors).card = 4) ∧
    (∀ i : Fin 6, (({i, i + 1, i + 2} : Finset (Fin 6)).biUnion (circulantGraph 6 3).neighbors).card = 5) := by
  decide

lemma isDraconian_c63_iff (a : Fin 6 → ℕ) :
    IsDraconian (circulantGraph 6 3) a ↔
      isFastC63 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = true := by
  unfold isFastC63
  rw [decide_eq_true_eq]
  constructor
  · intro h
    have h1 : ∀ i : Fin 6, a i ≤ 3 := fun i => by
      have hi := h {i}; rw [Finset.sum_singleton, c63_small_cards.1 i] at hi; exact hi
    have h2 : ∀ i : Fin 6, a i + a (i + 1) ≤ 4 := fun i => by
      have hi := h {i, i + 1}
      have hne : i ≠ i + 1 := by fin_cases i <;> decide
      rw [Finset.sum_pair hne, c63_small_cards.2.1 i] at hi; exact hi
    have h3 : ∀ i : Fin 6, a i + a (i + 1) + a (i + 2) ≤ 5 := fun i => by
      have hi := h {i, i + 1, i + 2}
      have hne1 : i ∉ ({i + 1, i + 2} : Finset (Fin 6)) := by fin_cases i <;> decide
      have hne2 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      rw [Finset.sum_insert hne1, Finset.sum_pair hne2, c63_small_cards.2.2 i] at hi
      omega
    have hall : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 ≤ 6 := by
      have hu := h Finset.univ
      have hcard : (Finset.univ.biUnion (circulantGraph 6 3).neighbors).card ≤ 6 :=
        le_trans (Finset.card_le_univ _) (by simp)
      rw [Fin.sum_univ_six] at hu
      omega
    exact ⟨h1 0, h1 1, h1 2, h1 3, h1 4, h1 5, hall,
      h2 0, h2 1, h2 2, h2 3, h2 4, h2 5,
      h3 0, h3 1, h3 2, h3 3, h3 4, h3 5⟩
  · rintro ⟨ha0, ha1, ha2, ha3, ha4, ha5, hall,
      h01, h12, h23, h34, h45, h50, h012, h123, h234, h345, h450, h501⟩ S
    rcases c63_subset_classify S with h6 | rfl | ⟨i, rfl, hcard⟩ | ⟨i, rfl, hcard⟩ |
        ⟨i, rfl, hcard⟩ | ⟨i, rfl, hcard⟩
    · rw [h6]
      calc ∑ j ∈ S, a j ≤ ∑ j : Fin 6, a j := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 := by rw [Fin.sum_univ_six]
        _ ≤ 6 := hall
    · simp
    · rw [hcard, Finset.sum_singleton]; fin_cases i <;> simp <;> omega
    · rw [hcard]; fin_cases i <;> simp <;> omega
    · rw [hcard]; fin_cases i <;> simp <;> omega
    · rw [hcard]; fin_cases i <;> simp <;> omega

/-- Fast kernel-reducible range summation helper (zero `Multiset` overhead). -/
def sumRange (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k g + g k

lemma sumRange_eq_sum (n : ℕ) (g : ℕ → ℕ) :
    sumRange n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRange, Finset.sum_range_succ, ih]

/-- Pruned 756-point computable evaluator for `∑ a ∈ D(C_6^(3)), ∏_i f (a i)`. -/
def c63SumEval (f : ℕ → ℕ) : ℕ :=
  sumRange 4 fun a0 =>
  sumRange (min 4 (7 - a0)) fun a1 =>
  sumRange (min 4 (7 - a0 - a1)) fun a2 =>
  sumRange (min 4 (7 - a0 - a1 - a2)) fun a3 =>
  sumRange (min 4 (7 - a0 - a1 - a2 - a3)) fun a4 =>
  sumRange (min 4 (7 - a0 - a1 - a2 - a3 - a4)) fun a5 =>
    if isFastC63 a0 a1 a2 a3 a4 a5 then
      f a0 * f a1 * f a2 * f a3 * f a4 * f a5
    else 0

lemma c63_draconian_sum_eq (f : ℕ → ℕ) :
    ∑ a ∈ draconianFinset (circulantGraph 6 3), ∏ i : Fin 6, f (a i) = c63SumEval f := by
  have hfull : ∑ a ∈ draconianFinset (circulantGraph 6 3), ∏ i : Fin 6, f (a i) =
      ∑ a0 ∈ Finset.range 4, ∑ a1 ∈ Finset.range 4, ∑ a2 ∈ Finset.range 4,
      ∑ a3 ∈ Finset.range 4, ∑ a4 ∈ Finset.range 4, ∑ a5 ∈ Finset.range 4,
        if isFastC63 a0 a1 a2 a3 a4 a5 then
          f a0 * f a1 * f a2 * f a3 * f a4 * f a5
        else 0 := by
    let B : Finset (Fin 6 → ℕ) := Fintype.piFinset fun _ : Fin 6 => Finset.range 4
    have hsub : draconianFinset (circulantGraph 6 3) =
        B.filter fun a => isFastC63 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = true := by
      ext a
      simp only [draconianFinset, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        isDraconian_c63_iff]
      constructor
      · rintro ⟨_, hfast⟩
        have h' := hfast
        unfold isFastC63 at h'; rw [decide_eq_true_eq] at h'
        rcases h' with ⟨h0, h1, h2, h3, h4, h5, _⟩
        refine ⟨fun i => ?_, hfast⟩
        fin_cases i <;> exact Nat.lt_succ_of_le (by assumption)
      · rintro ⟨h4, hfast⟩
        exact ⟨fun i => by have := h4 i; omega, hfast⟩
    rw [hsub, Finset.sum_filter]
    let e : (Fin 6 → ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
      fun a => (a 0, a 1, a 2, a 3, a 4, a 5)
    let eInv : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → (Fin 6 → ℕ) :=
      fun ⟨a0, a1, a2, a3, a4, a5⟩ i =>
        match i.val with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5
    let P : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4 ×ˢ
        Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4
    have hbij : ∑ a ∈ B,
        (if isFastC63 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = true then ∏ i : Fin 6, f (a i) else 0) =
        ∑ p ∈ P,
          if isFastC63 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true then
            f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2.1 * f p.2.2.2.2.1 * f p.2.2.2.2.2
          else 0 := by
      refine Finset.sum_bij' (fun a _ => e a) (fun p _ => eInv p) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [B, Fintype.mem_piFinset, Finset.mem_range] at ha
        simp only [P, e, Finset.mem_product, Finset.mem_range]
        exact ⟨ha 0, ha 1, ha 2, ha 3, ha 4, ha 5⟩
      · intro ⟨a0, a1, a2, a3, a4, a5⟩ hp
        simp only [P, Finset.mem_product, Finset.mem_range] at hp
        simp only [B, Fintype.mem_piFinset, Finset.mem_range, eInv]
        intro i; fin_cases i <;> tauto
      · intro a _
        ext i; fin_cases i <;> rfl
      · intro ⟨a0, a1, a2, a3, a4, a5⟩ _
        rfl
      · intro a _
        simp only [e, Fin.prod_univ_six]
    rw [hbij]
    simp only [P, Finset.sum_product]
  rw [hfull]
  unfold c63SumEval
  simp only [sumRange_eq_sum]
  have htrim : ∀ (a0 a1 a2 a3 a4 a5 : ℕ),
      ¬(a0 + a1 + a2 + a3 + a4 + a5 ≤ 6) →
      isFastC63 a0 a1 a2 a3 a4 a5 = false := by
    intro a0 a1 a2 a3 a4 a5 h
    unfold isFastC63
    rw [decide_eq_false_iff_not]
    rintro ⟨_, _, _, _, _, _, h6, _⟩
    exact h h6
  refine Finset.sum_congr rfl fun a0 _ => ?_
  refine (Finset.sum_subset (Finset.range_mono (Nat.min_le_left 4 (7 - a0))) fun a1 ha1 hnot1 => ?_).symm.trans ?_
  · rw [Finset.mem_range] at ha1 hnot1
    refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun a3 _ =>
      Finset.sum_eq_zero fun a4 _ => Finset.sum_eq_zero fun a5 _ => by
        rw [htrim a0 a1 a2 a3 a4 a5 (by omega)]; rfl
  refine Finset.sum_congr rfl fun a1 _ => ?_
  refine (Finset.sum_subset (Finset.range_mono (Nat.min_le_left 4 (7 - a0 - a1))) fun a2 ha2 hnot2 => ?_).symm.trans ?_
  · rw [Finset.mem_range] at ha2 hnot2
    refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun a4 _ =>
      Finset.sum_eq_zero fun a5 _ => by
        rw [htrim a0 a1 a2 a3 a4 a5 (by omega)]; rfl
  refine Finset.sum_congr rfl fun a2 _ => ?_
  refine (Finset.sum_subset (Finset.range_mono (Nat.min_le_left 4 (7 - a0 - a1 - a2))) fun a3 ha3 hnot3 => ?_).symm.trans ?_
  · rw [Finset.mem_range] at ha3 hnot3
    refine Finset.sum_eq_zero fun a4 _ => Finset.sum_eq_zero fun a5 _ => by
      rw [htrim a0 a1 a2 a3 a4 a5 (by omega)]; rfl
  refine Finset.sum_congr rfl fun a3 _ => ?_
  refine (Finset.sum_subset (Finset.range_mono (Nat.min_le_left 4 (7 - a0 - a1 - a2 - a3))) fun a4 ha4 hnot4 => ?_).symm.trans ?_
  · rw [Finset.mem_range] at ha4 hnot4
    refine Finset.sum_eq_zero fun a5 _ => by
      rw [htrim a0 a1 a2 a3 a4 a5 (by omega)]; rfl
  refine Finset.sum_congr rfl fun a4 _ => ?_
  refine (Finset.sum_subset (Finset.range_mono (Nat.min_le_left 4 (7 - a0 - a1 - a2 - a3 - a4))) fun a5 ha5 hnot5 => ?_).symm
  rw [Finset.mem_range] at ha5 hnot5
  rw [htrim a0 a1 a2 a3 a4 a5 (by omega)]; rfl

def risingVal (t x : ℕ) : ℕ :=
  match x with
  | 0 => 1
  | 1 => t
  | 2 => t * (t + 1) / 2
  | _ => t * (t + 1) * (t + 2) / 6

lemma risingChoosePoly_one_eval_eq (t x : ℕ) (hx : x ≤ 3) :
    (risingChoosePoly 1 x).eval (t : ℚ) = (risingVal t x : ℚ) := by
  rw [risingChoosePoly_eval_nat 1 x t, mul_one]
  interval_cases x
  · simp [risingVal]
  · simp [risingVal]
  · simp only [risingVal, show t + 2 - 1 = t + 1 by omega]
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  · simp only [risingVal, show t + 3 - 1 = t + 2 by omega]
    have hch : Nat.choose (t + 2) 3 = t * (t + 1) * (t + 2) / 6 := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (t + 2) 3
      have h6 : Nat.factorial 3 = 6 := by decide
      have hd : (t + 2).descFactorial 3 = t * (t + 1) * (t + 2) := by
        simp [Nat.descFactorial_succ]; ring
      rw [h6, hd] at hdesc
      omega
    rw [hch]

lemma c63_ehr_vals_kernel :
    c63SumEval (risingVal 0) = 1 ∧
    c63SumEval (risingVal 1) = 666 ∧
    c63SumEval (risingVal 2) = 14208 ∧
    c63SumEval (risingVal 3) = 106156 ∧
    c63SumEval (risingVal 4) = 476505 ∧
    c63SumEval (risingVal 5) = 1580706 ∧
    c63SumEval (risingVal 6) = 4290496 := by
  decide

lemma c63_pgEhrhartPoly_eval_nat (t : ℕ) :
    (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (t : ℚ) =
      (c63SumEval (risingVal t) : ℚ) := by
  unfold pgEhrhartPoly
  change (Polynomial.evalRingHom (t : ℚ)) _ = _
  rw [map_sum, ← c63_draconian_sum_eq (risingVal t)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_prod]
  have hfast : isFastC63 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = true :=
    (isDraconian_c63_iff a).mp (Finset.mem_filter.mp ha).2
  unfold isFastC63 at hfast
  rw [decide_eq_true_eq] at hfast
  rcases hfast with ⟨h0, h1, h2, h3, h4, h5, _⟩
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi3 : a i ≤ 3 := by fin_cases i <;> assumption
  exact risingChoosePoly_one_eval_eq t (a i) hi3

/-- Exact `h*`-polynomial of `P_{C_6^(3)}`: `1 + 659t + 9567t^2 + 20651t^3 + 8506t^4 + 456t^5`. -/
theorem c63_hStarPoly_eq :
    hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)) =
      1 + C 659 * X + C 9567 * X ^ 2 + C 20651 * X ^ 3 + C 8506 * X ^ 4 + C 456 * X ^ 5 := by
  have hv := c63_ehr_vals_kernel
  have he0 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (0 : ℚ) = 1 := by
    simpa [hv.1] using c63_pgEhrhartPoly_eval_nat 0
  have he1 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (1 : ℚ) = 666 := by
    simpa [hv.2.1] using c63_pgEhrhartPoly_eval_nat 1
  have he2 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (2 : ℚ) = 14208 := by
    simpa [hv.2.2.1] using c63_pgEhrhartPoly_eval_nat 2
  have he3 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (3 : ℚ) = 106156 := by
    simpa [hv.2.2.2.1] using c63_pgEhrhartPoly_eval_nat 3
  have he4 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (4 : ℚ) = 476505 := by
    simpa [hv.2.2.2.2.1] using c63_pgEhrhartPoly_eval_nat 4
  have he5 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (5 : ℚ) = 1580706 := by
    simpa [hv.2.2.2.2.2.1] using c63_pgEhrhartPoly_eval_nat 5
  have he6 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (6 : ℚ) = 4290496 := by
    simpa [hv.2.2.2.2.2.2] using c63_pgEhrhartPoly_eval_nat 6
  unfold hStarPoly
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, he0, he1, he2, he3, he4, he5, he6]
  norm_num [Nat.choose]

/-- **(4c):** `C_6^(3)` has `1 ∈ P_G`, fails magic positivity (`c_5 = -1`), yet has
a real-rooted `h*`-polynomial (certified by 5 strict rational sign changes + IVT). -/
theorem c63_separation_4c :
    MinkowskiPolytopeContainsOne (circulantGraph 6 3) ∧
    ¬ IsMagicPositive 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)) ∧
    IsRealRooted (hStarPoly 6 (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1))) := by
  refine ⟨circulantGraph_containsOne 6 3 (by omega),
    (circulantGraph_odd_disproof (k := 3) (by omega) ⟨1, rfl⟩).2 6 (by omega), ?_⟩
  rw [c63_hStarPoly_eq]
  let h : Polynomial ℚ :=
    1 + C 659 * X + C 9567 * X ^ 2 + C 20651 * X ^ 3 + C 8506 * X ^ 4 + C 456 * X ^ 5
  let hR : Polynomial ℝ := h.map (algebraMap ℚ ℝ)
  have hh_ne : h ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp [h] at this
  have hh_deg : h.natDegree ≤ 5 := by
    dsimp [h]
    compute_degree!
  have hhR_eval : ∀ x : ℝ, hR.eval x =
      1 + 659 * x + 9567 * x ^ 2 + 20651 * x ^ 3 + 8506 * x ^ 4 + 456 * x ^ 5 := fun x => by
    dsimp [hR, h]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hcont : Continuous fun x : ℝ => hR.eval x := hR.continuous
  have hroot_inc : ∀ a b : ℝ, a < b → hR.eval a < 0 → 0 < hR.eval b →
      ∃ c : ℝ, a < c ∧ c < b ∧ hR.eval c = 0 := fun a b hab ha hb => by
    have hmem : (0 : ℝ) ∈ Set.Ioo (hR.eval a) (hR.eval b) := ⟨ha, hb⟩
    have hsub := intermediate_value_Ioo (le_of_lt hab) hcont.continuousOn hmem
    rcases hsub with ⟨c, ⟨hca, hcb⟩, hc0⟩
    exact ⟨c, hca, hcb, hc0⟩
  have hroot_dec : ∀ a b : ℝ, a < b → 0 < hR.eval a → hR.eval b < 0 →
      ∃ c : ℝ, a < c ∧ c < b ∧ hR.eval c = 0 := fun a b hab ha hb => by
    have hmem : (0 : ℝ) ∈ Set.Ioo (hR.eval b) (hR.eval a) := ⟨hb, ha⟩
    have hsub := intermediate_value_Ioo' (le_of_lt hab) hcont.continuousOn hmem
    rcases hsub with ⟨c, ⟨hca, hcb⟩, hc0⟩
    exact ⟨c, hca, hcb, hc0⟩
  obtain ⟨r0, hr0a, hr0b, hr0⟩ := hroot_inc (-20) (-3) (by norm_num)
    (by rw [hhR_eval]; norm_num) (by rw [hhR_eval]; norm_num)
  obtain ⟨r1, hr1a, hr1b, hr1⟩ := hroot_dec (-3) (-1) (by norm_num)
    (by rw [hhR_eval]; norm_num) (by rw [hhR_eval]; norm_num)
  obtain ⟨r2, hr2a, hr2b, hr2⟩ := hroot_inc (-1) (-(1 / 5)) (by norm_num)
    (by rw [hhR_eval]; norm_num) (by rw [hhR_eval]; norm_num)
  obtain ⟨r3, hr3a, hr3b, hr3⟩ := hroot_dec (-(1 / 5)) (-(1 / 20)) (by norm_num)
    (by rw [hhR_eval]; norm_num) (by rw [hhR_eval]; norm_num)
  obtain ⟨r4, hr4a, hr4b, hr4⟩ := hroot_inc (-(1 / 20)) 0 (by norm_num)
    (by rw [hhR_eval]; norm_num) (by rw [hhR_eval]; norm_num)
  let t : Fin 5 → ℝ := ![r0, r1, r2, r3, r4]
  have ht_mono : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> linarith
  have ht_roots : ∀ i : Fin 5, hR.eval (t i) = 0 := by
    intro i; fin_cases i <;> simp [t, hr0, hr1, hr2, hr3, hr4]
  exact isRealRooted_of_distinct_real_roots h 5 hh_ne hh_deg t ht_mono.injective ht_roots

/-! ### 4. Concrete Kernel Non-Vacuity Witnesses (`NV1`–`NV5`) -/

/-- Complete machine-verified proof of `NonVacuitySpec` (`NV1`–`NV5`). -/
theorem nonVacuity_proved : NonVacuitySpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- NV1: C_6^(3) lattice points and |P_{C_6^(3)} ∩ ℤ^6| = 666
    refine ⟨circulantGraph_containsOne 6 3 (by omega), ?_, ?_⟩
    · change (fun _ : Fin 6 => ((1 : ℤ) : ℝ)) ∈ minkowskiPolytope (circulantGraph 6 3) (fun _ => 1)
      simp only [Int.cast_one]
      exact circulantGraph_containsOne 6 3 (by omega)
    · have h1 := (postnikov_ehrhart (circulantGraph 6 3) (fun _ => 1) 1).2
      have he1 : (pgEhrhartPoly (circulantGraph 6 3) (fun _ => 1)).eval (1 : ℚ) = 666 := by
        simpa [c63_ehr_vals_kernel.2.1] using c63_pgEhrhartPoly_eval_nat 1
      rw [Nat.cast_one, he1] at h1
      exact_mod_cast h1
  · -- NV2: Minimal 15-edge acyclic counterexample path3_6
    exact ⟨acyclicBand3Graph_containsOne 6, by decide⟩
  · -- NV3: Positive magic witness (n = 3) and Remark 6.2 simplex counterexample
    refine ⟨mainTheorem2_proved.1 3 3 (acyclicBand3Graph 3) (fun _ => 1) (by omega) (by omega)
      (acyclicBand3Graph_containsOne 3) (fun _ => le_rfl), ?_, ?_⟩
    · intro h1
      obtain ⟨f, hf_inj, _⟩ := (minkowskiPolytopeContainsOne_iff_exists_matching (singleFullGraph 3)).mp h1
      have hle := Fintype.card_le_of_injective f hf_inj
      simp at hle
    · rw [(magicPoly_coeff_zero_and_one (singleFullGraph 3) (fun _ => 1)).2]
      simp [singleFullGraph, harmonicRat, Finset.sum_range_succ]
      norm_num
  · -- NV4: Concrete rank-2 polymatroid witness M(3, 561, 600)
    have hcs := threeClassMap_classSize 3 561 600
    refine ⟨threeClassMap_surjective 3 561 600 (by omega) (by omega) (by omega),
      hcs.1, hcs.2.1, hcs.2.2, rank2Polymatroid_valid _, ?_⟩
    refine ⟨fun _ => le_rfl, fun S => ?_⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Nat.cast_nonneg _
  · -- NV5: Concrete real-rootedness witnesses (J_{2,3} and h*(P_{C_6^(3)}) with h*_1 = 659)
    refine ⟨jacobiHypergeom_isRealRooted 2 3 (by omega) (by omega), c63_separation_4c.2.2, ?_⟩
    rw [c63_hStarPoly_eq]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_one]

end

end PreorderFilter

module

public import Mathlib.Tactic
public import PreorderFilter.LaguerreDisproof

/-!
# Preorder-Filter Polytopes — Module 8: Effective Infinite Family Disproof of Conjecture 6.3

Completes `MainTheorem3Spec` by proving `(3f)`: for every integer $a \ge 10^{15}$, the
full-dimensional 0/1 matroid independence polytope $I(M(3, a, a + 29)) \subset \mathbb{R}^{2a+32}$
has a non-real-rooted $h^*$-polynomial (upgrading Houshan Fu's non-effective Bessel asymptotics
on base polytopes $B(M(4, a, a + 29))$ into a 0-axiom, completely effective rational certificate
on independence polytopes with threshold $c = 4 \to 3$):
1. Elementary Bernoulli product inequality `1 - ∑ x_i ≤ ∏ (1 - x_i) ≤ 1` for `x_i ∈ [0, 1]`.
2. Exact 3-term cancellation `limitCoeff29 k = 27! * (3k^2 + 85k + 812) / (k! * (k + 29)!)`.
3. Uniform `O(1 / 10^15)` error bounds on `S₁` and `S₂` for all `a ≥ 10^15` and `k ≤ 38`.
4. Single-pass `Int` fixed-point reflection (`decide`, 0 `native_decide`, `K = 38`, `z₀ = 290`,
   `B = 10^18`) → `infinite_disproof_3f` and `mainTheorem3_proved : MainTheorem3Spec`.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Bernoulli Product Bounds & Exact `δ = 29` Limit Coefficient -/

lemma prod_one_sub_bounds {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) ∧ ∏ i ∈ S, (1 - x i) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa : 0 ≤ x a ∧ x a ≤ 1 := hx a (Finset.mem_insert_self a s)
    have hih := ih hxs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hxs i hi).2
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => (hxs i hi).1
    constructor
    · have h1 : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
        mul_le_mul_of_nonneg_left hih.1 (sub_nonneg.mpr hxa.2)
      have h2 : 0 ≤ x a * ∑ i ∈ s, x i := mul_nonneg hxa.1 hsum_nonneg
      linarith
    · calc
        (1 - x a) * ∏ i ∈ s, (1 - x i) ≤ 1 * 1 :=
          mul_le_mul (by linarith) hih.2 hprod_nonneg (by norm_num)
        _ = 1 := one_mul 1

lemma descFactorial_div_pow_eq_prod (n m : ℕ) (d : ℚ) (hd : d ≠ 0) :
    (Nat.descFactorial n m : ℚ) / d ^ m =
      ∏ j ∈ Finset.range m, (((n : ℚ) - (j : ℚ)) / d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, pow_succ, ← ih]
    by_cases hmn : m ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hmn]; field_simp [hd]
    · push Not at hmn
      have h0 : Nat.descFactorial n m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmn
      have h0' : n - m = 0 := by omega
      rw [h0, h0']; simp

lemma sum_range_id_eq_rat (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℚ) = ((m * (m - 1) / 2 : ℕ) : ℚ) := by
  have hnat : ∑ j ∈ Finset.range m, j = m * (m - 1) / 2 := Finset.sum_range_id m
  rw [← Nat.cast_sum]; exact_mod_cast hnat

lemma sum_range_add_two_eq_rat (u : ℕ) :
    ∑ j ∈ Finset.range u, ((j + 2 : ℕ) : ℚ) = ((u * (u + 3) / 2 : ℕ) : ℚ) := by
  have hnat : 2 * (∑ j ∈ Finset.range u, (j + 2)) = u * (u + 3) := by
    induction u with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ]; linarith
  have hdiv : ∑ j ∈ Finset.range u, (j + 2) = u * (u + 3) / 2 := by omega
  rw [← Nat.cast_sum]; exact_mod_cast hdiv

/-- Exact leading asymptotic coefficient for `δ = 29, M = 27`. -/
def limitCoeff29 (k : ℕ) : ℚ :=
  ((Nat.factorial 27 * (3 * k * k + 85 * k + 812) : ℕ) : ℚ) /
    ((Nat.factorial k * Nat.factorial (k + 29) : ℕ) : ℚ)

/-- Exact 3-term cancellation proving `∑_{s=0}^k 27!/(s!(27+2k-s)!) - ∑_{u=0}^{k-3} ... = limitCoeff29 k`. -/
lemma sum_limit_s1_sub_s2 (k : ℕ) :
    (∑ s ∈ Finset.range (k + 1),
      (Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) : ℕ) : ℚ)) -
    (if 3 ≤ k then
      ∑ u ∈ Finset.range (k - 2),
        (Nat.factorial 27 : ℚ) / ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) : ℕ) : ℚ)
     else 0) =
    limitCoeff29 k := by
  let g : ℕ → ℚ := fun s =>
    (Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) : ℕ) : ℚ)
  change (∑ s ∈ Finset.range (k + 1), g s) - (if 3 ≤ k then ∑ u ∈ Finset.range (k - 2), g u else 0) =
    limitCoeff29 k
  rcases k with _ | _ | _ | k'
  · unfold limitCoeff29 g
    have h29 : (Nat.factorial 29 : ℚ) = 29 * 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 29 = 29 * 28 * Nat.factorial 27 := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    simp only [Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      show ¬(3 ≤ 0) by omega, ite_false, sub_zero, Nat.factorial_zero, Nat.one_mul,
      Nat.zero_add, h29]
    have h27 : (Nat.factorial 27 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 27)
    field_simp [h27]; ring
  · unfold limitCoeff29 g
    have h30 : (Nat.factorial 30 : ℚ) = 30 * 29 * 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 30 = 30 * 29 * 28 * Nat.factorial 27 := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    have h29 : (Nat.factorial 29 : ℚ) = 29 * 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 29 = 29 * 28 * Nat.factorial 27 := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    have h28 : (Nat.factorial 28 : ℚ) = 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 28 = 28 * Nat.factorial 27 := by rw [Nat.factorial_succ]
      exact_mod_cast this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show ¬(3 ≤ 1) by omega,
      ite_false, sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.one_mul]
    push_cast [h30, h29, h28]
    have h27 : (Nat.factorial 27 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 27)
    field_simp [h27]; ring
  · unfold limitCoeff29 g
    have h31 : (Nat.factorial 31 : ℚ) = 31 * 30 * 29 * 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 31 = 31 * 30 * 29 * 28 * Nat.factorial 27 := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    have h30 : (Nat.factorial 30 : ℚ) = 30 * 29 * 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 30 = 30 * 29 * 28 * Nat.factorial 27 := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    have h29 : (Nat.factorial 29 : ℚ) = 29 * 28 * (Nat.factorial 27 : ℚ) := by
      have : Nat.factorial 29 = 29 * 28 * Nat.factorial 27 := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show ¬(3 ≤ 2) by omega,
      ite_false, sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.one_mul]
    push_cast [h31, h30, h29]
    have h27 : (Nat.factorial 27 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 27)
    field_simp [h27]; ring
  · set k := k' + 3
    have hk3 : 3 ≤ k := by omega
    simp only [hk3, ite_true]
    have hsplit : ∑ s ∈ Finset.range (k + 1), g s =
        (∑ u ∈ Finset.range (k - 2), g u) + g (k - 2) + g (k - 1) + g k := by
      have h1 : k + 1 = (k - 2) + 3 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have ha1 : k - 2 + 1 = k - 1 := by omega
      have ha2 : k - 2 + 2 = k := by omega
      rw [ha1, ha2]
    rw [hsplit]
    have h3 : (∑ u ∈ Finset.range (k - 2), g u) + g (k - 2) + g (k - 1) + g k -
        ∑ u ∈ Finset.range (k - 2), g u = g (k - 2) + g (k - 1) + g k := by ring
    rw [h3]
    unfold g limitCoeff29
    have hf_k1 : (Nat.factorial k : ℚ) = (k : ℚ) * (Nat.factorial (k - 1) : ℚ) := by
      have : Nat.factorial k = k * Nat.factorial (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Nat.factorial_succ, show k - 1 + 1 = k by omega]
      exact_mod_cast this
    have hf_k2 : (Nat.factorial k : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * (Nat.factorial (k - 2) : ℚ) := by
      have h1 : Nat.factorial k = k * (k - 1) * Nat.factorial (k - 2) := by
        conv_lhs => rw [show k = (k - 2) + 2 by omega]
        rw [Nat.factorial_succ, Nat.factorial_succ]
        have ha : k - 2 + 2 = k := by omega
        have hb : k - 2 + 1 = k - 1 := by omega
        rw [ha, hb]; ring
      have hc : (Nat.factorial k : ℚ) = (k : ℚ) * ((k - 1 : ℕ) : ℚ) * (Nat.factorial (k - 2) : ℚ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc
      exact hc
    have harg0 : 27 + 2 * k - (k - 2) = k + 29 := by omega
    have harg1 : 27 + 2 * k - (k - 1) = k + 28 := by omega
    have harg2 : 27 + 2 * k - k = k + 27 := by omega
    rw [harg0, harg1, harg2]
    have hf_29_1 : (Nat.factorial (k + 29) : ℚ) = ((k : ℚ) + 29) * (Nat.factorial (k + 28) : ℚ) := by
      have : Nat.factorial (k + 29) = (k + 29) * Nat.factorial (k + 28) := by
        rw [show k + 29 = (k + 28) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast this
    have hf_29_2 : (Nat.factorial (k + 29) : ℚ) =
        ((k : ℚ) + 29) * ((k : ℚ) + 28) * (Nat.factorial (k + 27) : ℚ) := by
      have : Nat.factorial (k + 29) = (k + 29) * (k + 28) * Nat.factorial (k + 27) := by
        rw [show k + 29 = (k + 27) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    have hne1 : (Nat.factorial (k - 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (Nat.factorial (k - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (Nat.factorial (k + 27) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : (Nat.factorial (k + 28) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne6 : (Nat.factorial (k + 29) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    rw [div_add_div _ _ (mul_ne_zero hne1 hne6) (mul_ne_zero hne2 hne5),
      div_add_div _ _ (mul_ne_zero (mul_ne_zero hne1 hne6) (mul_ne_zero hne2 hne5)) (mul_ne_zero hne3 hne4),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne6) (mul_ne_zero hne2 hne5)) (mul_ne_zero hne3 hne4))
        (mul_ne_zero hne3 hne6)]
    rw [hf_k2]
    have hfk1' : (Nat.factorial (k - 1) : ℚ) = ((k : ℚ) - 1) * (Nat.factorial (k - 2) : ℚ) := by
      have : Nat.factorial (k - 1) = (k - 1) * Nat.factorial (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
        rw [Nat.factorial_succ, show k - 2 + 1 = k - 1 by omega]
      have hc : (Nat.factorial (k - 1) : ℚ) = ((k - 1 : ℕ) : ℚ) * (Nat.factorial (k - 2) : ℚ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc
      exact hc
    have hf28' : (Nat.factorial (k + 28) : ℚ) = ((k : ℚ) + 28) * (Nat.factorial (k + 27) : ℚ) := by
      have : Nat.factorial (k + 28) = (k + 28) * Nat.factorial (k + 27) := by
        rw [show k + 28 = (k + 27) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast this
    rw [hfk1', hf_29_2, hf28']
    ring

/-! ### 2. Uniform `O(1 / 10^15)` Product Error Bounds for `δ = 29, a ≥ 10^15, k ≤ 38` -/

/-- Per-term `S₁` error weight `s(s-1)/2 + (2k-s)(2k-s-1)/2`. -/
def errW1 (k s : ℕ) : ℕ :=
  s * (s - 1) / 2 + (2 * k - s) * (2 * k - s - 1) / 2

/-- Per-term `S₂` error weight `max(58, u(u+3)/2 + (2k-u-2)(2k-u-3)/2)`. -/
def errW2 (k u : ℕ) : ℕ :=
  max 58 (u * (u + 3) / 2 + (2 * k - u - 2) * (2 * k - u - 3) / 2)

/-- Uniform `O(1 / 10^15)` error bound on the `S₁` part for all `a ≥ 10^15, k ≤ 38`. -/
lemma s1Term_div_sub_limit_le (a k : ℕ) (ha : 10 ^ 15 ≤ a) (hk : k ≤ 38) :
    |(s1Term a 29 k : ℚ) / ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) -
      ∑ s ∈ Finset.range (k + 1),
        (Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) : ℕ) : ℚ)| ≤
    ∑ s ∈ Finset.range (k + 1),
      ((errW1 k s * Nat.factorial 27 : ℕ) : ℚ) /
        ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) * 10 ^ 15 : ℕ) : ℚ) := by
  set d := a + 3
  set denom := Nat.choose (a + 30) 27
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℚ) ≠ 0 := ne_of_gt hd_pos
  have hdenom_pos : (0 : ℚ) < (denom : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : 27 ≤ a + 30))
  have hdenom_ne : (denom : ℚ) ≠ 0 := ne_of_gt hdenom_pos
  have hinv_le : (1 : ℚ) / (d : ℚ) ≤ 1 / ((10 ^ 15 : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 10 ^ 15 ≤ d))
  unfold s1Term
  rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s hs => ?_)
  rw [Finset.mem_range] at hs
  set m := 2 * k - s
  have h27m : 29 - 2 + 2 * k - s = 27 + m := by omega
  rw [h27m]
  have hfac_eq :
      ((Nat.choose d s * Nat.choose (a + 29 + 1) (27 + m) : ℕ) : ℚ) / ((denom : ℚ) * (d : ℚ) ^ (2 * k)) =
      ((Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + m) : ℕ) : ℚ)) *
        ((∏ j ∈ Finset.range s, (1 - (j : ℚ) / (d : ℚ))) *
         (∏ j ∈ Finset.range m, (1 - (j : ℚ) / (d : ℚ)))) := by
    rw [Nat.cast_mul]
    have h1 : (Nat.choose d s : ℚ) * (Nat.factorial s : ℚ) = (Nat.descFactorial d s : ℚ) := by
      have hnat : Nat.choose d s * Nat.factorial s = Nat.descFactorial d s := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose d s).symm
      exact_mod_cast hnat
    have h2 : (Nat.choose (a + 30) (27 + m) : ℚ) * (Nat.factorial (27 + m) : ℚ) =
        (Nat.descFactorial (a + 30) 27 : ℚ) * (Nat.descFactorial d m : ℚ) := by
      have ha' := Nat.descFactorial_eq_factorial_mul_choose (a + 30) (27 + m)
      have hb := descFactorial_add_eq (a + 30) 27 m
      have hc : a + 30 - 27 = d := by omega
      rw [hc] at hb
      have hnat : Nat.choose (a + 30) (27 + m) * Nat.factorial (27 + m) =
          Nat.descFactorial (a + 30) 27 * Nat.descFactorial d m := by
        rw [mul_comm, ← ha', hb]
      exact_mod_cast hnat
    have h3 : (denom : ℚ) * (Nat.factorial 27 : ℚ) = (Nat.descFactorial (a + 30) 27 : ℚ) := by
      have hnat : denom * Nat.factorial 27 = Nat.descFactorial (a + 30) 27 := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (a + 30) 27).symm
      exact_mod_cast hnat
    have hp1 := descFactorial_div_pow_eq_prod d s (d : ℚ) hd_ne
    have hp2 := descFactorial_div_pow_eq_prod d m (d : ℚ) hd_ne
    have hsimp_p : ∀ r, ∏ j ∈ Finset.range r, (((d : ℚ) - (j : ℚ)) / (d : ℚ)) =
        ∏ j ∈ Finset.range r, (1 - (j : ℚ) / (d : ℚ)) := fun r =>
      Finset.prod_congr rfl fun j _ => by rw [sub_div, div_self hd_ne]
    rw [hsimp_p s] at hp1; rw [hsimp_p m] at hp2
    rw [← hp1, ← hp2]
    have hfs : (Nat.factorial s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf27 : (Nat.factorial 27 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm : (Nat.factorial (27 + m) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (d : ℚ) ^ (2 * k) = (d : ℚ) ^ s * (d : ℚ) ^ m := by
      rw [show 2 * k = s + m by omega, pow_add]
    have hch1 : (Nat.choose d s : ℚ) = (Nat.descFactorial d s : ℚ) / (Nat.factorial s : ℚ) :=
      eq_div_of_mul_eq hfs h1
    have hch2 : (Nat.choose (a + 30) (27 + m) : ℚ) =
        (Nat.descFactorial (a + 30) 27 : ℚ) * (Nat.descFactorial d m : ℚ) / (Nat.factorial (27 + m) : ℚ) :=
      eq_div_of_mul_eq hfm h2
    have hden_eq : (denom : ℚ) = (Nat.descFactorial (a + 30) 27 : ℚ) / (Nat.factorial 27 : ℚ) :=
      eq_div_of_mul_eq hf27 h3
    have hdesc_ne : (Nat.descFactorial (a + 30) 27 : ℚ) ≠ 0 := by
      rw [← h3]; exact mul_ne_zero hdenom_ne hf27
    have ha30 : a + 29 + 1 = a + 30 := by omega
    rw [ha30, hch1, hch2, hden_eq, hpow, Nat.cast_mul]
    field_simp [hfs, hf27, hfm, hdesc_ne, hd_ne]
  rw [hfac_eq]
  set base : ℚ := (Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + m) : ℕ) : ℚ)
  set P1 : ℚ := ∏ j ∈ Finset.range s, (1 - (j : ℚ) / (d : ℚ))
  set P2 : ℚ := ∏ j ∈ Finset.range m, (1 - (j : ℚ) / (d : ℚ))
  have hb1 := prod_one_sub_bounds (Finset.range s) (fun j => (j : ℚ) / (d : ℚ)) (fun j hj => by
    rw [Finset.mem_range] at hj
    exact ⟨by positivity, (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j ≤ d))⟩)
  have hb2 := prod_one_sub_bounds (Finset.range m) (fun j => (j : ℚ) / (d : ℚ)) (fun j hj => by
    rw [Finset.mem_range] at hj
    exact ⟨by positivity, (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j ≤ d))⟩)
  have hP1_nn : 0 ≤ P1 := Finset.prod_nonneg fun j hj => by
    rw [Finset.mem_range] at hj
    exact sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j ≤ d)))
  have hP2_nn : 0 ≤ P2 := Finset.prod_nonneg fun j hj => by
    rw [Finset.mem_range] at hj
    exact sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j ≤ d)))
  have hP_le1 : P1 * P2 ≤ 1 := by
    calc P1 * P2 ≤ 1 * 1 := mul_le_mul hb1.2 hb2.2 hP2_nn (by norm_num)
      _ = 1 := one_mul 1
  have hP_ge : 1 - (errW1 k s : ℚ) / (d : ℚ) ≤ P1 * P2 := by
    have h1 : 1 - (∑ j ∈ Finset.range s, (j : ℚ) / (d : ℚ)) - (∑ j ∈ Finset.range m, (j : ℚ) / (d : ℚ)) ≤
        P1 * P2 := by
      have hsum1_nn : 0 ≤ ∑ j ∈ Finset.range s, (j : ℚ) / (d : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
      have hsum2_nn : 0 ≤ ∑ j ∈ Finset.range m, (j : ℚ) / (d : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
      have hmul := mul_le_mul hb1.1 hb2.1 (by
        rw [← Finset.sum_div, sum_range_id_eq_rat]
        have : ((m * (m - 1) / 2 : ℕ) : ℚ) ≤ (d : ℚ) := by
          have hm : m ≤ 76 := by omega
          have hmul76 : m * (m - 1) ≤ 76 * 76 := Nat.mul_le_mul hm (by omega)
          have hnat : m * (m - 1) / 2 ≤ d := le_trans (Nat.div_le_self _ 2) (by omega)
          exact_mod_cast hnat
        exact sub_nonneg.mpr ((div_le_one hd_pos).mpr this)) hP1_nn
      have hprod_nn : 0 ≤ (∑ j ∈ Finset.range s, (j : ℚ) / (d : ℚ)) *
          (∑ j ∈ Finset.range m, (j : ℚ) / (d : ℚ)) := mul_nonneg hsum1_nn hsum2_nn
      linarith
    have heq_w : (∑ j ∈ Finset.range s, (j : ℚ) / (d : ℚ)) + (∑ j ∈ Finset.range m, (j : ℚ) / (d : ℚ)) =
        (errW1 k s : ℚ) / (d : ℚ) := by
      rw [← Finset.sum_div, ← Finset.sum_div, sum_range_id_eq_rat, sum_range_id_eq_rat, ← add_div]
      unfold errW1; rw [← Nat.cast_add]
    linarith
  have hbase_nn : 0 ≤ base := by
    unfold base; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdiff_eq : base * (P1 * P2) - base = -(base * (1 - P1 * P2)) := by ring
  rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg hbase_nn (sub_nonneg.mpr hP_le1))]
  calc
    base * (1 - P1 * P2) ≤ base * ((errW1 k s : ℚ) / (d : ℚ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hbase_nn
    _ ≤ base * ((errW1 k s : ℚ) / ((10 ^ 15 : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast (by omega : 10 ^ 15 ≤ d)))
        hbase_nn
    _ = ((errW1 k s * Nat.factorial 27 : ℕ) : ℚ) /
          ((Nat.factorial s * Nat.factorial (27 + m) * 10 ^ 15 : ℕ) : ℚ) := by
      unfold base
      rw [div_mul_div_comm, mul_comm (Nat.factorial 27 : ℚ), ← Nat.cast_mul, ← Nat.cast_mul]

/-- Uniform `O(1 / 10^15)` error bound on the `S₂` part for all `a ≥ 10^15, k ≤ 38`. -/
lemma s2Term_div_sub_limit_le (a k : ℕ) (ha : 10 ^ 15 ≤ a) (hk : k ≤ 38) :
    |(s2Term a 29 k : ℚ) / ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) -
      (if 3 ≤ k then
        ∑ u ∈ Finset.range (k - 2),
          (Nat.factorial 27 : ℚ) / ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) : ℕ) : ℚ)
       else 0)| ≤
    if 3 ≤ k then
      ∑ u ∈ Finset.range (k - 2),
        ((errW2 k u * Nat.factorial 27 : ℕ) : ℚ) /
          ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) * 10 ^ 15 : ℕ) : ℚ)
    else 0 := by
  set d := a + 3
  set denom := Nat.choose (a + 30) 27
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℚ) ≠ 0 := ne_of_gt hd_pos
  have hdenom_pos : (0 : ℚ) < (denom : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : 27 ≤ a + 30))
  have hdenom_ne : (denom : ℚ) ≠ 0 := ne_of_gt hdenom_pos
  have hinv_le : (1 : ℚ) / (d : ℚ) ≤ 1 / ((10 ^ 15 : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 10 ^ 15 ≤ d))
  unfold s2Term
  by_cases hk3 : 3 ≤ k
  · simp only [hk3, ite_true]
    rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u hu => ?_)
    rw [Finset.mem_range] at hu
    set r := 2 * k - u - 2
    have h27r : 29 - 2 + 2 * k - u = 27 + (r + 2) := by omega
    rw [h27r]
    have hfac_eq :
        ((Nat.choose (a + 1) u * Nat.choose (a + 29 + 3) (27 + (r + 2)) : ℕ) : ℚ) /
          ((denom : ℚ) * (d : ℚ) ^ (2 * k)) =
        ((Nat.factorial 27 : ℚ) / ((Nat.factorial u * Nat.factorial (27 + (r + 2)) : ℕ) : ℚ)) *
          ((1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ)) *
           (∏ j ∈ Finset.range u, (1 - ((j + 2 : ℕ) : ℚ) / (d : ℚ))) *
           (∏ j ∈ Finset.range r, (1 - (j : ℚ) / (d : ℚ)))) := by
      rw [Nat.cast_mul]
      have h1 : (Nat.choose (a + 1) u : ℚ) * (Nat.factorial u : ℚ) = (Nat.descFactorial (a + 1) u : ℚ) := by
        have hnat : Nat.choose (a + 1) u * Nat.factorial u = Nat.descFactorial (a + 1) u := by
          rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (a + 1) u).symm
        exact_mod_cast hnat
      have h2 : (Nat.choose (a + 32) (27 + (r + 2)) : ℚ) * (Nat.factorial (27 + (r + 2)) : ℚ) =
          ((a + 32 : ℕ) : ℚ) * ((a + 31 : ℕ) : ℚ) *
            (Nat.descFactorial (a + 30) 27 : ℚ) * (Nat.descFactorial d r : ℚ) := by
        have ha' := Nat.descFactorial_eq_factorial_mul_choose (a + 32) (27 + (r + 2))
        have hsp : 27 + (r + 2) = 2 + (27 + r) := by omega
        have hb := descFactorial_add_eq (a + 32) 2 (27 + r)
        have htop : Nat.descFactorial (a + 32) 2 = (a + 32) * (a + 31) := by
          simp [Nat.descFactorial_succ]; ring
        have hc := descFactorial_add_eq (a + 30) 27 r
        have hsub1 : a + 32 - 2 = a + 30 := by omega
        have hsub2 : a + 30 - 27 = d := by omega
        rw [hsp] at ha'; rw [htop, hsub1] at hb; rw [hsub2] at hc
        have hnat : Nat.choose (a + 32) (2 + (27 + r)) * Nat.factorial (2 + (27 + r)) =
            (a + 32) * (a + 31) * Nat.descFactorial (a + 30) 27 * Nat.descFactorial d r := by
          rw [mul_comm, ← ha', hb, hc]; ring
        rw [hsp]; exact_mod_cast hnat
      have h3 : (denom : ℚ) * (Nat.factorial 27 : ℚ) = (Nat.descFactorial (a + 30) 27 : ℚ) := by
        have hnat : denom * Nat.factorial 27 = Nat.descFactorial (a + 30) 27 := by
          rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (a + 30) 27).symm
        exact_mod_cast hnat
      have hp1 := descFactorial_div_pow_eq_prod (a + 1) u (d : ℚ) hd_ne
      have hp2 := descFactorial_div_pow_eq_prod d r (d : ℚ) hd_ne
      have hsp1 : ∏ j ∈ Finset.range u, ((((a + 1 : ℕ) : ℚ) - (j : ℚ)) / (d : ℚ)) =
          ∏ j ∈ Finset.range u, (1 - ((j + 2 : ℕ) : ℚ) / (d : ℚ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have : ((a + 1 : ℕ) : ℚ) - (j : ℚ) = (d : ℚ) - ((j + 2 : ℕ) : ℚ) := by
          dsimp [d]; push_cast; ring
        rw [this, sub_div, div_self hd_ne]
      have hsp2 : ∏ j ∈ Finset.range r, (((d : ℚ) - (j : ℚ)) / (d : ℚ)) =
          ∏ j ∈ Finset.range r, (1 - (j : ℚ) / (d : ℚ)) :=
        Finset.prod_congr rfl fun j _ => by rw [sub_div, div_self hd_ne]
      rw [hsp1] at hp1; rw [hsp2] at hp2
      rw [← hp1, ← hp2]
      have hfu : (Nat.factorial u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf27 : (Nat.factorial 27 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfr : (Nat.factorial (27 + (r + 2)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdesc_ne : (Nat.descFactorial (a + 30) 27 : ℚ) ≠ 0 := by
        rw [← h3]; exact mul_ne_zero hdenom_ne hf27
      have hpow : (d : ℚ) ^ (2 * k) = (d : ℚ) ^ 2 * (d : ℚ) ^ u * (d : ℚ) ^ r := by
        rw [show 2 * k = 2 + u + r by omega, pow_add, pow_add]
      have hch1 : (Nat.choose (a + 1) u : ℚ) = (Nat.descFactorial (a + 1) u : ℚ) / (Nat.factorial u : ℚ) :=
        eq_div_of_mul_eq hfu h1
      have hch2 : (Nat.choose (a + 32) (27 + (r + 2)) : ℚ) =
          ((a + 32 : ℕ) : ℚ) * ((a + 31 : ℕ) : ℚ) *
            (Nat.descFactorial (a + 30) 27 : ℚ) * (Nat.descFactorial d r : ℚ) /
            (Nat.factorial (27 + (r + 2)) : ℚ) :=
        eq_div_of_mul_eq hfr h2
      have hden_eq : (denom : ℚ) = (Nat.descFactorial (a + 30) 27 : ℚ) / (Nat.factorial 27 : ℚ) :=
        eq_div_of_mul_eq hf27 h3
      have ht1 : (1 : ℚ) + 29 / (d : ℚ) = ((a + 32 : ℕ) : ℚ) / (d : ℚ) := by
        dsimp [d]; field_simp [hd_ne]; push_cast; ring
      have ht2 : (1 : ℚ) + 28 / (d : ℚ) = ((a + 31 : ℕ) : ℚ) / (d : ℚ) := by
        dsimp [d]; field_simp [hd_ne]; push_cast; ring
      have ha32 : a + 29 + 3 = a + 32 := by omega
      rw [ha32, hch1, hch2, hden_eq, hpow, ht1, ht2, Nat.cast_mul]
      field_simp [hfu, hf27, hfr, hdesc_ne, hd_ne]
    rw [hfac_eq]
    set base : ℚ := (Nat.factorial 27 : ℚ) / ((Nat.factorial u * Nat.factorial (27 + (r + 2)) : ℕ) : ℚ)
    set P1 : ℚ := ∏ j ∈ Finset.range u, (1 - ((j + 2 : ℕ) : ℚ) / (d : ℚ))
    set P2 : ℚ := ∏ j ∈ Finset.range r, (1 - (j : ℚ) / (d : ℚ))
    set Pu : ℚ := (1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ)) * P1 * P2
    have hb1 := prod_one_sub_bounds (Finset.range u) (fun j => ((j + 2 : ℕ) : ℚ) / (d : ℚ)) (fun j hj => by
      rw [Finset.mem_range] at hj
      exact ⟨by positivity, (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j + 2 ≤ d))⟩)
    have hb2 := prod_one_sub_bounds (Finset.range r) (fun j => (j : ℚ) / (d : ℚ)) (fun j hj => by
      rw [Finset.mem_range] at hj
      exact ⟨by positivity, (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j ≤ d))⟩)
    have hP1_nn : 0 ≤ P1 := Finset.prod_nonneg fun j hj => by
      rw [Finset.mem_range] at hj
      exact sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j + 2 ≤ d)))
    have hP2_nn : 0 ≤ P2 := Finset.prod_nonneg fun j hj => by
      rw [Finset.mem_range] at hj
      exact sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j ≤ d)))
    have hPu_upper : Pu - 1 ≤ (errW2 k u : ℚ) / (d : ℚ) := by
      have hprod12 : P1 * P2 ≤ 1 := by
        calc P1 * P2 ≤ 1 * 1 := mul_le_mul hb1.2 hb2.2 hP2_nn (by norm_num)
          _ = 1 := one_mul 1
      have htop_nn : 0 ≤ (1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ)) := by positivity
      have hPu_le : Pu ≤ (1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ)) := by
        have : Pu = ((1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ))) * (P1 * P2) := by dsimp [Pu]; ring
        rw [this]
        calc ((1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ))) * (P1 * P2)
            ≤ ((1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ))) * 1 := mul_le_mul_of_nonneg_left hprod12 htop_nn
          _ = _ := mul_one _
      have h812 : (812 : ℚ) / ((d : ℚ) * (d : ℚ)) ≤ 1 / (d : ℚ) := by
        rw [div_le_div_iff₀ (mul_pos hd_pos hd_pos) hd_pos]
        have : (812 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 812 ≤ d)
        nlinarith
      have hexp : (1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ)) - 1 = 57 / (d : ℚ) + 812 / ((d : ℚ) * (d : ℚ)) := by
        field_simp [hd_ne]; ring
      have h58 : (58 : ℚ) / (d : ℚ) ≤ (errW2 k u : ℚ) / (d : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (le_max_left 58 _ : 58 ≤ errW2 k u)) (le_of_lt hd_pos)
      have h57 : (57 : ℚ) / (d : ℚ) + 1 / (d : ℚ) = 58 / (d : ℚ) := by ring
      linarith
    have hPu_lower : 1 - Pu ≤ (errW2 k u : ℚ) / (d : ℚ) := by
      have htop_ge1 : (1 : ℚ) ≤ (1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ)) := by
        have h1 : (0 : ℚ) ≤ 29 / (d : ℚ) := by positivity
        have h2 : (0 : ℚ) ≤ 28 / (d : ℚ) := by positivity
        nlinarith
      have hPu_ge : P1 * P2 ≤ Pu := by
        have : Pu = ((1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ))) * (P1 * P2) := by dsimp [Pu]; ring
        rw [this]
        calc P1 * P2 = 1 * (P1 * P2) := (one_mul _).symm
          _ ≤ ((1 + 29 / (d : ℚ)) * (1 + 28 / (d : ℚ))) * (P1 * P2) :=
            mul_le_mul_of_nonneg_right htop_ge1 (mul_nonneg hP1_nn hP2_nn)
      have hsum1_nn : 0 ≤ ∑ j ∈ Finset.range u, ((j + 2 : ℕ) : ℚ) / (d : ℚ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsum2_nn : 0 ≤ ∑ j ∈ Finset.range r, (j : ℚ) / (d : ℚ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hmul := mul_le_mul hb1.1 hb2.1 (by
        rw [← Finset.sum_div, sum_range_id_eq_rat]
        have : ((r * (r - 1) / 2 : ℕ) : ℚ) ≤ (d : ℚ) := by
          have hr : r ≤ 76 := by omega
          have hmul76 : r * (r - 1) ≤ 76 * 76 := Nat.mul_le_mul hr (by omega)
          have hnat : r * (r - 1) / 2 ≤ d := le_trans (Nat.div_le_self _ 2) (by omega)
          exact_mod_cast hnat
        exact sub_nonneg.mpr ((div_le_one hd_pos).mpr this)) hP1_nn
      have hprod_nn : 0 ≤ (∑ j ∈ Finset.range u, ((j + 2 : ℕ) : ℚ) / (d : ℚ)) *
          (∑ j ∈ Finset.range r, (j : ℚ) / (d : ℚ)) := mul_nonneg hsum1_nn hsum2_nn
      have hsum_eq : (∑ j ∈ Finset.range u, ((j + 2 : ℕ) : ℚ) / (d : ℚ)) +
          (∑ j ∈ Finset.range r, (j : ℚ) / (d : ℚ)) =
          (((u * (u + 3) / 2 + r * (r - 1) / 2 : ℕ) : ℚ)) / (d : ℚ) := by
        rw [← Finset.sum_div, ← Finset.sum_div, sum_range_add_two_eq_rat, sum_range_id_eq_rat, ← add_div]
        rw [← Nat.cast_add]
      have hle_max : (((u * (u + 3) / 2 + r * (r - 1) / 2 : ℕ) : ℚ)) / (d : ℚ) ≤ (errW2 k u : ℚ) / (d : ℚ) :=
        div_le_div_of_nonneg_right
          (by exact_mod_cast (le_max_right 58 _ : u * (u + 3) / 2 + r * (r - 1) / 2 ≤ errW2 k u))
          (le_of_lt hd_pos)
      linarith
    have habs_Pu : |Pu - 1| ≤ (errW2 k u : ℚ) / (d : ℚ) :=
      abs_le.mpr ⟨by linarith, hPu_upper⟩
    have hbase_nn : 0 ≤ base := by
      unfold base; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hdiff_eq : base * Pu - base = base * (Pu - 1) := by ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg hbase_nn]
    calc
      base * |Pu - 1| ≤ base * ((errW2 k u : ℚ) / (d : ℚ)) :=
        mul_le_mul_of_nonneg_left habs_Pu hbase_nn
      _ ≤ base * ((errW2 k u : ℚ) / ((10 ^ 15 : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast (by omega : 10 ^ 15 ≤ d)))
          hbase_nn
      _ = ((errW2 k u * Nat.factorial 27 : ℕ) : ℚ) /
            ((Nat.factorial u * Nat.factorial (27 + (r + 2)) * 10 ^ 15 : ℕ) : ℚ) := by
        unfold base
        rw [div_mul_div_comm, mul_comm (Nat.factorial 27 : ℚ), ← Nat.cast_mul, ← Nat.cast_mul]
  · simp only [hk3, ite_false, Nat.cast_zero, zero_div, sub_zero, abs_zero, le_refl]

/-- Uniform `O(1 / 10^15)` error bound on `c_k(a) - limitCoeff29 k` for all `a ≥ 10^15, k ≤ 38`. -/
lemma abs_recCoeff_sub_limitCoeff29_le (a k : ℕ) (ha : 10 ^ 15 ≤ a) (hk : k ≤ 38) :
    |rank2IndepHStarCoeff (threeClassMap 3 a (a + 29)) (a + 3 - k) /
      ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) - limitCoeff29 k| ≤
    (∑ s ∈ Finset.range (k + 1),
      ((errW1 k s * Nat.factorial 27 : ℕ) : ℚ) /
        ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) * 10 ^ 15 : ℕ) : ℚ)) +
    (if 3 ≤ k then
      ∑ u ∈ Finset.range (k - 2),
        ((errW2 k u * Nat.factorial 27 : ℕ) : ℚ) /
          ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) * 10 ^ 15 : ℕ) : ℚ)
     else 0) := by
  have hdec := rank2IndepHStarCoeff_threeClass3 a 29 k (by omega) (by omega)
  have hcl0 : cLowTerm a 29 k = 0 := by
    unfold cLowTerm
    simp only [show k ≠ a + 2 by omega, show k ≠ a + 1 by omega, show k ≠ a by omega, ite_false]
  rw [hdec, hcl0, Nat.cast_zero, sub_zero, ← sum_limit_s1_sub_s2 k]
  have hs1 := s1Term_div_sub_limit_le a k ha hk
  have hs2 := s2Term_div_sub_limit_le a k ha hk
  have htri :
      ((s1Term a 29 k : ℚ) - (s2Term a 29 k : ℚ)) /
          ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) -
      ((∑ s ∈ Finset.range (k + 1),
          (Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) : ℕ) : ℚ)) -
       (if 3 ≤ k then
          ∑ u ∈ Finset.range (k - 2),
            (Nat.factorial 27 : ℚ) / ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) : ℕ) : ℚ)
        else 0)) =
      ((s1Term a 29 k : ℚ) / ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) -
        ∑ s ∈ Finset.range (k + 1),
          (Nat.factorial 27 : ℚ) / ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) : ℕ) : ℚ)) -
      ((s2Term a 29 k : ℚ) / ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) -
        (if 3 ≤ k then
          ∑ u ∈ Finset.range (k - 2),
            (Nat.factorial 27 : ℚ) / ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) : ℕ) : ℚ)
         else 0)) := by ring
  change |((s1Term a 29 k : ℚ) - (s2Term a 29 k : ℚ)) /
    ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) - _| ≤ _
  rw [htri]
  exact le_trans (abs_sub _ _) (add_le_add hs1 hs2)

/-! ### 3. Single-Pass `Int` Fixed-Point Certificate & Effective Infinite Family `(3f)` -/

/-- Combined integer numerator for the `O(1 / 10^15)` error bound at degree `k`, bringing all
`S₁` and `S₂` error terms over the common denominator `(27 + 2k)! * 10^15`. -/
def infErrNum (k : ℕ) : ℕ :=
  (∑ s ∈ Finset.range (k + 1), errW1 k s * Nat.choose (27 + 2 * k) s) +
  (if 3 ≤ k then ∑ u ∈ Finset.range (k - 2), errW2 k u * Nat.choose (27 + 2 * k) u else 0)

lemma err_term_common_denom (k s w : ℕ) (hs : s ≤ 27 + 2 * k) :
    ((w * Nat.factorial 27 : ℕ) : ℚ) /
      ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) * 10 ^ 15 : ℕ) : ℚ) =
    ((w * Nat.choose (27 + 2 * k) s * Nat.factorial 27 : ℕ) : ℚ) /
      ((Nat.factorial (27 + 2 * k) * 10 ^ 15 : ℕ) : ℚ) := by
  have hd1 : ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) * 10 ^ 15 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (by positivity)))
  have hd2 : ((Nat.factorial (27 + 2 * k) * 10 ^ 15 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.factorial_pos _) (by positivity)))
  rw [div_eq_div_iff hd1 hd2]
  have hch : Nat.choose (27 + 2 * k) s * Nat.factorial s * Nat.factorial (27 + 2 * k - s) =
      Nat.factorial (27 + 2 * k) := Nat.choose_mul_factorial_mul_factorial hs
  have hnat : (w * Nat.factorial 27) * (Nat.factorial (27 + 2 * k) * 10 ^ 15) =
      (w * Nat.choose (27 + 2 * k) s * Nat.factorial 27) *
        (Nat.factorial s * Nat.factorial (27 + 2 * k - s) * 10 ^ 15) := by
    rw [← hch]; ring
  exact_mod_cast hnat

lemma abs_recCoeff_sub_limitCoeff29_le_infErrNum (a k : ℕ) (ha : 10 ^ 15 ≤ a) (hk : k ≤ 38) :
    |rank2IndepHStarCoeff (threeClassMap 3 a (a + 29)) (a + 3 - k) /
      ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) - limitCoeff29 k| ≤
    ((infErrNum k * Nat.factorial 27 : ℕ) : ℚ) /
      ((Nat.factorial (27 + 2 * k) * 10 ^ 15 : ℕ) : ℚ) := by
  refine le_trans (abs_recCoeff_sub_limitCoeff29_le a k ha hk) ?_
  have hs1 : ∑ s ∈ Finset.range (k + 1),
      ((errW1 k s * Nat.factorial 27 : ℕ) : ℚ) /
        ((Nat.factorial s * Nat.factorial (27 + 2 * k - s) * 10 ^ 15 : ℕ) : ℚ) =
      (((∑ s ∈ Finset.range (k + 1), errW1 k s * Nat.choose (27 + 2 * k) s) * Nat.factorial 27 : ℕ) : ℚ) /
        ((Nat.factorial (27 + 2 * k) * 10 ^ 15 : ℕ) : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    exact err_term_common_denom k s (errW1 k s) (by omega)
  have hs2 : (if 3 ≤ k then
      ∑ u ∈ Finset.range (k - 2),
        ((errW2 k u * Nat.factorial 27 : ℕ) : ℚ) /
          ((Nat.factorial u * Nat.factorial (27 + 2 * k - u) * 10 ^ 15 : ℕ) : ℚ)
      else 0) =
      (((if 3 ≤ k then ∑ u ∈ Finset.range (k - 2), errW2 k u * Nat.choose (27 + 2 * k) u else 0) *
          Nat.factorial 27 : ℕ) : ℚ) /
        ((Nat.factorial (27 + 2 * k) * 10 ^ 15 : ℕ) : ℚ) := by
    split_ifs with hk3
    · rw [Finset.sum_mul, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_range] at hu
      exact err_term_common_denom k u (errW2 k u) (by omega)
    · simp
  rw [hs1, hs2, ← add_div, ← Nat.cast_add, ← add_mul]
  rfl

/-- Single-pass `O(k)` binomial loop computing `infErrNum k` via `chooseNext`. -/
def errSumStep (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, s, c, acc =>
    let w := errW1 k s + (if 3 ≤ k ∧ s < k - 2 then errW2 k s else 0)
    errSumStep k steps (s + 1) (chooseNext (27 + 2 * k) s c) (acc + w * c)

lemma errSumStep_eq (k steps s acc : ℕ) :
    errSumStep k steps s (Nat.choose (27 + 2 * k) s) acc =
      acc + ∑ i ∈ Finset.range steps,
        (errW1 k (s + i) + (if 3 ≤ k ∧ s + i < k - 2 then errW2 k (s + i) else 0)) *
          Nat.choose (27 + 2 * k) (s + i) := by
  induction steps generalizing s acc with
  | zero => simp [errSumStep]
  | succ steps ih =>
    unfold errSumStep
    rw [chooseNext_eq, ih (s + 1)]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hcongr : ∑ i ∈ Finset.range steps,
        (errW1 k (s + 1 + i) + (if 3 ≤ k ∧ s + 1 + i < k - 2 then errW2 k (s + 1 + i) else 0)) *
          Nat.choose (27 + 2 * k) (s + 1 + i) =
        ∑ i ∈ Finset.range steps,
        (errW1 k (s + (i + 1)) + (if 3 ≤ k ∧ s + (i + 1) < k - 2 then errW2 k (s + (i + 1)) else 0)) *
          Nat.choose (27 + 2 * k) (s + (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show s + 1 + i = s + (i + 1) by omega]
    rw [hcongr]; ring

lemma errSumStep_full (k : ℕ) : errSumStep k (k + 1) 0 1 0 = infErrNum k := by
  have h := errSumStep_eq k (k + 1) 0 0
  simp only [Nat.choose_zero_right, Nat.zero_add] at h
  rw [h]
  simp only [add_mul, Finset.sum_add_distrib]
  unfold infErrNum
  congr 1
  by_cases hk3 : 3 ≤ k
  · simp only [hk3, ite_true, true_and]
    have hsplit : k + 1 = (k - 2) + 3 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [show ¬(k - 2 + 2 < k - 2) by omega, show ¬(k - 2 + 1 < k - 2) by omega,
      show ¬(k - 2 < k - 2) by omega, ite_false, Nat.zero_mul, Nat.add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    simp only [hu, ite_true]
  · simp only [hk3, ite_false, false_and, Nat.zero_mul, Finset.sum_const_zero]

/-- Fixed-point (`B = 10^18`) approximation of the `k`-th limit term of `Q^{(order)}(290)`. -/
def infApproxTerm (order k : ℕ) : ℤ :=
  let sg : ℤ := if k % 2 = 0 then 1 else -1
  let num : ℤ := sg * ((fallCoeff order k * Nat.factorial 27 * (3 * k * k + 85 * k + 812) * 290 ^ (k - order) : ℕ) : ℤ)
  let den : ℕ := Nat.factorial k * Nat.factorial (k + 29)
  (num * ((10 ^ 18 : ℕ) : ℤ)) / (den : ℤ)

/-- Fixed-point (`B = 10^18`) ceiling of the `k`-th `O(1 / 10^15)` error term. -/
def infErrTerm (order k : ℕ) : ℤ :=
  let num : ℕ := fallCoeff order k * infErrNum k * Nat.factorial 27 * 290 ^ (k - order)
  ((num * 1000 / Nat.factorial (27 + 2 * k) + 1 : ℕ) : ℤ)

lemma infErrTerm_bound (order k : ℕ) :
    (fallCoeff order k : ℚ) *
      (((infErrNum k * Nat.factorial 27 : ℕ) : ℚ) /
        ((Nat.factorial (27 + 2 * k) * 10 ^ 15 : ℕ) : ℚ)) *
      (290 : ℚ) ^ (k - order) ≤
    (infErrTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ) := by
  set num := fallCoeff order k * infErrNum k * Nat.factorial 27 * 290 ^ (k - order)
  set F := Nat.factorial (27 + 2 * k)
  have h1 := nat_ediv_ceil_bound num F 1000 (Nat.factorial_pos _) (by omega)
  have h15_pos : (0 : ℚ) < ((10 ^ 15 : ℕ) : ℚ) := by positivity
  have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt h15_pos)
  have hlhs : (fallCoeff order k : ℚ) *
      (((infErrNum k * Nat.factorial 27 : ℕ) : ℚ) / ((F * 10 ^ 15 : ℕ) : ℚ)) *
      (290 : ℚ) ^ (k - order) = (num : ℚ) / (F : ℚ) / ((10 ^ 15 : ℕ) : ℚ) := by
    dsimp [num]
    rw [Nat.cast_mul (F), Nat.cast_mul (infErrNum k), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    have h290 : ((290 : ℕ) : ℚ) = (290 : ℚ) := by norm_num
    rw [h290]; ring
  have hrhs : (((num * 1000 / F + 1 : ℕ) : ℤ) : ℚ) / (1000 : ℚ) / ((10 ^ 15 : ℕ) : ℚ) =
      (infErrTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ) := by
    unfold infErrTerm
    rw [div_div]
    congr 1
    norm_num
  rw [hlhs, ← hrhs]
  exact hdiv

@[ext]
structure InfCertTuple where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  e0 : ℤ
  e1 : ℤ
  e2 : ℤ

/-- Single-pass `O(K^2)` loop computing `(A0, A1, A2, E0_prod, E1_prod, E2_prod)` for `k = 0..38`. -/
def infPassLoop (f27 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → InfCertTuple → InfCertTuple
  | 0, _, _, _, _, _, acc => acc
  | rem + 1, k, fk, fk29, f27_2k, zk, acc =>
    let sg : ℤ := if k % 2 = 0 then 1 else -1
    let poly : ℕ := 3 * k * k + 85 * k + 812
    let den : ℤ := ((fk * fk29 : ℕ) : ℤ)
    let B : ℤ := ((10 ^ 18 : ℕ) : ℤ)
    let zk1 : ℕ := zk / 290
    let zk2 : ℕ := zk / (290 * 290)
    let t0 : ℤ := (sg * ((f27 * poly * zk : ℕ) : ℤ) * B) / den
    let t1 : ℤ := if k = 0 then 0 else (sg * ((k * f27 * poly * zk1 : ℕ) : ℤ) * B) / den
    let t2 : ℤ := if k < 2 then 0 else (sg * ((k * (k - 1) * f27 * poly * zk2 : ℕ) : ℤ) * B) / den
    let en : ℕ := errSumStep k (k + 1) 0 1 0
    let baseE : ℕ := en * f27
    let de0 : ℤ := ((baseE * zk * 1000 / f27_2k + 1 : ℕ) : ℤ)
    let de1 : ℤ := if k = 0 then 1 else ((k * baseE * zk1 * 1000 / f27_2k + 1 : ℕ) : ℤ)
    let de2 : ℤ := if k < 2 then 1 else ((k * (k - 1) * baseE * zk2 * 1000 / f27_2k + 1 : ℕ) : ℤ)
    let fk' := fk * (k + 1)
    let fk29' := fk29 * (k + 30)
    let f27_2k' := f27_2k * (28 + 2 * k) * (29 + 2 * k)
    infPassLoop f27 rem (k + 1) fk' fk29' f27_2k' (zk * 290)
      ⟨acc.a0 + t0, acc.a1 + t1, acc.a2 + t2, acc.e0 + de0, acc.e1 + de1, acc.e2 + de2⟩

lemma infPassLoop_eq (rem k : ℕ) (acc : InfCertTuple) :
    infPassLoop (Nat.factorial 27) rem k (Nat.factorial k) (Nat.factorial (k + 29))
      (Nat.factorial (27 + 2 * k)) (290 ^ k) acc =
      ⟨acc.a0 + ∑ i ∈ Finset.range rem, infApproxTerm 0 (k + i),
       acc.a1 + ∑ i ∈ Finset.range rem, infApproxTerm 1 (k + i),
       acc.a2 + ∑ i ∈ Finset.range rem, infApproxTerm 2 (k + i),
       acc.e0 + ∑ i ∈ Finset.range rem, infErrTerm 0 (k + i),
       acc.e1 + ∑ i ∈ Finset.range rem, infErrTerm 1 (k + i),
       acc.e2 + ∑ i ∈ Finset.range rem, infErrTerm 2 (k + i)⟩ := by
  induction rem generalizing k acc with
  | zero => simp [infPassLoop]
  | succ rem ih =>
    unfold infPassLoop
    have hfk' : Nat.factorial k * (k + 1) = Nat.factorial (k + 1) := by
      rw [Nat.factorial_succ, mul_comm]
    have hfk29' : Nat.factorial (k + 29) * (k + 30) = Nat.factorial (k + 1 + 29) := by
      rw [show k + 1 + 29 = (k + 29) + 1 by omega, Nat.factorial_succ (k + 29), mul_comm]
    have hf27_2k' : Nat.factorial (27 + 2 * k) * (28 + 2 * k) * (29 + 2 * k) =
        Nat.factorial (27 + 2 * (k + 1)) := by
      rw [show 27 + 2 * (k + 1) = (27 + 2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hz' : 290 ^ k * 290 = 290 ^ (k + 1) := by rw [pow_succ]
    have hen : errSumStep k (k + 1) 0 1 0 = infErrNum k := errSumStep_full k
    have ht0 : (((if k % 2 = 0 then (1 : ℤ) else -1) *
        ((Nat.factorial 27 * (3 * k * k + 85 * k + 812) * 290 ^ k : ℕ) : ℤ) * ((10 ^ 18 : ℕ) : ℤ)) /
        ((Nat.factorial k * Nat.factorial (k + 29) : ℕ) : ℤ)) = infApproxTerm 0 k := by
      unfold infApproxTerm fallCoeff
      simp only [ite_true, Nat.one_mul, Nat.sub_zero]
    have ht1 : (if k = 0 then (0 : ℤ) else
        ((if k % 2 = 0 then (1 : ℤ) else -1) *
          ((k * Nat.factorial 27 * (3 * k * k + 85 * k + 812) * (290 ^ k / 290) : ℕ) : ℤ) *
          ((10 ^ 18 : ℕ) : ℤ)) / ((Nat.factorial k * Nat.factorial (k + 29) : ℕ) : ℤ)) =
        infApproxTerm 1 k := by
      unfold infApproxTerm fallCoeff
      cases k with
      | zero => simp only [ite_true, show ¬(1 = 0) by omega, ite_false,
          Nat.cast_zero, mul_zero, zero_mul, Int.zero_ediv]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ite_false, show ¬(1 = 0) by omega, ite_true,
          show k' + 1 - 1 = k' by omega]
        rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 290)]
    have ht2 : (if k < 2 then (0 : ℤ) else
        ((if k % 2 = 0 then (1 : ℤ) else -1) *
          ((k * (k - 1) * Nat.factorial 27 * (3 * k * k + 85 * k + 812) * (290 ^ k / (290 * 290)) : ℕ) : ℤ) *
          ((10 ^ 18 : ℕ) : ℤ)) / ((Nat.factorial k * Nat.factorial (k + 29) : ℕ) : ℤ)) =
        infApproxTerm 2 k := by
      unfold infApproxTerm fallCoeff
      rcases k with _ | _ | k''
      · simp only [show (0 : ℕ) < 2 by omega, ite_true, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_false, Nat.cast_zero, mul_zero,
          zero_mul, Int.zero_ediv]
      · simp only [show (1 : ℕ) < 2 by omega, ite_true, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_false, Nat.sub_self,
          Nat.cast_zero, mul_zero, zero_mul, Int.zero_ediv]
      · simp only [show ¬(k'' + 2 < 2) by omega, ite_false, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, show k'' + 2 - 2 = k'' by omega]
        have hpow : 290 ^ (k'' + 2) = 290 ^ k'' * (290 * 290) := by rw [pow_add]; ring
        rw [hpow, Nat.mul_div_cancel _ (by omega : 0 < 290 * 290)]
    have hde0 : ((infErrNum k * Nat.factorial 27 * 290 ^ k * 1000 / Nat.factorial (27 + 2 * k) + 1 : ℕ) : ℤ) =
        infErrTerm 0 k := by
      unfold infErrTerm fallCoeff
      simp only [ite_true, Nat.one_mul, Nat.sub_zero]
    have hde1 : (if k = 0 then (1 : ℤ) else
        ((k * (infErrNum k * Nat.factorial 27) * (290 ^ k / 290) * 1000 /
          Nat.factorial (27 + 2 * k) + 1 : ℕ) : ℤ)) = infErrTerm 1 k := by
      unfold infErrTerm fallCoeff
      cases k with
      | zero => simp only [ite_true, show ¬(1 = 0) by omega, ite_false, Nat.zero_mul,
          Nat.zero_div, Nat.zero_add, Nat.cast_one]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ite_false, show ¬(1 = 0) by omega, ite_true,
          show k' + 1 - 1 = k' by omega]
        rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 290), ← Nat.mul_assoc]
    have hde2 : (if k < 2 then (1 : ℤ) else
        ((k * (k - 1) * (infErrNum k * Nat.factorial 27) * (290 ^ k / (290 * 290)) * 1000 /
          Nat.factorial (27 + 2 * k) + 1 : ℕ) : ℤ)) = infErrTerm 2 k := by
      unfold infErrTerm fallCoeff
      rcases k with _ | _ | k''
      · simp only [show (0 : ℕ) < 2 by omega, ite_true, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_false, Nat.zero_mul, Nat.zero_div, Nat.zero_add, Nat.cast_one]
      · simp only [show (1 : ℕ) < 2 by omega, ite_true, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_false, Nat.sub_self, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_div, Nat.zero_add, Nat.cast_one]
      · simp only [show ¬(k'' + 2 < 2) by omega, ite_false, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, show k'' + 2 - 2 = k'' by omega]
        have hpow : 290 ^ (k'' + 2) = 290 ^ k'' * (290 * 290) := by rw [pow_add]; ring
        rw [hpow, Nat.mul_div_cancel _ (by omega : 0 < 290 * 290), ← Nat.mul_assoc]
    simp only [hen, hfk', hfk29', hf27_2k', hz', ht0, ht1, ht2, hde0, hde1, hde2]
    rw [ih (k + 1)]
    have hc : ∀ r, ∑ x ∈ Finset.range rem, infApproxTerm r (k + 1 + x) =
        ∑ x ∈ Finset.range rem, infApproxTerm r (k + (x + 1)) := fun r =>
      Finset.sum_congr rfl fun x _ => by rw [show k + 1 + x = k + (x + 1) by omega]
    have he : ∀ r, ∑ x ∈ Finset.range rem, infErrTerm r (k + 1 + x) =
        ∑ x ∈ Finset.range rem, infErrTerm r (k + (x + 1)) := fun r =>
      Finset.sum_congr rfl fun x _ => by rw [show k + 1 + x = k + (x + 1) by omega]
    ext <;> simp only [Finset.sum_range_succ'] <;>
    · (try rw [hc]); (try rw [he]); simp only [Nat.add_zero]; ring

def infCertData : InfCertTuple :=
  let f27 := fastFact 27
  let f29 := f27 * 28 * 29
  infPassLoop f27 39 0 1 f29 f27 1 ⟨0, 0, 0, 0, 0, 0⟩

def infErrBase (order : ℕ) : ℤ :=
  tailCeilInt 27 290 38 order (10 ^ 18) + 1 + 39

def infCheckBool : Bool :=
  let res := infCertData
  let e0 := res.e0 + infErrBase 0
  let e1 := res.e1 + infErrBase 1
  let e2 := res.e2 + infErrBase 2
  decide (0 < res.a0 - e0 ∧ 0 < res.a2 - e2 ∧ (|res.a1| + e1) ^ 2 < (res.a0 - e0) * (res.a2 - e2))

lemma inf_int_cert_pass : infCheckBool = true := by
  decide

lemma inf_int_cert_spec :
    0 < infCertData.a0 - (infCertData.e0 + infErrBase 0) ∧
    0 < infCertData.a2 - (infCertData.e2 + infErrBase 2) ∧
    (|infCertData.a1| + (infCertData.e1 + infErrBase 1)) ^ 2 <
      (infCertData.a0 - (infCertData.e0 + infErrBase 0)) *
        (infCertData.a2 - (infCertData.e2 + infErrBase 2)) := by
  have h := inf_int_cert_pass
  unfold infCheckBool at h
  exact of_decide_eq_true h

/-- **Main Theorem 3 (3f):** Unconditional effective infinite family disproof of Conjecture 6.3:
for all $a \ge 10^{15}$, $I(M(3, a, a + 29)) \subset \mathbb{R}^{2a+32}$ has a non-real-rooted
$h^*$-polynomial. -/
theorem infinite_disproof_3f (a : ℕ) (ha : 10 ^ 15 ≤ a) :
    (rank2Polymatroid (threeClassMap 3 a (a + 29))).Valid ∧
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid (threeClassMap 3 a (a + 29)))) ehr ∧
      ehr.natDegree = 3 + a + (a + 29) ∧
      ¬ IsRealRooted (hStarPoly (3 + a + (a + 29)) ehr) := by
  have hsurj := threeClassMap_surjective 3 a (a + 29) (by omega) (by omega) (by omega)
  rcases rank2Indep_ehrhart_and_hStar (threeClassMap 3 a (a + 29)) (by omega) hsurj with
    ⟨hval, ehr, hehr, hdeg, hhstar⟩
  refine ⟨hval, ehr, hehr, hdeg, ?_⟩
  rw [hhstar]
  set h : Polynomial ℚ := rank2IndepHStarPoly (threeClassMap 3 a (a + 29))
  have hdeg_h : h.natDegree ≤ a + 3 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    dsimp [h, rank2IndepHStarPoly]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjeq
    · subst hjeq
      exact rank2IndepHStarCoeff_threeClass3_zero_gt a 29 r (by omega) (by omega)
    · rfl
  have hcoeff_h : ∀ r ≤ a + 3, h.coeff r = rank2IndepHStarCoeff (threeClassMap 3 a (a + 29)) r := by
    intro r hr
    dsimp [h, rank2IndepHStarPoly]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single r]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
    · intro j _ hjr
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro hEq; exact absurd hEq.symm hjr
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  set denom : ℚ := (Nat.choose (a + 30) 27 : ℚ)
  have hdenom_ne : denom ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have htop : h.coeff (a + 3) = denom := by
    rw [hcoeff_h (a + 3) (by omega)]
    exact rank2IndepHStarCoeff_threeClass3_top a 29 (by omega) (by omega)
  refine not_isRealRooted_of_recScaled_laguerre_viol h (a + 3) denom 290 (by omega) hdeg_h hdenom_ne htop ?_
  have hbound : ∀ order : ℕ, order ≤ 2 →
      |(if order = 0 then (recScaledPoly h (a + 3) denom).eval 290
        else if order = 1 then (Polynomial.derivative (recScaledPoly h (a + 3) denom)).eval 290
        else (Polynomial.derivative (Polynomial.derivative (recScaledPoly h (a + 3) denom))).eval 290) -
       ((∑ k ∈ Finset.range 39, infApproxTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| ≤
      (((∑ k ∈ Finset.range 39, infErrTerm order k : ℤ) + infErrBase order : ℤ) : ℚ) /
        ((10 ^ 18 : ℕ) : ℚ) := by
    intro order hord
    rw [recScaledPoly_deriv_eval h (a + 3) denom 290 order hord]
    let f : ℕ → ℚ := fun k =>
      (-1 : ℚ) ^ k * (fallCoeff order k : ℚ) *
        (h.coeff (a + 3 - k) / (denom * ((a + 3 : ℕ) : ℚ) ^ (2 * k))) * (290 : ℚ) ^ (k - order)
    have hsplit : ∑ k ∈ Finset.range (a + 3 + 1), f k =
        (∑ k ∈ Finset.range 39, f k) + ∑ k ∈ Finset.Icc 39 (a + 3), f k := by
      have hdisj : Disjoint (Finset.range 39) (Finset.Icc 39 (a + 3)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
      have hunion : Finset.range 39 ∪ Finset.Icc 39 (a + 3) = Finset.range (a + 3 + 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]
    change |(∑ k ∈ Finset.range (a + 3 + 1), f k) - _| ≤ _
    rw [hsplit]
    have hhead : |(∑ k ∈ Finset.range 39, f k) -
        ((∑ k ∈ Finset.range 39, infApproxTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| ≤
        ((∑ k ∈ Finset.range 39, infErrTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ) +
        (39 : ℚ) / ((10 ^ 18 : ℕ) : ℚ) := by
      rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h39 : (39 : ℚ) / ((10 ^ 18 : ℕ) : ℚ) = ∑ _k ∈ Finset.range 39, (1 : ℚ) / ((10 ^ 18 : ℕ) : ℚ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [h39, Int.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      let g : ℚ := (-1 : ℚ) ^ k * (fallCoeff order k : ℚ) * limitCoeff29 k * (290 : ℚ) ^ (k - order)
      have htri1 : |f k - (infApproxTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| ≤
          |f k - g| + |g - (infApproxTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| := by
        have : f k - (infApproxTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ) =
            (f k - g) + (g - (infApproxTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ)) := by ring
        rw [this]; exact abs_add_le _ _
      have hfg : |f k - g| ≤ (infErrTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ) := by
        have hfac : f k - g = (-1 : ℚ) ^ k * (fallCoeff order k : ℚ) *
            (rank2IndepHStarCoeff (threeClassMap 3 a (a + 29)) (a + 3 - k) /
              ((Nat.choose (a + 30) 27 : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) - limitCoeff29 k) *
            (290 : ℚ) ^ (k - order) := by
          dsimp [f, g, denom]
          rw [hcoeff_h (a + 3 - k) (by omega)]; ring
        rw [hfac, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 290) _)]
        have herr := abs_recCoeff_sub_limitCoeff29_le_infErrNum a k ha (by omega)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (fallCoeff order k)))
          (pow_nonneg (by norm_num : (0 : ℚ) ≤ 290) (k - order))
        exact le_trans hmul (infErrTerm_bound order k)
      have hround : |g - (infApproxTerm order k : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| ≤
          1 / ((10 ^ 18 : ℕ) : ℚ) := by
        have hg_eq : g =
            (((if k % 2 = 0 then (1 : ℤ) else -1) *
              ((fallCoeff order k * Nat.factorial 27 * (3 * k * k + 85 * k + 812) * 290 ^ (k - order) : ℕ) : ℤ) : ℤ) : ℚ) /
            ((Nat.factorial k * Nat.factorial (k + 29) : ℕ) : ℚ) := by
          dsimp [g]; unfold limitCoeff29
          have hsg_eq : ((if k % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℚ) = (-1 : ℚ) ^ k := by
            rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · simp [← two_mul, pow_mul]
            · simp [pow_succ, pow_mul]
          rw [Int.cast_mul, hsg_eq]
          push_cast; ring
        rw [hg_eq]
        unfold infApproxTerm
        exact int_ediv_rat_bounds _ _ (10 ^ 18)
          (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (by positivity)
      linarith
    have htail : |∑ k ∈ Finset.Icc 39 (a + 3), f k| ≤
        3 * tailFrac 27 290 38 order + 1 / ((10 ^ 30 : ℕ) : ℚ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm_abs : ∀ k ∈ Finset.Icc 39 (a + 3),
          |f k| ≤ 3 * uWeighted 27 290 order k +
            (fallCoeff order k : ℚ) *
              ((cLowTerm a 29 k : ℚ) /
                ((Nat.choose (a + 29 + 1) (29 - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k))) *
              (290 : ℚ) ^ (k - order) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hquad : (a + 29 + 3) * (a + 29 + 2) ≤ 2 * (a + 3) * (a + 3) := by nlinarith
        have habs_c := abs_recCoeff_le a 29 k (by omega) (by omega) hquad
        dsimp [f, denom]
        rw [hcoeff_h (a + 3 - k) (by omega)]
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 290) _)]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habs_c (Nat.cast_nonneg (fallCoeff order k)))
          (pow_nonneg (by norm_num : (0 : ℚ) ≤ 290) (k - order))
        unfold uWeighted
        have h290 : ((290 : ℕ) : ℚ) = (290 : ℚ) := by norm_num
        rw [h290]
        change (fallCoeff order k : ℚ) *
            |rank2IndepHStarCoeff (threeClassMap 3 a (a + 29)) (a + 3 - k) /
              ((Nat.choose (a + 29 + 1) (29 - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k))| *
            (290 : ℚ) ^ (k - order) ≤ _
        linarith
      refine le_trans (Finset.sum_le_sum hterm_abs) ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := sum_uWeighted_tail_le 27 290 38 order (a + 3) (by omega) (by omega) hord (by
        unfold tailRatio
        have hpos : (0 : ℚ) < (((38 + 2) * (27 + 38 + 2) * (38 + 2 - order) : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        rw [div_lt_one hpos]
        have hnat : 290 * (38 + 3) < (38 + 2) * (27 + 38 + 2) * (38 + 2 - order) := by
          rcases (show order = 0 ∨ order = 1 ∨ order = 2 by omega) with rfl | rfl | rfl <;> omega
        exact_mod_cast hnat)
      have h2 := sum_lowDeg_tail_le a 29 290 38 order (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hord
      linarith
    have htail_ceil := three_mul_tailFrac_le_tailCeilInt 27 290 38 order (10 ^ 18)
      (by positivity) hord (by omega) (by omega) (by
        rcases (show order = 0 ∨ order = 1 ∨ order = 2 by omega) with rfl | rfl | rfl <;> omega)
    have hld_ceil : (1 : ℚ) / ((10 ^ 30 : ℕ) : ℚ) ≤ 1 / ((10 ^ 18 : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (by positivity) (by norm_num)
    have htri : |(∑ k ∈ Finset.range 39, f k) + (∑ k ∈ Finset.Icc 39 (a + 3), f k) -
        ((∑ k ∈ Finset.range 39, infApproxTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| ≤
        |(∑ k ∈ Finset.range 39, f k) -
          ((∑ k ∈ Finset.range 39, infApproxTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ)| +
        |∑ k ∈ Finset.Icc 39 (a + 3), f k| := by
      have : (∑ k ∈ Finset.range 39, f k) + (∑ k ∈ Finset.Icc 39 (a + 3), f k) -
          ((∑ k ∈ Finset.range 39, infApproxTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ) =
          ((∑ k ∈ Finset.range 39, f k) -
            ((∑ k ∈ Finset.range 39, infApproxTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ)) +
          (∑ k ∈ Finset.Icc 39 (a + 3), f k) := by ring
      rw [this]; exact abs_add_le _ _
    have herr_eq : (((∑ k ∈ Finset.range 39, infErrTerm order k : ℤ) + infErrBase order : ℤ) : ℚ) /
        ((10 ^ 18 : ℕ) : ℚ) =
        ((∑ k ∈ Finset.range 39, infErrTerm order k : ℤ) : ℚ) / ((10 ^ 18 : ℕ) : ℚ) +
        (tailCeilInt 27 290 38 order (10 ^ 18) : ℚ) / ((10 ^ 18 : ℕ) : ℚ) +
        1 / ((10 ^ 18 : ℕ) : ℚ) + 39 / ((10 ^ 18 : ℕ) : ℚ) := by
      unfold infErrBase; push_cast; ring
    linarith
  have hdata : infCertData =
      ⟨∑ k ∈ Finset.range 39, infApproxTerm 0 k,
       ∑ k ∈ Finset.range 39, infApproxTerm 1 k,
       ∑ k ∈ Finset.range 39, infApproxTerm 2 k,
       ∑ k ∈ Finset.range 39, infErrTerm 0 k,
       ∑ k ∈ Finset.range 39, infErrTerm 1 k,
       ∑ k ∈ Finset.range 39, infErrTerm 2 k⟩ := by
    unfold infCertData
    dsimp only
    have hf27 : fastFact 27 = Nat.factorial 27 := fastFact_eq 27 (by omega)
    have hf29 : Nat.factorial 27 * 28 * 29 = Nat.factorial 29 := by
      rw [show (29 : ℕ) = 28 + 1 by omega, Nat.factorial_succ,
          show (28 : ℕ) = 27 + 1 by omega, Nat.factorial_succ]; ring
    rw [hf27, hf29]
    have hloop := infPassLoop_eq 39 0 ⟨0, 0, 0, 0, 0, 0⟩
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.factorial_zero, pow_zero, zero_add] using hloop
  have hc := inf_int_cert_spec
  have hb0 := hbound 0 (by omega); simp only [ite_true] at hb0
  have hb1 := hbound 1 (by omega); simp only [show ¬(1 = 0) by omega, ite_false, ite_true] at hb1
  have hb2 := hbound 2 (by omega); simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ite_false] at hb2
  rw [show infCertData.a0 = ∑ k ∈ Finset.range 39, infApproxTerm 0 k by rw [hdata],
      show infCertData.a1 = ∑ k ∈ Finset.range 39, infApproxTerm 1 k by rw [hdata],
      show infCertData.a2 = ∑ k ∈ Finset.range 39, infApproxTerm 2 k by rw [hdata],
      show infCertData.e0 = ∑ k ∈ Finset.range 39, infErrTerm 0 k by rw [hdata],
      show infCertData.e1 = ∑ k ∈ Finset.range 39, infErrTerm 1 k by rw [hdata],
      show infCertData.e2 = ∑ k ∈ Finset.range 39, infErrTerm 2 k by rw [hdata]] at hc
  exact laguerre_viol_of_int_bounds _ _ _ _ _ _ _ _ _ (10 ^ 18) (by positivity)
    hb0 hb1 hb2 hc.1 hc.2.1 hc.2.2

/-- **Main Theorem 3 (`MainTheorem3Spec`):** Complete proof assembling `(3a)`–`(3f)`. -/
theorem mainTheorem3_proved : MainTheorem3Spec :=
  ⟨hStarPoly_binomial_basis,
   fun _ _ cls => rank2Indep_ehrhart_and_hStar cls,
   fun _ _ cls => rank2AddFree_bridge cls,
   fun _ _ cls => rank2IncrClass_bridge cls,
   concrete_disproof_3e,
   infinite_disproof_3f⟩

end

end PreorderFilter

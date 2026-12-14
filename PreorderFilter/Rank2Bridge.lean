module

public import Mathlib.Tactic
public import PreorderFilter.Statement

/-!
# Preorder-Filter Polytopes — Module 6: Rank-2 Matroid Independence–Base Bridge

Proves the structural core of `MainTheorem3Spec` (`(3a)`–`(3d)`):
1. Exact binomial-basis characterization `(3a)` and uniqueness of `hStarPoly d p`.
2. Pure `ℕ` Chu–Vandermonde and Pascal-telescoping identities linking lattice counts to
   `rank2IndepHStarCoeff`.
3. Genuine Edmonds `IntegralPolymatroid.Valid` proof, disjoint-complement lattice-point
   counts for `rank2IndepPolytope` and `rank2BasePolytope`, exact degree `natDegree = n`
   via strict superadditivity of binomial tail sums (`s ≥ 2` for `I(M)`, connected `s ≥ 3`
   for `B(M)`), closed-form `h*(I(M))` `(3b)`, free-element bridge `(3c)`, and connected
   parallel-class increment bridge `(3d)` (contrasting with Fu `arXiv:2609.37439v2` base polytopes).
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Binomial Basis Polynomials, Finite Differences, & `hStarPoly` Characterization `(3a)` -/

/-- The binomial basis polynomial $\binom{X + d - k}{d} = \frac{1}{d!}\prod_{r=0}^{d-1}(X + d - k - r) \in \mathbb{Q}[X]$. -/
noncomputable def binomBasisPoly (d k : ℕ) : Polynomial ℚ :=
  C ((Nat.factorial d : ℚ)⁻¹) *
    ∏ r ∈ Finset.range d, (X + C ((d - r : ℕ) : ℚ) - C (k : ℚ))

lemma binomBasisPoly_natDegree_le (d k : ℕ) : (binomBasisPoly d k).natDegree ≤ d := by
  unfold binomBasisPoly
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc
    ∑ r ∈ Finset.range d, (X + C ((d - r : ℕ) : ℚ) - C (k : ℚ)).natDegree
      ≤ ∑ _r ∈ Finset.range d, 1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hlin : X + C ((d - r : ℕ) : ℚ) - C (k : ℚ) =
            X + C (((d - r : ℕ) : ℚ) - (k : ℚ)) := by
          rw [map_sub]; ring
        rw [hlin]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
    _ = d := by simp

lemma binomBasisPoly_eval_nat (d k t : ℕ) (hk : k ≤ d) :
    (binomBasisPoly d k).eval (t : ℚ) = (Nat.choose (t + d - k) d : ℚ) := by
  unfold binomBasisPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hfact_ne : (Nat.factorial d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  by_cases htk : t < k
  · have hlt : t + d - k < d := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    have hmem : d - (k - t) ∈ Finset.range d := by
      rw [Finset.mem_range]; omega
    have hzero : ∏ r ∈ Finset.range d,
        Polynomial.eval (t : ℚ) (X + C ((d - r : ℕ) : ℚ) - C (k : ℚ)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have h1 : d - (d - (k - t)) = k - t := by omega
      rw [h1, Nat.cast_sub (le_of_lt htk)]
      ring
    rw [hzero, mul_zero]
  · push Not at htk
    have hdesc : ∏ r ∈ Finset.range d,
        Polynomial.eval (t : ℚ) (X + C ((d - r : ℕ) : ℚ) - C (k : ℚ)) =
        (Nat.descFactorial (t + d - k) d : ℚ) := by
      have hprod_eq : ∏ r ∈ Finset.range d,
          Polynomial.eval (t : ℚ) (X + C ((d - r : ℕ) : ℚ) - C (k : ℚ)) =
          ∏ r ∈ Finset.range d, ((t + d - k - r : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        have hle1 : r ≤ t + d - k := by omega
        have hle2 : k ≤ t + d := by omega
        have hle3 : r ≤ d := le_of_lt hr
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_sub hle3]
        ring
      rw [hprod_eq, ← Nat.cast_prod]
      congr 1
      have hdesc_prod : ∀ m n : ℕ, ∏ r ∈ Finset.range n, (m - r) = Nat.descFactorial m n := by
        intro m n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
      exact hdesc_prod (t + d - k) d
    rw [hdesc]
    have hch : (Nat.choose (t + d - k) d : ℚ) * (Nat.factorial d : ℚ) =
        (Nat.descFactorial (t + d - k) d : ℚ) := by
      have hnat := Nat.descFactorial_eq_factorial_mul_choose (t + d - k) d
      have hcast : (Nat.descFactorial (t + d - k) d : ℚ) =
          (Nat.factorial d : ℚ) * (Nat.choose (t + d - k) d : ℚ) := by exact_mod_cast hnat
      linarith
    rw [← hch]
    field_simp [hfact_ne]

/-- Forward difference of a polynomial lowers its degree by at least 1. -/
lemma poly_comp_add_one_sub_natDegree_le (p : Polynomial ℚ) (d : ℕ) (hp : p.natDegree ≤ d + 1) :
    (p.comp (X + 1) - p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hcomp : (p.comp (X + 1)).coeff m =
      ∑ k ∈ Finset.range (d + 2), p.coeff k * (Nat.choose k m : ℚ) := by
    have hpeq : p = ∑ k ∈ Finset.range (d + 2), C (p.coeff k) * X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < d + 2)
    conv_lhs => rw [hpeq]
    rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_C_mul]
    congr 1
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, one_pow, mul_one]
    rw [Finset.sum_eq_single m]
    · simp [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    · intro j _ hjm
      rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      simp [hjm.symm]
    · intro hm_not
      rw [Finset.mem_range, not_lt] at hm_not
      simp [Nat.choose_eq_zero_of_lt (by omega : k < m)]
  rw [Polynomial.coeff_sub, hcomp]
  by_cases hmd : m = d + 1
  · subst hmd
    rw [Finset.sum_eq_single (d + 1)]
    · simp
    · intro k hk hkne
      rw [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hgt : d + 1 < m := by omega
    have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0, sub_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- The `(d + 1)`-th alternating binomial difference of any polynomial of degree `≤ d` vanishes. -/
lemma alt_sum_choose_poly_eq_zero :
    ∀ (d : ℕ) (p : Polynomial ℚ), p.natDegree ≤ d →
      ∑ m ∈ Finset.range (d + 2), (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * p.eval (m : ℚ) = 0
  | 0, p, hp => by
    have hpc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    rw [hpc]
    simp [Finset.sum_range_succ]
  | d + 1, p, hp => by
    let q : Polynomial ℚ := p.comp (X + 1) - p
    have hq_deg : q.natDegree ≤ d := poly_comp_add_one_sub_natDegree_le p d hp
    have ih := alt_sum_choose_poly_eq_zero d q hq_deg
    have hq_eval : ∀ m : ℕ, q.eval (m : ℚ) = p.eval ((m + 1 : ℕ) : ℚ) - p.eval (m : ℚ) := by
      intro m
      simp [q, Polynomial.eval_sub, Polynomial.eval_comp, Nat.cast_add]
    have hsplit :
        ∑ m ∈ Finset.range (d + 3),
          (-1 : ℚ) ^ m * (Nat.choose (d + 2) m : ℚ) * p.eval (m : ℚ) =
        -(∑ m ∈ Finset.range (d + 2),
          (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * q.eval (m : ℚ)) := by
      have h1 :
          ∑ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * q.eval (m : ℚ) =
          (∑ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * p.eval ((m + 1 : ℕ) : ℚ)) -
          (∑ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * p.eval (m : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hq_eval m]; ring
      rw [h1, neg_sub]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero]
      have htail :
          ∑ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ (m + 1) * (Nat.choose (d + 2) (m + 1) : ℚ) * p.eval ((m + 1 : ℕ) : ℚ) =
          -(∑ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * p.eval ((m + 1 : ℕ) : ℚ)) +
          (∑ m ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (m + 1) * (Nat.choose (d + 1) (m + 1) : ℚ) * p.eval ((m + 1 : ℕ) : ℚ)) := by
        have hstep : ∀ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ (m + 1) * (Nat.choose (d + 2) (m + 1) : ℚ) * p.eval ((m + 1 : ℕ) : ℚ) =
            -((-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * p.eval ((m + 1 : ℕ) : ℚ)) +
            (-1 : ℚ) ^ (m + 1) * (Nat.choose (d + 1) (m + 1) : ℚ) * p.eval ((m + 1 : ℕ) : ℚ) := by
          intro m _
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        ring
      rw [htail]
      have hzero_split :
          ∑ m ∈ Finset.range (d + 2),
            (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * p.eval (m : ℚ) =
          p.eval 0 + ∑ m ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (m + 1) * (Nat.choose (d + 1) (m + 1) : ℚ) * p.eval ((m + 1 : ℕ) : ℚ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      rw [hzero_split]
      ring
    rw [hsplit, ih, neg_zero]

/-- Exact binomial inversion identity underlying `hStarPoly`:
$\sum_{m=0}^{N} (-1)^m \binom{d+1}{m} \binom{N - m + d}{d} = \delta_{N, 0}$. -/
lemma alt_sum_choose_choose_eq_ite (d N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * (Nat.choose (N - m + d) d : ℚ) =
    if N = 0 then 1 else 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp [hN]
    let P : Polynomial ℚ :=
      C ((Nat.factorial d : ℚ)⁻¹) *
        ∏ r ∈ Finset.range d, (C ((N + d - r : ℕ) : ℚ) - X)
    have hP_deg : P.natDegree ≤ d := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc
        ∑ r ∈ Finset.range d, (C ((N + d - r : ℕ) : ℚ) - X).natDegree
          ≤ ∑ _r ∈ Finset.range d, 1 := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
        _ = d := by simp
    have hP_eval_le : ∀ m : ℕ, m ≤ N → P.eval (m : ℚ) = (Nat.choose (N - m + d) d : ℚ) := by
      intro m hm
      unfold P
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hfact_ne : (Nat.factorial d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hprod : ∏ r ∈ Finset.range d, Polynomial.eval (m : ℚ) (C ((N + d - r : ℕ) : ℚ) - X) =
          (Nat.descFactorial (N - m + d) d : ℚ) := by
        have h1 : ∏ r ∈ Finset.range d, Polynomial.eval (m : ℚ) (C ((N + d - r : ℕ) : ℚ) - X) =
            ∏ r ∈ Finset.range d, ((N - m + d - r : ℕ) : ℚ) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          have hle1 : r ≤ N - m + d := by omega
          have hle2 : r ≤ N + d := by omega
          rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_sub hm, Nat.cast_sub hle2, Nat.cast_add]
          ring
        rw [h1, ← Nat.cast_prod]
        congr 1
        have hdesc : ∀ a b : ℕ, ∏ r ∈ Finset.range b, (a - r) = Nat.descFactorial a b := by
          intro a b
          induction b with
          | zero => simp
          | succ b ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
        exact hdesc (N - m + d) d
      rw [hprod]
      have hch : (Nat.choose (N - m + d) d : ℚ) * (Nat.factorial d : ℚ) =
          (Nat.descFactorial (N - m + d) d : ℚ) := by
        have hnat := Nat.descFactorial_eq_factorial_mul_choose (N - m + d) d
        have hcast : (Nat.descFactorial (N - m + d) d : ℚ) =
            (Nat.factorial d : ℚ) * (Nat.choose (N - m + d) d : ℚ) := by exact_mod_cast hnat
        linarith
      rw [← hch]; field_simp [hfact_ne]
    have hP_eval_zero : ∀ m : ℕ, N < m → m ≤ d + 1 → P.eval (m : ℚ) = 0 := by
      intro m hNm hmd
      unfold P
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hmem : N + d - m ∈ Finset.range d := by
        rw [Finset.mem_range]; omega
      have hzero : ∏ r ∈ Finset.range d, Polynomial.eval (m : ℚ) (C ((N + d - r : ℕ) : ℚ) - X) = 0 := by
        refine Finset.prod_eq_zero hmem ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : N + d - (N + d - m) = m := by omega
        rw [h1, sub_self]
      rw [hzero, mul_zero]
    have hzero := alt_sum_choose_poly_eq_zero d P hP_deg
    have hstep1 :
        ∑ m ∈ Finset.range (N + 1),
          (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * (Nat.choose (N - m + d) d : ℚ) =
        ∑ m ∈ Finset.range (N + 1),
          (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) * P.eval (m : ℚ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [hP_eval_le m (by omega)]
    rw [hstep1]
    by_cases hNd : N ≤ d + 1
    · rw [← hzero]
      refine Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ d + 2)) fun m hm hnot => ?_
      rw [Finset.mem_range] at hm hnot
      rw [hP_eval_zero m (by omega) (by omega), mul_zero]
    · push Not at hNd
      rw [← hzero]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : d + 2 ≤ N + 1)) fun m hm hnot => ?_
      rw [Finset.mem_range] at hm hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- Extract the `j`-th coefficient of `hStarPoly d p` for `j ≤ d`. -/
lemma hStarPoly_coeff (d : ℕ) (p : Polynomial ℚ) (j : ℕ) (hj : j ≤ d) :
    (hStarPoly d p).coeff j =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) * p.eval (i : ℚ) := by
  unfold hStarPoly
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
  · intro b _ hbj
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    intro h; exact absurd h.symm hbj
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma hStarPoly_natDegree_le (d : ℕ) (p : Polynomial ℚ) : (hStarPoly d p).natDegree ≤ d := by
  unfold hStarPoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun j hj => ?_⟩
  rw [Finset.mem_range] at hj
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

/-- Uniqueness of `hStarPoly`: if a polynomial `p` evaluates to a binomial-basis linear
combination with coefficients `c 0, ..., c d` at every `t ∈ ℕ`, then `hStarPoly d p = ∑ c_j X^j`. -/
theorem hStarPoly_eq_of_binom_eval (d : ℕ) (p : Polynomial ℚ) (c : ℕ → ℚ)
    (heval : ∀ t : ℕ, p.eval (t : ℚ) =
      ∑ k ∈ Finset.range (d + 1), c k * (Nat.choose (t + d - k) d : ℚ)) :
    hStarPoly d p = ∑ j ∈ Finset.range (d + 1), C (c j) * X ^ j := by
  ext j
  by_cases hj : j ≤ d
  · rw [hStarPoly_coeff d p j hj]
    have hrhs : (∑ r ∈ Finset.range (d + 1), C (c r) * X ^ r).coeff j = c j := by
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro r _ hrj
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
        intro h; exact absurd h.symm hrj
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hrhs]
    have hsub :
        ∑ i ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) * p.eval (i : ℚ) =
        ∑ k ∈ Finset.range (d + 1), c k *
          ∑ i ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
              (Nat.choose (i + d - k) d : ℚ) := by
      calc
        ∑ i ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) * p.eval (i : ℚ)
          = ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (d + 1),
              c k * ((-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                (Nat.choose (i + d - k) d : ℚ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [heval i, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (j + 1),
              c k * ((-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                (Nat.choose (i + d - k) d : ℚ)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
    rw [hsub, Finset.sum_eq_single j]
    · have hinner :
          ∑ i ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
              (Nat.choose (i + d - j) d : ℚ) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i hi hij
          rw [Finset.mem_range] at hi
          have hlt : i + d - j < d := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hinner, mul_one]
    · intro k hk hkj
      rw [Finset.mem_range] at hk
      by_cases hlt : j < k
      · have hzero :
            ∑ i ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                (Nat.choose (i + d - k) d : ℚ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega : i + d - k < d), Nat.cast_zero, mul_zero]
        rw [hzero, mul_zero]
      · have hkj_lt : k < j := by omega
        have hsub_icc : Finset.Icc k j ⊆ Finset.range (j + 1) := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]; omega
        have hfilter :
            ∑ i ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                (Nat.choose (i + d - k) d : ℚ) =
            ∑ i ∈ Finset.Icc k j,
              (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                (Nat.choose (i + d - k) d : ℚ) := by
          symm
          refine Finset.sum_subset hsub_icc fun i hi hnot => ?_
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc] at hnot
          have hik : i < k := by omega
          rw [Nat.choose_eq_zero_of_lt (by omega : i + d - k < d), Nat.cast_zero, mul_zero]
        have hreindex :
            ∑ i ∈ Finset.Icc k j,
              (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                (Nat.choose (i + d - k) d : ℚ) =
            ∑ m ∈ Finset.range (j - k + 1),
              (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) *
                (Nat.choose ((j - k) - m + d) d : ℚ) := by
          refine Finset.sum_bij'
            (fun i _ => j - i) (fun m _ => j - m)
            (fun i hi => by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
            (fun m hm => by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
            (fun i hi => by rw [Finset.mem_Icc] at hi; omega)
            (fun m hm => by rw [Finset.mem_range] at hm; omega)
            (fun i hi => by
              rw [Finset.mem_Icc] at hi
              have harg : i + d - k = (j - k) - (j - i) + d := by omega
              rw [harg])
        rw [hfilter, hreindex, alt_sum_choose_choose_eq_ite d (j - k)]
        simp [show j - k ≠ 0 by omega]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have h1 : (hStarPoly d p).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hStarPoly_natDegree_le d p) (by omega))
    have h2 : (∑ r ∈ Finset.range (d + 1), C (c r) * X ^ r).coeff j = 0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h; omega
    rw [h1, h2]

/-- **Main Theorem 3 (3a):** Exact binomial-basis characterization of `hStarPoly d p`
for every polynomial `p : Polynomial ℚ` of degree `≤ d`. -/
theorem hStarPoly_binomial_basis (d : ℕ) (p : Polynomial ℚ) (hp : p.natDegree ≤ d) (t : ℕ) :
    p.eval (t : ℚ) =
      ∑ j ∈ Finset.range (d + 1),
        (hStarPoly d p).coeff j * (Nat.choose (t + d - j) d : ℚ) := by
  let q : Polynomial ℚ :=
    ∑ j ∈ Finset.range (d + 1), C ((hStarPoly d p).coeff j) * binomBasisPoly d j
  have hq_deg : q.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun j _ => ?_⟩
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (binomBasisPoly_natDegree_le d j)
  have hq_eval : ∀ u : ℕ, q.eval (u : ℚ) =
      ∑ j ∈ Finset.range (d + 1),
        (hStarPoly d p).coeff j * (Nat.choose (u + d - j) d : ℚ) := by
    intro u
    change (Polynomial.evalRingHom (u : ℚ)) q = _
    simp only [q, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [binomBasisPoly_eval_nat d j u (by omega)]
  have hagree : ∀ u ∈ Finset.range (d + 1), q.eval (u : ℚ) = p.eval (u : ℚ) := by
    intro u hu
    rw [Finset.mem_range] at hu
    rw [hq_eval u]
    have htrunc :
        ∑ j ∈ Finset.range (d + 1),
          (hStarPoly d p).coeff j * (Nat.choose (u + d - j) d : ℚ) =
        ∑ j ∈ Finset.range (u + 1),
          (hStarPoly d p).coeff j * (Nat.choose (u + d - j) d : ℚ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : u + 1 ≤ d + 1)) fun j hj hnot => ?_
      rw [Finset.mem_range] at hj hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : u + d - j < d), Nat.cast_zero, mul_zero]
    rw [htrunc]
    have hexpand :
        ∑ j ∈ Finset.range (u + 1),
          (hStarPoly d p).coeff j * (Nat.choose (u + d - j) d : ℚ) =
        ∑ i ∈ Finset.range (u + 1), p.eval (i : ℚ) *
          ∑ j ∈ Finset.Icc i u,
            (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
              (Nat.choose (u + d - j) d : ℚ) := by
      calc
        ∑ j ∈ Finset.range (u + 1),
            (hStarPoly d p).coeff j * (Nat.choose (u + d - j) d : ℚ)
          = ∑ j ∈ Finset.range (u + 1), ∑ i ∈ Finset.range (u + 1),
              if i ≤ j then
                p.eval (i : ℚ) *
                  ((-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                    (Nat.choose (u + d - j) d : ℚ))
              else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [hStarPoly_coeff d p j (by omega), Finset.sum_mul]
            symm
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range (u + 1)).filter (fun i => i ≤ j) = Finset.range (j + 1) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ Finset.range (u + 1), ∑ j ∈ Finset.range (u + 1),
              if i ≤ j then
                p.eval (i : ℚ) *
                  ((-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
                    (Nat.choose (u + d - j) d : ℚ))
              else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have hfilt : (Finset.range (u + 1)).filter (fun j => i ≤ j) = Finset.Icc i u := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
            rw [hfilt]
    rw [hexpand, Finset.sum_eq_single u]
    · simp
    · intro i hi hiu
      rw [Finset.mem_range] at hi
      have hre :
          ∑ j ∈ Finset.Icc i u,
            (-1 : ℚ) ^ (j - i) * (Nat.choose (d + 1) (j - i) : ℚ) *
              (Nat.choose (u + d - j) d : ℚ) =
          ∑ m ∈ Finset.range (u - i + 1),
            (-1 : ℚ) ^ m * (Nat.choose (d + 1) m : ℚ) *
              (Nat.choose ((u - i) - m + d) d : ℚ) := by
        refine Finset.sum_bij'
          (fun j _ => j - i) (fun m _ => i + m)
          (fun j hj => by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
          (fun m hm => by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
          (fun j hj => by rw [Finset.mem_Icc] at hj; omega)
          (fun m hm => by rw [Finset.mem_range] at hm; omega)
          (fun j hj => by
            rw [Finset.mem_Icc] at hj
            have harg : u + d - j = (u - i) - (j - i) + d := by omega
            rw [harg])
      rw [hre, alt_sum_choose_choose_eq_ite d (u - i)]
      simp [show u - i ≠ 0 by omega]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hpq : p = q := by
    by_contra hne
    have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (p - q).natDegree ≤ d :=
      le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq_deg)
    let S : Finset ℚ := (Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)
    have hS_sub : S ⊆ (p - q).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hagree u hu, sub_self]
    have hcard : d + 1 ≤ (p - q).natDegree := by
      calc
        d + 1 = S.card := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
    omega
  conv_lhs => rw [hpq]
  exact hq_eval t

/-! ### 2. Pure `ℕ` Binomial Identities (Even/Odd `h*`, 4-Line Chu–Vandermonde, & Pascal Telescoping) -/

/-- Simultaneous even/odd binomial-basis expansion of $\binom{2t + n}{n}$ and $\binom{2t + 1 + n}{n}$. -/
lemma choose_even_odd_binom_basis :
    ∀ n t : ℕ,
      Nat.choose (2 * t + n) n =
        ∑ r ∈ Finset.range (n + 1), Nat.choose (n + 1) (2 * r) * Nat.choose (t + n - r) n ∧
      Nat.choose (2 * t + 1 + n) n =
        ∑ r ∈ Finset.range (n + 1), Nat.choose (n + 1) (2 * r + 1) * Nat.choose (t + n - r) n
  | 0, t => by simp
  | n + 1, t => by
    induction t with
    | zero =>
      constructor
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro r _ hr0
          rw [Nat.choose_eq_zero_of_lt (by omega : 0 + (n + 1) - r < n + 1), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [Finset.sum_eq_single 0]
        · simp only [Nat.zero_add, Nat.sub_zero, Nat.choose_self, mul_one, mul_zero]
          rw [show 1 + (n + 1) = (n + 1) + 1 by omega, Nat.choose_succ_self_right,
            Nat.choose_one_right]
        · intro r _ hr0
          rw [Nat.choose_eq_zero_of_lt (by omega : 0 + (n + 1) - r < n + 1), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ t ih =>
      have h_prev_n := choose_even_odd_binom_basis n t
      have h_next_n := choose_even_odd_binom_basis n (t + 1)
      have h_step_even :
          ∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r) * Nat.choose (t + 1 + (n + 1) - r) (n + 1) =
          (∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r) * Nat.choose (t + (n + 1) - r) (n + 1)) +
          ∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r) * Nat.choose (t + (n + 1) - r) n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hsub : t + 1 + (n + 1) - r = (t + (n + 1) - r) + 1 := by omega
        rw [hsub]
        have hpas : Nat.choose ((t + (n + 1) - r) + 1) (n + 1) =
            Nat.choose (t + (n + 1) - r) n + Nat.choose (t + (n + 1) - r) (n + 1) :=
          Nat.choose_succ_succ _ _
        rw [hpas]
        ring
      have h_split_even :
          ∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r) * Nat.choose (t + (n + 1) - r) n =
          (∑ r ∈ Finset.range (n + 1),
            Nat.choose (n + 1) (2 * r) * Nat.choose (t + 1 + n - r) n) +
          ∑ r ∈ Finset.range (n + 1),
            Nat.choose (n + 1) (2 * r + 1) * Nat.choose (t + n - r) n := by
        rw [Finset.sum_range_succ']
        simp only [mul_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero]
        have htail :
            ∑ r ∈ Finset.range (n + 1),
              Nat.choose (n + 2) (2 * (r + 1)) * Nat.choose (t + (n + 1) - (r + 1)) n =
            (∑ r ∈ Finset.range (n + 1),
              Nat.choose (n + 1) (2 * r + 1) * Nat.choose (t + n - r) n) +
            ∑ r ∈ Finset.range (n + 1),
              Nat.choose (n + 1) (2 * (r + 1)) * Nat.choose (t + 1 + n - (r + 1)) n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
          have ha1 : t + (n + 1) - (r + 1) = t + n - r := by omega
          have ha2 : t + 1 + n - (r + 1) = t + n - r := by omega
          rw [ha1, ha2, h2, Nat.choose_succ_succ, add_mul]
        rw [htail]
        have hsum1 :
            ∑ r ∈ Finset.range (n + 1),
              Nat.choose (n + 1) (2 * r) * Nat.choose (t + 1 + n - r) n =
            Nat.choose (t + (n + 1)) n +
            ∑ r ∈ Finset.range (n + 1),
              Nat.choose (n + 1) (2 * (r + 1)) * Nat.choose (t + 1 + n - (r + 1)) n := by
          have hr_ext :
              ∑ r ∈ Finset.range (n + 2),
                Nat.choose (n + 1) (2 * r) * Nat.choose (t + 1 + n - r) n =
              ∑ r ∈ Finset.range (n + 1),
                Nat.choose (n + 1) (2 * r) * Nat.choose (t + 1 + n - r) n := by
            rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n + 1 < 2 * (n + 1)),
              zero_mul, add_zero]
          rw [← hr_ext, Finset.sum_range_succ']
          simp only [mul_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero]
          have harg : t + 1 + n = t + (n + 1) := by omega
          rw [harg, add_comm]
        omega
      have h_step_odd :
          ∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r + 1) * Nat.choose (t + 1 + (n + 1) - r) (n + 1) =
          (∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r + 1) * Nat.choose (t + (n + 1) - r) (n + 1)) +
          ∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r + 1) * Nat.choose (t + (n + 1) - r) n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hsub : t + 1 + (n + 1) - r = (t + (n + 1) - r) + 1 := by omega
        rw [hsub]
        have hpas : Nat.choose ((t + (n + 1) - r) + 1) (n + 1) =
            Nat.choose (t + (n + 1) - r) n + Nat.choose (t + (n + 1) - r) (n + 1) :=
          Nat.choose_succ_succ _ _
        rw [hpas]
        ring
      have h_split_odd :
          ∑ r ∈ Finset.range (n + 2),
            Nat.choose (n + 2) (2 * r + 1) * Nat.choose (t + (n + 1) - r) n =
          (∑ r ∈ Finset.range (n + 1),
            Nat.choose (n + 1) (2 * r) * Nat.choose (t + 1 + n - r) n) +
          ∑ r ∈ Finset.range (n + 1),
            Nat.choose (n + 1) (2 * r + 1) * Nat.choose (t + 1 + n - r) n := by
        have hdrop :
            ∑ r ∈ Finset.range (n + 2),
              Nat.choose (n + 2) (2 * r + 1) * Nat.choose (t + (n + 1) - r) n =
            ∑ r ∈ Finset.range (n + 1),
              Nat.choose (n + 2) (2 * r + 1) * Nat.choose (t + (n + 1) - r) n := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n + 2 < 2 * (n + 1) + 1),
            zero_mul, add_zero]
        rw [hdrop, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have harg : t + (n + 1) - r = t + 1 + n - r := by omega
        rw [harg, Nat.choose_succ_succ, add_mul]
      constructor
      · rw [h_step_even, h_split_even, ← ih.1, ← h_next_n.1, ← h_prev_n.2]
        have h1 : 2 * (t + 1) + (n + 1) = (2 * t + 1 + n + 1) + 1 := by omega
        have h2 : 2 * t + 1 + n + 1 = (2 * t + (n + 1)) + 1 := by omega
        have h3 : 2 * (t + 1) + n = 2 * t + 1 + n + 1 := by omega
        rw [h1, Nat.choose_succ_succ, h2, Nat.choose_succ_succ, ← h2, ← h3]
        have h4 : 2 * t + (n + 1) = 2 * t + 1 + n := by omega
        rw [h4]; ring
      · rw [h_step_odd, h_split_odd, ← ih.2, ← h_next_n.1, ← h_next_n.2]
        have h1 : 2 * (t + 1) + 1 + (n + 1) = (2 * (t + 1) + n + 1) + 1 := by omega
        have h2 : 2 * (t + 1) + n + 1 = (2 * t + 1 + (n + 1)) + 1 := by omega
        have h3 : 2 * (t + 1) + 1 + n = 2 * (t + 1) + n + 1 := by omega
        rw [h1, Nat.choose_succ_succ, h2, Nat.choose_succ_succ, ← h2, ← h3]
        have h4 : 2 * t + 1 + (n + 1) = 2 * (t + 1) + n := by omega
        rw [h4]; ring

/-- Absorption identity without side conditions:
$\binom{a + b}{b}\binom{a}{c} = \binom{a + b}{b + c}\binom{b + c}{b}$. -/
lemma choose_mul_choose_absorb (a b c : ℕ) :
    Nat.choose (a + b) b * Nat.choose a c =
      Nat.choose (a + b) (b + c) * Nat.choose (b + c) b := by
  by_cases hca : c ≤ a
  · have h1 := Nat.choose_mul (n := a + b) (k := b + c) (s := b) (by omega)
    have h2 : a + b - b = a := by omega
    have h3 : b + c - b = c := by omega
    rw [h2, h3] at h1
    linarith
  · push Not at hca
    rw [Nat.choose_eq_zero_of_lt hca, Nat.choose_eq_zero_of_lt (by omega : a + b < b + c),
      mul_zero, zero_mul]

/-- 4-line Chu–Vandermonde identity:
$\binom{t + c}{c}\binom{t + k}{k + 1} = \sum_{j=0}^{c} \binom{c+1}{j+1}\binom{k}{j}\binom{t+c+k-j}{c+k+1}$. -/
lemma choose_mul_choose_shift_eq_sum (c k t : ℕ) :
    Nat.choose (t + c) c * Nat.choose (t + k) (k + 1) =
      ∑ j ∈ Finset.range (c + 1),
        Nat.choose (c + 1) (j + 1) * Nat.choose k j *
          Nat.choose (t + c + k - j) (c + k + 1) := by
  cases t with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega : k < k + 1), mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : c + k - j < c + k + 1), mul_zero]
  | succ s =>
    have hstep1 : Nat.choose (s + 1 + c) c =
        ∑ v ∈ Finset.range (c + 1), Nat.choose (c + 1) (c - v) * Nat.choose s v := by
      have hcv := Nat.add_choose_eq (c + 1) s c
      have harg : c + 1 + s = s + 1 + c := by omega
      rw [harg] at hcv
      rw [hcv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => Nat.choose (c + 1) x * Nat.choose s y)]
      refine Finset.sum_bij' (fun x _ => c - x) (fun v _ => c - v)
        (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega)
        (fun v hv => by rw [Finset.mem_range] at hv ⊢; omega)
        (fun x hx => by rw [Finset.mem_range] at hx; omega)
        (fun v hv => by rw [Finset.mem_range] at hv; omega)
        (fun x hx => by rw [Finset.mem_range] at hx; simp [show c - (c - x) = x by omega])
    have hstep2 :
        Nat.choose (s + 1 + c) c * Nat.choose (s + 1 + k) (k + 1) =
        ∑ v ∈ Finset.range (c + 1),
          Nat.choose (c + 1) (c - v) *
            Nat.choose (s + 1 + k) (k + 1 + v) * Nat.choose (k + 1 + v) (k + 1) := by
      rw [hstep1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hab := choose_mul_choose_absorb s (k + 1) v
      have harg : s + (k + 1) = s + 1 + k := by omega
      rw [harg] at hab
      calc
        Nat.choose (c + 1) (c - v) * Nat.choose s v * Nat.choose (s + 1 + k) (k + 1)
          = Nat.choose (c + 1) (c - v) * (Nat.choose (s + 1 + k) (k + 1) * Nat.choose s v) := by ring
        _ = Nat.choose (c + 1) (c - v) * (Nat.choose (s + 1 + k) (k + 1 + v) * Nat.choose (k + 1 + v) (k + 1)) := by
            rw [hab]
        _ = _ := by ring
    have hstep3 : ∀ v ∈ Finset.range (c + 1),
        Nat.choose (k + 1 + v) (k + 1) =
          ∑ j ∈ Finset.range (c + 1), Nat.choose k j * Nat.choose (v + 1) (j + 1) := by
      intro v hv
      rw [Finset.mem_range] at hv
      have hcv := Nat.add_choose_eq k (v + 1) (k + 1)
      have harg : k + (v + 1) = k + 1 + v := by omega
      rw [harg] at hcv
      rw [hcv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => Nat.choose k x * Nat.choose (v + 1) y)]
      have hsub_range :
          ∑ x ∈ Finset.range (k + 2), Nat.choose k x * Nat.choose (v + 1) (k + 1 - x) =
          ∑ j ∈ Finset.range (v + 1), Nat.choose k j * Nat.choose (v + 1) (j + 1) := by
        have hdrop :
            ∑ x ∈ Finset.range (k + 2), Nat.choose k x * Nat.choose (v + 1) (k + 1 - x) =
            ∑ x ∈ Finset.range (k + 1), Nat.choose k x * Nat.choose (v + 1) (k + 1 - x) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k < k + 1), zero_mul, add_zero]
        rw [hdrop]
        have hflip :
            ∑ x ∈ Finset.range (k + 1), Nat.choose k x * Nat.choose (v + 1) (k + 1 - x) =
            ∑ j ∈ Finset.range (k + 1), Nat.choose k j * Nat.choose (v + 1) (j + 1) := by
          refine Finset.sum_bij' (fun x _ => k - x) (fun j _ => k - j)
            (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega)
            (fun j hj => by rw [Finset.mem_range] at hj ⊢; omega)
            (fun x hx => by rw [Finset.mem_range] at hx; omega)
            (fun j hj => by rw [Finset.mem_range] at hj; omega)
            (fun x hx => by
              rw [Finset.mem_range] at hx
              rw [Nat.choose_symm (by omega : x ≤ k)]
              congr 2; omega)
        rw [hflip]
        by_cases hkv : k ≤ v
        · refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ v + 1)) fun j hj hnot => ?_
          rw [Finset.mem_range] at hj hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : k < j), zero_mul]
        · symm
          refine Finset.sum_subset (Finset.range_mono (by omega : v + 1 ≤ k + 1)) fun j hj hnot => ?_
          rw [Finset.mem_range] at hj hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : v + 1 < j + 1), mul_zero]
      rw [hsub_range]
      refine Finset.sum_subset (Finset.range_mono (by omega : v + 1 ≤ c + 1)) fun j hj hnot => ?_
      rw [Finset.mem_range] at hj hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : v + 1 < j + 1), mul_zero]
    have hstep4 : ∀ v ∈ Finset.range (c + 1), ∀ j ∈ Finset.range (c + 1),
        Nat.choose (c + 1) (c - v) * Nat.choose (v + 1) (j + 1) =
          Nat.choose (c + 1) (j + 1) * Nat.choose (c - j) (c - v) := by
      intro v hv j hj
      rw [Finset.mem_range] at hv hj
      have hab := choose_mul_choose_absorb (v + 1) (c - v) (j + 1)
      have harg1 : v + 1 + (c - v) = c + 1 := by omega
      rw [harg1] at hab
      by_cases hjv : j ≤ v
      · have h2 := choose_mul_choose_absorb (c - j) (j + 1) (c - v)
        have harg2 : c - j + (j + 1) = c + 1 := by omega
        have harg3 : j + 1 + (c - v) = c - v + (j + 1) := by omega
        rw [harg2, harg3] at h2
        have hsym2 : Nat.choose (c - v + (j + 1)) (c - v) = Nat.choose (c - v + (j + 1)) (j + 1) :=
          Nat.choose_symm_add
        rw [hab, hsym2, ← h2]
      · push Not at hjv
        rw [Nat.choose_eq_zero_of_lt (by omega : v + 1 < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : c - j < c - v), mul_zero, mul_zero]
    rw [hstep2]
    calc
      ∑ v ∈ Finset.range (c + 1),
          Nat.choose (c + 1) (c - v) *
            Nat.choose (s + 1 + k) (k + 1 + v) * Nat.choose (k + 1 + v) (k + 1)
        = ∑ v ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (c + 1),
            Nat.choose (c + 1) (j + 1) * Nat.choose k j *
              (Nat.choose (c - j) (c - v) * Nat.choose (s + 1 + k) (k + 1 + v)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hstep3 v hv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have h4 := hstep4 v hv j hj
          calc
            Nat.choose (c + 1) (c - v) * Nat.choose (s + 1 + k) (k + 1 + v) *
                (Nat.choose k j * Nat.choose (v + 1) (j + 1))
              = (Nat.choose (c + 1) (c - v) * Nat.choose (v + 1) (j + 1)) *
                  Nat.choose k j * Nat.choose (s + 1 + k) (k + 1 + v) := by ring
            _ = _ := by rw [h4]; ring
      _ = ∑ j ∈ Finset.range (c + 1), ∑ v ∈ Finset.range (c + 1),
            Nat.choose (c + 1) (j + 1) * Nat.choose k j *
              (Nat.choose (c - j) (c - v) * Nat.choose (s + 1 + k) (k + 1 + v)) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (c + 1),
            Nat.choose (c + 1) (j + 1) * Nat.choose k j *
              Nat.choose (s + 1 + c + k - j) (c + k + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [← Finset.mul_sum]
          congr 1
          have hcv := Nat.add_choose_eq (c - j) (s + 1 + k) (c + k + 1)
          have harg : c - j + (s + 1 + k) = s + 1 + c + k - j := by omega
          rw [harg] at hcv
          rw [hcv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y => Nat.choose (c - j) x * Nat.choose (s + 1 + k) y)]
          have htrunc :
              ∑ x ∈ Finset.range (c + k + 2),
                Nat.choose (c - j) x * Nat.choose (s + 1 + k) (c + k + 1 - x) =
              ∑ x ∈ Finset.range (c + 1),
                Nat.choose (c - j) x * Nat.choose (s + 1 + k) (c + k + 1 - x) := by
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega : c + 1 ≤ c + k + 2))
              fun x hx hnot => ?_
            rw [Finset.mem_range] at hx hnot
            rw [Nat.choose_eq_zero_of_lt (by omega : c - j < x), zero_mul]
          rw [htrunc]
          refine Finset.sum_bij' (fun v _ => c - v) (fun x _ => c - x)
            (fun v hv => by rw [Finset.mem_range] at hv ⊢; omega)
            (fun x hx => by rw [Finset.mem_range] at hx ⊢; omega)
            (fun v hv => by rw [Finset.mem_range] at hv; omega)
            (fun x hx => by rw [Finset.mem_range] at hx; omega)
            (fun v hv => by
              rw [Finset.mem_range] at hv
              congr 2; omega)

/-- Per-class bad lattice-point count $F(n, c, t)$ appearing in both $I(M)$ and $B(M')$. -/
def rank2BadSum (n c t : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc (t + 1) (2 * t),
    Nat.choose (u + c - 1) (c - 1) * Nat.choose (2 * t - u + (n - c)) (n - c)

/-- Per-class subtracted $h^*$-coefficient for class size `c` in dimension `n`. -/
def rank2BadCoeff (n c r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, Nat.choose (c + 1) (2 * r - i) * Nat.choose (n - c) i

lemma rank2BadSum_one (n t : ℕ) (hn : 1 ≤ n) :
    rank2BadSum n 1 t = Nat.choose (t + n - 1) n := by
  unfold rank2BadSum
  simp only [Nat.sub_self, Nat.choose_zero_right, one_mul]
  have hre :
      ∑ u ∈ Finset.Icc (t + 1) (2 * t), Nat.choose (2 * t - u + (n - 1)) (n - 1) =
      ∑ v ∈ Finset.range t, Nat.choose (v + (n - 1)) (n - 1) := by
    refine Finset.sum_bij' (fun u _ => 2 * t - u) (fun v _ => 2 * t - v)
      (fun u hu => by rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega)
      (fun v hv => by rw [Finset.mem_range] at hv; rw [Finset.mem_Icc]; omega)
      (fun u hu => by rw [Finset.mem_Icc] at hu; omega)
      (fun v hv => by rw [Finset.mem_range] at hv; omega)
      (fun _ _ => rfl)
  rw [hre]
  clear hre
  induction t with
  | zero =>
    simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : t + 1 + n - 1 = (t + n - 1) + 1 := by omega
    have h2 : t + (n - 1) = t + n - 1 := by omega
    rw [h1, h2]
    have hpas : Nat.choose ((t + n - 1) + 1) n =
        Nat.choose (t + n - 1) (n - 1) + Nat.choose (t + n - 1) n := by
      cases n with
      | zero => omega
      | succ n' => simp [Nat.choose_succ_succ]
    rw [hpas]; ring

lemma rank2BadCoeff_one (n r : ℕ) :
    rank2BadCoeff n 1 r = if r = 1 then 1 else 0 := by
  unfold rank2BadCoeff
  by_cases hr : r = 1
  · subst hr; simp
  · simp only [hr, ite_false]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hgt : 2 < 2 * r - i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]

/-- Exact Pascal telescoping for $F(n, c + 1, t) - F(n, c, t)$. -/
lemma rank2BadSum_succ (n c t : ℕ) (hc1 : 1 ≤ c) (hcn : c < n) :
    rank2BadSum n (c + 1) t =
      rank2BadSum n c t + Nat.choose (t + c) c * Nat.choose (t + (n - c) - 1) (n - c) := by
  set m := n - c with hm_def
  have hm1 : 1 ≤ m := by omega
  have hmc : n - (c + 1) = m - 1 := by omega
  zify
  unfold rank2BadSum
  rw [hmc]
  push_cast
  let H : ℕ → ℤ := fun u =>
    (Nat.choose (u + c) c : ℤ) * (Nat.choose (2 * t - u + m - 1) m : ℤ)
  have hstep : ∀ u ∈ Finset.Icc (t + 1) (2 * t),
      ((Nat.choose (u + (c + 1) - 1) (c + 1 - 1) : ℤ) *
          (Nat.choose (2 * t - u + (m - 1)) (m - 1) : ℤ)) -
      ((Nat.choose (u + c - 1) (c - 1) : ℤ) *
          (Nat.choose (2 * t - u + m) m : ℤ)) =
      H (u - 1) - H u := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have ha1 : u + (c + 1) - 1 = (u + c - 1) + 1 := by omega
    have ha2 : c + 1 - 1 = (c - 1) + 1 := by omega
    have ha3 : 2 * t - u + m = (2 * t - u + (m - 1)) + 1 := by omega
    have ha4 : m = (m - 1) + 1 := by omega
    have hpas1 : (Nat.choose (u + (c + 1) - 1) (c + 1 - 1) : ℤ) =
        (Nat.choose (u + c - 1) (c - 1) : ℤ) + (Nat.choose (u + c - 1) c : ℤ) := by
      have h : Nat.choose (u + (c + 1) - 1) (c + 1 - 1) =
          Nat.choose (u + c - 1) (c - 1) + Nat.choose (u + c - 1) c := by
        rw [ha1, ha2, Nat.choose_succ_succ]
        congr 1; exact congrArg (Nat.choose (u + c - 1)) (by omega : (c - 1).succ = c)
      exact_mod_cast h
    have hpas2 : (Nat.choose (2 * t - u + m) m : ℤ) =
        (Nat.choose (2 * t - u + (m - 1)) (m - 1) : ℤ) +
        (Nat.choose (2 * t - u + (m - 1)) m : ℤ) := by
      have h : Nat.choose (2 * t - u + m) m =
          Nat.choose (2 * t - u + (m - 1)) (m - 1) + Nat.choose (2 * t - u + (m - 1)) m := by
        conv_lhs => rw [ha3, ha4]
        rw [Nat.choose_succ_succ]
        congr 1; exact congrArg (Nat.choose (2 * t - u + (m - 1))) (by omega : (m - 1).succ = m)
      exact_mod_cast h
    have hH1 : H (u - 1) =
        (Nat.choose (u + c - 1) c : ℤ) * (Nat.choose (2 * t - u + m) m : ℤ) := by
      dsimp [H]
      have hb1 : u - 1 + c = u + c - 1 := by omega
      have hb2 : 2 * t - (u - 1) + m - 1 = 2 * t - u + m := by omega
      rw [hb1, hb2]
    have hH2 : H u =
        (Nat.choose (u + (c + 1) - 1) (c + 1 - 1) : ℤ) *
          (Nat.choose (2 * t - u + (m - 1)) m : ℤ) := by
      dsimp [H]
      have hb3 : 2 * t - u + m - 1 = 2 * t - u + (m - 1) := by omega
      rw [hb3]
    rw [hH1, hH2, hpas1, hpas2]
    ring
  have htel :
      ∑ u ∈ Finset.Icc (t + 1) (2 * t), (H (u - 1) - H u) = H t - H (2 * t) := by
    have hre :
        ∑ u ∈ Finset.Icc (t + 1) (2 * t), (H (u - 1) - H u) =
        ∑ k ∈ Finset.range t, (H (t + k) - H (t + k + 1)) := by
      refine Finset.sum_bij' (fun u _ => u - (t + 1)) (fun k _ => t + 1 + k)
        (fun u hu => by rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega)
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
        (fun u hu => by rw [Finset.mem_Icc] at hu; omega)
        (fun k hk => by rw [Finset.mem_range] at hk; omega)
        (fun u hu => by
          rw [Finset.mem_Icc] at hu
          have h1 : u - 1 = t + (u - (t + 1)) := by omega
          have h2 : u = t + (u - (t + 1)) + 1 := by omega
          exact congrArg₂ (· - ·) (congrArg H h1) (congrArg H h2))
    rw [hre]
    have hsum_tel : ∀ s : ℕ,
        ∑ k ∈ Finset.range s, (H (t + k) - H (t + k + 1)) = H t - H (t + s) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ, ih]
        have : t + (s + 1) = t + s + 1 := by omega
        rw [this]; ring
    rw [hsum_tel t]
    have : t + t = 2 * t := by omega
    rw [this]
  have hH_end : H (2 * t) = 0 := by
    dsimp [H]
    rw [Nat.sub_self, Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega : m - 1 < m),
      Nat.cast_zero, mul_zero]
  have hH_start : H t = (Nat.choose (t + c) c : ℤ) * (Nat.choose (t + m - 1) m : ℤ) := by
    dsimp [H]
    have : 2 * t - t = t := by omega
    rw [this]
  have hdiff :
      (∑ u ∈ Finset.Icc (t + 1) (2 * t),
        (Nat.choose (u + (c + 1) - 1) (c + 1 - 1) : ℤ) *
          (Nat.choose (2 * t - u + (m - 1)) (m - 1) : ℤ)) -
      (∑ u ∈ Finset.Icc (t + 1) (2 * t),
        (Nat.choose (u + c - 1) (c - 1) : ℤ) *
          (Nat.choose (2 * t - u + m) m : ℤ)) =
      (Nat.choose (t + c) c : ℤ) * (Nat.choose (t + m - 1) m : ℤ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hstep, htel, hH_end, sub_zero, hH_start]
  have hfix :
      (∑ x ∈ Finset.Icc (t + 1) (2 * t),
        (Nat.choose (x + (c + 1) - 1) c : ℤ) *
          (Nat.choose (2 * t - x + (m - 1)) (m - 1) : ℤ)) =
      (∑ u ∈ Finset.Icc (t + 1) (2 * t),
        (Nat.choose (u + (c + 1) - 1) (c + 1 - 1) : ℤ) *
          (Nat.choose (2 * t - u + (m - 1)) (m - 1) : ℤ)) := by rfl
  rw [hfix, ← hm_def]
  linarith

/-- Exact Pascal telescoping for the subtracted $h^*$-coefficients. -/
lemma rank2BadCoeff_succ (n c r : ℕ) (hcn : c < n) :
    rank2BadCoeff n (c + 1) r =
      rank2BadCoeff n c r +
        if 1 ≤ r ∧ r ≤ c + 1 then
          Nat.choose (c + 1) r * Nat.choose (n - c - 1) (r - 1)
        else 0 := by
  set m := n - c with hm_def
  have hm1 : 1 ≤ m := by omega
  have hmc : n - (c + 1) = m - 1 := by omega
  cases r with
  | zero => simp [rank2BadCoeff]
  | succ r' =>
    have hge1 : 1 ≤ r' + 1 := by omega
    have hsplit_if :
        (if 1 ≤ r' + 1 ∧ r' + 1 ≤ c + 1 then
          Nat.choose (c + 1) (r' + 1) * Nat.choose (n - c - 1) (r' + 1 - 1)
        else 0) =
        Nat.choose (c + 1) (r' + 1) * Nat.choose (n - c - 1) r' := by
      by_cases hrc : r' + 1 ≤ c + 1
      · simp [hge1, hrc]
      · simp [hrc, Nat.choose_eq_zero_of_lt (by omega : c + 1 < r' + 1)]
    rw [hsplit_if]
    zify
    unfold rank2BadCoeff
    rw [hmc]
    push_cast
    let G : ℕ → ℤ := fun i =>
      (Nat.choose (c + 1) (2 * (r' + 1) - 1 - i) : ℤ) * (Nat.choose (m - 1) i : ℤ)
    have hsplit1 :
        ∑ i ∈ Finset.range (r' + 1),
          (Nat.choose (c + 2) (2 * (r' + 1) - i) : ℤ) * (Nat.choose (m - 1) i : ℤ) =
        (∑ i ∈ Finset.range (r' + 1),
          (Nat.choose (c + 1) (2 * (r' + 1) - i) : ℤ) * (Nat.choose (m - 1) i : ℤ)) +
        ∑ i ∈ Finset.range (r' + 1), G i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      dsimp [G]
      have harg : 2 * (r' + 1) - i = (2 * (r' + 1) - 1 - i) + 1 := by omega
      have hpas : (Nat.choose (c + 2) (2 * (r' + 1) - i) : ℤ) =
          (Nat.choose (c + 1) (2 * (r' + 1) - 1 - i) : ℤ) +
          (Nat.choose (c + 1) (2 * (r' + 1) - i) : ℤ) := by
        have h : Nat.choose (c + 2) (2 * (r' + 1) - i) =
            Nat.choose (c + 1) (2 * (r' + 1) - 1 - i) + Nat.choose (c + 1) (2 * (r' + 1) - i) := by
          conv_lhs => rw [harg]
          rw [Nat.choose_succ_succ]
          congr 1; exact congrArg (Nat.choose (c + 1)) (by omega : (2 * (r' + 1) - 1 - i).succ = 2 * (r' + 1) - i)
        exact_mod_cast h
      rw [hpas]; ring
    have hsplit2 :
        ∑ i ∈ Finset.range (r' + 1),
          (Nat.choose (c + 1) (2 * (r' + 1) - i) : ℤ) * (Nat.choose m i : ℤ) =
        (∑ i ∈ Finset.range (r' + 1),
          (Nat.choose (c + 1) (2 * (r' + 1) - i) : ℤ) * (Nat.choose (m - 1) i : ℤ)) +
        ∑ i ∈ Finset.range r', G i := by
      rw [Finset.sum_range_succ' (fun i => (Nat.choose (c + 1) (2 * (r' + 1) - i) : ℤ) * (Nat.choose m i : ℤ))]
      rw [Finset.sum_range_succ' (fun i => (Nat.choose (c + 1) (2 * (r' + 1) - i) : ℤ) * (Nat.choose (m - 1) i : ℤ))]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
      have htail :
          ∑ i ∈ Finset.range r',
            (Nat.choose (c + 1) (2 * (r' + 1) - (i + 1)) : ℤ) * (Nat.choose m (i + 1) : ℤ) =
          (∑ i ∈ Finset.range r',
            (Nat.choose (c + 1) (2 * (r' + 1) - (i + 1)) : ℤ) * (Nat.choose (m - 1) (i + 1) : ℤ)) +
          ∑ i ∈ Finset.range r', G i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [G]
        have ha : m = (m - 1) + 1 := by omega
        have hpas : (Nat.choose m (i + 1) : ℤ) =
            (Nat.choose (m - 1) i : ℤ) + (Nat.choose (m - 1) (i + 1) : ℤ) := by
          have h : Nat.choose m (i + 1) = Nat.choose (m - 1) i + Nat.choose (m - 1) (i + 1) := by
            conv_lhs => rw [ha]
            rw [Nat.choose_succ_succ]
          exact_mod_cast h
        have hb : 2 * (r' + 1) - (i + 1) = 2 * (r' + 1) - 1 - i := by omega
        rw [hpas, hb]; ring
      rw [htail]; ring
    have hGr : G r' = (Nat.choose (c + 1) (r' + 1) : ℤ) * (Nat.choose (m - 1) r' : ℤ) := by
      dsimp [G]
      have : 2 * (r' + 1) - 1 - r' = r' + 1 := by omega
      rw [this]
    have hsum_diff : ∑ i ∈ Finset.range (r' + 1), G i = (∑ i ∈ Finset.range r', G i) + G r' :=
      Finset.sum_range_succ G r'
    rw [← hm_def]
    linarith

/-- **Identity B:** Exact binomial-basis expansion of the per-class bad count $F(n, c, t)$
for all $1 \le c \le n$ and $t \in \mathbb{N}$. -/
theorem rank2BadSum_eq_hStar_sum (n c t : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    rank2BadSum n c t =
      ∑ r ∈ Finset.range (n + 1), rank2BadCoeff n c r * Nat.choose (t + n - r) n := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc0 : c = 0
    · subst hc0
      rw [rank2BadSum_one n t (by omega)]
      rw [Finset.sum_eq_single 1]
      · simp [rank2BadCoeff_one]
      · intro r _ hr1
        simp [rank2BadCoeff_one, hr1]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hc_pos : 1 ≤ c := by omega
      have hcn_lt : c < n := by omega
      rw [rank2BadSum_succ n c t hc_pos hcn_lt, ih hc_pos (le_of_lt hcn_lt)]
      have hcoeff_sum :
          ∑ r ∈ Finset.range (n + 1), rank2BadCoeff n (c + 1) r * Nat.choose (t + n - r) n =
          (∑ r ∈ Finset.range (n + 1), rank2BadCoeff n c r * Nat.choose (t + n - r) n) +
          ∑ j ∈ Finset.range (c + 1),
            Nat.choose (c + 1) (j + 1) * Nat.choose (n - c - 1) j *
              Nat.choose (t + n - (j + 1)) n := by
        have h1 :
            ∑ r ∈ Finset.range (n + 1), rank2BadCoeff n (c + 1) r * Nat.choose (t + n - r) n =
            (∑ r ∈ Finset.range (n + 1), rank2BadCoeff n c r * Nat.choose (t + n - r) n) +
            ∑ r ∈ Finset.range (n + 1),
              (if 1 ≤ r ∧ r ≤ c + 1 then
                Nat.choose (c + 1) r * Nat.choose (n - c - 1) (r - 1) * Nat.choose (t + n - r) n
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [rank2BadCoeff_succ n c r hcn_lt, add_mul]
          split_ifs <;> simp
        rw [h1]
        congr 1
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (n + 1)).filter (fun r => 1 ≤ r ∧ r ≤ c + 1) =
            Finset.Icc 1 (c + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [hfilt]
        refine Finset.sum_bij' (fun r _ => r - 1) (fun j _ => j + 1)
          (fun r hr => by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
          (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
          (fun r hr => by rw [Finset.mem_Icc] at hr; omega)
          (fun j hj => by rw [Finset.mem_range] at hj; omega)
          (fun r hr => by
            rw [Finset.mem_Icc] at hr
            have : r - 1 + 1 = r := by omega
            rw [this])
      rw [hcoeff_sum]
      congr 1
      have hcv := choose_mul_choose_shift_eq_sum c (n - c - 1) t
      have ha1 : t + (n - c) - 1 = t + (n - c - 1) := by omega
      have ha2 : n - c = (n - c - 1) + 1 := by omega
      have ha3 : c + (n - c - 1) + 1 = n := by omega
      have hlhs : Nat.choose (t + c) c * Nat.choose (t + (n - c) - 1) (n - c) =
          Nat.choose (t + c) c * Nat.choose (t + (n - c - 1)) ((n - c - 1) + 1) := by
        rw [ha1, ← ha2]
      rw [hlhs, hcv]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have ha4 : t + c + (n - c - 1) - j = t + n - (j + 1) := by omega
      rw [ha3, ha4]

/-! ### 3. Edmonds Polymatroid Validity, Stars-and-Bars, & Rank-2 Independence–Base Bridges -/

/-- Every loopless rank-2 matroid rank function defines a valid Edmonds integral polymatroid. -/
theorem rank2Polymatroid_valid {n s : ℕ} (cls : Fin n → Fin s) :
    (rank2Polymatroid cls).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rank2Polymatroid, rank2RankFn]
  · intro S T hST
    dsimp [rank2Polymatroid, rank2RankFn]
    exact min_le_min_left 2 (Finset.card_le_card (Finset.image_subset_image hST))
  · intro S T
    dsimp [rank2Polymatroid, rank2RankFn]
    have hun : (S ∪ T).image cls = S.image cls ∪ T.image cls := Finset.image_union _ _
    have hin : ((S ∩ T).image cls).card ≤ (S.image cls ∩ T.image cls).card :=
      Finset.card_le_card (Finset.image_inter_subset cls S T)
    rw [hun]
    have hmod := Finset.card_union_add_card_inter (S.image cls) (T.image cls)
    have hle1 : (S.image cls ∩ T.image cls).card ≤ (S.image cls).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hle2 : (S.image cls ∩ T.image cls).card ≤ (T.image cls).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega

/-- Stars-and-bars count of tuples in `Fin m → ℕ` summing to `K` (`m ≥ 1`). -/
lemma rank2_card_fin_sum_eq (m K : ℕ) (hm : 1 ≤ m) :
    ((Fintype.piFinset fun _ : Fin m => Finset.range (K + 1)).filter
      fun x => ∑ i : Fin m, x i = K).card = Nat.choose (K + m - 1) (m - 1) := by
  induction m generalizing K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hset : ((Fintype.piFinset fun _ : Fin 1 => Finset.range (K + 1)).filter
          fun x => ∑ i : Fin 1, x i = K) = {fun _ => K} := by
        ext x
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
          Finset.mem_singleton]
        constructor
        · intro ⟨_, hsum⟩; ext i; fin_cases i; exact hsum
        · intro hx; subst hx; refine ⟨fun _ => by dsimp; omega, rfl⟩
      rw [hset, Finset.card_singleton]; simp
    | succ m' =>
      set M := m' + 1
      have hM : 1 ≤ M := by omega
      let S := (Fintype.piFinset fun _ : Fin (M + 1) => Finset.range (K + 1)).filter
        fun x => ∑ i : Fin (M + 1), x i = K
      have hfib : S.card = ∑ v ∈ Finset.range (K + 1),
          (S.filter fun x => x (Fin.last M) = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hx
            refine ⟨x (Fin.last M), ?_, hx, rfl⟩
            have hmem := (Finset.mem_filter.mp hx).1
            exact Finset.mem_range.mp ((Fintype.mem_piFinset.mp hmem) (Fin.last M))
          · rintro ⟨_, _, hx, _⟩; exact hx
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hxa hxb
          exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
      have hfiber_card : ∀ v ∈ Finset.range (K + 1),
          (S.filter fun x => x (Fin.last M) = v).card =
            Nat.choose ((K - v) + M - 1) (M - 1) := by
        intro v hv
        rw [Finset.mem_range] at hv
        rw [← ih (K - v) hM]
        refine Finset.card_bij
          (fun x _ => fun i : Fin M => x i.castSucc)
          ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
          rcases hx with ⟨⟨hx_b, hx_sum⟩, hx_last⟩
          rw [Fin.sum_univ_castSucc, hx_last] at hx_sum
          refine ⟨fun i => ?_, by omega⟩
          have hle : x i.castSucc ≤ ∑ j : Fin M, x j.castSucc :=
            Finset.single_le_sum (f := fun j : Fin M => x j.castSucc)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · intro x hx y hy hxy
          simp only [S, Finset.mem_filter] at hx hy
          ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [hx.2, hy.2]
          · intro j; exact congrFun hxy j
        · intro y hy
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
          refine ⟨Fin.lastCases v y, ?_, by ext j; simp⟩
          simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨⟨fun i => Fin.lastCases (by simp; omega)
            (fun j => by simp; have := hy.1 j; omega) i, ?_⟩, by simp⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hy.2]
          omega
      rw [hfib, Finset.sum_congr rfl hfiber_card]
      have hflip : ∑ v ∈ Finset.range (K + 1), Nat.choose ((K - v) + M - 1) (M - 1) =
          ∑ u ∈ Finset.range (K + 1), Nat.choose (u + (M - 1)) (M - 1) := by
        refine Finset.sum_bij' (fun v _ => K - v) (fun u _ => K - u)
          (fun v hv => by rw [Finset.mem_range] at hv ⊢; omega)
          (fun u hu => by rw [Finset.mem_range] at hu ⊢; omega)
          (fun v hv => by rw [Finset.mem_range] at hv; omega)
          (fun u hu => by rw [Finset.mem_range] at hu; omega)
          (fun v hv => by rw [Finset.mem_range] at hv; congr 1)
      rw [hflip]
      have hhs : ∀ T : ℕ, ∑ u ∈ Finset.range (T + 1), Nat.choose (u + (M - 1)) (M - 1) =
          Nat.choose (T + M) M := by
        intro T
        induction T with
        | zero => simp
        | succ T ihT =>
          rw [Finset.sum_range_succ, ihT]
          have h1 : T + 1 + (M - 1) = T + M := by omega
          rw [h1]
          have hpas : Nat.choose (T + 1 + M) M =
              Nat.choose (T + M) (M - 1) + Nat.choose (T + M) M := by
            have ha : T + 1 + M = (T + M) + 1 := by omega
            rw [ha]
            dsimp [M]
            simp [Nat.choose_succ_succ]
          rw [hpas]; ring
      rw [hhs K]
      have harg1 : K + (M + 1) - 1 = K + M := by omega
      have harg2 : (M + 1) - 1 = M := by omega
      rw [harg1, harg2]

/-- Stars-and-bars count of tuples in `Fin m → ℕ` with sum `≤ K`. -/
lemma card_fin_sum_le (m K : ℕ) :
    ((Fintype.piFinset fun _ : Fin m => Finset.range (K + 1)).filter
      fun x => ∑ i : Fin m, x i ≤ K).card = Nat.choose (K + m) m := by
  have h := rank2_card_fin_sum_eq (m + 1) K (by omega)
  have harg1 : K + (m + 1) - 1 = K + m := by omega
  have harg2 : (m + 1) - 1 = m := by omega
  rw [harg1, harg2] at h
  rw [← h]
  refine Finset.card_bij
    (fun x _ => Fin.lastCases (K - ∑ i : Fin m, x i) x)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
    refine ⟨fun i => Fin.lastCases (by simp) (fun j => by simpa using hx.1 j) i, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    omega
  · intro x _ y _ hxy
    ext j
    have := congrFun hxy j.castSucc
    simpa using this
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
    refine ⟨fun j => y j.castSucc, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun j => hy.1 j.castSucc, ?_⟩
      rw [Fin.sum_univ_castSucc] at hy; omega
    · ext i
      refine Fin.lastCases ?_ (fun j => by simp) i
      simp only [Fin.lastCases_last]
      rw [Fin.sum_univ_castSucc] at hy; omega

/-- Stars-and-bars count on an arbitrary `Finset` subtype with sum `= K`. -/
lemma card_subtype_sum_eq {α : Type*} [DecidableEq α] (A : Finset α) (K : ℕ) (hA : 1 ≤ A.card) :
    ((Fintype.piFinset fun _ : A => Finset.range (K + 1)).filter
      fun x => ∑ i : A, x i = K).card = Nat.choose (K + A.card - 1) (A.card - 1) := by
  rw [← rank2_card_fin_sum_eq A.card K hA]
  let e : A ≃ Fin A.card := A.equivFin
  refine Finset.card_bij (fun x _ => fun j : Fin A.card => x (e.symm j)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
    refine ⟨fun j => hx.1 (e.symm j), ?_⟩
    rw [← hx.2]; exact Equiv.sum_comp e.symm x
  · intro x _ y _ hxy
    ext i
    have := congrFun hxy (e i)
    simpa using this
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
    refine ⟨fun i => y (e i), ?_, by ext j; simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => hy.1 (e i), ?_⟩
    rw [← hy.2]; exact Equiv.sum_comp e y

/-- Stars-and-bars count on an arbitrary `Finset` subtype with sum `≤ K`. -/
lemma card_subtype_sum_le {α : Type*} [DecidableEq α] (A : Finset α) (K : ℕ) :
    ((Fintype.piFinset fun _ : A => Finset.range (K + 1)).filter
      fun x => ∑ i : A, x i ≤ K).card = Nat.choose (K + A.card) A.card := by
  rw [← card_fin_sum_le A.card K]
  let e : A ≃ Fin A.card := A.equivFin
  refine Finset.card_bij (fun x _ => fun j : Fin A.card => x (e.symm j)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
    refine ⟨fun j => hx.1 (e.symm j), ?_⟩
    rw [Equiv.sum_comp e.symm x]; exact hx.2
  · intro x _ y _ hxy
    ext i
    have := congrFun hxy (e i)
    simpa using this
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
    refine ⟨fun i => y (e i), ?_, by ext j; simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => hy.1 (e i), ?_⟩
    rw [Equiv.sum_comp e y]; exact hy.2

/-- Surjectivity implies every parallel class has size `≥ 1` and `≤ n - 1` when `s ≥ 2`. -/
lemma rank2ClassSize_bounds {n s : ℕ} (cls : Fin n → Fin s) (hs : 2 ≤ s)
    (hsurj : Function.Surjective cls) (ℓ : Fin s) :
    1 ≤ rank2ClassSize cls ℓ ∧ rank2ClassSize cls ℓ < n := by
  rcases hsurj ℓ with ⟨i, hi⟩
  have h1 : 1 ≤ rank2ClassSize cls ℓ := by
    unfold rank2ClassSize
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hne : ∃ ℓ' : Fin s, ℓ' ≠ ℓ := by
    by_cases h0 : ℓ.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · refine ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  rcases hne with ⟨ℓ', hℓ'⟩
  rcases hsurj ℓ' with ⟨j, hj⟩
  have hlt : rank2ClassSize cls ℓ < n := by
    unfold rank2ClassSize
    have hsub : Finset.univ.filter (fun k : Fin n => cls k = ℓ) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : j ∈ Finset.univ.filter (fun k : Fin n => cls k = ℓ) := by rw [heq]; exact Finset.mem_univ j
      rw [Finset.mem_filter] at hmem
      exact hℓ' (hj.symm.trans hmem.2)
    simpa using Finset.card_lt_card hsub
  exact ⟨h1, hlt⟩

/-- Characterization of nonnegative integer tuples satisfying the rank-2 polymatroid inequalities. -/
lemma rank2_nat_ineqs_iff {n s : ℕ} (cls : Fin n → Fin s) (hs : 2 ≤ s)
    (hsurj : Function.Surjective cls) (t : ℕ) (x : Fin n → ℕ) :
    (∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ t * rank2RankFn cls S) ↔
      (∑ i : Fin n, x i ≤ 2 * t) ∧
      (∀ ℓ : Fin s, ∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), x i ≤ t) := by
  constructor
  · intro h
    constructor
    · have huniv := h Finset.univ
      have himg : (Finset.univ.image cls).card = s := by
        have heq : Finset.univ.image cls = Finset.univ := by
          ext ℓ; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact hsurj ℓ
        rw [heq, Finset.card_univ, Fintype.card_fin]
      dsimp [rank2RankFn] at huniv
      rw [himg, Nat.min_eq_left hs] at huniv
      linarith
    · intro ℓ
      have hcls := h (Finset.univ.filter fun i => cls i = ℓ)
      rcases hsurj ℓ with ⟨i₀, hi₀⟩
      have himg : ((Finset.univ.filter fun i => cls i = ℓ).image cls) = {ℓ} := by
        ext ℓ'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl, rfl⟩; rfl
        · intro heq; subst heq; exact ⟨i₀, hi₀, hi₀⟩
      dsimp [rank2RankFn] at hcls
      rw [himg, Finset.card_singleton] at hcls
      simpa using hcls
  · rintro ⟨htot, hcls⟩ S
    dsimp [rank2RankFn]
    by_cases h0 : (S.image cls).card = 0
    · have hSe : S = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨i, hi⟩
        have hpos := Finset.card_pos.mpr ⟨cls i, Finset.mem_image_of_mem cls hi⟩
        omega
      subst hSe; simp
    · by_cases h1 : (S.image cls).card = 1
      · rw [h1, show min 2 1 = 1 by decide, mul_one]
        rcases Finset.card_eq_one.mp h1 with ⟨ℓ, hℓ⟩
        have hsub : S ⊆ Finset.univ.filter (fun i => cls i = ℓ) := by
          intro i hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          have hmem : cls i ∈ ({ℓ} : Finset (Fin s)) := by rw [← hℓ]; exact Finset.mem_image_of_mem cls hi
          exact Finset.mem_singleton.mp hmem
        exact le_trans (Finset.sum_le_sum_of_subset hsub) (hcls ℓ)
      · have h2 : 2 ≤ (S.image cls).card := by omega
        rw [Nat.min_eq_left h2]
        have hsub : ∑ i ∈ S, x i ≤ ∑ i : Fin n, x i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ S)
        linarith

/-- Nonemptiness of the rank-2 base polytope when `2 ≤ s` and `cls` is surjective. -/
lemma rank2BasePolytope_nonempty {n s : ℕ} (cls : Fin n → Fin s) (hs : 2 ≤ s)
    (hsurj : Function.Surjective cls) :
    (rank2BasePolytope cls).Nonempty := by
  rcases hsurj ⟨0, by omega⟩ with ⟨i₀, hi₀⟩
  rcases hsurj ⟨1, by omega⟩ with ⟨i₁, hi₁⟩
  have hne : i₀ ≠ i₁ := fun h => by
    have : cls i₀ = cls i₁ := congrArg cls h
    rw [hi₀, hi₁] at this
    have hv := congrArg Fin.val this; dsimp at hv; omega
  refine ⟨fun i => (if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0), ?_, ?_⟩
  · refine ⟨fun i => by dsimp; split_ifs <;> norm_num, fun S => ?_⟩
    dsimp [rank2RankFn]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq']
    by_cases h0 : i₀ ∈ S <;> by_cases h1 : i₁ ∈ S
    · simp only [h0, h1, ite_true]
      have hcard : 2 ≤ (S.image cls).card := by
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin s)) ⊆ S.image cls := by
          intro ℓ hℓ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
          rcases hℓ with rfl | rfl
          · exact hi₀ ▸ Finset.mem_image_of_mem cls h0
          · exact hi₁ ▸ Finset.mem_image_of_mem cls h1
        have hc2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin s)).card = 2 := by
          rw [Finset.card_pair]
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        exact hc2 ▸ Finset.card_le_card hsub
      rw [Nat.min_eq_left hcard]; norm_num
    · simp only [h0, h1, ite_true, ite_false, add_zero]
      have hcard : 1 ≤ (S.image cls).card := Finset.card_pos.mpr ⟨cls i₀, Finset.mem_image_of_mem cls h0⟩
      have hmin : 1 ≤ min 2 (S.image cls).card := le_min (by omega) hcard
      exact_mod_cast hmin
    · simp only [h0, h1, ite_true, ite_false, zero_add]
      have hcard : 1 ≤ (S.image cls).card := Finset.card_pos.mpr ⟨cls i₁, Finset.mem_image_of_mem cls h1⟩
      have hmin : 1 ≤ min 2 (S.image cls).card := le_min (by omega) hcard
      exact_mod_cast hmin
    · simp only [h0, h1, ite_false, add_zero]
      positivity
  · rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- Lattice-point membership characterization for $t \cdot I(M)$. -/
lemma mem_latticePoints_dilated_rank2Indep {n s : ℕ} (cls : Fin n → Fin s)
    (hs : 2 ≤ s) (hsurj : Function.Surjective cls) (t : ℕ) (x : Fin n → ℤ) :
    x ∈ latticePoints (dilatedSet t (rank2IndepPolytope cls)) ↔
      ∃ y : Fin n → ℕ, (∀ i, x i = (y i : ℤ)) ∧
        ∑ i : Fin n, y i ≤ 2 * t ∧
        ∀ ℓ : Fin s, ∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i ≤ t := by
  constructor
  · rintro ⟨p, ⟨hp0, hprk⟩, hxp⟩
    have hx0 : ∀ i : Fin n, 0 ≤ x i := by
      intro i
      have h1 : (x i : ℝ) = (t : ℝ) * p i := congrFun hxp i
      have h2 : (0 : ℝ) ≤ (x i : ℝ) := by rw [h1]; exact mul_nonneg (Nat.cast_nonneg t) (hp0 i)
      exact_mod_cast h2
    refine ⟨fun i => (x i).toNat, fun i => (Int.toNat_of_nonneg (hx0 i)).symm, ?_⟩
    rw [← rank2_nat_ineqs_iff cls hs hsurj t]
    intro S
    have hsum_r : (∑ i ∈ S, ((x i).toNat : ℝ)) ≤ (t : ℝ) * (rank2RankFn cls S : ℝ) := by
      calc
        ∑ i ∈ S, ((x i).toNat : ℝ) = ∑ i ∈ S, (x i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have := Int.toNat_of_nonneg (hx0 i)
          exact_mod_cast this
        _ = ∑ i ∈ S, (t : ℝ) * p i := Finset.sum_congr rfl fun i _ => congrFun hxp i
        _ = (t : ℝ) * ∑ i ∈ S, p i := by rw [← Finset.mul_sum]
        _ ≤ (t : ℝ) * (rank2RankFn cls S : ℝ) :=
          mul_le_mul_of_nonneg_left (hprk S) (Nat.cast_nonneg t)
    exact_mod_cast hsum_r
  · rintro ⟨y, hxy, htot, hcls⟩
    have hineq := (rank2_nat_ineqs_iff cls hs hsurj t y).mpr ⟨htot, hcls⟩
    by_cases ht : t = 0
    · subst ht
      have hy0 : ∀ i, y i = 0 := fun i => by
        have hle : y i ≤ ∑ j : Fin n, y j :=
          Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨0, ⟨fun _ => le_rfl, fun S => by simp⟩, ?_⟩
      ext i; simp [hxy i, hy0 i]
    · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      refine ⟨fun i => (y i : ℝ) / (t : ℝ), ⟨fun i => div_nonneg (Nat.cast_nonneg _) (le_of_lt ht_pos), fun S => ?_⟩, ?_⟩
      · rw [← Finset.sum_div, div_le_iff₀ ht_pos]
        have hS : (∑ i ∈ S, (y i : ℝ)) ≤ (rank2RankFn cls S : ℝ) * (t : ℝ) := by
          have := hineq S
          rw [mul_comm] at this
          exact_mod_cast this
        exact hS
      · ext i; simp only [Pi.smul_apply, smul_eq_mul, hxy i, Int.cast_natCast]
        field_simp [ne_of_gt ht_pos]

/-- Lattice-point membership characterization for $t \cdot B(M')$. -/
lemma mem_latticePoints_dilated_rank2Base {n s : ℕ} (cls : Fin (n + 1) → Fin s)
    (hs : 2 ≤ s) (hsurj : Function.Surjective cls) (t : ℕ) (x : Fin (n + 1) → ℤ) :
    x ∈ latticePoints (dilatedSet t (rank2BasePolytope cls)) ↔
      ∃ y : Fin (n + 1) → ℕ, (∀ i, x i = (y i : ℤ)) ∧
        ∑ i : Fin (n + 1), y i = 2 * t ∧
        ∀ ℓ : Fin s, ∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i ≤ t := by
  constructor
  · rintro ⟨p, ⟨⟨hp0, hprk⟩, hpsum⟩, hxp⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i => by
      have h1 : (x i : ℝ) = (t : ℝ) * p i := congrFun hxp i
      have h2 : (0 : ℝ) ≤ (x i : ℝ) := by rw [h1]; exact mul_nonneg (Nat.cast_nonneg t) (hp0 i)
      exact_mod_cast h2
    refine ⟨fun i => (x i).toNat, fun i => (Int.toNat_of_nonneg (hx0 i)).symm, ?_, ?_⟩
    · have hsum_r : (∑ i : Fin (n + 1), ((x i).toNat : ℝ)) = (2 * t : ℕ) := by
        calc
          ∑ i : Fin (n + 1), ((x i).toNat : ℝ) = ∑ i : Fin (n + 1), (x i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => by exact_mod_cast Int.toNat_of_nonneg (hx0 i)
          _ = (t : ℝ) * ∑ i : Fin (n + 1), p i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => congrFun hxp i
          _ = (t : ℝ) * 2 := by rw [hpsum]
          _ = ((2 * t : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hsum_r
    · have hineq : ∀ S, ∑ i ∈ S, (x i).toNat ≤ t * rank2RankFn cls S := fun S => by
        have hsum_r : (∑ i ∈ S, ((x i).toNat : ℝ)) ≤ (t : ℝ) * (rank2RankFn cls S : ℝ) := by
          calc
            ∑ i ∈ S, ((x i).toNat : ℝ) = ∑ i ∈ S, (x i : ℝ) :=
              Finset.sum_congr rfl fun i _ => by exact_mod_cast Int.toNat_of_nonneg (hx0 i)
            _ = (t : ℝ) * ∑ i ∈ S, p i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => congrFun hxp i
            _ ≤ (t : ℝ) * (rank2RankFn cls S : ℝ) :=
              mul_le_mul_of_nonneg_left (hprk S) (Nat.cast_nonneg t)
        exact_mod_cast hsum_r
      exact ((rank2_nat_ineqs_iff cls hs hsurj t _).mp hineq).2
  · rintro ⟨y, hxy, htot, hcls⟩
    have hineq := (rank2_nat_ineqs_iff cls hs hsurj t y).mpr ⟨le_of_eq htot, hcls⟩
    by_cases ht : t = 0
    · subst ht
      have hy0 : ∀ i, y i = 0 := fun i => by
        have hle : y i ≤ ∑ j : Fin (n + 1), y j :=
          Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      rcases rank2BasePolytope_nonempty cls hs hsurj with ⟨p₀, hp₀⟩
      refine ⟨p₀, hp₀, ?_⟩
      ext i; simp [hxy i, hy0 i]
    · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      refine ⟨fun i => (y i : ℝ) / (t : ℝ), ⟨⟨fun i => div_nonneg (Nat.cast_nonneg _) (le_of_lt ht_pos), fun S => ?_⟩, ?_⟩, ?_⟩
      · rw [← Finset.sum_div, div_le_iff₀ ht_pos]
        have := hineq S; rw [mul_comm] at this; exact_mod_cast this
      · rw [← Finset.sum_div, div_eq_iff (ne_of_gt ht_pos)]
        have htot_r : (∑ i : Fin (n + 1), (y i : ℝ)) = 2 * (t : ℝ) := by
          have : (∑ i : Fin (n + 1), y i : ℕ) = 2 * t := htot
          exact_mod_cast this
        exact htot_r
      · ext i; simp only [Pi.smul_apply, smul_eq_mul, hxy i, Int.cast_natCast]
        field_simp [ne_of_gt ht_pos]

/-- Fiber product bijection: tuples on `Fin N` with `∑_{i ∈ A} y i = u` and a predicate `P`
on the complement sum `∑_{i ∈ Aᶜ} y i` biject with `(f : A → ℕ, g : Aᶜ → ℕ)`. -/
lemma card_filter_sum_split {N : ℕ} (A : Finset (Fin N)) (K u : ℕ) (hu : u ≤ K)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ s, P s → s ≤ K - u) :
    (((Fintype.piFinset fun _ : Fin N => Finset.range (K + 1)).filter
        fun y => ∑ i ∈ A, y i = u ∧ P (∑ i ∈ Aᶜ, y i))).card =
      ((Fintype.piFinset fun _ : A => Finset.range (u + 1)).filter fun f => ∑ i : A, f i = u).card *
      ((Fintype.piFinset fun _ : ↥(Aᶜ) => Finset.range (K - u + 1)).filter
        fun g => P (∑ i : ↥(Aᶜ), g i)).card := by
  let Ac : Finset (Fin N) := Aᶜ
  change _ = _ * ((Fintype.piFinset fun _ : Ac => Finset.range (K - u + 1)).filter
    fun g => P (∑ i : Ac, g i)).card
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun y _ => (fun i : A => y i.1, fun i : Ac => y i.1))
    ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hy ⊢
    rcases hy with ⟨_, hsumA, hPAc⟩
    have hsum_in : ∑ i : A, y i.1 = u := by rw [← hsumA]; exact Finset.sum_coe_sort A y
    have hsum_out : ∑ i : Ac, y i.1 = ∑ i ∈ Aᶜ, y i := Finset.sum_coe_sort Aᶜ y
    have hle_out : ∑ i : Ac, y i.1 ≤ K - u := hsum_out ▸ hP _ hPAc
    refine ⟨⟨fun i => ?_, hsum_in⟩, ⟨fun i => ?_, hsum_out ▸ hPAc⟩⟩
    · have hle : y i.1 ≤ ∑ j : A, y j.1 :=
        Finset.single_le_sum (f := fun j : A => y j.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · have hle : y i.1 ≤ ∑ j : Ac, y j.1 :=
        Finset.single_le_sum (f := fun j : Ac => y j.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  · intro y₁ _ y₂ _ heq
    rcases Prod.mk.inj heq with ⟨h1eq, h2eq⟩
    ext i
    by_cases hi : i ∈ A
    · exact congrFun h1eq ⟨i, hi⟩
    · exact congrFun h2eq ⟨i, Finset.mem_compl.mpr hi⟩
  · rintro ⟨f, g⟩ hfg
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hfg
    let y : Fin N → ℕ := fun i => if h : i ∈ A then f ⟨i, h⟩ else g ⟨i, Finset.mem_compl.mpr h⟩
    have hyA : ∑ i ∈ A, y i = u := by
      rw [← Finset.sum_coe_sort A y, ← hfg.1.2]
      refine Finset.sum_congr rfl fun i _ => by simp [y, i.2]
    have hyAc : ∑ i ∈ Aᶜ, y i = ∑ i : Ac, g i := by
      rw [← Finset.sum_coe_sort Aᶜ y]
      refine Finset.sum_congr rfl fun i _ => by
        have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
        simp [y, hnot]
    have hytot : ∑ i : Fin N, y i ≤ K := by
      have hsp := Finset.sum_add_sum_compl A y
      have hle := hP _ hfg.2.2
      omega
    refine ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun i => by
        have hle : y i ≤ ∑ j, y j := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega, hyA, hyAc ▸ hfg.2.2⟩
    · ext i
      · simp [y, i.2]
      · have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
        simp [y, hnot]

/-- Shared disjoint-complement counting lemma for `I(M)` (`exactSum = false`) and `B(M')` (`exactSum = true`). -/
lemma rank2_disjoint_complement_card {N s : ℕ} (cls : Fin N → Fin s) (t : ℕ)
    (Ptot : ℕ → Prop) [DecidablePred Ptot] (hPtot : ∀ v, Ptot v → v ≤ 2 * t)
    (U : Finset (Fin N → ℕ))
    (hU : U = (Fintype.piFinset fun _ : Fin N => Finset.range (2 * t + 1)).filter fun y => Ptot (∑ i, y i))
    (Bad : Fin s → Finset (Fin N → ℕ))
    (hBad : ∀ ℓ, Bad ℓ = U.filter fun y => t < ∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i) :
    (U \ Finset.univ.biUnion Bad).card + ∑ ℓ : Fin s, (Bad ℓ).card = U.card := by
  have hsub_U : Finset.univ.biUnion Bad ⊆ U := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨ℓ, _, hℓ⟩
    rw [hBad ℓ] at hℓ
    exact (Finset.mem_filter.mp hℓ).1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)) Bad := by
    intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint (Bad ℓ₁) (Bad ℓ₂)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [hBad ℓ₁, hU] at hy1; rw [hBad ℓ₂, hU] at hy2
    simp only [Finset.mem_filter] at hy1 hy2
    have htot := hPtot _ hy1.1.2
    have hdisjC : Disjoint (Finset.univ.filter fun i : Fin N => cls i = ℓ₁)
        (Finset.univ.filter fun i : Fin N => cls i = ℓ₂) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
    have hsum_le : (∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ₁), y i) +
        (∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ₂), y i) ≤ ∑ i : Fin N, y i := by
      rw [← Finset.sum_union hdisjC]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have h1 := Finset.card_sdiff_add_card_eq_card hsub_U
  rwa [Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)] at h1

/-- Exact disjoint-complement lattice-point count for $t \cdot I(M)$. -/
theorem rank2IndepPolytope_latticePointCount {n s : ℕ} (cls : Fin n → Fin s)
    (hs : 2 ≤ s) (hsurj : Function.Surjective cls) (t : ℕ) :
    (latticePoints (dilatedSet t (rank2IndepPolytope cls))).Finite ∧
    (latticePointCount (rank2IndepPolytope cls) t : ℚ) =
      (Nat.choose (2 * t + n) n : ℚ) -
        ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) := by
  let U : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (2 * t + 1)).filter fun y => ∑ i, y i ≤ 2 * t
  let Bad : Fin s → Finset (Fin n → ℕ) := fun ℓ =>
    U.filter fun y => t < ∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i
  let Good : Finset (Fin n → ℕ) := U \ Finset.univ.biUnion Bad
  let lift : (Fin n → ℕ) → (Fin n → ℤ) := fun y i => (y i : ℤ)
  have hlift_inj : Function.Injective lift := fun _ _ h => by ext i; exact Int.ofNat.inj (congrFun h i)
  have hset_eq : latticePoints (dilatedSet t (rank2IndepPolytope cls)) = (Good.image lift : Set (Fin n → ℤ)) := by
    ext x
    rw [mem_latticePoints_dilated_rank2Indep cls hs hsurj t x, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨y, hxy, htot, hcls⟩
      refine ⟨y, ?_, by ext i; exact (hxy i).symm⟩
      simp only [Good, Finset.mem_sdiff, U, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and, Bad, not_exists]
      refine ⟨⟨fun i => by
        have hle : y i ≤ ∑ j, y j := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega, htot⟩, fun ℓ hbad => by have := hcls ℓ; omega⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [Good, Finset.mem_sdiff, U, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and, Bad, not_exists] at hy
      refine ⟨y, fun _ => rfl, hy.1.2, fun ℓ => by
        by_contra hgt; push Not at hgt; exact hy.2 ℓ ⟨hy.1, hgt⟩⟩
  have hBad_card : ∀ ℓ : Fin s, (Bad ℓ).card = rank2BadSum n (rank2ClassSize cls ℓ) t := by
    intro ℓ
    let A := Finset.univ.filter fun i : Fin n => cls i = ℓ
    have hA_bd := rank2ClassSize_bounds cls hs hsurj ℓ
    have hfib : (Bad ℓ).card = ∑ u ∈ Finset.Icc (t + 1) (2 * t),
        ((Bad ℓ).filter fun y => ∑ i ∈ A, y i = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Bad, U]
        constructor
        · intro hy
          have hle : ∑ i ∈ A, y i ≤ ∑ i : Fin n, y i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          dsimp [A] at hle ⊢
          exact ⟨∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i, ⟨by omega, by omega⟩, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro y hya hyb; exact hab ((Finset.mem_filter.mp hya).2.symm.trans (Finset.mem_filter.mp hyb).2)
    rw [hfib]; unfold rank2BadSum
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    have hfilt_eq : (Bad ℓ).filter (fun y => ∑ i ∈ A, y i = u) =
        (Fintype.piFinset fun _ : Fin n => Finset.range (2 * t + 1)).filter
          fun y => ∑ i ∈ A, y i = u ∧ ∑ i ∈ Aᶜ, y i ≤ 2 * t - u := by
      ext y; simp only [Bad, U, Finset.mem_filter, A]
      have hsp := Finset.sum_add_sum_compl (Finset.univ.filter fun i : Fin n => cls i = ℓ) y
      constructor
      · rintro ⟨⟨⟨hpi, htot⟩, _⟩, hsum⟩; exact ⟨hpi, hsum, by omega⟩
      · rintro ⟨hpi, hsum, hrem⟩; exact ⟨⟨⟨hpi, by omega⟩, by omega⟩, hsum⟩
    rw [hfilt_eq, card_filter_sum_split A (2 * t) u hu.2 (fun s => s ≤ 2 * t - u) (fun _ h => h),
      card_subtype_sum_eq A u hA_bd.1, card_subtype_sum_le Aᶜ (2 * t - u),
      Finset.card_compl, Fintype.card_fin]
    rfl
  have hcard_eq := rank2_disjoint_complement_card cls t (fun v => v ≤ 2 * t) (fun _ h => h) U rfl Bad (fun _ => rfl)
  rw [Finset.sum_congr rfl fun ℓ _ => hBad_card ℓ, card_fin_sum_le n (2 * t)] at hcard_eq
  refine ⟨by rw [hset_eq]; exact Finset.finite_toSet _, ?_⟩
  unfold latticePointCount
  rw [hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hlift_inj]
  have hq : (Good.card : ℚ) + ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) =
      (Nat.choose (2 * t + n) n : ℚ) := by exact_mod_cast hcard_eq
  linarith

/-- Exact disjoint-complement lattice-point count for $t \cdot B(M')$ on `Fin (n + 1)`. -/
theorem rank2BasePolytope_latticePointCount {n s : ℕ} (cls : Fin (n + 1) → Fin s)
    (hs : 2 ≤ s) (hsurj : Function.Surjective cls) (t : ℕ) :
    (latticePoints (dilatedSet t (rank2BasePolytope cls))).Finite ∧
    (latticePointCount (rank2BasePolytope cls) t : ℚ) =
      (Nat.choose (2 * t + n) n : ℚ) -
        ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) := by
  let U : Finset (Fin (n + 1) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (2 * t + 1)).filter fun y => ∑ i, y i = 2 * t
  let Bad : Fin s → Finset (Fin (n + 1) → ℕ) := fun ℓ =>
    U.filter fun y => t < ∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i
  let Good : Finset (Fin (n + 1) → ℕ) := U \ Finset.univ.biUnion Bad
  let lift : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℤ) := fun y i => (y i : ℤ)
  have hlift_inj : Function.Injective lift := fun _ _ h => by ext i; exact Int.ofNat.inj (congrFun h i)
  have hset_eq : latticePoints (dilatedSet t (rank2BasePolytope cls)) = (Good.image lift : Set (Fin (n + 1) → ℤ)) := by
    ext x
    rw [mem_latticePoints_dilated_rank2Base cls hs hsurj t x, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨y, hxy, htot, hcls⟩
      refine ⟨y, ?_, by ext i; exact (hxy i).symm⟩
      simp only [Good, Finset.mem_sdiff, U, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and, Bad, not_exists]
      refine ⟨⟨fun i => by
        have hle : y i ≤ ∑ j, y j := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega, htot⟩, fun ℓ hbad => by have := hcls ℓ; omega⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [Good, Finset.mem_sdiff, U, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and, Bad, not_exists] at hy
      refine ⟨y, fun _ => rfl, hy.1.2, fun ℓ => by
        by_contra hgt; push Not at hgt; exact hy.2 ℓ ⟨hy.1, hgt⟩⟩
  have hBad_card : ∀ ℓ : Fin s, (Bad ℓ).card = rank2BadSum n (rank2ClassSize cls ℓ) t := by
    intro ℓ
    let A := Finset.univ.filter fun i : Fin (n + 1) => cls i = ℓ
    have hA_bd := rank2ClassSize_bounds cls hs hsurj ℓ
    have hAc_pos : 1 ≤ Aᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; change 1 ≤ n + 1 - rank2ClassSize cls ℓ; omega
    have hfib : (Bad ℓ).card = ∑ u ∈ Finset.Icc (t + 1) (2 * t),
        ((Bad ℓ).filter fun y => ∑ i ∈ A, y i = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Bad, U]
        constructor
        · intro hy
          have hle : ∑ i ∈ A, y i ≤ ∑ i : Fin (n + 1), y i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          dsimp [A] at hle ⊢
          exact ⟨∑ i ∈ Finset.univ.filter (fun i => cls i = ℓ), y i, ⟨by omega, by omega⟩, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro y hya hyb; exact hab ((Finset.mem_filter.mp hya).2.symm.trans (Finset.mem_filter.mp hyb).2)
    rw [hfib]; unfold rank2BadSum
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    have hfilt_eq : (Bad ℓ).filter (fun y => ∑ i ∈ A, y i = u) =
        (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (2 * t + 1)).filter
          fun y => ∑ i ∈ A, y i = u ∧ ∑ i ∈ Aᶜ, y i = 2 * t - u := by
      ext y; simp only [Bad, U, Finset.mem_filter, A]
      have hsp := Finset.sum_add_sum_compl (Finset.univ.filter fun i : Fin (n + 1) => cls i = ℓ) y
      constructor
      · rintro ⟨⟨⟨hpi, htot⟩, _⟩, hsum⟩; exact ⟨hpi, hsum, by omega⟩
      · rintro ⟨hpi, hsum, hrem⟩; exact ⟨⟨⟨hpi, by omega⟩, by omega⟩, hsum⟩
    rw [hfilt_eq, card_filter_sum_split A (2 * t) u hu.2 (fun s => s = 2 * t - u) (fun _ h => le_of_eq h),
      card_subtype_sum_eq A u hA_bd.1, card_subtype_sum_eq Aᶜ (2 * t - u) hAc_pos,
      Finset.card_compl, Fintype.card_fin]
    have ha1 : 2 * t - u + (n + 1 - A.card) - 1 = 2 * t - u + (n - A.card) := by
      change 2 * t - u + (n + 1 - rank2ClassSize cls ℓ) - 1 = 2 * t - u + (n - rank2ClassSize cls ℓ); omega
    have ha2 : n + 1 - A.card - 1 = n - A.card := by
      change n + 1 - rank2ClassSize cls ℓ - 1 = n - rank2ClassSize cls ℓ; omega
    rw [ha1, ha2]; rfl
  have hcard_eq := rank2_disjoint_complement_card cls t (fun v => v = 2 * t) (fun _ h => le_of_eq h) U rfl Bad (fun _ => rfl)
  rw [Finset.sum_congr rfl fun ℓ _ => hBad_card ℓ, rank2_card_fin_sum_eq (n + 1) (2 * t) (by omega)] at hcard_eq
  have ha1 : 2 * t + (n + 1) - 1 = 2 * t + n := by omega
  have ha2 : n + 1 - 1 = n := by omega
  rw [ha1, ha2] at hcard_eq
  refine ⟨by rw [hset_eq]; exact Finset.finite_toSet _, ?_⟩
  unfold latticePointCount
  rw [hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hlift_inj]
  have hq : (Good.card : ℚ) + ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) =
      (Nat.choose (2 * t + n) n : ℚ) := by exact_mod_cast hcard_eq
  linarith

/-- Closed-form $h^*$-coefficient of $B(M')$ in dimension `n` for `cls' : Fin (n + 1) → Fin s`. -/
noncomputable def rank2BaseHStarCoeff {n s : ℕ} (cls : Fin (n + 1) → Fin s) (r : ℕ) : ℚ :=
  (Nat.choose (n + 1) (2 * r) : ℚ) -
    ∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ)

private lemma binomBasisPoly_coeff_top (d k : ℕ) :
    (binomBasisPoly d k).coeff d = ((Nat.factorial d : ℚ)⁻¹) := by
  unfold binomBasisPoly
  rw [Polynomial.coeff_C_mul]
  let fac : ℕ → Polynomial ℚ := fun r => X + C (((d - r : ℕ) : ℚ) - (k : ℚ))
  have hprod_eq :
      ∏ r ∈ Finset.range d, (X + C ((d - r : ℕ) : ℚ) - C (k : ℚ)) =
      ∏ r ∈ Finset.range d, fac r :=
    Finset.prod_congr rfl fun r _ => by dsimp [fac]; rw [map_sub]; ring
  rw [hprod_eq]
  have hmon : (∏ r ∈ Finset.range d, fac r).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_add_C _
  have hdeg : (∏ r ∈ Finset.range d, fac r).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_add_C _]
    simp only [fac, Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have hcoeff : (∏ r ∈ Finset.range d, fac r).coeff d = 1 := by
    simpa [hdeg] using hmon.coeff_natDegree
  rw [hcoeff, mul_one]

private lemma natDegree_eq_of_binom_sum_pos (d : ℕ) (c : ℕ → ℚ)
    (hpos : 0 < ∑ r ∈ Finset.range (d + 1), c r) :
    (∑ r ∈ Finset.range (d + 1), C (c r) * binomBasisPoly d r).natDegree = d := by
  have hle : (∑ r ∈ Finset.range (d + 1), C (c r) * binomBasisPoly d r).natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le d, fun r _ =>
      le_trans (Polynomial.natDegree_C_mul_le _ _) (binomBasisPoly_natDegree_le d r)⟩
  have hcoeff : (∑ r ∈ Finset.range (d + 1), C (c r) * binomBasisPoly d r).coeff d =
      (∑ r ∈ Finset.range (d + 1), c r) * ((Nat.factorial d : ℚ)⁻¹) := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, binomBasisPoly_coeff_top]
  have hfac_pos : (0 : ℚ) < ((Nat.factorial d : ℚ)⁻¹) := by positivity
  have hne : (∑ r ∈ Finset.range (d + 1), C (c r) * binomBasisPoly d r).coeff d ≠ 0 := by
    rw [hcoeff]; exact ne_of_gt (mul_pos hpos hfac_pos)
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

private lemma sum_range_two_mul_succ (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), f k =
      f 0 + ∑ j ∈ Finset.range m, (f (2 * j + 1) + f (2 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_choose_even_eq_two_pow (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), Nat.choose (n + 1) (2 * r) = 2 ^ n := by
  rw [Finset.sum_range_succ', Nat.choose_zero_right]
  have hstep : ∑ j ∈ Finset.range n, Nat.choose (n + 1) (2 * (j + 1)) =
      ∑ j ∈ Finset.range n, (Nat.choose n (2 * j + 1) + Nat.choose n (2 * j + 2)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ]
  rw [hstep, add_comm]
  rw [show 1 + ∑ j ∈ Finset.range n, (Nat.choose n (2 * j + 1) + Nat.choose n (2 * j + 2)) =
        Nat.choose n 0 + ∑ j ∈ Finset.range n, (Nat.choose n (2 * j + 1) + Nat.choose n (2 * j + 2))
      by simp, ← sum_range_two_mul_succ (Nat.choose n) n]
  have hsub : ∑ k ∈ Finset.range (n + 1), Nat.choose n k =
      ∑ k ∈ Finset.range (2 * n + 1), Nat.choose n k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [← hsub, Nat.sum_range_choose]

private lemma sum_rank2BadCoeff_eq (n c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    ∑ r ∈ Finset.range (n + 1), rank2BadCoeff n c r = ∑ k ∈ Finset.range c, Nat.choose n k := by
  induction c with
  | zero => omega
  | succ c' ih =>
    rcases Nat.eq_zero_or_pos c' with rfl | hc'
    · rw [Finset.sum_congr rfl fun r _ => rank2BadCoeff_one n r, Finset.sum_eq_single 1]
      · simp
      · intro r _ hr; simp [hr]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · conv_rhs => rw [Finset.sum_range_succ]
      rw [← ih hc' (by omega)]
      have hcongr : ∑ r ∈ Finset.range (n + 1), rank2BadCoeff n (c' + 1) r =
          ∑ r ∈ Finset.range (n + 1),
            (rank2BadCoeff n c' r +
              if 1 ≤ r ∧ r ≤ c' + 1 then
                Nat.choose (c' + 1) r * Nat.choose (n - c' - 1) (r - 1)
              else 0) :=
        Finset.sum_congr rfl fun r _ => rank2BadCoeff_succ n c' r (by omega)
      rw [hcongr, Finset.sum_add_distrib]
      congr 1
      have hfilt : (Finset.range (n + 1)).filter (fun r => 1 ≤ r ∧ r ≤ c' + 1) =
          Finset.Icc 1 (c' + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hfilt]
      have hbij : ∑ r ∈ Finset.Icc 1 (c' + 1),
            Nat.choose (c' + 1) r * Nat.choose (n - c' - 1) (r - 1) =
          ∑ j ∈ Finset.range (c' + 1),
            Nat.choose (n - c' - 1) j * Nat.choose (c' + 1) (c' - j) := by
        refine Finset.sum_bij' (fun r _ => r - 1) (fun j _ => j + 1)
          (fun r hr => by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
          (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
          (fun r hr => by rw [Finset.mem_Icc] at hr; omega)
          (fun j _ => by omega)
          (fun r hr => ?_)
        rw [Finset.mem_Icc] at hr
        rw [mul_comm, ← Nat.choose_symm hr.2, show c' + 1 - r = c' - (r - 1) by omega]
      rw [hbij, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          Nat.choose (n - c' - 1) a * Nat.choose (c' + 1) b), ← Nat.add_choose_eq,
        show n - c' - 1 + (c' + 1) = n by omega]

private lemma choose_lt_of_lt_half {n a b : ℕ} (hab : a < b) (hb : 2 * b ≤ n) :
    Nat.choose n a < Nat.choose n b := by
  induction b with
  | zero => omega
  | succ b' ih =>
    have hstep : Nat.choose n b' < Nat.choose n (b' + 1) := by
      have hrel := Nat.choose_succ_right_eq n b'
      have hpos : 0 < Nat.choose n b' := Nat.choose_pos (by omega)
      have hlt : b' + 1 < n - b' := by omega
      nlinarith
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) hstep
    · exact hstep

private lemma choose_lt_choose_of_lt_symm {n j k : ℕ} (hjk : j < k) (hkn : k < n - j) :
    Nat.choose n j < Nat.choose n k := by
  by_cases hk : 2 * k ≤ n
  · exact choose_lt_of_lt_half hjk hk
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_lt_of_lt_half (by omega) (by omega)

private lemma binomTailSum_add_lt (n A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A + B ≤ n) :
    (∑ k ∈ Finset.range A, Nat.choose n k) + (∑ k ∈ Finset.range B, Nat.choose n k) <
      ∑ k ∈ Finset.range (A + B), Nat.choose n k := by
  wlog hBA : B ≤ A generalizing A B
  · have h := this B A hB hA (by omega) (by omega)
    rw [add_comm B A] at h; omega
  have hsplit : ∑ k ∈ Finset.range (A + B), Nat.choose n k =
      (∑ k ∈ Finset.range A, Nat.choose n k) +
      ∑ j ∈ Finset.range B, Nat.choose n (A + B - 1 - j) := by
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_bij' (fun j _ => B - 1 - j) (fun j _ => B - 1 - j)
      (fun j hj => by rw [Finset.mem_range] at hj ⊢; omega)
      (fun j hj => by rw [Finset.mem_range] at hj ⊢; omega)
      (fun j hj => by rw [Finset.mem_range] at hj; omega)
      (fun j hj => by rw [Finset.mem_range] at hj; omega)
      (fun j hj => by rw [Finset.mem_range] at hj; congr 1; omega)
  rw [hsplit]
  have hlt : ∑ j ∈ Finset.range B, Nat.choose n j <
      ∑ j ∈ Finset.range B, Nat.choose n (A + B - 1 - j) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact choose_lt_choose_of_lt_symm (by omega) (by omega)
  omega

private lemma sum_binomTailSum_lt_of_card_ge_two {ι : Type*} [DecidableEq ι] (n : ℕ)
    (c : ι → ℕ) (S : Finset ι) (hcard : 2 ≤ S.card)
    (hc : ∀ ℓ ∈ S, 1 ≤ c ℓ) (hsum : ∑ ℓ ∈ S, c ℓ ≤ n) :
    ∑ ℓ ∈ S, ∑ k ∈ Finset.range (c ℓ), Nat.choose n k <
      ∑ k ∈ Finset.range (∑ ℓ ∈ S, c ℓ), Nat.choose n k := by
  induction S using Finset.induction_on with
  | empty => simp at hcard
  | insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hcard
    rw [Finset.sum_insert ha] at hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha1 : 1 ≤ c a := hc a (Finset.mem_insert_self a T)
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hT_nonempty with ⟨b, hb⟩
    have hTsum_pos : 1 ≤ ∑ ℓ ∈ T, c ℓ :=
      le_trans (hc b (Finset.mem_insert_of_mem hb))
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb)
    have hT_le : ∑ ℓ ∈ T, ∑ k ∈ Finset.range (c ℓ), Nat.choose n k ≤
        ∑ k ∈ Finset.range (∑ ℓ ∈ T, c ℓ), Nat.choose n k := by
      by_cases hT1 : T.card = 1
      · rcases Finset.card_eq_one.mp hT1 with ⟨x, rfl⟩; simp
      · exact le_of_lt (ih (by omega) (fun ℓ hℓ => hc ℓ (Finset.mem_insert_of_mem hℓ)) (by omega))
    exact lt_of_le_of_lt (Nat.add_le_add_left hT_le _)
      (binomTailSum_add_lt n (c a) (∑ ℓ ∈ T, c ℓ) ha1 hTsum_pos hsum)

private lemma binomTailSum_compl_eq (n A : ℕ) (hA : 1 ≤ A) (hAn : A ≤ n) :
    (∑ k ∈ Finset.range A, Nat.choose n k) +
      (∑ k ∈ Finset.range (n + 1 - A), Nat.choose n k) = 2 ^ n := by
  have hrev : ∑ k ∈ Finset.range (n + 1 - A), Nat.choose n k =
      ∑ j ∈ Finset.Ico A (n + 1), Nat.choose n j := by
    refine Finset.sum_bij' (fun k _ => n - k) (fun j _ => n - j)
      (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega)
      (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun k hk => by rw [Finset.mem_range] at hk; omega)
      (fun j hj => by rw [Finset.mem_Ico] at hj; omega)
      (fun k hk => by rw [Finset.mem_range] at hk; exact (Nat.choose_symm (by omega)).symm)
  rw [hrev, ← Nat.sum_range_choose n]
  have hdisj : Disjoint (Finset.range A) (Finset.Ico A (n + 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
  have hunion : Finset.range A ∪ Finset.Ico A (n + 1) = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma rank2ClassSize_sum {N s : ℕ} (cls : Fin N → Fin s) :
    ∑ ℓ : Fin s, rank2ClassSize cls ℓ = N := by
  unfold rank2ClassSize
  simpa using (Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

/-- **Main Theorem 3 (3b):** Genuine Edmonds polymatroid and closed-form $h^*(I(M))$ for all
loopless rank-2 matroids (exact degree `ehr.natDegree = n`). -/
theorem rank2Indep_ehrhart_and_hStar {n s : ℕ} (cls : Fin n → Fin s)
    (hs : 2 ≤ s) (hsurj : Function.Surjective cls) :
    (rank2Polymatroid cls).Valid ∧
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid cls)) ehr ∧
      ehr.natDegree = n ∧
      hStarPoly n ehr = rank2IndepHStarPoly cls := by
  refine ⟨rank2Polymatroid_valid cls, ?_⟩
  let ehr : Polynomial ℚ :=
    ∑ r ∈ Finset.range (n + 1), C (rank2IndepHStarCoeff cls r) * binomBasisPoly n r
  have hehr_deg : ehr.natDegree = n := by
    refine natDegree_eq_of_binom_sum_pos n (rank2IndepHStarCoeff cls) ?_
    have hsum_eq : ∑ r ∈ Finset.range (n + 1), rank2IndepHStarCoeff cls r =
        ((2 ^ n : ℕ) : ℚ) -
          ((∑ ℓ : Fin s, ∑ k ∈ Finset.range (rank2ClassSize cls ℓ), Nat.choose n k : ℕ) : ℚ) := by
      have hcast : ∀ r : ℕ, rank2IndepHStarCoeff cls r =
          (Nat.choose (n + 1) (2 * r) : ℚ) -
            ∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ) := by
        intro r; unfold rank2IndepHStarCoeff rank2BadCoeff; push_cast; rfl
      simp_rw [hcast]
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_choose_even_eq_two_pow, Finset.sum_comm]
      congr 1
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hb := rank2ClassSize_bounds cls hs hsurj ℓ
      rw [← Nat.cast_sum, sum_rank2BadCoeff_eq n (rank2ClassSize cls ℓ) hb.1 (le_of_lt hb.2)]
    rw [hsum_eq, sub_pos]
    have hlt_nat : ∑ ℓ : Fin s, ∑ k ∈ Finset.range (rank2ClassSize cls ℓ), Nat.choose n k < 2 ^ n := by
      have h1 := sum_binomTailSum_lt_of_card_ge_two n (rank2ClassSize cls) Finset.univ
        (by simpa using hs) (fun ℓ _ => (rank2ClassSize_bounds cls hs hsurj ℓ).1)
        (by rw [rank2ClassSize_sum])
      rw [rank2ClassSize_sum] at h1
      have h2 : ∑ k ∈ Finset.range n, Nat.choose n k < 2 ^ n := by
        rw [← Nat.sum_range_choose n, Finset.sum_range_succ, Nat.choose_self]; omega
      exact lt_trans h1 h2
    exact_mod_cast hlt_nat
  have hehr_eval : ∀ t : ℕ, ehr.eval (t : ℚ) =
      ∑ r ∈ Finset.range (n + 1), rank2IndepHStarCoeff cls r * (Nat.choose (t + n - r) n : ℚ) := by
    intro t
    change (Polynomial.evalRingHom (t : ℚ)) ehr = _
    simp only [ehr, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [binomBasisPoly_eval_nat n r t (by omega)]
  have hehr_match : ∀ t : ℕ,
      (Nat.choose (2 * t + n) n : ℚ) - ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) =
      ehr.eval (t : ℚ) := by
    intro t
    rw [hehr_eval t]
    have hA : (Nat.choose (2 * t + n) n : ℚ) =
        ∑ r ∈ Finset.range (n + 1), (Nat.choose (n + 1) (2 * r) : ℚ) * (Nat.choose (t + n - r) n : ℚ) := by
      exact_mod_cast (choose_even_odd_binom_basis n t).1
    have hB : ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) =
        ∑ r ∈ Finset.range (n + 1),
          (∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ)) * (Nat.choose (t + n - r) n : ℚ) := by
      calc
        ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ)
          = ∑ ℓ : Fin s, ∑ r ∈ Finset.range (n + 1),
              (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ) * (Nat.choose (t + n - r) n : ℚ) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hb := rank2ClassSize_bounds cls hs hsurj ℓ
            exact_mod_cast rank2BadSum_eq_hStar_sum n (rank2ClassSize cls ℓ) t hb.1 (le_of_lt hb.2)
        _ = ∑ r ∈ Finset.range (n + 1), ∑ ℓ : Fin s,
              (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ) * (Nat.choose (t + n - r) n : ℚ) := Finset.sum_comm
        _ = _ := by refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← sub_mul]
    congr 1
    unfold rank2IndepHStarCoeff rank2BadCoeff
    push_cast; rfl
  refine ⟨ehr, fun t => ?_, hehr_deg, ?_⟩
  · have hc := rank2IndepPolytope_latticePointCount cls hs hsurj t
    refine ⟨hc.1, ?_⟩
    change (latticePointCount (rank2IndepPolytope cls) t : ℚ) = ehr.eval (t : ℚ)
    rw [hc.2, hehr_match t]
  · exact hStarPoly_eq_of_binom_eval n ehr (rank2IndepHStarCoeff cls) hehr_eval

/-- Closed-form Ehrhart polynomial and $h^*$-polynomial of a connected base polytope $B(M')$
on `Fin (n + 1)` (`3 ≤ s`, exact degree `ehrB.natDegree = n`). -/
theorem rank2Base_ehrhart_and_hStar {n s : ℕ} (cls : Fin (n + 1) → Fin s)
    (hs : 3 ≤ s) (hsurj : Function.Surjective cls) :
    ∃ ehrB : Polynomial ℚ,
      IsEhrhartPoly (rank2BasePolytope cls) ehrB ∧
      ehrB.natDegree = n ∧
      hStarPoly n ehrB = ∑ r ∈ Finset.range (n + 1), C (rank2BaseHStarCoeff cls r) * X ^ r := by
  have hs2 : 2 ≤ s := by omega
  let ehrB : Polynomial ℚ :=
    ∑ r ∈ Finset.range (n + 1), C (rank2BaseHStarCoeff cls r) * binomBasisPoly n r
  have hehr_deg : ehrB.natDegree = n := by
    refine natDegree_eq_of_binom_sum_pos n (rank2BaseHStarCoeff cls) ?_
    have hsum_eq : ∑ r ∈ Finset.range (n + 1), rank2BaseHStarCoeff cls r =
        ((2 ^ n : ℕ) : ℚ) -
          ((∑ ℓ : Fin s, ∑ k ∈ Finset.range (rank2ClassSize cls ℓ), Nat.choose n k : ℕ) : ℚ) := by
      unfold rank2BaseHStarCoeff
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_choose_even_eq_two_pow, Finset.sum_comm]
      congr 1
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hb := rank2ClassSize_bounds cls hs2 hsurj ℓ
      rw [← Nat.cast_sum, sum_rank2BadCoeff_eq n (rank2ClassSize cls ℓ) hb.1 (by omega)]
    rw [hsum_eq, sub_pos]
    have hlt_nat : ∑ ℓ : Fin s, ∑ k ∈ Finset.range (rank2ClassSize cls ℓ), Nat.choose n k < 2 ^ n := by
      let ℓ₀ : Fin s := ⟨0, by omega⟩
      have hb0 := rank2ClassSize_bounds cls hs2 hsurj ℓ₀
      have htot := rank2ClassSize_sum cls
      have herase_sum : ∑ ℓ ∈ Finset.univ.erase ℓ₀, rank2ClassSize cls ℓ =
          n + 1 - rank2ClassSize cls ℓ₀ := by
        have hsp := Finset.add_sum_erase Finset.univ (rank2ClassSize cls) (Finset.mem_univ ℓ₀)
        omega
      have herase_card : 2 ≤ (Finset.univ.erase ℓ₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ₀), Finset.card_univ, Fintype.card_fin]; omega
      have h1 := sum_binomTailSum_lt_of_card_ge_two n (rank2ClassSize cls) (Finset.univ.erase ℓ₀)
        herase_card (fun ℓ _ => (rank2ClassSize_bounds cls hs2 hsurj ℓ).1) (by omega)
      rw [herase_sum] at h1
      have hsp2 := Finset.add_sum_erase Finset.univ
        (fun ℓ => ∑ k ∈ Finset.range (rank2ClassSize cls ℓ), Nat.choose n k) (Finset.mem_univ ℓ₀)
      have hcompl := binomTailSum_compl_eq n (rank2ClassSize cls ℓ₀) hb0.1 (by omega)
      omega
    exact_mod_cast hlt_nat
  have hehr_eval : ∀ t : ℕ, ehrB.eval (t : ℚ) =
      ∑ r ∈ Finset.range (n + 1), rank2BaseHStarCoeff cls r * (Nat.choose (t + n - r) n : ℚ) := by
    intro t
    change (Polynomial.evalRingHom (t : ℚ)) ehrB = _
    simp only [ehrB, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [binomBasisPoly_eval_nat n r t (by omega)]
  have hehr_match : ∀ t : ℕ,
      (Nat.choose (2 * t + n) n : ℚ) - ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) =
      ehrB.eval (t : ℚ) := by
    intro t
    rw [hehr_eval t]
    have hA : (Nat.choose (2 * t + n) n : ℚ) =
        ∑ r ∈ Finset.range (n + 1), (Nat.choose (n + 1) (2 * r) : ℚ) * (Nat.choose (t + n - r) n : ℚ) := by
      exact_mod_cast (choose_even_odd_binom_basis n t).1
    have hB : ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ) =
        ∑ r ∈ Finset.range (n + 1),
          (∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ)) * (Nat.choose (t + n - r) n : ℚ) := by
      calc
        ∑ ℓ : Fin s, (rank2BadSum n (rank2ClassSize cls ℓ) t : ℚ)
          = ∑ ℓ : Fin s, ∑ r ∈ Finset.range (n + 1),
              (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ) * (Nat.choose (t + n - r) n : ℚ) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hb := rank2ClassSize_bounds cls hs2 hsurj ℓ
            exact_mod_cast rank2BadSum_eq_hStar_sum n (rank2ClassSize cls ℓ) t hb.1 (by omega)
        _ = ∑ r ∈ Finset.range (n + 1), ∑ ℓ : Fin s,
              (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ) * (Nat.choose (t + n - r) n : ℚ) := Finset.sum_comm
        _ = _ := by refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← sub_mul]; rfl
  refine ⟨ehrB, fun t => ?_, hehr_deg, hStarPoly_eq_of_binom_eval n ehrB (rank2BaseHStarCoeff cls) hehr_eval⟩
  have hc := rank2BasePolytope_latticePointCount cls hs2 hsurj t
  exact ⟨hc.1, by rw [hc.2, hehr_match t]⟩

/-- **Main Theorem 3 (3c):** Universal free-element bridge $h^*(I(M)) = h^*(B(M \cup \{e_0\})) + t$
(exact degree `n` on both polytopes). -/
theorem rank2AddFree_bridge {n s : ℕ} (cls : Fin n → Fin s)
    (hs : 2 ≤ s) (hsurj : Function.Surjective cls) :
    ∃ (ehrI ehrB : Polynomial ℚ),
      IsEhrhartPoly (rank2IndepPolytope cls) ehrI ∧ ehrI.natDegree = n ∧
      IsEhrhartPoly (rank2BasePolytope (rank2AddFree cls)) ehrB ∧ ehrB.natDegree = n ∧
      hStarPoly n ehrI = hStarPoly n ehrB + X := by
  have hsurj' : Function.Surjective (rank2AddFree cls) := by
    intro ℓ
    refine Fin.lastCases ⟨Fin.last n, by simp [rank2AddFree]⟩ (fun ℓ₀ => ?_) ℓ
    rcases hsurj ℓ₀ with ⟨i, hi⟩
    exact ⟨i.castSucc, by simp [rank2AddFree, hi]⟩
  rcases (rank2Indep_ehrhart_and_hStar cls hs hsurj).2 with ⟨ehrI, hI_ehr, hI_deg, hI_hstar⟩
  rcases rank2Base_ehrhart_and_hStar (rank2AddFree cls) (by omega) hsurj' with
    ⟨ehrB, hB_ehr, hB_deg, hB_hstar⟩
  have hcs_cast : ∀ ℓ : Fin s, rank2ClassSize (rank2AddFree cls) ℓ.castSucc = rank2ClassSize cls ℓ := by
    intro ℓ
    unfold rank2ClassSize
    symm
    refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simp [rank2AddFree, hi]
    · intro i₁ _ i₂ _ h; exact Fin.castSucc_inj.mp h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Fin.lastCases ?_ (fun i => ?_) j hj
      · intro h; simp only [rank2AddFree, Fin.lastCases_last] at h
        exact absurd h (Fin.castSucc_ne_last ℓ).symm
      · intro h; simp only [rank2AddFree, Fin.lastCases_castSucc] at h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.castSucc_inj.mp h⟩, rfl⟩
  have hcs_last : rank2ClassSize (rank2AddFree cls) (Fin.last s) = 1 := by
    unfold rank2ClassSize
    have hset : Finset.univ.filter (fun i : Fin (n + 1) => rank2AddFree cls i = Fin.last s) =
        {Fin.last n} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.lastCases (by simp [rank2AddFree]) (fun i => ?_) j
      simp only [rank2AddFree, Fin.lastCases_castSucc]
      constructor
      · intro h; exact absurd h (Fin.castSucc_ne_last _)
      · intro h; exact absurd h (Fin.castSucc_ne_last _)
    rw [hset, Finset.card_singleton]
  have hn1 : 1 ≤ n := by
    have hb := rank2ClassSize_bounds cls hs hsurj ⟨0, by omega⟩; omega
  refine ⟨ehrI, ehrB, hI_ehr, hI_deg, hB_ehr, hB_deg, ?_⟩
  rw [hI_hstar, hB_hstar]
  unfold rank2IndepHStarPoly
  have hX : (X : Polynomial ℚ) =
      ∑ r ∈ Finset.range (n + 1), C (if r = 1 then (1 : ℚ) else 0) * X ^ r := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro r _ hr1; simp [hr1]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hrhs_add :
      (∑ r ∈ Finset.range (n + 1), C (rank2BaseHStarCoeff (rank2AddFree cls) r) * X ^ r) + X =
      ∑ r ∈ Finset.range (n + 1),
        (C (rank2BaseHStarCoeff (rank2AddFree cls) r) * X ^ r +
          C (if r = 1 then (1 : ℚ) else 0) * X ^ r) := by
    conv_lhs => rhs; rw [hX]
    rw [Finset.sum_add_distrib]
  rw [hrhs_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← add_mul, ← map_add]
  congr 2
  unfold rank2IndepHStarCoeff rank2BaseHStarCoeff
  rw [Fin.sum_univ_castSucc, hcs_last, rank2BadCoeff_one]
  have hsum_eq : ∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize (rank2AddFree cls) ℓ.castSucc) r : ℚ) =
      ∑ ℓ : Fin s, ∑ i ∈ Finset.range r,
        (Nat.choose (rank2ClassSize cls ℓ + 1) (2 * r - i) : ℚ) *
          (Nat.choose (n - rank2ClassSize cls ℓ) i : ℚ) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hcs_cast ℓ]; unfold rank2BadCoeff; push_cast; rfl
  rw [hsum_eq]
  split_ifs <;> ring

/-- **Main Theorem 3 (3d):** Universal connected parallel-class increment bridge (`3 ≤ s`,
exact degree `n` on both polytopes) contrasting with Fu (`arXiv:2609.37439v2`) base polytopes. -/
theorem rank2IncrClass_bridge {n s : ℕ} (cls : Fin n → Fin s) (ℓ₀ : Fin s)
    (hs : 3 ≤ s) (hsurj : Function.Surjective cls) :
    ∃ (ehrI ehrB : Polynomial ℚ),
      IsEhrhartPoly (rank2IndepPolytope cls) ehrI ∧ ehrI.natDegree = n ∧
      IsEhrhartPoly (rank2BasePolytope (rank2IncrClass cls ℓ₀)) ehrB ∧ ehrB.natDegree = n ∧
      hStarPoly n ehrI = hStarPoly n ehrB +
        ∑ j ∈ Finset.range (rank2ClassSize cls ℓ₀ + 1),
          C ((Nat.choose (rank2ClassSize cls ℓ₀ + 1) (j + 1) *
              Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) j : ℕ) : ℚ) *
            X ^ (j + 1) := by
  have hs2 : 2 ≤ s := by omega
  have hsurj' : Function.Surjective (rank2IncrClass cls ℓ₀) := fun ℓ => by
    rcases hsurj ℓ with ⟨i, hi⟩
    exact ⟨i.castSucc, by simp [rank2IncrClass, hi]⟩
  rcases (rank2Indep_ehrhart_and_hStar cls hs2 hsurj).2 with ⟨ehrI, hI_ehr, hI_deg, hI_hstar⟩
  rcases rank2Base_ehrhart_and_hStar (rank2IncrClass cls ℓ₀) hs hsurj' with
    ⟨ehrB, hB_ehr, hB_deg, hB_hstar⟩
  have hcs_eq : ∀ ℓ : Fin s, rank2ClassSize (rank2IncrClass cls ℓ₀) ℓ =
      rank2ClassSize cls ℓ + if ℓ = ℓ₀ then 1 else 0 := by
    intro ℓ
    unfold rank2ClassSize
    have hsplit : (Finset.univ.filter fun j : Fin (n + 1) => rank2IncrClass cls ℓ₀ j = ℓ).card =
        ((Finset.univ.filter fun i : Fin n => cls i = ℓ).image Fin.castSucc).card +
        if ℓ = ℓ₀ then 1 else 0 := by
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        have hset : Finset.univ.filter (fun j : Fin (n + 1) => rank2IncrClass cls ℓ j = ℓ) =
            insert (Fin.last n) ((Finset.univ.filter fun i : Fin n => cls i = ℓ).image Fin.castSucc) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
          refine Fin.lastCases (by simp [rank2IncrClass]) (fun i => ?_) j
          simp only [rank2IncrClass, Fin.lastCases_castSucc, Fin.castSucc_ne_last, false_or]
          constructor
          · intro h; exact ⟨i, h, rfl⟩
          · rintro ⟨i', hi', heq⟩; rw [← Fin.castSucc_inj.mp heq]; exact hi'
        rw [hset, Finset.card_insert_of_notMem]
        · simp
        · intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
      · have hset : Finset.univ.filter (fun j : Fin (n + 1) => rank2IncrClass cls ℓ₀ j = ℓ) =
            (Finset.univ.filter fun i : Fin n => cls i = ℓ).image Fin.castSucc := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine Fin.lastCases (by simp [rank2IncrClass, Ne.symm hℓ]) (fun i => ?_) j
          simp only [rank2IncrClass, Fin.lastCases_castSucc]
          constructor
          · intro h; exact ⟨i, h, rfl⟩
          · rintro ⟨i', hi', heq⟩; rw [← Fin.castSucc_inj.mp heq]; exact hi'
        rw [hset, ite_eq_right_iff.mpr (fun h => absurd h hℓ), add_zero]
    rw [hsplit, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  have hbd := rank2ClassSize_bounds cls hs2 hsurj ℓ₀
  refine ⟨ehrI, ehrB, hI_ehr, hI_deg, hB_ehr, hB_deg, ?_⟩
  rw [hI_hstar, hB_hstar]
  unfold rank2IndepHStarPoly
  have htail :
      ∑ j ∈ Finset.range (rank2ClassSize cls ℓ₀ + 1),
        C ((Nat.choose (rank2ClassSize cls ℓ₀ + 1) (j + 1) *
            Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) j : ℕ) : ℚ) * X ^ (j + 1) =
      ∑ r ∈ Finset.range (n + 1),
        C ((if 1 ≤ r ∧ r ≤ rank2ClassSize cls ℓ₀ + 1 then
            Nat.choose (rank2ClassSize cls ℓ₀ + 1) r *
              Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) (r - 1)
          else 0 : ℕ) : ℚ) * X ^ r := by
    have hfilt : (Finset.range (n + 1)).filter (fun r => 1 ≤ r ∧ r ≤ rank2ClassSize cls ℓ₀ + 1) =
        Finset.Icc 1 (rank2ClassSize cls ℓ₀ + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    have hsub :
        ∑ r ∈ Finset.range (n + 1),
          C ((if 1 ≤ r ∧ r ≤ rank2ClassSize cls ℓ₀ + 1 then
              Nat.choose (rank2ClassSize cls ℓ₀ + 1) r *
                Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) (r - 1)
            else 0 : ℕ) : ℚ) * X ^ r =
        ∑ r ∈ Finset.Icc 1 (rank2ClassSize cls ℓ₀ + 1),
          C ((Nat.choose (rank2ClassSize cls ℓ₀ + 1) r *
              Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) (r - 1) : ℕ) : ℚ) * X ^ r := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [hsub]
    refine Finset.sum_bij' (fun j _ => j + 1) (fun r _ => r - 1)
      (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun r hr => by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
      (fun j hj => by rw [Finset.mem_range] at hj; omega)
      (fun r hr => by rw [Finset.mem_Icc] at hr; omega)
      (fun j _ => by simp)
  rw [htail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← add_mul, ← map_add]
  congr 2
  unfold rank2IndepHStarCoeff rank2BaseHStarCoeff
  have hdiff_sum :
      (∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize (rank2IncrClass cls ℓ₀) ℓ) r : ℚ)) -
      (∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ)) =
      ((if 1 ≤ r ∧ r ≤ rank2ClassSize cls ℓ₀ + 1 then
          Nat.choose (rank2ClassSize cls ℓ₀ + 1) r *
            Nat.choose (n - rank2ClassSize cls ℓ₀ - 1) (r - 1)
        else 0 : ℕ) : ℚ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ℓ₀]
    · rw [hcs_eq ℓ₀]
      simp only [↓reduceIte]
      rw [rank2BadCoeff_succ n (rank2ClassSize cls ℓ₀) r hbd.2]
      push_cast; ring
    · intro ℓ _ hne
      rw [hcs_eq ℓ, ite_eq_right_iff.mpr (fun h => absurd h hne), add_zero, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ ℓ₀) hnot
  have hcast_ind :
      ∑ ℓ : Fin s, ∑ i ∈ Finset.range r,
        (Nat.choose (rank2ClassSize cls ℓ + 1) (2 * r - i) : ℚ) *
          (Nat.choose (n - rank2ClassSize cls ℓ) i : ℚ) =
      ∑ ℓ : Fin s, (rank2BadCoeff n (rank2ClassSize cls ℓ) r : ℚ) := by
    refine Finset.sum_congr rfl fun ℓ _ => by unfold rank2BadCoeff; push_cast; rfl
  rw [hcast_ind]; linarith

end

end PreorderFilter

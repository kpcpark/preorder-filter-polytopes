module

public import Mathlib.Tactic
public import PreorderFilter.Postnikov

/-!
# Preorder-Filter Polytopes — Module 3: Magic Calculus & Universal Disproof of Conjecture 6.1

Proves the complete `MainTheorem1Spec`:
1. Exact algebra of `magicPoly d p`: additivity, multiplicativity, Thawinrak `Eq. (1)` inversion,
   and Postnikov magic expansion `magicPoly_pgEhrhartPoly`.
2. Universal magic boundary laws (`c_0 = 1`, `c_1 = ∑ y_i H_{|I_i|} - n ≥ 0`, and for `n ≥ 2`,
   `m = n, y = 1, 1 ∈ P_G`: `c_n = 0` and `c_{n-1} = cNm1Formula G`).
3. Cyclic-interval expansion lemma and exact closed-form `c_{n-1}(C_n^(k)) = 1 + (-1)^k / k * C(n-2, k-1)`
   for all `2 ≤ k < n`, disproving Conjecture 6.1 for all odd `k ≥ 3` and `n ≥ k + 3` (with boundary
   zero at `n = k + 2`).
4. Zero-toggling involution and exact directed-acyclic (upper-triangular) reflexive 3-band formula
   `c_{n-1}(path3_n) = -(n - 5) / 6` (`n ≥ 4`), disproving Conjecture 6.1 for all `n ≥ 6` even for
   directed-acyclic reflexive relations.
5. Weighted product disproof `C_n^(3) ⊔ K_{1,1}` (`n ≥ 6, Y ≥ 2`) with `c_n = -(Y - 1) * n(n - 5) / 6 < 0`.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Exact Algebra of `magicPoly` & Postnikov Magic Expansion -/

lemma magicPoly_zero (d : ℕ) : magicPoly d 0 = 0 := by
  simp [magicPoly]

lemma magicPoly_add (d : ℕ) (p q : Polynomial ℚ) :
    magicPoly d (p + q) = magicPoly d p + magicPoly d q := by
  unfold magicPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, map_add]; ring

lemma magicPoly_C_mul (d : ℕ) (c : ℚ) (p : Polynomial ℚ) :
    magicPoly d (C c * p) = C c * magicPoly d p := by
  unfold magicPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]; ring

lemma magicPoly_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℚ) :
    magicPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, magicPoly d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [magicPoly_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, magicPoly_add, ih]

lemma magicPoly_monomial (d k : ℕ) (c : ℚ) (hk : k ≤ d) :
    magicPoly d (C c * X ^ k) = C c * X ^ k * (1 - X) ^ (d - k) := by
  unfold magicPoly
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

lemma magicPoly_mul {d1 d2 : ℕ} {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    magicPoly (d1 + d2) (p * q) = magicPoly d1 p * magicPoly d2 q := by
  have hp_eq : p = ∑ i ∈ Finset.range (d1 + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq_eq : q = ∑ j ∈ Finset.range (d2 + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp_eq, hq_eq]
  rw [Finset.sum_mul]
  rw [magicPoly_sum]
  have hrhs : magicPoly d1 p * magicPoly d2 q =
      ∑ i ∈ Finset.range (d1 + 1),
        ∑ j ∈ Finset.range (d2 + 1),
          (C (p.coeff i) * X ^ i * (1 - X) ^ (d1 - i)) *
          (C (q.coeff j) * X ^ j * (1 - X) ^ (d2 - j)) := by
    unfold magicPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, magicPoly_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ d1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ d2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
      C (p.coeff i * q.coeff j) * X ^ (i + j) := by
    rw [map_mul, pow_add]; ring
  rw [hmul, magicPoly_monomial (d1 + d2) (i + j) _ (by omega)]
  have hsub : d1 + d2 - (i + j) = (d1 - i) + (d2 - j) := by omega
  rw [hsub, pow_add, pow_add, map_mul]; ring

lemma magicPoly_raise_deg {d r : ℕ} {p : Polynomial ℚ} (hp : p.natDegree ≤ d) :
    magicPoly (d + r) p = magicPoly d p * (1 - X) ^ r := by
  have h1 : magicPoly r (1 : Polynomial ℚ) = (1 - X) ^ r := by
    simpa using magicPoly_monomial r 0 1 (Nat.zero_le r)
  have hmul := magicPoly_mul hp (d2 := r) (q := 1) (by simp)
  simpa [h1] using hmul

lemma magicPoly_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → Polynomial ℚ)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    magicPoly (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, magicPoly (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [magicPoly]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod_deg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      le_trans (Polynomial.natDegree_prod_le s f)
        (Finset.sum_le_sum fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
    rw [magicPoly_mul (hdeg a (Finset.mem_insert_self a s)) hprod_deg,
      ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))]

/-- Thawinrak `Eq. (1)` inversion: `p(t) = ∑_{i=0}^d c_i t^i (1 + t)^{d - i}` whenever `deg p ≤ d`. -/
theorem magicPoly_inversion (d : ℕ) (p : Polynomial ℚ) (hp : p.natDegree ≤ d) :
    p = ∑ i ∈ Finset.range (d + 1),
      C ((magicPoly d p).coeff i) * X ^ i * (1 + X) ^ (d - i) := by
  let invOp : Polynomial ℚ → Polynomial ℚ := fun q =>
    ∑ i ∈ Finset.range (d + 1), C (q.coeff i) * X ^ i * (1 + X) ^ (d - i)
  have hinv_add : ∀ q1 q2, invOp (q1 + q2) = invOp q1 + invOp q2 := by
    intro q1 q2; dsimp [invOp]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
  have hinv_C : ∀ c q, invOp (C c * q) = C c * invOp q := by
    intro c q; dsimp [invOp]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, map_mul]; ring
  have hinv_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
      invOp (∑ j ∈ s, f j) = ∑ j ∈ s, invOp (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [invOp]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hinv_add, ih]
  have hmon : ∀ k ≤ d, invOp (magicPoly d (C (1 : ℚ) * X ^ k)) = X ^ k := by
    intro k hk
    rw [magicPoly_monomial d k 1 hk]
    simp only [map_one, one_mul]
    have hcoeff : ∀ i, ((X : Polynomial ℚ) ^ k * (1 - X) ^ (d - k)).coeff i =
        if k ≤ i ∧ i ≤ d then (-1 : ℚ) ^ (i - k) * (Nat.choose (d - k) (i - k) : ℚ) else 0 := by
      intro i
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
      by_cases hki : k ≤ i
      · simp only [hki, true_and, ↓reduceIte]
        have hbin : (1 - X : Polynomial ℚ) ^ (d - k) =
            ∑ j ∈ Finset.range (d - k + 1), C ((-1 : ℚ) ^ j * (Nat.choose (d - k) j : ℚ)) * X ^ j := by
          rw [sub_eq_add_neg, add_comm, add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
            map_natCast]
          ring
        rw [hbin, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        by_cases hid : i ≤ d
        · simp only [hid, ↓reduceIte]
          rw [Finset.sum_eq_single (i - k)]
          · rw [Polynomial.coeff_C_mul_X_pow]; simp
          · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · simp only [hid, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have hne : i - k ≠ j := by omega
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
      · simp [hki]
    dsimp [invOp]
    have hsum1 : ∑ i ∈ Finset.range (d + 1),
        C (((X : Polynomial ℚ) ^ k * (1 - X) ^ (d - k)).coeff i) * X ^ i * (1 + X) ^ (d - i) =
        ∑ j ∈ Finset.range (d - k + 1),
          C ((-1 : ℚ) ^ j * (Nat.choose (d - k) j : ℚ)) * X ^ (k + j) * (1 + X) ^ (d - k - j) := by
      rw [Finset.sum_congr rfl fun i _ => by rw [hcoeff i]]
      have hfilt : ∑ i ∈ Finset.range (d + 1),
          C (if k ≤ i ∧ i ≤ d then (-1 : ℚ) ^ (i - k) * (Nat.choose (d - k) (i - k) : ℚ) else 0) *
            X ^ i * (1 + X) ^ (d - i) =
          ∑ i ∈ (Finset.range (d + 1)).filter (fun i => k ≤ i),
            C ((-1 : ℚ) ^ (i - k) * (Nat.choose (d - k) (i - k) : ℚ)) *
              X ^ i * (1 + X) ^ (d - i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hki : k ≤ i <;> simp [hki, hid]
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi; exact Finset.mem_range.mpr (by omega)
      · intro i1 h1 i2 h2 heq; rw [Finset.mem_filter] at h1 h2; omega
      · intro j hj; refine ⟨k + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h1 : k + (i - k) = i := by omega
        have h2 : d - k - (i - k) = d - i := by omega
        rw [h1, h2]
    rw [hsum1]
    have hfact : ∑ j ∈ Finset.range (d - k + 1),
        C ((-1 : ℚ) ^ j * (Nat.choose (d - k) j : ℚ)) * X ^ (k + j) * (1 + X) ^ (d - k - j) =
        X ^ k * ∑ j ∈ Finset.range (d - k + 1),
          (-X) ^ j * (1 + X) ^ (d - k - j) * (Nat.choose (d - k) j : Polynomial ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, map_mul, map_pow, map_neg, map_one, map_natCast, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hfact, ← add_pow (-X) (1 + X) (d - k)]
    have hcancel : (-X : Polynomial ℚ) + (1 + X) = 1 := by ring
    rw [hcancel, one_pow, mul_one]
  change p = invOp (magicPoly d p)
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [magicPoly_sum, hinv_sum]
  symm
  calc ∑ k ∈ Finset.range (d + 1), invOp (magicPoly d (C (p.coeff k) * X ^ k))
      = ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * X ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : C (p.coeff k) * X ^ k = C (p.coeff k) * (C (1 : ℚ) * X ^ k) := by
          rw [map_one, one_mul]
        conv_lhs => rw [h1]
        rw [magicPoly_C_mul, hinv_C, hmon k hkd]
    _ = p := (Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

/-- Single-coordinate rising magic factor `(1 / a!) * ∏_{r=0}^{a-1} (r + (y - r) * X)`. -/
noncomputable def risingMagicFactor (y a : ℕ) : Polynomial ℚ :=
  C ((Nat.factorial a : ℚ)⁻¹) *
    ∏ r ∈ Finset.range a, (C (r : ℚ) + C ((y : ℚ) - (r : ℚ)) * X)

lemma risingChoosePoly_natDegree_le (y a : ℕ) : (risingChoosePoly y a).natDegree ≤ a := by
  unfold risingChoosePoly
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ r ∈ Finset.range a, (C (y : ℚ) * X + C (r : ℚ)).natDegree
      ≤ ∑ _r ∈ Finset.range a, 1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp
    _ = a := by simp

lemma magicPoly_risingChoosePoly (y a : ℕ) :
    magicPoly a (risingChoosePoly y a) = risingMagicFactor y a := by
  unfold risingChoosePoly risingMagicFactor
  rw [magicPoly_C_mul]
  congr 1
  have h1 : a = ∑ _r ∈ Finset.range a, (1 : ℕ) := by simp
  conv_lhs => arg 1; rw [h1]
  rw [magicPoly_prod]
  · refine Finset.prod_congr rfl fun r _ => ?_
    have hlin : C (y : ℚ) * X + C (r : ℚ) = C (r : ℚ) * X ^ 0 + C (y : ℚ) * X ^ 1 := by ring
    rw [hlin, magicPoly_add, magicPoly_monomial 1 0 _ (by omega),
      magicPoly_monomial 1 1 _ (by omega)]
    simp only [pow_zero, mul_one, pow_one, Nat.sub_zero, Nat.sub_self, map_sub]
    ring
  · intro r _
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans Polynomial.natDegree_mul_le ?_; simp

/-- Explicit Postnikov expansion of `magicPoly n (pgEhrhartPoly G y)`. -/
theorem magicPoly_pgEhrhartPoly {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    magicPoly n (pgEhrhartPoly G y) =
      ∑ a ∈ draconianFinset G,
        (1 - X) ^ (n - ∑ i : Fin m, a i) * ∏ i : Fin m, risingMagicFactor (y i) (a i) := by
  unfold pgEhrhartPoly
  rw [magicPoly_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsum_le : ∑ i : Fin m, a i ≤ n :=
    le_trans ((Finset.mem_filter.mp ha).2 Finset.univ)
      (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
  have hdeg : (∏ i : Fin m, risingChoosePoly (y i) (a i)).natDegree ≤ ∑ i : Fin m, a i :=
    le_trans (Polynomial.natDegree_prod_le _ _)
      (Finset.sum_le_sum fun i _ => risingChoosePoly_natDegree_le (y i) (a i))
  have hn_eq : n = (∑ i : Fin m, a i) + (n - ∑ i : Fin m, a i) := by omega
  conv_lhs => rw [hn_eq]
  rw [magicPoly_raise_deg hdeg, magicPoly_prod _ _ _ (fun i _ => risingChoosePoly_natDegree_le (y i) (a i))]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => magicPoly_risingChoosePoly (y i) (a i)

/-! ### 2. Universal Boundary Laws (`c_0`, `c_1`, `c_n = 0`, and `n ≥ 2 → c_{n-1} = cNm1Formula`) -/

lemma risingMagicFactor_zero (y : ℕ) : risingMagicFactor y 0 = 1 := by
  simp [risingMagicFactor]

lemma risingMagicFactor_one (y : ℕ) : risingMagicFactor y 1 = C (y : ℚ) * X := by
  simp [risingMagicFactor]

lemma risingMagicFactor_coeff_zero (y a : ℕ) :
    (risingMagicFactor y a).coeff 0 = if a = 0 then 1 else 0 := by
  cases a with
  | zero => simp [risingMagicFactor_zero]
  | succ a =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    unfold risingMagicFactor
    rw [Polynomial.coeff_C_mul, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, map_zero, zero_add]
    rw [show (∏ k ∈ Finset.range a, (C ((k + 1 : ℕ) : ℚ) + C ((y : ℚ) - ((k + 1 : ℕ) : ℚ)) * X)) *
        (C (y : ℚ) * X) =
        ((∏ k ∈ Finset.range a, (C ((k + 1 : ℕ) : ℚ) + C ((y : ℚ) - ((k + 1 : ℕ) : ℚ)) * X)) *
          C (y : ℚ)) * X by ring]
    rw [Polynomial.coeff_mul_X_zero, mul_zero]

lemma risingMagicFactor_coeff_one (y a : ℕ) (ha : 1 ≤ a) :
    (risingMagicFactor y a).coeff 1 = (y : ℚ) / (a : ℚ) := by
  cases a with
  | zero => omega
  | succ k =>
    unfold risingMagicFactor
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, map_zero, zero_add]
    have hmul : C ((Nat.factorial (k + 1) : ℚ)⁻¹) *
        ((∏ j ∈ Finset.range k, (C ((j + 1 : ℕ) : ℚ) + C ((y : ℚ) - ((j + 1 : ℕ) : ℚ)) * X)) *
          (C (y : ℚ) * X)) =
        (C ((Nat.factorial (k + 1) : ℚ)⁻¹ * (y : ℚ)) *
          ∏ j ∈ Finset.range k, (C ((j + 1 : ℕ) : ℚ) + C ((y : ℚ) - ((j + 1 : ℕ) : ℚ)) * X)) * X := by
      rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
    have hprod0 : (∏ j ∈ Finset.range k, (C ((j + 1 : ℕ) : ℚ) + C ((y : ℚ) - ((j + 1 : ℕ) : ℚ)) * X)).coeff 0 =
        (Nat.factorial k : ℚ) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      have hnat : ∀ m : ℕ, ∏ j ∈ Finset.range m, (j + 1) = Nat.factorial m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.factorial_succ]; ring
      rw [← hnat k, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hprod0, Nat.factorial_succ, Nat.cast_mul]
    have hne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hne]

lemma risingMagicFactor_unit_natDegree_le (a : ℕ) :
    (risingMagicFactor 1 a).natDegree ≤ if 2 ≤ a then a - 1 else a := by
  by_cases ha : 2 ≤ a
  · simp only [ha, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    unfold risingMagicFactor
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    rw [show 2 + k = k + 1 + 1 by omega, Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero, map_zero, zero_add, sub_self, zero_mul,
      add_zero, map_one, one_mul, mul_one]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X]
    refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_prod_le _ _) 1) ?_
    calc (∑ r ∈ Finset.range k, (C ((r + 1 + 1 : ℕ) : ℚ) + C ((1 : ℚ) - ((r + 1 + 1 : ℕ) : ℚ)) * X).natDegree) + 1
        ≤ (∑ _r ∈ Finset.range k, 1) + 1 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun r _ => ?_) 1
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      _ = k + 1 := by simp
      _ = k + 1 + 1 - 1 := by omega
  · simp only [ha, ↓reduceIte]
    interval_cases a
    · simp [risingMagicFactor_zero]
    · simp [risingMagicFactor_one]

lemma risingMagicFactor_unit_coeff_pred (a : ℕ) (ha : 2 ≤ a) :
    (risingMagicFactor 1 a).coeff (a - 1) = (-1 : ℚ) ^ a / ((a * (a - 1) : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hsub : 2 + k - 1 = k + 1 := by omega
  rw [hsub]
  unfold risingMagicFactor
  rw [show 2 + k = k + 1 + 1 by omega, Finset.prod_range_succ', Finset.prod_range_succ']
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, map_zero, zero_add, sub_self, zero_mul,
    add_zero, map_one, one_mul, mul_one]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
  have hlead : ∀ m : ℕ, (∏ x ∈ Finset.range m,
      (C ((x + 1 + 1 : ℕ) : ℚ) + C ((1 : ℚ) - ((x + 1 + 1 : ℕ) : ℚ)) * X)).coeff m =
      (-1 : ℚ) ^ m * (Nat.factorial m : ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ]
      set P := ∏ x ∈ Finset.range m, (C ((x + 1 + 1 : ℕ) : ℚ) + C ((1 : ℚ) - ((x + 1 + 1 : ℕ) : ℚ)) * X)
      have hPdeg : P.natDegree ≤ m := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc ∑ x ∈ Finset.range m, (C ((x + 1 + 1 : ℕ) : ℚ) + C ((1 : ℚ) - ((x + 1 + 1 : ℕ) : ℚ)) * X).natDegree
            ≤ ∑ _x ∈ Finset.range m, 1 := by
              refine Finset.sum_le_sum fun x _ => le_trans (Polynomial.natDegree_add_le _ _)
                (max_le (by simp) (le_trans Polynomial.natDegree_mul_le
                  (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
          _ = m := by simp
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 1), zero_mul, zero_add,
        show P * (C ((1 : ℚ) - ((m + 1 + 1 : ℕ) : ℚ)) * X) = (P * C ((1 : ℚ) - ((m + 1 + 1 : ℕ) : ℚ))) * X by ring,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ihm, Nat.factorial_succ]
      push_cast; ring
  rw [hlead k]
  have hfact : Nat.factorial (k + 1 + 1) = (2 + k) * (k + 1) * Nat.factorial k := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [hfact]
  have hne1 : ((2 + k : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne3 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  have hpow : (-1 : ℚ) ^ (k + 1 + 1) = (-1 : ℚ) ^ k := by
    rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
  rw [hpow]
  field_simp [hne1, hne2, hne3]; ring

theorem magicPoly_coeff_zero_and_one {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ) :
    (magicPoly n (pgEhrhartPoly G y)).coeff 0 = 1 ∧
    (magicPoly n (pgEhrhartPoly G y)).coeff 1 =
      (∑ i : Fin m, (y i : ℚ) * harmonicRat (G.neighbors i).card) - (n : ℚ) := by
  classical
  have h0_mem : (0 : Fin m → ℕ) ∈ draconianFinset G := by
    simp [draconianFinset]
  have hpow_coeff0 : ∀ d : ℕ, ((1 - X : Polynomial ℚ) ^ d).coeff 0 = 1 := fun d => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]; simp
  have hpow_coeff1 : ∀ d : ℕ, ((1 - X : Polynomial ℚ) ^ d).coeff 1 = -(d : ℚ) := fun d => by
    induction d with
    | zero => simp [Polynomial.coeff_one]
    | succ d ihd =>
      rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, ihd, Polynomial.coeff_mul_X, hpow_coeff0]
      push_cast; ring
  have hprod_coeff0 : ∀ a : Fin m → ℕ,
      (∏ i : Fin m, risingMagicFactor (y i) (a i)).coeff 0 = if a = 0 then 1 else 0 := by
    intro a
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    by_cases ha : a = 0
    · subst ha; simp [risingMagicFactor_zero]
    · simp only [ha, ↓reduceIte]
      have hex : ∃ i : Fin m, a i ≠ 0 := by
        by_contra h; push Not at h; exact ha (funext h)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [← Polynomial.coeff_zero_eq_eval_zero, risingMagicFactor_coeff_zero]
      simp [hi]
  constructor
  · rw [magicPoly_pgEhrhartPoly, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        hpow_coeff0, hprod_coeff0]; simp
    · intro a _ hne
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        hprod_coeff0]
      simp [hne]
    · intro h; exact absurd h0_mem h
  · rw [magicPoly_pgEhrhartPoly, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hcoeff1_term : ∀ a : Fin m → ℕ,
        ((1 - X) ^ (n - ∑ i : Fin m, a i) * ∏ i : Fin m, risingMagicFactor (y i) (a i)).coeff 1 =
        if a = 0 then -(n : ℚ)
        else if (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1 then
          ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0
        else 0 := by
      intro a
      rw [Polynomial.coeff_mul]
      have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hanti1, Finset.sum_pair (by decide)]
      rw [hpow_coeff0, hpow_coeff1, hprod_coeff0]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.sub_zero, ↓reduceIte, mul_one, one_mul]
        have hp1 : (∏ i : Fin m, risingMagicFactor (y i) 0).coeff 1 = 0 := by
          have : ∏ i : Fin m, risingMagicFactor (y i) 0 = 1 :=
            Finset.prod_eq_one fun i _ => risingMagicFactor_zero (y i)
          rw [this, Polynomial.coeff_one]; norm_num
        rw [hp1]; ring
      · simp only [ha0, ↓reduceIte, mul_zero, add_zero, one_mul]
        set supp := Finset.univ.filter fun i : Fin m => a i ≠ 0
        have hsupp_ne : supp.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply ha0; ext i; by_contra hi
          have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        by_cases hcard1 : supp.card = 1
        · simp only [hcard1, ↓reduceIte]
          obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hcard1
          have hi0_ne : a i0 ≠ 0 := by
            have : i0 ∈ supp := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
            exact (Finset.mem_filter.mp this).2
          have hother0 : ∀ j : Fin m, j ≠ i0 → a j = 0 := by
            intro j hj; by_contra hne
            have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            rw [hi0_eq, Finset.mem_singleton] at this; exact hj this
          have hprod_eq : ∏ i : Fin m, risingMagicFactor (y i) (a i) = risingMagicFactor (y i0) (a i0) := by
            rw [Finset.prod_eq_single i0]
            · intro j _ hj; rw [hother0 j hj, risingMagicFactor_zero]
            · intro h; exact absurd (Finset.mem_univ i0) h
          rw [hprod_eq, risingMagicFactor_coeff_one (y i0) (a i0) (Nat.pos_of_ne_zero hi0_ne)]
          rw [Finset.sum_eq_single i0]
          · simp [hi0_ne]
          · intro j _ hj; simp [hother0 j hj]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · simp only [hcard1, ↓reduceIte]
          have hge2 : 2 ≤ supp.card := by have := Finset.one_le_card.mpr hsupp_ne; omega
          obtain ⟨i1, hi1, i2, hi2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < supp.card)
          have hne1 : a i1 ≠ 0 := (Finset.mem_filter.mp hi1).2
          have hne2 : a i2 ≠ 0 := (Finset.mem_filter.mp hi2).2
          have hX_dvd : ∀ i : Fin m, a i ≠ 0 → X ∣ risingMagicFactor (y i) (a i) := fun i hi => by
            rw [Polynomial.X_dvd_iff, risingMagicFactor_coeff_zero]; simp [hi]
          rcases hX_dvd i1 hne1 with ⟨q1, hq1⟩
          rcases hX_dvd i2 hne2 with ⟨q2, hq2⟩
          have hprod_split : ∏ i : Fin m, risingMagicFactor (y i) (a i) =
              risingMagicFactor (y i1) (a i1) * risingMagicFactor (y i2) (a i2) *
                ∏ i ∈ (Finset.univ.erase i1).erase i2, risingMagicFactor (y i) (a i) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i1),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i2⟩)]
            ring
          rw [hprod_split, hq1, hq2]
          rw [show (X * q1) * (X * q2) * ∏ i ∈ (Finset.univ.erase i1).erase i2, risingMagicFactor (y i) (a i) =
              (q1 * q2 * ∏ i ∈ (Finset.univ.erase i1).erase i2, risingMagicFactor (y i) (a i)) * X ^ 2 by ring]
          rw [Polynomial.coeff_mul_X_pow']
          simp
    rw [Finset.sum_congr rfl fun a _ => hcoeff1_term a]
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp only [↓reduceIte]
    have hrest : ∑ a ∈ (draconianFinset G).erase 0,
        (if a = 0 then -(n : ℚ)
         else if (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1 then
           ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0
         else 0) =
        ∑ i : Fin m, (y i : ℚ) * harmonicRat (G.neighbors i).card := by
      let singletons := (draconianFinset G).filter fun a => (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1
      have h1 : ∑ a ∈ (draconianFinset G).erase 0,
          (if a = 0 then -(n : ℚ)
           else if (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1 then
             ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0
           else 0) =
          ∑ a ∈ singletons, ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0 := by
        calc ∑ a ∈ (draconianFinset G).erase 0,
              (if a = 0 then -(n : ℚ)
               else if (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1 then
                 ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0
               else 0)
            = ∑ a ∈ (draconianFinset G).erase 0,
                if (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1 then
                  ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0
                else 0 := by
              refine Finset.sum_congr rfl fun a ha => ?_
              simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
          _ = ∑ a ∈ ((draconianFinset G).erase 0).filter
                (fun a => (Finset.univ.filter fun i : Fin m => a i ≠ 0).card = 1),
                ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0 :=
              (Finset.sum_filter _ _).symm
          _ = ∑ a ∈ singletons, ∑ i : Fin m, if a i ≠ 0 then (y i : ℚ) / (a i : ℚ) else 0 := by
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext a; simp only [Finset.mem_filter, Finset.mem_erase, singletons]
              constructor
              · rintro ⟨⟨_, haD⟩, h1⟩; exact ⟨haD, h1⟩
              · rintro ⟨haD, h1⟩
                refine ⟨⟨?_, haD⟩, h1⟩
                rintro rfl; simp at h1
      rw [h1]
      have hharm : ∑ i : Fin m, (y i : ℚ) * harmonicRat (G.neighbors i).card =
          ∑ p ∈ (Finset.univ : Finset (Fin m)).sigma (fun i => Finset.Icc 1 (G.neighbors i).card),
            (y p.1 : ℚ) / (p.2 : ℚ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold harmonicRat
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro r1 _ r2 _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r _; rw [div_eq_mul_inv]
      rw [hharm]
      refine (Finset.sum_bij (fun p _ => fun j : Fin m => if j = p.1 then p.2 else 0) ?_ ?_ ?_ ?_).symm
      · intro ⟨i, k⟩ hp
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp
        dsimp only at hp
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun j => by
            split_ifs
            · exact Nat.lt_succ_of_le (le_trans hp.2.2 (by simpa using Finset.card_le_univ (G.neighbors i)))
            · exact Nat.succ_pos n, fun S => ?_⟩
          by_cases hiS : i ∈ S
          · rw [Finset.sum_ite_eq' S i (fun _ => k)]; simp only [hiS, ↓reduceIte]
            exact le_trans hp.2.2 (Finset.card_le_card fun r hr => Finset.mem_biUnion.mpr ⟨i, hiS, hr⟩)
          · rw [Finset.sum_ite_eq' S i (fun _ => k)]; simp only [hiS, ↓reduceIte]; exact Nat.zero_le _
        · have hfilt : (Finset.univ.filter fun j : Fin m => (if j = i then k else 0) ≠ 0) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hji : j = i
            · subst hji; simp [show k ≠ 0 by omega]
            · simp [hji]
          rw [hfilt, Finset.card_singleton]
      · intro ⟨i1, k1⟩ h1 ⟨i2, k2⟩ h2 heq
        rw [Finset.mem_sigma, Finset.mem_Icc] at h1 h2
        dsimp only at h1 h2
        have h1' := congr_fun heq i1
        simp only [↓reduceIte] at h1'
        have hi : i1 = i2 := by
          by_contra hne
          simp only [hne, ↓reduceIte] at h1'; omega
        subst hi
        have hk : k1 = k2 := by simpa using h1'
        subst hk; rfl
      · intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp ha.2
        have hi0_ne : a i0 ≠ 0 := by
          have : i0 ∈ Finset.univ.filter fun i : Fin m => a i ≠ 0 := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
          exact (Finset.mem_filter.mp this).2
        have haD := (Finset.mem_filter.mp ha.1).2 {i0}
        simp only [Finset.sum_singleton, Finset.singleton_biUnion] at haD
        refine ⟨⟨i0, a i0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i0, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0_ne, haD⟩⟩, ?_⟩
        ext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp only [hj, ↓reduceIte]
          by_contra hne
          have : j ∈ Finset.univ.filter fun i : Fin m => a i ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
          rw [hi0_eq, Finset.mem_singleton] at this; exact hj this
      · intro ⟨i, k⟩ hp
        rw [Finset.mem_sigma, Finset.mem_Icc] at hp
        dsimp only at hp
        rw [Finset.sum_eq_single i]
        · simp [show k ≠ 0 by omega]
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
    rw [hrest]; ring

theorem magicPoly_coeff_one_nonneg {m n : ℕ} (G : BipartiteGraph m n) (y : Fin m → ℕ)
    (h1 : MinkowskiPolytopeContainsOne G) (hy : ∀ i : Fin m, 1 ≤ y i) :
    0 ≤ (magicPoly n (pgEhrhartPoly G y)).coeff 1 := by
  rw [(magicPoly_coeff_zero_and_one G y).2]
  rcases (minkowskiPolytopeContainsOne_iff_exists_matching G).mp h1 with ⟨f, hfinj, hfmem⟩
  have hge1 : ∀ j : Fin n, (1 : ℚ) ≤ (y (f j) : ℚ) * harmonicRat (G.neighbors (f j)).card := by
    intro j
    have hcard : 1 ≤ (G.neighbors (f j)).card := Finset.one_le_card.mpr ⟨j, hfmem j⟩
    have hharm : (1 : ℚ) ≤ harmonicRat (G.neighbors (f j)).card := by
      unfold harmonicRat
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (G.neighbors (f j)).card ≠ 0)
      rw [hk, Finset.sum_range_succ']
      have hnn : 0 ≤ ∑ x ∈ Finset.range k, (((x : ℚ) + 1 + 1))⁻¹ :=
        Finset.sum_nonneg fun x _ => inv_nonneg.mpr (by positivity)
      norm_num; linarith
    have hyj : (1 : ℚ) ≤ (y (f j) : ℚ) := by exact_mod_cast hy (f j)
    nlinarith
  have hsum_ge : (n : ℚ) ≤ ∑ i : Fin m, (y i : ℚ) * harmonicRat (G.neighbors i).card := by
    calc (n : ℚ)
        = ∑ _j : Fin n, (1 : ℚ) := by simp
      _ ≤ ∑ j : Fin n, (y (f j) : ℚ) * harmonicRat (G.neighbors (f j)).card :=
          Finset.sum_le_sum fun j _ => hge1 j
      _ = ∑ i ∈ Finset.univ.image f, (y i : ℚ) * harmonicRat (G.neighbors i).card :=
          (Finset.sum_image (f := fun i => (y i : ℚ) * harmonicRat (G.neighbors i).card)
            fun _ _ _ _ h => hfinj h).symm
      _ ≤ ∑ i : Fin m, (y i : ℚ) * harmonicRat (G.neighbors i).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith

/-! ### 2B. Top and Penultimate Magic Coefficients (`c_n = 0` & `c_{n-1} = cNm1Formula`) -/

lemma coeff_mul_of_natDegree_le {P Q : Polynomial ℚ} {d1 d2 : ℕ}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) :
    (P * Q).coeff (d1 + d2) = P.coeff d1 * Q.coeff d2 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d1, d2)]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : d1 < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hi), zero_mul]
    · have hj : d2 < j := by
        have hne' : i ≠ d1 ∨ j ≠ d2 := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hj), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : d1 + d2 = d1 + d2)) h

lemma one_sub_X_pow_natDegree_le (d : ℕ) :
    ((1 - X : Polynomial ℚ) ^ d).natDegree ≤ d := by
  refine le_trans Polynomial.natDegree_pow_le ?_
  have h1 : (1 - X : Polynomial ℚ).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
  nlinarith

lemma one_sub_X_pow_coeff_top (d : ℕ) :
    ((1 - X : Polynomial ℚ) ^ d).coeff d = (-1 : ℚ) ^ d := by
  induction d with
  | zero => simp
  | succ d ihd =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (one_sub_X_pow_natDegree_le d) (Nat.lt_succ_self d)),
      Polynomial.coeff_mul_X, ihd, pow_succ]
    ring

lemma sum_powerset_one_sub_X_mul_X (n : ℕ) :
    ∑ S : Finset (Fin n), (1 - X : Polynomial ℚ) ^ (n - S.card) * X ^ S.card = 1 := by
  have h := Finset.prod_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun _ => (X : Polynomial ℚ)) (g := fun _ => (1 - X : Polynomial ℚ))
  have hlhs : ∏ _i : Fin n, ((X : Polynomial ℚ) + (1 - X)) = 1 := by
    refine Finset.prod_eq_one fun _ _ => by ring
  rw [hlhs] at h
  conv_rhs => rw [h]
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_const, Finset.prod_const, hcard, mul_comm]

lemma neg_one_pow_sub_add {a s n : ℕ} (h : a + s ≤ n) :
    (-1 : ℚ) ^ (n - (a + s)) * (-1 : ℚ) ^ a = (-1 : ℚ) ^ n * (-1 : ℚ) ^ s := by
  have hsum : n - (a + s) + a + s = n := by omega
  calc (-1 : ℚ) ^ (n - (a + s)) * (-1 : ℚ) ^ a
      = (-1 : ℚ) ^ (n - (a + s)) * (-1 : ℚ) ^ a * ((-1 : ℚ) ^ 2) ^ s := by norm_num
    _ = (-1 : ℚ) ^ (n - (a + s) + a + s) * (-1 : ℚ) ^ s := by
        rw [← pow_mul, two_mul, pow_add]; simp only [pow_add]; ring
    _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ s := by rw [hsum]

theorem magicPoly_unit_coeff_top_and_pred {n : ℕ} (G : BipartiteGraph n n)
    (hn : 2 ≤ n) (h1 : MinkowskiPolytopeContainsOne G) :
    (magicPoly n (pgEhrhartPoly G (fun _ => 1))).coeff n = 0 ∧
    (magicPoly n (pgEhrhartPoly G (fun _ => 1))).coeff (n - 1) = cNm1Formula G := by
  classical
  let term : (Fin n → ℕ) → Polynomial ℚ := fun a =>
    (1 - X) ^ (n - ∑ i : Fin n, a i) * ∏ i : Fin n, risingMagicFactor 1 (a i)
  let bigSet : (Fin n → ℕ) → Finset (Fin n) := fun a =>
    Finset.univ.filter fun i : Fin n => 2 ≤ a i
  have hsum_le : ∀ a ∈ draconianFinset G, ∑ i : Fin n, a i ≤ n := fun a ha =>
    le_trans ((Finset.mem_filter.mp ha).2 Finset.univ)
      (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
  have hterm_deg : ∀ a ∈ draconianFinset G, (term a).natDegree ≤ n - (bigSet a).card := by
    intro a ha
    have hle := hsum_le a ha
    have hprod_deg : (∏ i : Fin n, risingMagicFactor 1 (a i)).natDegree ≤
        (∑ i : Fin n, a i) - (bigSet a).card := by
      have h1' : (∏ i : Fin n, risingMagicFactor 1 (a i)).natDegree ≤
          ∑ i : Fin n, if 2 ≤ a i then a i - 1 else a i :=
        le_trans (Polynomial.natDegree_prod_le _ _)
          (Finset.sum_le_sum fun i _ => risingMagicFactor_unit_natDegree_le (a i))
      have h2' : (∑ i : Fin n, if 2 ≤ a i then a i - 1 else a i) + (bigSet a).card =
          ∑ i : Fin n, a i := by
        have hc : (bigSet a).card = ∑ i : Fin n, if 2 ≤ a i then 1 else 0 := by
          dsimp only [bigSet]; rw [Finset.card_filter]
        rw [hc, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> omega
      omega
    have hpow_deg := one_sub_X_pow_natDegree_le (n - ∑ i : Fin n, a i)
    have hbig_le : (bigSet a).card ≤ ∑ i : Fin n, a i := by
      have hc : (bigSet a).card = ∑ i : Fin n, if 2 ≤ a i then 1 else 0 := by
        dsimp only [bigSet]; rw [Finset.card_filter]
      rw [hc]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> omega
    refine le_trans Polynomial.natDegree_mul_le ?_
    omega
  let D0 := (draconianFinset G).filter fun a => (bigSet a).card = 0
  let Dpos := (draconianFinset G).filter fun a => ¬ ((bigSet a).card = 0)
  have hsplit0 : magicPoly n (pgEhrhartPoly G (fun _ => 1)) =
      (∑ a ∈ D0, term a) + ∑ a ∈ Dpos, term a := by
    rw [magicPoly_pgEhrhartPoly]
    exact (Finset.sum_filter_add_sum_filter_not (draconianFinset G)
      (fun a => (bigSet a).card = 0) term).symm
  have hD0_sum : ∑ a ∈ D0, term a = 1 := by
    rw [← sum_powerset_one_sub_X_mul_X n]
    refine (Finset.sum_bij (fun (S : Finset (Fin n)) _ =>
        fun j : Fin n => if j ∈ S then 1 else 0) ?_ ?_ ?_ ?_).symm
    · intro S _
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun j => by split_ifs <;> omega, square_containsOne_all_subset_draconian G h1 S⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; dsimp only; split_ifs <;> omega
    · intro S1 _ S2 _ heq
      ext j
      have h := congr_fun heq j
      by_cases h1j : j ∈ S1 <;> by_cases h2j : j ∈ S2 <;> simp [h1j, h2j] at h ⊢
    · intro a ha
      rw [Finset.mem_filter] at ha
      have hle1 : ∀ j : Fin n, a j ≤ 1 := by
        intro j; by_contra hgt
        have hmem : j ∈ bigSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
        have hpos : 0 < (bigSet a).card := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      refine ⟨Finset.univ.filter fun j : Fin n => a j = 1, Finset.mem_univ _, ?_⟩
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hle1 j; split_ifs <;> omega
    · intro S _
      dsimp only [term]
      have hsumS : (∑ i : Fin n, if i ∈ S then 1 else 0) = S.card := by
        simp
      have hprodS : ∏ i : Fin n, risingMagicFactor 1 (if i ∈ S then 1 else 0) = X ^ S.card := by
        calc ∏ i : Fin n, risingMagicFactor 1 (if i ∈ S then 1 else 0)
            = ∏ i : Fin n, if i ∈ S then X else 1 := by
              refine Finset.prod_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S
              · simp [hi, risingMagicFactor_one]
              · simp [hi, risingMagicFactor_zero]
          _ = ∏ _i ∈ S, (X : Polynomial ℚ) := by
              rw [← Finset.prod_filter]; congr 1; ext i; simp
          _ = X ^ S.card := by rw [Finset.prod_const]
      rw [hsumS, hprodS]
  rw [hsplit0, hD0_sum]
  constructor
  · rw [Polynomial.coeff_add, Polynomial.coeff_one]
    simp only [show n ≠ 0 by omega, ↓reduceIte, zero_add]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have hdeg := hterm_deg a ha.1
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [Polynomial.coeff_add, Polynomial.coeff_one]
    simp only [show n - 1 ≠ 0 by omega, ↓reduceIte, zero_add]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    let D1 := (draconianFinset G).filter fun a => (bigSet a).card = 1
    have hDpos_eq : ∑ a ∈ Dpos, (term a).coeff (n - 1) = ∑ a ∈ D1, (term a).coeff (n - 1) := by
      have hfilt : D1 = Dpos.filter fun a => (bigSet a).card = 1 := by
        ext a; simp only [D1, Dpos, Finset.mem_filter]; constructor
        · intro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        · intro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      calc ∑ a ∈ Dpos, (term a).coeff (n - 1)
          = ∑ a ∈ Dpos, if (bigSet a).card = 1 then (term a).coeff (n - 1) else 0 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_filter] at ha
            by_cases hc : (bigSet a).card = 1
            · simp [hc]
            · simp only [hc, ↓reduceIte]
              have hdeg := hterm_deg a ha.1
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        _ = ∑ a ∈ Dpos.filter (fun a => (bigSet a).card = 1), (term a).coeff (n - 1) :=
            (Finset.sum_filter _ _).symm
        _ = ∑ a ∈ D1, (term a).coeff (n - 1) := by rw [hfilt]
    rw [hDpos_eq]
    -- Unfold `cNm1Formula G` into a flat sigma sum and match term-by-term with `D1`.
    unfold cNm1Formula
    rw [Finset.mul_sum]
    have hsig :
        (∑ i : Fin n, (-1 : ℚ) ^ n *
          ∑ a ∈ Finset.Icc 2 (G.neighbors i).card,
            ((a * (a - 1) : ℕ) : ℚ)⁻¹ *
              ∑ S ∈ ((Finset.univ.erase i).powerset.filter fun S =>
                IsDraconian G (fun j => if j = i then a else if j ∈ S then 1 else 0)),
                (-1 : ℚ) ^ S.card) =
        ∑ t ∈ ((Finset.univ : Finset (Fin n)).sigma fun i =>
            (Finset.Icc 2 (G.neighbors i).card).sigma fun a =>
              (Finset.univ.erase i).powerset.filter fun S =>
                IsDraconian G (fun j => if j = i then a else if j ∈ S then 1 else 0)),
          (-1 : ℚ) ^ n * ((t.2.1 * (t.2.1 - 1) : ℕ) : ℚ)⁻¹ * (-1 : ℚ) ^ t.2.2.card := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hsig]
    refine (Finset.sum_bij (fun t _ =>
        fun j : Fin n => if j = t.1 then t.2.1 else if j ∈ t.2.2 then 1 else 0)
        ?_ ?_ ?_ ?_).symm
    · intro ⟨i, a, S⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_powerset] at ht
      rcases ht with ⟨⟨ha2, haN⟩, hSsub, hDrac⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun j => ?_, hDrac⟩
        split_ifs
        · exact Nat.lt_succ_of_le (le_trans haN (by simpa using Finset.card_le_univ (G.neighbors i)))
        · omega
        · omega
      · have hbig : bigSet (fun j => if j = i then a else if j ∈ S then 1 else 0) = {i} := by
          ext j; simp only [bigSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj : j = i
          · subst hj; simp [ha2]
          · simp only [hj, ↓reduceIte]; split_ifs <;> simp
        rw [hbig, Finset.card_singleton]
    · intro ⟨i1, a1, S1⟩ h1t ⟨i2, a2, S2⟩ h2t heq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_powerset] at h1t h2t
      have hi : i1 = i2 := by
        by_contra hne
        have h := congr_fun heq i1
        simp only [↓reduceIte, hne] at h
        split_ifs at h <;> omega
      subst i2
      have ha : a1 = a2 := by
        have h := congr_fun heq i1
        simpa using h
      subst a2
      have hS : S1 = S2 := by
        ext j
        by_cases hj : j = i1
        · subst j
          have h1not : i1 ∉ S1 := fun hm => (Finset.mem_erase.mp (h1t.2.1 hm)).1 rfl
          have h2not : i1 ∉ S2 := fun hm => (Finset.mem_erase.mp (h2t.2.1 hm)).1 rfl
          simp [h1not, h2not]
        · have h := congr_fun heq j
          simp only [hj, ↓reduceIte] at h
          by_cases hm1 : j ∈ S1 <;> by_cases hm2 : j ∈ S2 <;> simp [hm1, hm2] at h ⊢
      subst S2; rfl
    · intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hv.2
      have hi0_ge2 : 2 ≤ v i0 := by
        have : i0 ∈ bigSet v := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
        exact (Finset.mem_filter.mp this).2
      have hv_drac : IsDraconian G v := (Finset.mem_filter.mp hv.1).2
      have hi0_le : v i0 ≤ (G.neighbors i0).card := by
        simpa using hv_drac {i0}
      have hother_le1 : ∀ j : Fin n, j ≠ i0 → v j ≤ 1 := by
        intro j hj; by_contra hgt
        have : j ∈ bigSet v := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
        rw [hi0_eq, Finset.mem_singleton] at this; exact hj this
      let S0 := (Finset.univ.erase i0).filter fun j : Fin n => v j = 1
      have hv_eq : (fun j : Fin n => if j = i0 then v i0 else if j ∈ S0 then 1 else 0) = v := by
        ext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp only [hj, ↓reduceIte, S0, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true, true_and, ne_eq, not_false_eq_true]
          have := hother_le1 j hj; split_ifs <;> omega
      refine ⟨⟨i0, v i0, S0⟩, ?_, hv_eq⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_powerset]
      refine ⟨⟨hi0_ge2, hi0_le⟩, Finset.filter_subset _ _, ?_⟩
      rwa [hv_eq]
    · intro ⟨i, a, S⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_powerset] at ht
      rcases ht with ⟨⟨ha2, _⟩, hSsub, hDrac⟩
      have hi_not_S : i ∉ S := fun hm => (Finset.mem_erase.mp (hSsub hm)).1 rfl
      dsimp only [term]
      have hsum_val : (∑ j : Fin n, if j = i then a else if j ∈ S then 1 else 0) = a + S.card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        calc ∑ j ∈ Finset.univ.erase i, (if j = i then a else if j ∈ S then 1 else 0)
            = ∑ j ∈ Finset.univ.erase i, if j ∈ S then 1 else 0 :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          _ = (S.erase i).card := by simp
          _ = S.card := by rw [Finset.erase_eq_of_notMem hi_not_S]
      have has_le : a + S.card ≤ n := by
        have htot := hDrac Finset.univ
        rw [hsum_val] at htot
        exact le_trans htot (by simpa using Finset.card_le_univ (Finset.univ.biUnion G.neighbors))
      have hprod_val : (∏ j : Fin n, risingMagicFactor 1 (if j = i then a else if j ∈ S then 1 else 0)) =
          risingMagicFactor 1 a * X ^ S.card := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        calc ∏ j ∈ Finset.univ.erase i, risingMagicFactor 1 (if j = i then a else if j ∈ S then 1 else 0)
            = ∏ j ∈ Finset.univ.erase i, if j ∈ S then X else 1 := by
              refine Finset.prod_congr rfl fun j hj => ?_
              simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
              by_cases hjs : j ∈ S
              · simp [hjs, risingMagicFactor_one]
              · simp [hjs, risingMagicFactor_zero]
          _ = ∏ _j ∈ S, (X : Polynomial ℚ) := by
              rw [← Finset.prod_filter]; congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_erase.mp (hSsub h)).1, h⟩⟩
          _ = X ^ S.card := by rw [Finset.prod_const]
      rw [hsum_val, hprod_val]
      have hd_eq : n - 1 = (n - (a + S.card)) + (a - 1 + S.card) := by omega
      have hPdeg : ((1 - X : Polynomial ℚ) ^ (n - (a + S.card))).natDegree ≤ n - (a + S.card) :=
        one_sub_X_pow_natDegree_le _
      have hQdeg : (risingMagicFactor 1 a * X ^ S.card).natDegree ≤ a - 1 + S.card := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1' := risingMagicFactor_unit_natDegree_le a
        simp only [ha2, ↓reduceIte] at h1'
        have h2' : ((X : Polynomial ℚ) ^ S.card).natDegree ≤ S.card := by simp
        omega
      rw [hd_eq, coeff_mul_of_natDegree_le hPdeg hQdeg, one_sub_X_pow_coeff_top,
        Polynomial.coeff_mul_X_pow, risingMagicFactor_unit_coeff_pred a ha2]
      rw [div_eq_mul_inv, ← mul_assoc, neg_one_pow_sub_add has_le]
      ring

/-! ### 3. Circulant Family `C_n^(k)`: Exact Formula & Infinite Odd-`k` Disproof -/

lemma circulantGraph_neighbors_card (n k : ℕ) (hk : k ≤ n) (i : Fin n) :
    ((circulantGraph n k).neighbors i).card = k := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by have := i.isLt; omega)
  have hcard : ((circulantGraph n k).neighbors i).card = (Finset.univ : Finset (Fin k)).card := by
    refine (Finset.card_bij (fun (t : Fin k) _ => (⟨(i.val + t.val) % n, Nat.mod_lt _ hn⟩ : Fin n))
      ?_ ?_ ?_).symm
    · intro t _
      simp only [circulantGraph, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : ((i.val + t.val) % n + n - i.val) % n = t.val := by
        by_cases hlt : i.val + t.val < n
        · rw [Nat.mod_eq_of_lt hlt, show i.val + t.val + n - i.val = t.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hge : n ≤ i.val + t.val := by omega
          have hlt2 : i.val + t.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
            show i.val + t.val - n + n - i.val = t.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; exact t.isLt
    · intro t1 _ t2 _ heq
      have hval : (i.val + t1.val) % n = (i.val + t2.val) % n := congr_arg Fin.val heq
      have hmod1 : ((i.val + t1.val) % n + n - i.val) % n = t1.val := by
        by_cases hlt : i.val + t1.val < n
        · rw [Nat.mod_eq_of_lt hlt, show i.val + t1.val + n - i.val = t1.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hge : n ≤ i.val + t1.val := by omega
          have hlt2 : i.val + t1.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
            show i.val + t1.val - n + n - i.val = t1.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      have hmod2 : ((i.val + t2.val) % n + n - i.val) % n = t2.val := by
        by_cases hlt : i.val + t2.val < n
        · rw [Nat.mod_eq_of_lt hlt, show i.val + t2.val + n - i.val = t2.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hge : n ≤ i.val + t2.val := by omega
          have hlt2 : i.val + t2.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
            show i.val + t2.val - n + n - i.val = t2.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      ext; rw [← hmod1, hval, hmod2]
    · intro r hr
      simp only [circulantGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨(r.val + n - i.val) % n, hr⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp only
      by_cases hir : i.val ≤ r.val
      · have hmod : (r.val + n - i.val) % n = r.val - i.val := by
          rw [show r.val + n - i.val = (r.val - i.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show i.val + (r.val - i.val) = r.val by omega, Nat.mod_eq_of_lt r.isLt]
      · have hmod : (r.val + n - i.val) % n = r.val + n - i.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show i.val + (r.val + n - i.val) = r.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  simpa using hcard

lemma circulantGraph_self_mem (n k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    i ∈ (circulantGraph n k).neighbors i := by
  simp only [circulantGraph, Finset.mem_filter, Finset.mem_univ, true_and]
  have : i.val + n - i.val = n := by omega
  rw [this, Nat.mod_self]; omega

lemma circulantGraph_containsOne (n k : ℕ) (hk : 1 ≤ k) :
    MinkowskiPolytopeContainsOne (circulantGraph n k) :=
  (minkowskiPolytopeContainsOne_iff_exists_matching _).mpr
    ⟨id, Function.injective_id, fun j => circulantGraph_self_mem n k hk j⟩

lemma circulantGraph_biUnion_card_ge {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∀ k : ℕ, 1 ≤ k → min n (A.card + k - 1) ≤ (A.biUnion (circulantGraph n k).neighbors).card := by
  have hn : 0 < n := by rcases hA with ⟨a, _⟩; exact Nat.pos_of_ne_zero (by have := a.isLt; omega)
  let shift1 : Fin n → Fin n := fun r => ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩
  have hshift_reach : ∀ (r0 r : Fin n), ∃ t : ℕ, shift1^[t] r0 = r := by
    intro r0 r
    have hiter : ∀ t : ℕ, (shift1^[t] r0).val = (r0.val + t) % n := by
      intro t
      induction t with
      | zero => simp [Nat.mod_eq_of_lt r0.isLt]
      | succ t iht =>
        rw [Function.iterate_succ_apply']
        dsimp only [shift1]
        rw [iht, Nat.mod_add_mod, Nat.add_assoc]
    refine ⟨(r.val + n - r0.val) % n, ?_⟩
    ext; rw [hiter]
    by_cases hle : r0.val ≤ r.val
    · have hmod : (r.val + n - r0.val) % n = r.val - r0.val := by
        rw [show r.val + n - r0.val = (r.val - r0.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show r0.val + (r.val - r0.val) = r.val by omega, Nat.mod_eq_of_lt r.isLt]
    · have hmod : (r.val + n - r0.val) % n = r.val + n - r0.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show r0.val + (r.val + n - r0.val) = r.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hsub : A ⊆ A.biUnion (circulantGraph n 1).neighbors := fun i hi =>
      Finset.mem_biUnion.mpr ⟨i, hi, circulantGraph_self_mem n 1 le_rfl i⟩
    have hc := Finset.card_le_card hsub
    omega
  | succ k hk ih =>
    set Bk := A.biUnion (circulantGraph n k).neighbors
    set Bk1 := A.biUnion (circulantGraph n (k + 1)).neighbors
    have hsub : Bk ⊆ Bk1 := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨i, hiA, hri⟩
      simp only [circulantGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hri
      exact Finset.mem_biUnion.mpr ⟨i, hiA, by simp [circulantGraph]; omega⟩
    have hshift_mem : ∀ r ∈ Bk, shift1 r ∈ Bk1 := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨i, hiA, hri⟩
      simp only [circulantGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hri
      refine Finset.mem_biUnion.mpr ⟨i, hiA, ?_⟩
      simp only [circulantGraph, Finset.mem_filter, Finset.mem_univ, true_and, shift1]
      have hmod_step : ((r.val + 1) % n + n - i.val) % n = ((r.val + n - i.val) % n + 1) % n := by
        by_cases hr1 : r.val + 1 < n
        · rw [Nat.mod_eq_of_lt hr1]
          by_cases hir : i.val ≤ r.val
          · have hm1 : (r.val + 1 + n - i.val) % n = (r.val - i.val + 1) % n := by
              rw [show r.val + 1 + n - i.val = (r.val - i.val + 1) + n by omega, Nat.add_mod_right]
            have hm2 : (r.val + n - i.val) % n = r.val - i.val := by
              rw [show r.val + n - i.val = (r.val - i.val) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hm1, hm2]
          · have hm2 : (r.val + n - i.val) % n = r.val + n - i.val := Nat.mod_eq_of_lt (by omega)
            rw [hm2, show r.val + 1 + n - i.val = (r.val + n - i.val) + 1 by omega]
        · have hrn : r.val + 1 = n := by omega
          rw [hrn, Nat.mod_self, zero_add]
          by_cases hi0 : i.val = 0
          · have hm2 : (r.val + n - i.val) % n = r.val := by
              rw [hi0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
            rw [hm2, hi0, Nat.sub_zero, Nat.mod_self, hrn, Nat.mod_self]
          · have hm2 : (r.val + n - i.val) % n = n - 1 - i.val := by
              rw [show r.val + n - i.val = (n - 1 - i.val) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hm2, show n - 1 - i.val + 1 = n - i.val by omega]
      rw [hmod_step]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    by_cases hfull : Bk.card = n
    · have hc := Finset.card_le_card hsub
      omega
    · have hBk_ne : Bk.Nonempty := by
        rcases hA with ⟨a, ha⟩
        exact ⟨a, Finset.mem_biUnion.mpr ⟨a, ha, circulantGraph_self_mem n k hk a⟩⟩
      have hnot_closed : ∃ r ∈ Bk, shift1 r ∉ Bk := by
        by_contra hcl; push Not at hcl
        rcases hBk_ne with ⟨r0, hr0⟩
        have hall : ∀ r : Fin n, r ∈ Bk := by
          intro r
          rcases hshift_reach r0 r with ⟨t, rfl⟩
          induction t with
          | zero => exact hr0
          | succ t iht => rw [Function.iterate_succ_apply']; exact hcl _ iht
        have heq : Bk = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [heq, Finset.card_univ, Fintype.card_fin] at hfull
        exact hfull rfl
      rcases hnot_closed with ⟨r, hrBk, hsr_not⟩
      have hss : Bk ⊂ Bk1 := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun h => hsr_not (h ▸ hshift_mem r hrBk)⟩
      have hlt := Finset.card_lt_card hss
      omega

lemma circulantGraph_draconian_iff {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (i : Fin n) {a : ℕ} (_ha2 : 2 ≤ a) (hak : a ≤ k)
    {S : Finset (Fin n)} (hS : S ⊆ Finset.univ.erase i) :
    IsDraconian (circulantGraph n k) (fun j => if j = i then a else if j ∈ S then 1 else 0) ↔
      S.card ≤ n - a := by
  have hi_not_S : i ∉ S := fun hm => (Finset.mem_erase.mp (hS hm)).1 rfl
  constructor
  · intro hD
    have htot := hD Finset.univ
    have hsum : (∑ j : Fin n, if j = i then a else if j ∈ S then 1 else 0) = a + S.card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      calc ∑ j ∈ Finset.univ.erase i, (if j = i then a else if j ∈ S then 1 else 0)
          = ∑ j ∈ Finset.univ.erase i, if j ∈ S then 1 else 0 :=
            Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        _ = (S.erase i).card := by simp
        _ = S.card := by rw [Finset.erase_eq_of_notMem hi_not_S]
    rw [hsum] at htot
    have hle : (Finset.univ.biUnion (circulantGraph n k).neighbors).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.biUnion (circulantGraph n k).neighbors)
    omega
  · intro hScard U
    dsimp only
    by_cases hiU : i ∈ U
    · have hU_ne : U.Nonempty := ⟨i, hiU⟩
      have hexp := circulantGraph_biUnion_card_ge U hU_ne k (by omega)
      have hsum_le1 : (∑ j ∈ U, if j = i then a else if j ∈ S then 1 else 0) ≤ a + S.card := by
        rw [← Finset.add_sum_erase _ _ hiU]
        simp only [↓reduceIte]
        refine Nat.add_le_add_left ?_ a
        calc ∑ j ∈ U.erase i, (if j = i then a else if j ∈ S then 1 else 0)
            = ∑ j ∈ U.erase i, if j ∈ S then 1 else 0 :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          _ = ((U ∩ S).erase i).card := by simp
          _ ≤ S.card := Finset.card_le_card fun j hj =>
              (Finset.mem_inter.mp (Finset.mem_erase.mp hj).2).2
      have hsum_le2 : (∑ j ∈ U, if j = i then a else if j ∈ S then 1 else 0) ≤ a + (U.card - 1) := by
        rw [← Finset.add_sum_erase _ _ hiU]
        simp only [↓reduceIte]
        refine Nat.add_le_add_left ?_ a
        calc ∑ j ∈ U.erase i, (if j = i then a else if j ∈ S then 1 else 0)
            ≤ ∑ _j ∈ U.erase i, 1 := Finset.sum_le_sum fun j hj => by
              simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]; split_ifs <;> omega
          _ = (U.erase i).card := by simp
          _ = U.card - 1 := Finset.card_erase_of_mem hiU
      have hU1 : 1 ≤ U.card := Finset.one_le_card.mpr hU_ne
      omega
    · have hsum_le : (∑ j ∈ U, if j = i then a else if j ∈ S then 1 else 0) ≤ U.card := by
        calc ∑ j ∈ U, (if j = i then a else if j ∈ S then 1 else 0)
            ≤ ∑ _j ∈ U, 1 := Finset.sum_le_sum fun j hj => by
              have hji : j ≠ i := fun h => hiU (h ▸ hj)
              simp only [hji, ↓reduceIte]; split_ifs <;> omega
          _ = U.card := by simp
      have hsub : U ⊆ U.biUnion (circulantGraph n k).neighbors := fun j hj =>
        Finset.mem_biUnion.mpr ⟨j, hj, circulantGraph_self_mem n k (by omega) j⟩
      exact le_trans hsum_le (Finset.card_le_card hsub)

lemma sum_powerset_filter_card_le_neg_one_pow {α : Type*} [DecidableEq α]
    (T : Finset α) (hT : 1 ≤ T.card) (r : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ r), (-1 : ℚ) ^ S.card =
      (-1 : ℚ) ^ r * (Nat.choose (T.card - 1) r : ℚ) := by
  have hgroup : ∑ S ∈ T.powerset.filter (fun S => S.card ≤ r), (-1 : ℚ) ^ S.card =
      ∑ s ∈ Finset.range (r + 1), (-1 : ℚ) ^ s * (Nat.choose T.card s : ℚ) := by
    have hmap : ∀ S ∈ T.powerset.filter (fun S => S.card ≤ r), S.card ∈ Finset.range (r + 1) := by
      intro S hS; rw [Finset.mem_filter] at hS; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hfib : (T.powerset.filter (fun S => S.card ≤ r)).filter (fun S => S.card = s) =
        T.powersetCard s := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hST, _⟩, hcs⟩; exact ⟨hST, hcs⟩
      · rintro ⟨hST, hcs⟩; exact ⟨⟨hST, by omega⟩, hcs⟩
    rw [hfib]
    calc ∑ S ∈ T.powersetCard s, (-1 : ℚ) ^ S.card
        = ∑ _S ∈ T.powersetCard s, (-1 : ℚ) ^ s :=
          Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      _ = ((T.powersetCard s).card : ℚ) * (-1 : ℚ) ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (-1 : ℚ) ^ s * (Nat.choose T.card s : ℚ) := by
          rw [Finset.card_powersetCard]; ring
  rw [hgroup]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.card ≠ 0)
  rw [hm]
  simp only [Nat.succ_sub_one]
  have halt : ∀ t : ℕ, ∑ s ∈ Finset.range (t + 1), (-1 : ℚ) ^ s * (Nat.choose (m + 1) s : ℚ) =
      (-1 : ℚ) ^ t * (Nat.choose m t : ℚ) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Finset.sum_range_succ, iht, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
  exact halt r

lemma circulantGraph_cNm1_sum_identity (n : ℕ) :
    ∀ k : ℕ, 2 ≤ k → k < n →
      (n : ℚ) * ∑ a ∈ Finset.Icc 2 k,
          ((-1 : ℚ) ^ a / ((a * (a - 1) : ℕ) : ℚ)) * (Nat.choose (n - 2) (a - 2) : ℚ) =
        1 + ((-1 : ℚ) ^ k / (k : ℚ)) * (Nat.choose (n - 2) (k - 1) : ℚ) := by
  intro k hk2 hkn
  induction k, hk2 using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, show 2 - 1 = 1 by rfl,
      Nat.choose_zero_right, Nat.choose_one_right]
    have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn2]; ring
  | succ k hk ih =>
    have hkn' : k < n := by omega
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih hkn']
    have habs : (Nat.choose (n - 2) k : ℚ) * (k : ℚ) =
        (Nat.choose (n - 2) (k - 1) : ℚ) * ((n - 1 - k : ℕ) : ℚ) := by
      have hnat := Nat.choose_succ_right_eq (n - 2) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : n - 2 - (k - 1) = n - 1 - k := by omega
      rw [h1, h2] at hnat
      exact_mod_cast hnat
    have hsub : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - 1 - (k : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [hsub] at habs
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    have hk10 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    rw [hsub1, hsub2, show (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) by rw [pow_succ]; ring]
    have hchoose_eq : (Nat.choose (n - 2) k : ℚ) =
        (Nat.choose (n - 2) (k - 1) : ℚ) * ((n : ℚ) - 1 - (k : ℚ)) / (k : ℚ) := by
      rw [eq_div_iff hk0]; exact habs
    rw [hchoose_eq]
    push_cast
    field_simp [hk0, hk10]
    ring

theorem circulantGraph_cNm1 {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (magicPoly n (pgEhrhartPoly (circulantGraph n k) (fun _ => 1))).coeff (n - 1) =
      1 + ((-1 : ℚ) ^ k / (k : ℚ)) * (Nat.choose (n - 2) (k - 1) : ℚ) := by
  rw [(magicPoly_unit_coeff_top_and_pred (circulantGraph n k) (by omega)
    (circulantGraph_containsOne n k (by omega))).2]
  unfold cNm1Formula
  have hterm_i : ∀ i : Fin n,
      ∑ a ∈ Finset.Icc 2 ((circulantGraph n k).neighbors i).card,
        ((a * (a - 1) : ℕ) : ℚ)⁻¹ *
          ∑ S ∈ ((Finset.univ.erase i).powerset.filter fun S =>
            IsDraconian (circulantGraph n k) (fun j => if j = i then a else if j ∈ S then 1 else 0)),
            (-1 : ℚ) ^ S.card =
      ∑ a ∈ Finset.Icc 2 k,
        ((a * (a - 1) : ℕ) : ℚ)⁻¹ *
          ((-1 : ℚ) ^ (n - a) * (Nat.choose (n - 2) (a - 2) : ℚ)) := by
    intro i
    rw [circulantGraph_neighbors_card n k (by omega) i]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    congr 1
    have hfilt : ((Finset.univ.erase i).powerset.filter fun S =>
        IsDraconian (circulantGraph n k) (fun j => if j = i then a else if j ∈ S then 1 else 0)) =
        (Finset.univ.erase i).powerset.filter (fun S => S.card ≤ n - a) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro ⟨hS, hD⟩; exact ⟨hS, (circulantGraph_draconian_iff hk2 hkn i ha.1 ha.2 hS).mp hD⟩
      · intro ⟨hS, hC⟩; exact ⟨hS, (circulantGraph_draconian_iff hk2 hkn i ha.1 ha.2 hS).mpr hC⟩
    rw [hfilt]
    have hcard_erase : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [sum_powerset_filter_card_le_neg_one_pow (Finset.univ.erase i) (by omega) (n - a), hcard_erase]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub, ← Nat.choose_symm (by omega : n - a ≤ n - 2)]
    have hsub2 : n - 2 - (n - a) = a - 2 := by omega
    rw [hsub2]
  rw [Finset.sum_congr rfl fun i _ => hterm_i i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_comm ((-1 : ℚ) ^ n) (n : ℚ), mul_assoc, Finset.mul_sum]
  have hre : (n : ℚ) * ∑ a ∈ Finset.Icc 2 k,
      (-1 : ℚ) ^ n * (((a * (a - 1) : ℕ) : ℚ)⁻¹ *
        ((-1 : ℚ) ^ (n - a) * (Nat.choose (n - 2) (a - 2) : ℚ))) =
      (n : ℚ) * ∑ a ∈ Finset.Icc 2 k,
        ((-1 : ℚ) ^ a / ((a * (a - 1) : ℕ) : ℚ)) * (Nat.choose (n - 2) (a - 2) : ℚ) := by
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - a) = (-1 : ℚ) ^ a := by
      have h := neg_one_pow_sub_add (a := a) (s := 0) (n := n) (by omega)
      simp only [add_zero, pow_zero, mul_one] at h
      calc (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - a)
          = ((-1 : ℚ) ^ (n - a) * (-1 : ℚ) ^ a) * (-1 : ℚ) ^ (n - a) := by rw [← h]
        _ = ((-1 : ℚ) ^ 2) ^ (n - a) * (-1 : ℚ) ^ a := by
            rw [← pow_mul, two_mul, pow_add]; ring
        _ = (-1 : ℚ) ^ a := by norm_num
    rw [div_eq_mul_inv]
    calc (-1 : ℚ) ^ n * (((a * (a - 1) : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (n - a) * (Nat.choose (n - 2) (a - 2) : ℚ)))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - a)) * ((a * (a - 1) : ℕ) : ℚ)⁻¹ * (Nat.choose (n - 2) (a - 2) : ℚ) := by ring
      _ = (-1 : ℚ) ^ a * ((a * (a - 1) : ℕ) : ℚ)⁻¹ * (Nat.choose (n - 2) (a - 2) : ℚ) := by rw [hsign]
  rw [hre]
  exact circulantGraph_cNm1_sum_identity n k hk2 hkn

theorem circulantGraph_odd_disproof {k : ℕ} (hk3 : 3 ≤ k) (hodd : Odd k) :
    (magicPoly (k + 2) (pgEhrhartPoly (circulantGraph (k + 2) k) (fun _ => 1))).coeff (k + 1) = 0 ∧
    ∀ n : ℕ, k + 3 ≤ n →
      ¬ IsMagicPositive n (pgEhrhartPoly (circulantGraph n k) (fun _ => 1)) := by
  have hneg1 : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd
  constructor
  · have h := circulantGraph_cNm1 (n := k + 2) (k := k) (by omega) (by omega)
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 2 - 2 = k := by omega
    rw [hsub1, hsub2, hneg1, ← Nat.choose_symm (by omega : k - 1 ≤ k),
      show k - (k - 1) = 1 by omega, Nat.choose_one_right] at h
    rw [h]
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    field_simp [hk0]; ring
  · intro n hn hpos
    have hcoeff := circulantGraph_cNm1 (n := n) (k := k) (by omega) (by omega)
    have hnn := hpos (n - 1) (Finset.mem_range.mpr (by omega))
    rw [hcoeff, hneg1] at hnn
    have hchoose_ge : Nat.choose (k + 1) (k - 1) ≤ Nat.choose (n - 2) (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    have hchoose_val : Nat.choose (k + 1) (k - 1) = (k + 1) * k / 2 := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega,
        Nat.choose_two_right, show k + 1 - 1 = k by omega]
    have hgt_nat : k < Nat.choose (n - 2) (k - 1) := by
      have h2 : 2 * k + 1 < (k + 1) * k := by nlinarith
      have hdiv : k < (k + 1) * k / 2 := by omega
      omega
    have hgt_q : (k : ℚ) < (Nat.choose (n - 2) (k - 1) : ℚ) := by exact_mod_cast hgt_nat
    have hkpos : (0 : ℚ) < (k : ℚ) := by positivity
    have hneg : 1 + (-1 : ℚ) / (k : ℚ) * (Nat.choose (n - 2) (k - 1) : ℚ) < 0 := by
      have h1 : (1 : ℚ) < (Nat.choose (n - 2) (k - 1) : ℚ) / (k : ℚ) := (one_lt_div hkpos).mpr hgt_q
      have h2 : (-1 : ℚ) / (k : ℚ) * (Nat.choose (n - 2) (k - 1) : ℚ) =
          -((Nat.choose (n - 2) (k - 1) : ℚ) / (k : ℚ)) := by ring
      linarith
    linarith

/-! ### 4. Acyclic 3-Band Path `path3_n`: Exact Formula & Infinite Disproof -/

lemma acyclicBand3Graph_self_mem (n : ℕ) (i : Fin n) :
    i ∈ (acyclicBand3Graph n).neighbors i := by
  simp [acyclicBand3Graph]

lemma acyclicBand3Graph_containsOne (n : ℕ) :
    MinkowskiPolytopeContainsOne (acyclicBand3Graph n) :=
  (minkowskiPolytopeContainsOne_iff_exists_matching _).mpr
    ⟨id, Function.injective_id, fun j => acyclicBand3Graph_self_mem n j⟩

lemma acyclicBand3Graph_upper_tri (n : ℕ) (i r : Fin n)
    (h : r ∈ (acyclicBand3Graph n).neighbors i) : i.val ≤ r.val :=
  (Finset.mem_filter.mp h).2.1

lemma acyclicBand3Graph_zero_not_mem_of_ne_zero {n : ℕ} (hn : 0 < n) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) : (⟨0, hn⟩ : Fin n) ∉ (acyclicBand3Graph n).neighbors j := by
  simp only [acyclicBand3Graph, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  intro hle
  have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
  omega

lemma acyclicBand3Graph_neighbors_zero_card {n : ℕ} (hn : 4 ≤ n) :
    ((acyclicBand3Graph n).neighbors ⟨0, by omega⟩).card = 3 := by
  have heq : (acyclicBand3Graph n).neighbors ⟨0, by omega⟩ =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext r
    simp only [acyclicBand3Graph, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

lemma acyclicBand3Graph_biUnion_eq_circulant {n : ℕ} (hn : 4 ≤ n) (U : Finset (Fin n))
    (h0 : (⟨0, by omega⟩ : Fin n) ∈ U) :
    U.biUnion (acyclicBand3Graph n).neighbors = U.biUnion (circulantGraph n 3).neighbors := by
  ext r
  simp only [Finset.mem_biUnion, acyclicBand3Graph, circulantGraph, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hjU, hjr, hrlt⟩
    refine ⟨j, hjU, ?_⟩
    have hmod : (r.val + n - j.val) % n = r.val - j.val := by
      rw [show r.val + n - j.val = (r.val - j.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · rintro ⟨j, hjU, hmod⟩
    by_cases hjr : j.val ≤ r.val
    · have hm : (r.val + n - j.val) % n = r.val - j.val := by
        rw [show r.val + n - j.val = (r.val - j.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hmod
      exact ⟨j, hjU, hjr, by omega⟩
    · have hm : (r.val + n - j.val) % n = r.val + n - j.val := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hmod
      exact ⟨⟨0, by omega⟩, h0, Nat.zero_le _, by dsimp only; omega⟩

lemma acyclicBand3Graph_zero_draconian_iff {n : ℕ} (hn : 4 ≤ n) {a : ℕ}
    {S : Finset (Fin n)} :
    IsDraconian (acyclicBand3Graph n)
      (fun j => if j = ⟨0, by omega⟩ then a else if j ∈ S then 1 else 0) ↔
    IsDraconian (circulantGraph n 3)
      (fun j => if j = ⟨0, by omega⟩ then a else if j ∈ S then 1 else 0) := by
  let z0 : Fin n := ⟨0, by omega⟩
  constructor <;> intro hD U
  · by_cases h0 : z0 ∈ U
    · rw [← acyclicBand3Graph_biUnion_eq_circulant hn U h0]; exact hD U
    · have hsum : (∑ j ∈ U, if j = z0 then a else if j ∈ S then 1 else 0) ≤ U.card := by
        calc ∑ j ∈ U, (if j = z0 then a else if j ∈ S then 1 else 0)
            ≤ ∑ _j ∈ U, 1 := Finset.sum_le_sum fun j hj => by
              have hne : j ≠ z0 := fun h => h0 (h ▸ hj)
              simp only [hne, ↓reduceIte]; split_ifs <;> omega
          _ = U.card := by simp
      have hsub : U ⊆ U.biUnion (circulantGraph n 3).neighbors := fun j hj =>
        Finset.mem_biUnion.mpr ⟨j, hj, circulantGraph_self_mem n 3 (by omega) j⟩
      exact le_trans hsum (Finset.card_le_card hsub)
  · by_cases h0 : z0 ∈ U
    · rw [acyclicBand3Graph_biUnion_eq_circulant hn U h0]; exact hD U
    · have hsum : (∑ j ∈ U, if j = z0 then a else if j ∈ S then 1 else 0) ≤ U.card := by
        calc ∑ j ∈ U, (if j = z0 then a else if j ∈ S then 1 else 0)
            ≤ ∑ _j ∈ U, 1 := Finset.sum_le_sum fun j hj => by
              have hne : j ≠ z0 := fun h => h0 (h ▸ hj)
              simp only [hne, ↓reduceIte]; split_ifs <;> omega
          _ = U.card := by simp
      have hsub : U ⊆ U.biUnion (acyclicBand3Graph n).neighbors := fun j hj =>
        Finset.mem_biUnion.mpr ⟨j, hj, acyclicBand3Graph_self_mem n j⟩
      exact le_trans hsum (Finset.card_le_card hsub)

lemma acyclicBand3Graph_nonzero_sum_zero {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (hi : i ≠ ⟨0, by omega⟩) (a : ℕ) :
    ∑ S ∈ ((Finset.univ.erase i).powerset.filter fun S =>
      IsDraconian (acyclicBand3Graph n) (fun j => if j = i then a else if j ∈ S then 1 else 0)),
      (-1 : ℚ) ^ S.card = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hz0_ne_i : z0 ≠ i := hi.symm
  let g : Finset (Fin n) → Finset (Fin n) := fun S => if z0 ∈ S then S.erase z0 else insert z0 S
  refine Finset.sum_involution (fun S _ => g S) ?_ ?_ ?_ ?_
  · intro S _
    dsimp only [g]
    by_cases h0 : z0 ∈ S
    · simp only [h0, ↓reduceIte]
      have hc : (S.erase z0).card + 1 = S.card := by
        have := Finset.card_erase_add_one h0; omega
      rw [← hc, pow_succ]; ring
    · simp only [h0, ↓reduceIte, Finset.card_insert_of_notMem h0, pow_succ]; ring
  · intro S _ _ heq
    dsimp only [g] at heq
    by_cases h0 : z0 ∈ S
    · simp only [h0, ↓reduceIte] at heq
      have hnot : z0 ∉ S.erase z0 := Finset.notMem_erase z0 S
      rw [heq] at hnot; exact hnot h0
    · simp only [h0, ↓reduceIte] at heq
      have hmem : z0 ∈ insert z0 S := Finset.mem_insert_self z0 S
      rw [heq] at hmem; exact h0 hmem
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    rcases hS with ⟨hSsub, hDrac⟩
    dsimp only [g]
    by_cases h0 : z0 ∈ S
    · simp only [h0, ↓reduceIte]
      refine ⟨Finset.Subset.trans (Finset.erase_subset z0 S) hSsub, fun U => ?_⟩
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hDrac U)
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        by_cases hj : j ∈ S.erase z0
        · simp [hj, Finset.mem_of_mem_erase hj]
        · simp only [hj, ↓reduceIte]; exact Nat.zero_le _
    · simp only [h0, ↓reduceIte]
      refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hz0_ne_i, Finset.mem_univ z0⟩, hSsub⟩,
        fun U => ?_⟩
      by_cases hzU : z0 ∈ U
      · let U' := U.erase z0
        have hsum_split : (∑ j ∈ U, if j = i then a else if j ∈ insert z0 S then 1 else 0) =
            1 + ∑ j ∈ U', if j = i then a else if j ∈ S then 1 else 0 := by
          rw [← Finset.add_sum_erase _ _ hzU]
          simp only [hz0_ne_i, ↓reduceIte, Finset.mem_insert_self]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ z0 := (Finset.mem_erase.mp hj).1
          simp [Finset.mem_insert, hjne]
        have hz_not_U' : z0 ∉ U'.biUnion (acyclicBand3Graph n).neighbors := by
          intro hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨j, hjU', hzj⟩
          exact acyclicBand3Graph_zero_not_mem_of_ne_zero (by omega)
            (Finset.mem_erase.mp hjU').1 hzj
        have hsub_ins : insert z0 (U'.biUnion (acyclicBand3Graph n).neighbors) ⊆
            U.biUnion (acyclicBand3Graph n).neighbors := by
          refine Finset.insert_subset_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨z0, hzU, acyclicBand3Graph_self_mem n z0⟩,
            Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset z0 U)⟩
        have hcard_ge : (U'.biUnion (acyclicBand3Graph n).neighbors).card + 1 ≤
            (U.biUnion (acyclicBand3Graph n).neighbors).card := by
          have := Finset.card_le_card hsub_ins
          rw [Finset.card_insert_of_notMem hz_not_U'] at this
          exact this
        have hU'_drac := hDrac U'
        dsimp only at hU'_drac ⊢
        omega
      · have hsum_eq : (∑ j ∈ U, if j = i then a else if j ∈ insert z0 S then 1 else 0) =
            ∑ j ∈ U, if j = i then a else if j ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ z0 := fun h => hzU (h ▸ hj)
          simp [Finset.mem_insert, hjne]
        dsimp only; rw [hsum_eq]; exact hDrac U
  · intro S _
    dsimp only [g]
    by_cases h0 : z0 ∈ S
    · simp only [h0, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase h0]
    · simp only [h0, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert h0]

theorem acyclicBand3Graph_cNm1 {n : ℕ} (hn : 4 ≤ n) :
    (magicPoly n (pgEhrhartPoly (acyclicBand3Graph n) (fun _ => 1))).coeff (n - 1) =
      -(((n : ℚ) - 5) / 6) := by
  rw [(magicPoly_unit_coeff_top_and_pred (acyclicBand3Graph n) (by omega)
    (acyclicBand3Graph_containsOne n)).2]
  unfold cNm1Formula
  let z0 : Fin n := ⟨0, by omega⟩
  rw [Finset.sum_eq_single z0]
  · rw [acyclicBand3Graph_neighbors_zero_card hn]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have heval : ∀ a : ℕ, 2 ≤ a → a ≤ 3 →
        (∑ S ∈ ((Finset.univ.erase z0).powerset.filter fun S =>
          IsDraconian (acyclicBand3Graph n) (fun j => if j = z0 then a else if j ∈ S then 1 else 0)),
          (-1 : ℚ) ^ S.card) =
        (-1 : ℚ) ^ (n - a) * (Nat.choose (n - 2) (a - 2) : ℚ) := by
      intro a ha2 ha3
      have hfilt : ((Finset.univ.erase z0).powerset.filter fun S =>
          IsDraconian (acyclicBand3Graph n) (fun j => if j = z0 then a else if j ∈ S then 1 else 0)) =
          (Finset.univ.erase z0).powerset.filter (fun S => S.card ≤ n - a) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro ⟨hS, hD⟩
          exact ⟨hS, (circulantGraph_draconian_iff (k := 3) (by omega) (by omega) z0 ha2 ha3 hS).mp
            ((acyclicBand3Graph_zero_draconian_iff hn).mp hD)⟩
        · intro ⟨hS, hC⟩
          exact ⟨hS, (acyclicBand3Graph_zero_draconian_iff hn).mpr
            ((circulantGraph_draconian_iff (k := 3) (by omega) (by omega) z0 ha2 ha3 hS).mpr hC)⟩
      rw [hfilt]
      have hcard_erase : (Finset.univ.erase z0).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
      rw [sum_powerset_filter_card_le_neg_one_pow (Finset.univ.erase z0) (by omega) (n - a), hcard_erase]
      rw [show n - 1 - 1 = n - 2 by omega, ← Nat.choose_symm (by omega : n - a ≤ n - 2),
        show n - 2 - (n - a) = a - 2 by omega]
    rw [heval 2 le_rfl (by omega), heval 3 (by omega) le_rfl]
    simp only [Nat.sub_self, show 3 - 2 = 1 by rfl, Nat.choose_zero_right, Nat.choose_one_right]
    have hsign2 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 2) = 1 := by
      have h := neg_one_pow_sub_add (a := 2) (s := 0) (n := n) (by omega)
      simp only [add_zero, pow_zero, mul_one] at h
      calc (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 2)
          = ((-1 : ℚ) ^ (n - 2) * (-1 : ℚ) ^ 2) * (-1 : ℚ) ^ (n - 2) := by rw [← h]
        _ = ((-1 : ℚ) ^ 2) ^ (n - 2) * (-1 : ℚ) ^ 2 := by rw [← pow_mul, two_mul, pow_add]; ring
        _ = 1 := by norm_num
    have hsign3 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 3) = -1 := by
      have h := neg_one_pow_sub_add (a := 3) (s := 0) (n := n) (by omega)
      simp only [add_zero, pow_zero, mul_one] at h
      calc (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 3)
          = ((-1 : ℚ) ^ (n - 3) * (-1 : ℚ) ^ 3) * (-1 : ℚ) ^ (n - 3) := by rw [← h]
        _ = ((-1 : ℚ) ^ 2) ^ (n - 3) * (-1 : ℚ) ^ 3 := by rw [← pow_mul, two_mul, pow_add]; ring
        _ = -1 := by norm_num
    have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    calc (-1 : ℚ) ^ n *
          (((2 * (2 - 1) : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (n - 2) * (1 : ℕ)) +
           ((3 * (3 - 1) : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ (n - 3) * ((n - 2 : ℕ) : ℚ)))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 2)) * (1 / 2) +
          ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 3)) * (((n - 2 : ℕ) : ℚ) / 6) := by norm_num; ring
      _ = -(((n : ℚ) - 5) / 6) := by rw [hsign2, hsign3, hn2]; ring
  · intro i _ hne
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [acyclicBand3Graph_nonzero_sum_zero hn i hne a, mul_zero]
  · intro h; exact absurd (Finset.mem_univ z0) h

theorem acyclicBand3Graph_disproof {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsMagicPositive n (pgEhrhartPoly (acyclicBand3Graph n) (fun _ => 1)) := by
  intro hpos
  have hnn := hpos (n - 1) (Finset.mem_range.mpr (by omega))
  rw [acyclicBand3Graph_cNm1 (by omega)] at hnn
  have hnq : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  linarith

/-! ### 5. Non-Unit Weight Product Family `C_n^(3) ⊔ K_{1,1}` -/

lemma circulantDisjointEdge_containsOne (n : ℕ) :
    MinkowskiPolytopeContainsOne (circulantDisjointEdge n) := by
  refine (minkowskiPolytopeContainsOne_iff_exists_matching _).mpr ⟨id, Function.injective_id, fun j => ?_⟩
  refine Fin.lastCases ?_ ?_ j
  · simp [circulantDisjointEdge]
  · intro i
    simp only [circulantDisjointEdge, id_eq, Fin.lastCases_castSucc, Finset.mem_image]
    exact ⟨i, circulantGraph_self_mem n 3 (by omega) i, rfl⟩

lemma circulantDisjointEdge_draconian_iff (n : ℕ) (a : Fin (n + 1) → ℕ) :
    IsDraconian (circulantDisjointEdge n) a ↔
      IsDraconian (circulantGraph n 3) (fun i => a i.castSucc) ∧ a (Fin.last n) ≤ 1 := by
  constructor
  · intro hD
    refine ⟨fun U => ?_, ?_⟩
    · have hU := hD (U.image Fin.castSucc)
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)] at hU
      have hbi : (U.image Fin.castSucc).biUnion (circulantDisjointEdge n).neighbors =
          (U.biUnion (circulantGraph n 3).neighbors).image Fin.castSucc := by
        ext r; simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨i, hiU, rfl⟩, hrx⟩
          simp only [circulantDisjointEdge, Fin.lastCases_castSucc, Finset.mem_image] at hrx
          rcases hrx with ⟨y, hyi, rfl⟩
          exact ⟨y, ⟨i, hiU, hyi⟩, rfl⟩
        · rintro ⟨y, ⟨i, hiU, hyi⟩, rfl⟩
          exact ⟨i.castSucc, ⟨i, hiU, rfl⟩, by
            simp only [circulantDisjointEdge, Fin.lastCases_castSucc, Finset.mem_image]
            exact ⟨y, hyi, rfl⟩⟩
      rw [hbi, Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at hU
      exact hU
    · have hL := hD {Fin.last n}
      simpa [circulantDisjointEdge] using hL
  · rintro ⟨hD3, hlast⟩ U
    let U0 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.castSucc ∈ U
    have hdisj_img : Fin.last n ∉ U0.image Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i _; exact Fin.castSucc_ne_last i
    have hdisj_bi : Fin.last n ∉ (U0.biUnion (circulantGraph n 3).neighbors).image Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i _; exact Fin.castSucc_ne_last i
    have hsub_bi : (U0.biUnion (circulantGraph n 3).neighbors).image Fin.castSucc ⊆
        U.biUnion (circulantDisjointEdge n).neighbors := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
      rcases Finset.mem_biUnion.mp hy with ⟨i, hiU0, hyi⟩
      have hiU : i.castSucc ∈ U := (Finset.mem_filter.mp hiU0).2
      refine Finset.mem_biUnion.mpr ⟨i.castSucc, hiU, ?_⟩
      simp only [circulantDisjointEdge, Fin.lastCases_castSucc, Finset.mem_image]
      exact ⟨y, hyi, rfl⟩
    by_cases hL : Fin.last n ∈ U
    · have hU_eq : U = insert (Fin.last n) (U0.image Fin.castSucc) := by
        ext x; refine Fin.lastCases ?_ ?_ x
        · simp [hL]
        · intro i
          simp only [Finset.mem_insert, Finset.mem_image, U0, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
          · rintro (h | ⟨j, hj, hji⟩)
            · exact absurd h (Fin.castSucc_ne_last i)
            · have := Fin.castSucc_injective n hji; subst this; exact hj
      rw [hU_eq, Finset.sum_insert hdisj_img,
        Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
      have hsub_ins : insert (Fin.last n) ((U0.biUnion (circulantGraph n 3).neighbors).image Fin.castSucc) ⊆
          (insert (Fin.last n) (U0.image Fin.castSucc)).biUnion (circulantDisjointEdge n).neighbors := by
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨Fin.last n, Finset.mem_insert_self _ _, by simp [circulantDisjointEdge]⟩, ?_⟩
        rw [← hU_eq]; exact hsub_bi
      have hcard_ge : (U0.biUnion (circulantGraph n 3).neighbors).card + 1 ≤
          ((insert (Fin.last n) (U0.image Fin.castSucc)).biUnion (circulantDisjointEdge n).neighbors).card := by
        have := Finset.card_le_card hsub_ins
        rw [Finset.card_insert_of_notMem hdisj_bi,
          Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at this
        exact this
      have hD3' := hD3 U0
      dsimp only at hD3'
      omega
    · have hU_eq : U = U0.image Fin.castSucc := by
        ext x; refine Fin.lastCases ?_ ?_ x
        · simp [hL, hdisj_img]
        · intro i
          simp only [Finset.mem_image, U0, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ => by
            have := Fin.castSucc_injective n hji; subst this; exact hj⟩
      rw [hU_eq, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
      have hcard_ge : (U0.biUnion (circulantGraph n 3).neighbors).card ≤
          ((U0.image Fin.castSucc).biUnion (circulantDisjointEdge n).neighbors).card := by
        rw [← hU_eq]
        have := Finset.card_le_card hsub_bi
        rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at this
      exact le_trans (hD3 U0) hcard_ge

theorem circulantDisjointEdge_ehrhart (n Y : ℕ) :
    pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y) =
      pgEhrhartPoly (circulantGraph n 3) (fun _ => 1) * (C (Y : ℚ) * X + 1) := by
  classical
  unfold pgEhrhartPoly
  have hprod_sum : (∑ a ∈ draconianFinset (circulantGraph n 3),
        ∏ i : Fin n, risingChoosePoly 1 (a i)) * (C (Y : ℚ) * X + 1) =
      ∑ p ∈ (draconianFinset (circulantGraph n 3)) ×ˢ ({0, 1} : Finset ℕ),
        (∏ i : Fin n, risingChoosePoly 1 (p.1 i)) * risingChoosePoly Y p.2 := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_pair (by decide), ← mul_add]
    congr 1
    simp only [risingChoosePoly, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero,
      Nat.cast_one, inv_one, map_one, mul_one, Finset.range_one, Finset.prod_singleton,
      Nat.factorial_one, Nat.cast_zero, map_zero, add_zero, one_mul]
    ring
  rw [hprod_sum]
  refine (Finset.sum_bij (fun (p : (Fin n → ℕ) × ℕ) _ => Fin.lastCases p.2 p.1)
    ?_ ?_ ?_ ?_).symm
  · intro ⟨a0, b⟩ hp
    rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
    dsimp only at hp
    rcases hp with ⟨ha0, hb⟩
    have ha0_bnd := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha0).1)
    have ha0_drac := (Finset.mem_filter.mp ha0).2
    simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.lastCases_last]; rcases hb with rfl | rfl <;> omega
      · intro i; simp only [Fin.lastCases_castSucc]
        have := Finset.mem_range.mp (ha0_bnd i); omega
    · change IsDraconian (circulantDisjointEdge n) (Fin.lastCases b a0)
      rw [circulantDisjointEdge_draconian_iff]
      refine ⟨?_, ?_⟩
      · simpa using ha0_drac
      · simp only [Fin.lastCases_last]; rcases hb with rfl | rfl <;> omega
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
    have hb : b1 = b2 := by
      have := congr_fun heq (Fin.last n); simpa using this
    have ha : a1 = a2 := by
      ext i; have := congr_fun heq i.castSucc; simpa using this
    subst hb ha; rfl
  · intro a ha
    have hD := (circulantDisjointEdge_draconian_iff n a).mp (Finset.mem_filter.mp ha).2
    refine ⟨⟨fun i => a i.castSucc, a (Fin.last n)⟩, ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, by omega⟩
      simp only [draconianFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun i => ?_, hD.1⟩
      have htot := hD.1 {i}
      simp only [Finset.sum_singleton, Finset.singleton_biUnion] at htot
      have hle : ((circulantGraph n 3).neighbors i).card ≤ n := by
        simpa using Finset.card_le_univ ((circulantGraph n 3).neighbors i)
      omega
    · ext x; refine Fin.lastCases (by simp) (fun i => by simp) x
  · intro ⟨a0, b⟩ _
    rw [Fin.prod_univ_castSucc]
    simp [weightUnitLast]

theorem circulantDisjointEdge_disproof {n Y : ℕ} (hn : 6 ≤ n) (hY : 2 ≤ Y) :
    (magicPoly (n + 1) (pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y))).coeff n =
      -(((Y : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 5) / 6)) ∧
    ¬ IsMagicPositive (n + 1) (pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y)) := by
  have hdegL : (C (Y : ℚ) * X + 1).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have hmagL : magicPoly 1 (C (Y : ℚ) * X + 1) = 1 + C ((Y : ℚ) - 1) * X := by
    have hlin : C (Y : ℚ) * X + 1 = C (1 : ℚ) * X ^ 0 + C (Y : ℚ) * X ^ 1 := by
      rw [map_one, pow_zero, pow_one, mul_one]; ring
    rw [hlin, magicPoly_add, magicPoly_monomial 1 0 1 (by omega),
      magicPoly_monomial 1 1 (Y : ℚ) (by omega)]
    simp only [map_one, pow_zero, mul_one, pow_one, Nat.sub_zero, Nat.sub_self, map_sub]
    ring
  have hmag_prod : magicPoly (n + 1) (pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y)) =
      magicPoly n (pgEhrhartPoly (circulantGraph n 3) (fun _ => 1)) * (1 + C ((Y : ℚ) - 1) * X) := by
    rw [circulantDisjointEdge_ehrhart,
      magicPoly_mul (pgEhrhartPoly_natDegree_le (circulantGraph n 3) (fun _ => 1)) hdegL, hmagL]
  have hcoeff : (magicPoly (n + 1)
      (pgEhrhartPoly (circulantDisjointEdge n) (weightUnitLast n Y))).coeff n =
      -(((Y : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 5) / 6)) := by
    rw [hmag_prod, mul_add, mul_one, Polynomial.coeff_add,
      show magicPoly n (pgEhrhartPoly (circulantGraph n 3) (fun _ => 1)) * (C ((Y : ℚ) - 1) * X) =
        (magicPoly n (pgEhrhartPoly (circulantGraph n 3) (fun _ => 1)) * C ((Y : ℚ) - 1)) * X by ring,
      show n = (n - 1) + 1 by omega, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      show (n - 1) + 1 = n by omega]
    have htop := (magicPoly_unit_coeff_top_and_pred (circulantGraph n 3) (by omega)
      (circulantGraph_containsOne n 3 (by omega))).1
    have hpred := circulantGraph_cNm1 (n := n) (k := 3) (by omega) (by omega)
    rw [htop, hpred, zero_add]
    have hch : (Nat.choose (n - 2) 2 : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 3) / 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (n - 2) * (n - 2 - 1) := Nat.even_mul_pred_self (n - 2) |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul,
        Nat.cast_sub (by omega), show n - 2 - 1 = n - 3 by omega, Nat.cast_sub (by omega)]
      norm_num
    rw [show 3 - 1 = 2 by rfl, hch]
    norm_num; ring
  refine ⟨hcoeff, fun hpos => ?_⟩
  have hnn := hpos n (Finset.mem_range.mpr (by omega))
  rw [hcoeff] at hnn
  have hnq : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hYq : (2 : ℚ) ≤ (Y : ℚ) := by exact_mod_cast hY
  have hprod_pos : (0 : ℚ) < ((Y : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 5) / 6) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-! ### 6. Main Theorem 1 Assembly -/

/-- Complete machine-verified proof of `MainTheorem1Spec`. -/
theorem mainTheorem1_proved : MainTheorem1Spec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n G y
    exact ⟨pgPolymatroid_valid G y, minkowskiPolytope_eq_polymatroidPolytope G y,
      postnikov_ehrhart G y, pgEhrhartPoly_natDegree_le G y⟩
  · intro d p hp
    exact magicPoly_inversion d p hp
  · intro m n G y
    exact magicPoly_coeff_zero_and_one G y
  · intro m n G y h1 hy
    exact magicPoly_coeff_one_nonneg G y h1 hy
  · intro n G hn h1
    exact magicPoly_unit_coeff_top_and_pred G hn h1
  · intro n k hk2 hkn
    exact ⟨circulantGraph_containsOne n k (by omega), circulantGraph_cNm1 hk2 hkn⟩
  · intro k hk3 hodd
    exact circulantGraph_odd_disproof hk3 hodd
  · intro n hn
    exact ⟨acyclicBand3Graph_containsOne n, acyclicBand3Graph_upper_tri n,
      acyclicBand3Graph_cNm1 hn⟩
  · intro n hn
    exact acyclicBand3Graph_disproof hn
  · intro n Y hn hY
    refine ⟨circulantDisjointEdge_containsOne n, ?_, (circulantDisjointEdge_disproof hn hY).1,
      (circulantDisjointEdge_disproof hn hY).2⟩
    intro i; refine Fin.lastCases ?_ ?_ i
    · simp only [weightUnitLast, Fin.lastCases_last]; omega
    · intro _; simp [weightUnitLast]

end

end PreorderFilter

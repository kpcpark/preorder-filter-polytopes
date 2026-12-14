module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic
public import PreorderFilter.Rank2Bridge

/-!
# Preorder-Filter Polytopes — Module 7: Laguerre Inequality & Concrete Disproof `(3e)`

Proves the Laguerre inequality, `c = 3` two-sum + `C_k` decomposition, `[B1]` triangle bound,
and concrete disproof `(3e)` of `MainTheorem3Spec` (Module 8 `PreorderFilter/InfiniteFamily.lean`
completes `(3f)` and assembles `mainTheorem3_proved`):
1. Self-contained Laguerre inequality `(p'(x))^2 ≥ p(x) p''(x)` for every `IsRealRooted p`
   (via `IsAlgClosed.splits` over `ℂ` and the multiplicative identity
   `L(f * g) = L(f) * g^2 + f^2 * L(g)` — zero logarithmic-derivative division).
2. Reversal-rescaling preservation of `IsRealRooted` for `Q(z) = z^d h(-d^2 / z) / (denom * d^(2d))`.
3. Exact `c = 3` (`δ ≥ 3`) two-sum + `C_k` decomposition of `rank2IndepHStarCoeff (threeClassMap 3 a (a + δ))`.
4. Unconditional `[B1]` triangle bound `|c_k| ≤ 3 * U_k + C_k / (denom * d^(2k))` (zero reliance on
   unproved `c_k ≥ 0`), geometric tail bound, and uniform `1 / 10^30` low-degree `C_k` bound.
5. Pure kernel `Int` fixed-point reflection (`decide`, 0 `native_decide`) certifying `(3e)`:
   concrete 0/1 counterexample `I(M(3, 561, 600)) ⊂ ℝ^{1164}` (`K = 46`, `z = 481`).
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

/-! ### 1. Self-Contained Laguerre Inequality & Reversal-Rescaling Preservation -/

/-- The Laguerre polynomial $L(f) = (f')^2 - f f'' \in \mathbb{R}[X]$. -/
noncomputable def laguerrePoly (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative f ^ 2 - f * Polynomial.derivative (Polynomial.derivative f)

lemma laguerrePoly_mul (f g : Polynomial ℝ) :
    laguerrePoly (f * g) = laguerrePoly f * g ^ 2 + f ^ 2 * laguerrePoly g := by
  unfold laguerrePoly
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add]
  ring

lemma laguerrePoly_eval_nonneg_of_prod (c : ℝ) (S : Multiset ℝ) (x : ℝ) :
    0 ≤ (laguerrePoly (C c * (S.map fun r => X - C r).prod)).eval x := by
  induction S using Multiset.induction_on with
  | empty =>
    simp [laguerrePoly]
  | cons r S ih =>
    have hmul : C c * ((r ::ₘ S).map fun a => X - C a).prod =
        (C c * (S.map fun a => X - C a).prod) * (X - C r) := by
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hmul, laguerrePoly_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow]
    have hlin : laguerrePoly (X - C r) = 1 := by
      unfold laguerrePoly
      simp
    rw [hlin, Polynomial.eval_one, mul_one]
    have h1 : 0 ≤ (laguerrePoly (C c * (S.map fun a => X - C a).prod)).eval x *
        ((X - C r).eval x) ^ 2 := mul_nonneg ih (sq_nonneg _)
    have h2 : 0 ≤ ((C c * (S.map fun a => X - C a).prod).eval x) ^ 2 := sq_nonneg _
    linarith

/-- Self-contained Laguerre inequality: every real-rooted rational polynomial satisfies
$p(z) p''(z) \le (p'(z))^2$ at every $z \in \mathbb{Q}$. -/
theorem isRealRooted_laguerre_rat (p : Polynomial ℚ) (hp : IsRealRooted p) (z : ℚ) :
    p.eval z * (Polynomial.derivative (Polynomial.derivative p)).eval z ≤
      ((Polynomial.derivative p).eval z) ^ 2 := by
  let pR : Polynomial ℝ := p.map (algebraMap ℚ ℝ)
  let pC : Polynomial ℂ := pR.map Complex.ofRealHom
  have hpC_eq : pC = p.map (algebraMap ℚ ℂ) := by
    dsimp [pC, pR]
    rw [Polynomial.map_map]
    rfl
  have hpC_ne : pC ≠ 0 := by
    rw [hpC_eq]
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp.1
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hfacC : pC = C pC.leadingCoeff * (pC.roots.map fun a => X - C a).prod := by
    exact hsplits.eq_prod_roots
  have hroots_real : ∀ a ∈ pC.roots, a.im = 0 := by
    intro a ha
    have hroot : pC.eval a = 0 := (Polynomial.mem_roots hpC_ne).mp ha
    have haeval : Polynomial.aeval a p = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hpC_eq]
      exact hroot
    exact hp.2 a haeval
  let R : Multiset ℝ := pC.roots.map Complex.re
  have hR_map : R.map Complex.ofReal = pC.roots := by
    dsimp [R]
    rw [Multiset.map_map]
    calc
      pC.roots.map (Complex.ofReal ∘ Complex.re) = pC.roots.map id := by
        refine Multiset.map_congr rfl fun a ha => ?_
        exact Complex.ext (by simp) (by simp [hroots_real a ha])
      _ = pC.roots := Multiset.map_id _
  have hlc : pC.leadingCoeff = Complex.ofRealHom pR.leadingCoeff := by
    dsimp [pC]
    exact Polynomial.leadingCoeff_map_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective pR
  have hfacR : pR = C pR.leadingCoeff * (R.map fun r => X - C r).prod := by
    refine Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_
    change pC = (C pR.leadingCoeff * (R.map fun r => X - C r).prod).map Complex.ofRealHom
    rw [Polynomial.map_mul, Polynomial.map_C, ← hlc, Polynomial.map_multiset_prod,
      Multiset.map_map]
    have hprod_eq : (R.map (Polynomial.map Complex.ofRealHom ∘ fun r => X - C r)).prod =
        (pC.roots.map fun a => X - C a).prod := by
      conv_rhs => rw [← hR_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [hprod_eq]
    exact hfacC
  have hnonneg : 0 ≤ (laguerrePoly pR).eval (z : ℝ) := by
    rw [hfacR]
    exact laguerrePoly_eval_nonneg_of_prod pR.leadingCoeff R (z : ℝ)
  have hderiv1 : Polynomial.derivative pR = (Polynomial.derivative p).map (algebraMap ℚ ℝ) := by
    dsimp [pR]; exact Polynomial.derivative_map p (algebraMap ℚ ℝ)
  have hderiv2 : Polynomial.derivative (Polynomial.derivative pR) =
      (Polynomial.derivative (Polynomial.derivative p)).map (algebraMap ℚ ℝ) := by
    rw [hderiv1]; exact Polynomial.derivative_map _ (algebraMap ℚ ℝ)
  have heval_cast : ∀ q : Polynomial ℚ, (q.map (algebraMap ℚ ℝ)).eval (z : ℝ) = ((q.eval z : ℚ) : ℝ) := by
    intro q
    exact Polynomial.eval_map_apply (algebraMap ℚ ℝ) z
  have hreal : ((p.eval z : ℚ) : ℝ) * (((Polynomial.derivative (Polynomial.derivative p)).eval z : ℚ) : ℝ) ≤
      (((Polynomial.derivative p).eval z : ℚ) : ℝ) ^ 2 := by
    unfold laguerrePoly at hnonneg
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hderiv2, hderiv1,
      heval_cast p, heval_cast (Polynomial.derivative p),
      heval_cast (Polynomial.derivative (Polynomial.derivative p))] at hnonneg
    linarith
  exact_mod_cast hreal

/-- Reversed and rescaled polynomial $Q(z) = \sum_{k=0}^{d} (-1)^k \frac{h_{d-k}}{\mathrm{denom}\cdot d^{2k}} z^k$. -/
noncomputable def recScaledPoly (h : Polynomial ℚ) (d : ℕ) (denom : ℚ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1),
    C ((-1 : ℚ) ^ k * h.coeff (d - k) / (denom * (d : ℚ) ^ (2 * k))) * X ^ k

/-- Reversal-rescaling preserves real-rootedness whenever `h.natDegree ≤ d` and `h.coeff d = denom ≠ 0`. -/
theorem isRealRooted_recScaledPoly (h : Polynomial ℚ) (d : ℕ) (denom : ℚ)
    (hd : 1 ≤ d) (hdeg : h.natDegree ≤ d) (hdenom : denom ≠ 0) (htop : h.coeff d = denom)
    (hrr : IsRealRooted h) :
    IsRealRooted (recScaledPoly h d denom) := by
  have hQ0 : (recScaledPoly h d denom).eval 0 = 1 := by
    unfold recScaledPoly
    change (Polynomial.evalRingHom (0 : ℚ)) _ = 1
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [htop, hdenom]
    · intro k _ hk0
      simp [Polynomial.coe_evalRingHom, zero_pow hk0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hQ_ne : recScaledPoly h d denom ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hQ0; norm_num at hQ0
  refine ⟨hQ_ne, fun z hz => ?_⟩
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0
    have h1 : Polynomial.aeval (0 : ℂ) (recScaledPoly h d denom) =
        algebraMap ℚ ℂ ((recScaledPoly h d denom).eval 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [hQ0, map_one] at h1
    rw [h1] at hz
    exact one_ne_zero hz
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenomC : (denom : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hdenom
  let w : ℂ := -((d : ℂ) ^ 2) / z
  have hrel : Polynomial.aeval z (recScaledPoly h d denom) =
      ((-1 : ℂ) ^ d * (z / (d : ℂ) ^ 2) ^ d / (denom : ℂ)) * Polynomial.aeval w h := by
    have hh_sum : h = ∑ r ∈ Finset.range (d + 1), C (h.coeff r) * X ^ r :=
      Polynomial.as_sum_range_C_mul_X_pow' h (by omega : h.natDegree < d + 1)
    have hQ_eval : Polynomial.aeval z (recScaledPoly h d denom) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ k * (h.coeff (d - k) : ℂ) / ((denom : ℂ) * (d : ℂ) ^ (2 * k)) * z ^ k := by
      unfold recScaledPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
    have hh_eval : Polynomial.aeval w h =
        ∑ k ∈ Finset.range (d + 1), (h.coeff (d - k) : ℂ) * w ^ (d - k) := by
      conv_lhs => rw [hh_sum]
      rw [map_sum]
      refine Finset.sum_bij' (fun r _ => d - r) (fun k _ => d - k)
        (fun r hr => by rw [Finset.mem_range] at hr ⊢; omega)
        (fun k hk => by rw [Finset.mem_range] at hk ⊢; omega)
        (fun r hr => by rw [Finset.mem_range] at hr; omega)
        (fun k hk => by rw [Finset.mem_range] at hk; omega)
        (fun r hr => by
          rw [Finset.mem_range] at hr
          simp [Polynomial.aeval_C, Polynomial.aeval_X, show d - (d - r) = r by omega])
    rw [hQ_eval, hh_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    dsimp [w]
    have hsplit_d : d = (d - k) + k := by omega
    have hpow_z : z ^ d = z ^ (d - k) * z ^ k := by conv_lhs => rw [hsplit_d]; rw [pow_add]
    have hpow_d : ((d : ℂ) ^ 2) ^ d = ((d : ℂ) ^ 2) ^ (d - k) * ((d : ℂ) ^ 2) ^ k := by
      rw [← pow_add, ← hsplit_d]
    have hpow_d2k : (d : ℂ) ^ (2 * k) = ((d : ℂ) ^ 2) ^ k := by rw [pow_mul]
    have hneg_pow : (-((d : ℂ) ^ 2) / z) ^ (d - k) =
        (-1 : ℂ) ^ (d - k) * ((d : ℂ) ^ 2) ^ (d - k) / z ^ (d - k) := by
      rw [div_pow, show -((d : ℂ) ^ 2) = (-1 : ℂ) * (d : ℂ) ^ 2 by ring, mul_pow]
    have hsign : (-1 : ℂ) ^ k = (-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - k) := by
      have : (-1 : ℂ) ^ d = (-1 : ℂ) ^ (d - k) * (-1 : ℂ) ^ k := by
        conv_lhs => rw [hsplit_d]; rw [pow_add]
      have hsq : (-1 : ℂ) ^ (d - k) * (-1 : ℂ) ^ (d - k) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℂ) ^ k = 1 * (-1 : ℂ) ^ k := (one_mul _).symm
        _ = ((-1 : ℂ) ^ (d - k) * (-1 : ℂ) ^ (d - k)) * (-1 : ℂ) ^ k := by rw [hsq]
        _ = ((-1 : ℂ) ^ (d - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ (d - k) := by ring
        _ = (-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - k) := by rw [← this]
    rw [div_pow, hpow_z, hpow_d, hpow_d2k, hneg_pow, hsign]
    have hzk : z ^ (d - k) ≠ 0 := pow_ne_zero _ hz_ne
    have hdk1 : ((d : ℂ) ^ 2) ^ (d - k) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hdC)
    have hdk2 : ((d : ℂ) ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hdC)
    field_simp [hdenomC, hzk, hdk1, hdk2]
  have hfac_ne : (-1 : ℂ) ^ d * (z / (d : ℂ) ^ 2) ^ d / (denom : ℂ) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (div_ne_zero hz_ne (pow_ne_zero _ hdC)))) hdenomC
  have hw_root : Polynomial.aeval w h = 0 := by
    rw [hrel] at hz
    exact (mul_eq_zero.mp hz).resolve_left hfac_ne
  have hw_im : w.im = 0 := hrr.2 w hw_root
  have hnorm_pos : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  have hw_im_eq : w.im = ((d : ℝ) ^ 2 * z.im) / Complex.normSq z := by
    dsimp [w]
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    have hre : (-((d : ℂ) ^ 2)).re = -((d : ℝ) ^ 2) := by
      simp [sq]
    have him : (-((d : ℂ) ^ 2)).im = 0 := by
      simp [sq]
    rw [hre, him]
    ring
  rw [hw_im_eq, div_eq_zero_iff] at hw_im
  have hmul0 : (d : ℝ) ^ 2 * z.im = 0 := hw_im.resolve_right (ne_of_gt hnorm_pos)
  exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))

/-- If the reversed-rescaled polynomial `recScaledPoly h d denom` violates Laguerre's inequality
at some rational point `z₀`, then `h` is NOT real-rooted. -/
theorem not_isRealRooted_of_recScaled_laguerre_viol (h : Polynomial ℚ) (d : ℕ) (denom z₀ : ℚ)
    (hd : 1 ≤ d) (hdeg : h.natDegree ≤ d) (hdenom : denom ≠ 0) (htop : h.coeff d = denom)
    (hviol : ((Polynomial.derivative (recScaledPoly h d denom)).eval z₀) ^ 2 <
      (recScaledPoly h d denom).eval z₀ *
        (Polynomial.derivative (Polynomial.derivative (recScaledPoly h d denom))).eval z₀) :
    ¬ IsRealRooted h := by
  intro hrr
  have hq := isRealRooted_laguerre_rat _ (isRealRooted_recScaledPoly h d denom hd hdeg hdenom htop hrr) z₀
  linarith

/-! ### 2. `threeClassMap` Class Sizes & Exact `c = 3` (`δ ≥ 3`) Two-Sum + `C_k` Decomposition -/

lemma threeClassMap_surjective (c a b : ℕ) (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Surjective (threeClassMap c a b) := by
  intro ℓ
  fin_cases ℓ
  · exact ⟨⟨0, by omega⟩, by simp [threeClassMap, show 0 < c by omega]⟩
  · exact ⟨⟨c, by omega⟩, by simp [threeClassMap, show c < c + a by omega]⟩
  · exact ⟨⟨c + a, by omega⟩, by simp [threeClassMap]⟩

lemma threeClassMap_classSize (c a b : ℕ) :
    rank2ClassSize (threeClassMap c a b) 0 = c ∧
    rank2ClassSize (threeClassMap c a b) 1 = a ∧
    rank2ClassSize (threeClassMap c a b) 2 = b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rank2ClassSize
    have hcard : (Finset.univ.filter fun i : Fin (c + a + b) => threeClassMap c a b i = 0).card =
        (Finset.range c).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h0 := hi.2
        dsimp [threeClassMap] at h0
        rw [Finset.mem_range]
        split_ifs at h0 with h1 h2
        · exact h1
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      · intro i _ j _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp [threeClassMap, hk]
    rw [hcard, Finset.card_range]
  · unfold rank2ClassSize
    have hcard : (Finset.univ.filter fun i : Fin (c + a + b) => threeClassMap c a b i = 1).card =
        (Finset.range a).card := by
      refine Finset.card_bij (fun i _ => i.val - c) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h0 := hi.2; dsimp [threeClassMap] at h0
        rw [Finset.mem_range]
        split_ifs at h0 with h1 h2
        · exact absurd h0 (by decide)
        · omega
        · exact absurd h0 (by decide)
      · intro i hi j hj h
        rw [Finset.mem_filter] at hi hj
        have hi0 := hi.2; have hj0 := hj.2
        dsimp [threeClassMap] at hi0 hj0
        split_ifs at hi0 with h1 h2
        · exact absurd hi0 (by decide)
        · split_ifs at hj0 with h3 h4
          · exact absurd hj0 (by decide)
          · exact Fin.ext (by omega)
          · exact absurd hj0 (by decide)
        · exact absurd hi0 (by decide)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨c + k, by omega⟩, ?_, by simp⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [threeClassMap]
        simp [show ¬(c + k < c) by omega, show c + k < c + a by omega]
    rw [hcard, Finset.card_range]
  · unfold rank2ClassSize
    have hcard : (Finset.univ.filter fun i : Fin (c + a + b) => threeClassMap c a b i = 2).card =
        (Finset.range b).card := by
      refine Finset.card_bij (fun i _ => i.val - (c + a)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h0 := hi.2; dsimp [threeClassMap] at h0
        rw [Finset.mem_range]
        split_ifs at h0 with h1 h2
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · omega
      · intro i hi j hj h
        rw [Finset.mem_filter] at hi hj
        have hi0 := hi.2; have hj0 := hj.2
        dsimp [threeClassMap] at hi0 hj0
        split_ifs at hi0 with h1 h2
        · exact absurd hi0 (by decide)
        · exact absurd hi0 (by decide)
        · split_ifs at hj0 with h3 h4
          · exact absurd hj0 (by decide)
          · exact absurd hj0 (by decide)
          · exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨c + a + k, by omega⟩, ?_, by simp⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [threeClassMap]
        simp [show ¬(c + a + k < c) by omega, show ¬(c + a + k < c + a) by omega]
    rw [hcard, Finset.card_range]

/-- First main binomial sum $S_1(a, \delta, k)$ in the exact $c = 3$ decomposition (`δ ≥ 3`). -/
def s1Term (a δ k : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (k + 1),
    Nat.choose (a + 3) s * Nat.choose (a + δ + 1) (δ - 2 + 2 * k - s)

/-- Second subtracted binomial sum $S_2(a, \delta, k)$ in the exact $c = 3$ decomposition (`δ ≥ 3`). -/
def s2Term (a δ k : ℕ) : ℕ :=
  if 3 ≤ k then
    ∑ u ∈ Finset.range (k - 2),
      Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (δ - 2 + 2 * k - u)
  else 0

/-- Low-degree correction term $C_k(a, \delta)$ (nonzero only at $r \in \{1, 2, 3\} \iff k \in \{a+2, a+1, a\}$). -/
def cLowTerm (a δ k : ℕ) : ℕ :=
  if k = a + 2 then 6
  else if k = a + 1 then 1 + 4 * (2 * a + δ)
  else if k = a then Nat.choose (2 * a + δ) 2
  else 0

/-- Explicit evaluation of `rank2BadCoeff (3 + a + (a + δ)) 3 r`. -/
lemma rank2BadCoeff_three (a δ r : ℕ) :
    rank2BadCoeff (3 + a + (a + δ)) 3 r =
      if r = 1 then 6
      else if r = 2 then 1 + 4 * (2 * a + δ)
      else if r = 3 then Nat.choose (2 * a + δ) 2
      else 0 := by
  have hsub : 3 + a + (a + δ) - 3 = 2 * a + δ := by omega
  unfold rank2BadCoeff
  rw [hsub]
  rcases r with _ | _ | _ | _ | r'
  · simp
  · simp; decide
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ, show Nat.choose 4 6 = 0 by decide]
  · simp only [show ¬(r' + 4 = 1) by omega, show ¬(r' + 4 = 2) by omega,
      show ¬(r' + 4 = 3) by omega, ite_false]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : 4 < 2 * (r' + 4) - i), zero_mul]

/-- Exact vanishing of `rank2IndepHStarCoeff (threeClassMap 3 a (a + δ)) r` for `r > a + 3`. -/
lemma rank2IndepHStarCoeff_threeClass3_zero_gt (a δ r : ℕ) (_hδ : 3 ≤ δ) (hr : a + 3 < r) :
    rank2IndepHStarCoeff (threeClassMap 3 a (a + δ)) r = 0 := by
  have hcs := threeClassMap_classSize 3 a (a + δ)
  unfold rank2IndepHStarCoeff
  rw [Fin.sum_univ_three, hcs.1, hcs.2.1, hcs.2.2]
  have hsum3 : (∑ i ∈ Finset.range r, (Nat.choose 4 (2 * r - i) : ℚ) * (Nat.choose (3 + a + (a + δ) - 3) i : ℚ)) = 0 := by
    have hnat : rank2BadCoeff (3 + a + (a + δ)) 3 r = 0 := by
      rw [rank2BadCoeff_three]; simp [show r ≠ 1 by omega, show r ≠ 2 by omega, show r ≠ 3 by omega]
    exact_mod_cast hnat
  have hsum_a : (∑ i ∈ Finset.range r, (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (3 + a + (a + δ) - a) i : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : a + 1 < 2 * r - i), Nat.cast_zero, zero_mul]
  have hcv : Nat.choose (3 + a + (a + δ) + 1) (2 * r) =
      ∑ i ∈ Finset.range r, Nat.choose (a + δ + 1) (2 * r - i) * Nat.choose (3 + a + (a + δ) - (a + δ)) i := by
    have h1 := Nat.add_choose_eq (a + 3) (a + δ + 1) (2 * r)
    have ha1 : a + 3 + (a + δ + 1) = 3 + a + (a + δ) + 1 := by omega
    have ha2 : 3 + a + (a + δ) - (a + δ) = a + 3 := by omega
    rw [ha1] at h1
    rw [ha2, h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => Nat.choose (a + 3) x * Nat.choose (a + δ + 1) y)]
    have hsub :
        ∑ i ∈ Finset.range r, Nat.choose (a + 3) i * Nat.choose (a + δ + 1) (2 * r - i) =
        ∑ x ∈ Finset.range (2 * r + 1), Nat.choose (a + 3) x * Nat.choose (a + δ + 1) (2 * r - x) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : r ≤ 2 * r + 1)) fun i hi hnot => ?_
      rw [Finset.mem_range] at hi hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : a + 3 < i), zero_mul]
    rw [← hsub]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcv_q : (Nat.choose (3 + a + (a + δ) + 1) (2 * r) : ℚ) =
      ∑ i ∈ Finset.range r,
        (Nat.choose (a + δ + 1) (2 * r - i) : ℚ) * (Nat.choose (3 + a + (a + δ) - (a + δ)) i : ℚ) := by
    exact_mod_cast hcv
  rw [hsum3, hsum_a, hcv_q]; ring

/-- Exact `c = 3` (`δ ≥ 3`) two-sum + `C_k` decomposition for all `k ≤ a + 3` (`r = a + 3 - k`). -/
theorem rank2IndepHStarCoeff_threeClass3 (a δ k : ℕ) (hδ : 3 ≤ δ) (hk : k ≤ a + 3) :
    rank2IndepHStarCoeff (threeClassMap 3 a (a + δ)) (a + 3 - k) =
      (s1Term a δ k : ℚ) - (s2Term a δ k : ℚ) - (cLowTerm a δ k : ℚ) := by
  set r := a + 3 - k with hr_def
  have hcs := threeClassMap_classSize 3 a (a + δ)
  unfold rank2IndepHStarCoeff
  rw [Fin.sum_univ_three, hcs.1, hcs.2.1, hcs.2.2]
  have hlow : (∑ i ∈ Finset.range r,
      (Nat.choose 4 (2 * r - i) : ℚ) * (Nat.choose (3 + a + (a + δ) - 3) i : ℚ)) =
      (cLowTerm a δ k : ℚ) := by
    have hnat : rank2BadCoeff (3 + a + (a + δ)) 3 r = cLowTerm a δ k := by
      rw [rank2BadCoeff_three]; unfold cLowTerm
      by_cases h1 : k = a + 2
      · subst h1; simp [hr_def]
      · by_cases h2 : k = a + 1
        · subst h2; simp [hr_def]
        · by_cases h3 : k = a
          · subst h3; simp [hr_def]
          · simp [h1, h2, h3, show r ≠ 1 by omega, show r ≠ 2 by omega, show r ≠ 3 by omega]
    exact_mod_cast hnat
  have hs1 : (Nat.choose (3 + a + (a + δ) + 1) (2 * r) : ℚ) -
      (∑ i ∈ Finset.range r,
        (Nat.choose (a + δ + 1) (2 * r - i) : ℚ) *
          (Nat.choose (3 + a + (a + δ) - (a + δ)) i : ℚ)) = (s1Term a δ k : ℚ) := by
    have hnat : Nat.choose (3 + a + (a + δ) + 1) (2 * r) =
        (∑ i ∈ Finset.range r,
          Nat.choose (a + δ + 1) (2 * r - i) * Nat.choose (3 + a + (a + δ) - (a + δ)) i) +
        s1Term a δ k := by
      have h1 := Nat.add_choose_eq (a + 3) (a + δ + 1) (2 * r)
      have ha1 : a + 3 + (a + δ + 1) = 3 + a + (a + δ) + 1 := by omega
      have ha2 : 3 + a + (a + δ) - (a + δ) = a + 3 := by omega
      rw [ha1] at h1
      rw [ha2, h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => Nat.choose (a + 3) x * Nat.choose (a + δ + 1) y)]
      have hsplit :
          ∑ x ∈ Finset.range (2 * r + 1), Nat.choose (a + 3) x * Nat.choose (a + δ + 1) (2 * r - x) =
          (∑ x ∈ Finset.range r, Nat.choose (a + 3) x * Nat.choose (a + δ + 1) (2 * r - x)) +
          ∑ x ∈ Finset.Icc r (2 * r), Nat.choose (a + 3) x * Nat.choose (a + δ + 1) (2 * r - x) := by
        have hdisj : Disjoint (Finset.range r) (Finset.Icc r (2 * r)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
        have hunion : Finset.range r ∪ Finset.Icc r (2 * r) = Finset.range (2 * r + 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
        rw [← hunion, Finset.sum_union hdisj]
      rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · unfold s1Term
        have htrunc :
            ∑ x ∈ Finset.Icc r (2 * r), Nat.choose (a + 3) x * Nat.choose (a + δ + 1) (2 * r - x) =
            ∑ x ∈ Finset.Icc r (a + 3),
              if x ≤ 2 * r then Nat.choose (a + 3) x * Nat.choose (a + δ + 1) (2 * r - x) else 0 := by
          rw [← Finset.sum_filter]
          have hsub : (Finset.Icc r (a + 3)).filter (fun x => x ≤ 2 * r) =
              Finset.Icc r (min (a + 3) (2 * r)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hsub]
          by_cases h2r : 2 * r ≤ a + 3
          · simp [Nat.min_eq_right h2r]
          · rw [Nat.min_eq_left (by omega : a + 3 ≤ 2 * r)]
            symm
            refine Finset.sum_subset (by intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega) fun x hx hnot => ?_
            rw [Finset.mem_Icc] at hx hnot
            rw [Nat.choose_eq_zero_of_lt (by omega : a + 3 < x), zero_mul]
        rw [htrunc]
        refine Finset.sum_bij' (fun x _ => a + 3 - x) (fun s _ => a + 3 - s)
          (fun x hx => by rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega)
          (fun s hs => by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
          (fun x hx => by rw [Finset.mem_Icc] at hx; omega)
          (fun s hs => by rw [Finset.mem_range] at hs; omega)
          (fun x hx => by
            rw [Finset.mem_Icc] at hx
            by_cases hx2r : x ≤ 2 * r
            · simp only [hx2r, ite_true]
              rw [Nat.choose_symm (by omega : x ≤ a + 3)]
              have hsym2 := Nat.choose_symm (n := a + δ + 1) (k := 2 * r - x) (by omega)
              have harg : a + δ + 1 - (2 * r - x) = δ - 2 + 2 * k - (a + 3 - x) := by omega
              rw [harg] at hsym2
              rw [hsym2]
            · simp only [hx2r, ite_false]
              rw [Nat.choose_eq_zero_of_lt (by omega : a + δ + 1 < δ - 2 + 2 * k - (a + 3 - x)), mul_zero])
    have hq : (Nat.choose (3 + a + (a + δ) + 1) (2 * r) : ℚ) =
        (∑ i ∈ Finset.range r,
          (Nat.choose (a + δ + 1) (2 * r - i) : ℚ) * (Nat.choose (3 + a + (a + δ) - (a + δ)) i : ℚ)) +
        (s1Term a δ k : ℚ) := by exact_mod_cast hnat
    linarith
  have hs2 : (∑ i ∈ Finset.range r,
      (Nat.choose (a + 1) (2 * r - i) : ℚ) * (Nat.choose (3 + a + (a + δ) - a) i : ℚ)) =
      (s2Term a δ k : ℚ) := by
    have hnat : ∑ i ∈ Finset.range r,
        Nat.choose (a + 1) (2 * r - i) * Nat.choose (3 + a + (a + δ) - a) i = s2Term a δ k := by
      have ha3 : 3 + a + (a + δ) - a = a + δ + 3 := by omega
      rw [ha3]
      unfold s2Term
      by_cases hk3 : 3 ≤ k
      · simp only [hk3, ite_true]
        by_cases hr0 : r = 0
        · rw [hr0, Finset.range_zero, Finset.sum_empty]
          symm; refine Finset.sum_eq_zero fun u hu => ?_
          rw [Finset.mem_range] at hu
          rw [Nat.choose_eq_zero_of_lt (by omega : a + δ + 3 < δ - 2 + 2 * k - u), mul_zero]
        · have htrunc :
              ∑ i ∈ Finset.range r, Nat.choose (a + 1) (2 * r - i) * Nat.choose (a + δ + 3) i =
              ∑ i ∈ Finset.Icc (2 * r - (a + 1)) (r - 1),
                Nat.choose (a + 1) (2 * r - i) * Nat.choose (a + δ + 3) i := by
            have hsub : Finset.Icc (2 * r - (a + 1)) (r - 1) ⊆ Finset.range r := by
              intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
            symm
            refine Finset.sum_subset hsub fun i hi hnot => ?_
            rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hnot
            rw [Nat.choose_eq_zero_of_lt (by omega : a + 1 < 2 * r - i), zero_mul]
          have hpad :
              ∑ u ∈ Finset.range (k - 2),
                Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (δ - 2 + 2 * k - u) =
              ∑ u ∈ (Finset.range (k - 2)).filter (fun u => a + 1 ≤ u + 2 * r),
                Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (δ - 2 + 2 * k - u) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
            rw [Finset.mem_range] at hu
            rw [Finset.mem_filter, Finset.mem_range] at hnot
            have hlt_u : u + 2 * r < a + 1 := by omega
            have hbig : a + δ + 3 < δ - 2 + 2 * k - u := by omega
            rw [Nat.choose_eq_zero_of_lt hbig, mul_zero]
          rw [htrunc, hpad]
          refine Finset.sum_bij'
            (fun i _ => a + 1 - (2 * r - i))
            (fun u _ => u + 2 * r - (a + 1))
            (fun i hi => by
              rw [Finset.mem_Icc] at hi
              rw [Finset.mem_filter, Finset.mem_range]; omega)
            (fun u hu => by
              rw [Finset.mem_filter, Finset.mem_range] at hu
              rw [Finset.mem_Icc]; omega)
            (fun i hi => by rw [Finset.mem_Icc] at hi; omega)
            (fun u hu => by rw [Finset.mem_filter, Finset.mem_range] at hu; omega)
            (fun i hi => by
              rw [Finset.mem_Icc] at hi
              rw [Nat.choose_symm (by omega : 2 * r - i ≤ a + 1)]
              have hsym2 := Nat.choose_symm (n := a + δ + 3) (k := i) (by omega)
              have harg : a + δ + 3 - i = δ - 2 + 2 * k - (a + 1 - (2 * r - i)) := by omega
              rw [harg] at hsym2
              rw [hsym2])
      · simp only [hk3, ite_false]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega : a + 1 < 2 * r - i), zero_mul]
    exact_mod_cast hnat
  linarith

/-- Leading top coefficient ($r = a + 3$, i.e. $k = 0$) of $h^*(I(M(3, a, a + \delta)))$. -/
lemma rank2IndepHStarCoeff_threeClass3_top (a δ : ℕ) (ha : 1 ≤ a) (hδ : 3 ≤ δ) :
    rank2IndepHStarCoeff (threeClassMap 3 a (a + δ)) (a + 3) =
      (Nat.choose (a + δ + 1) (δ - 2) : ℚ) := by
  have h := rank2IndepHStarCoeff_threeClass3 a δ 0 hδ (by omega)
  simp only [Nat.sub_zero, s1Term, s2Term, cLowTerm] at h
  simp [show ¬(0 = a) by omega] at h
  exact h

/-! ### 3. Unconditional `[B1]` Triangle Bound, Geometric Tail Bound, & Low-Degree `C_k` Bound -/

/-- Universal factorial envelope $U_k(M) = \frac{(k + 1) M!}{k!\, (M + k)!} \in \mathbb{Q}$. -/
def uBound (M k : ℕ) : ℚ :=
  (((k + 1) * Nat.factorial M : ℕ) : ℚ) / ((Nat.factorial k * Nat.factorial (M + k) : ℕ) : ℚ)

/-- Falling-factorial derivative weight $[k]_{\mathrm{order}}$ for `order ∈ {0, 1, 2}`. -/
def fallCoeff (order k : ℕ) : ℕ :=
  if order = 0 then 1 else if order = 1 then k else k * (k - 1)

/-- Weighted envelope term $[k]_{\mathrm{order}} U_k(M) z_0^{k - \mathrm{order}}$. -/
def uWeighted (M z₀ order k : ℕ) : ℚ :=
  (fallCoeff order k : ℚ) * uBound M k * (z₀ : ℚ) ^ (k - order)

/-- Geometric ratio dominating $uWeighted(k + 1) / uWeighted(k)$ for all $k \ge K + 1$. -/
def tailRatio (M z₀ K order : ℕ) : ℚ :=
  ((z₀ * (K + 3) : ℕ) : ℚ) / (((K + 2) * (M + K + 2) * (K + 2 - order) : ℕ) : ℚ)

/-- Closed-form geometric series upper bound on $\sum_{k \ge K+1} uWeighted(M, z_0, \mathrm{order}, k)$. -/
def tailFrac (M z₀ K order : ℕ) : ℚ :=
  uWeighted M z₀ order (K + 1) / (1 - tailRatio M z₀ K order)

lemma fact_mul_fact_le_of_le (M k s : ℕ) (hs : s ≤ k) :
    Nat.factorial k * Nat.factorial (M + k) ≤ Nat.factorial s * Nat.factorial (M + 2 * k - s) := by
  have hstep : ∀ j : ℕ, j ≤ k →
      Nat.factorial k * Nat.factorial (M + k) ≤
        Nat.factorial (k - j) * Nat.factorial (M + k + j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have hkj : k - j = (k - (j + 1)) + 1 := by omega
      have hf1 : Nat.factorial (k - j) = (k - j) * Nat.factorial (k - (j + 1)) := by
        conv_lhs => rw [hkj]
        rw [Nat.factorial_succ, ← hkj]
      have hf2 : Nat.factorial (M + k + (j + 1)) = (M + k + j + 1) * Nat.factorial (M + k + j) := by
        have : M + k + (j + 1) = (M + k + j) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hle : k - j ≤ M + k + j + 1 := by omega
      calc
        Nat.factorial k * Nat.factorial (M + k)
          ≤ Nat.factorial (k - j) * Nat.factorial (M + k + j) := h1
        _ = (k - j) * (Nat.factorial (k - (j + 1)) * Nat.factorial (M + k + j)) := by rw [hf1]; ring
        _ ≤ (M + k + j + 1) * (Nat.factorial (k - (j + 1)) * Nat.factorial (M + k + j)) :=
            Nat.mul_le_mul_right _ hle
        _ = Nat.factorial (k - (j + 1)) * Nat.factorial (M + k + (j + 1)) := by rw [hf2]; ring
  have h := hstep (k - s) (by omega)
  have ha1 : k - (k - s) = s := by omega
  have ha2 : M + k + (k - s) = M + 2 * k - s := by omega
  rwa [ha1, ha2] at h

lemma descFactorial_le_pow (n k : ℕ) : Nat.descFactorial n k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

lemma descFactorial_add_eq (n a b : ℕ) :
    Nat.descFactorial n (a + b) = Nat.descFactorial n a * Nat.descFactorial (n - a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have ha : a + (b + 1) = (a + b) + 1 := by omega
    rw [ha, Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have hb : n - (a + b) = n - a - b := by omega
    rw [hb]; ring

lemma choose_mul_fact_le_pow (n k : ℕ) : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n k
  have h1 : Nat.choose n k * Nat.factorial k = Nat.descFactorial n k := by linarith
  rw [h1]; exact descFactorial_le_pow n k

lemma choose_shift_mul_fact_le (b M r : ℕ) :
    Nat.choose b (M + r) * Nat.factorial (M + r) ≤
      Nat.choose b M * Nat.factorial M * (b - M) ^ r := by
  have h1 : Nat.choose b (M + r) * Nat.factorial (M + r) = Nat.descFactorial b (M + r) := by
    have := Nat.descFactorial_eq_factorial_mul_choose b (M + r); linarith
  have h2 : Nat.choose b M * Nat.factorial M = Nat.descFactorial b M := by
    have := Nat.descFactorial_eq_factorial_mul_choose b M; linarith
  rw [h1, h2, descFactorial_add_eq]
  exact Nat.mul_le_mul_left _ (descFactorial_le_pow (b - M) r)

/-- Exact unconditional upper bound `S₁(a, δ, k) / (denom * d^(2k)) ≤ U_k(δ - 2)`. -/
lemma s1Term_div_le_uBound (a δ k : ℕ) (hδ : 3 ≤ δ) :
    (s1Term a δ k : ℚ) /
      ((Nat.choose (a + δ + 1) (δ - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) ≤
    uBound (δ - 2) k := by
  set M := δ - 2
  set d := a + 3
  set denom := Nat.choose (a + δ + 1) M
  have hdenom_pos : (0 : ℚ) < (denom : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : M ≤ a + δ + 1))
  have hd_pos : (0 : ℚ) < (d : ℚ) ^ (2 * k) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hden_pos : (0 : ℚ) < (denom : ℚ) * (d : ℚ) ^ (2 * k) := mul_pos hdenom_pos hd_pos
  have hfk_pos : (0 : ℚ) < ((Nat.factorial k * Nat.factorial (M + k) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  unfold uBound s1Term
  rw [div_le_div_iff₀ hden_pos hfk_pos]
  have hnat :
      (∑ s ∈ Finset.range (k + 1),
        Nat.choose d s * Nat.choose (a + δ + 1) (M + 2 * k - s)) *
        (Nat.factorial k * Nat.factorial (M + k)) ≤
      (k + 1) * Nat.factorial M * (denom * d ^ (2 * k)) := by
    rw [Finset.sum_mul]
    calc
      ∑ s ∈ Finset.range (k + 1),
          Nat.choose d s * Nat.choose (a + δ + 1) (M + 2 * k - s) *
            (Nat.factorial k * Nat.factorial (M + k))
        ≤ ∑ _s ∈ Finset.range (k + 1), Nat.factorial M * (denom * d ^ (2 * k)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [Finset.mem_range] at hs
          have hfm := fact_mul_fact_le_of_le M k s (by omega)
          have hr : M + 2 * k - s = M + (2 * k - s) := by omega
          have h1 := choose_mul_fact_le_pow d s
          have h2 := choose_shift_mul_fact_le (a + δ + 1) M (2 * k - s)
          have hsub : a + δ + 1 - M = d := by omega
          rw [hsub] at h2
          calc
            Nat.choose d s * Nat.choose (a + δ + 1) (M + 2 * k - s) *
                (Nat.factorial k * Nat.factorial (M + k))
              ≤ Nat.choose d s * Nat.choose (a + δ + 1) (M + 2 * k - s) *
                  (Nat.factorial s * Nat.factorial (M + 2 * k - s)) :=
                Nat.mul_le_mul_left _ hfm
            _ = (Nat.choose d s * Nat.factorial s) *
                  (Nat.choose (a + δ + 1) (M + (2 * k - s)) * Nat.factorial (M + (2 * k - s))) := by
                rw [hr]; ring
            _ ≤ d ^ s * (denom * Nat.factorial M * d ^ (2 * k - s)) :=
                Nat.mul_le_mul h1 h2
            _ = Nat.factorial M * (denom * (d ^ s * d ^ (2 * k - s))) := by ring
            _ = Nat.factorial M * (denom * d ^ (2 * k)) := by
                rw [← pow_add, show s + (2 * k - s) = 2 * k by omega]
      _ = (k + 1) * Nat.factorial M * (denom * d ^ (2 * k)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  exact_mod_cast hnat

/-- Upper bound `S₂(a, δ, k) / (denom * d^(2k)) ≤ 2 * U_k(δ - 2)` under `(b + 3)(b + 2) ≤ 2 d^2`. -/
lemma s2Term_div_le_two_uBound (a δ k : ℕ) (hδ : 3 ≤ δ)
    (hb3 : (a + δ + 3) * (a + δ + 2) ≤ 2 * (a + 3) * (a + 3)) :
    (s2Term a δ k : ℚ) /
      ((Nat.choose (a + δ + 1) (δ - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) ≤
    2 * uBound (δ - 2) k := by
  set M := δ - 2
  set d := a + 3
  set denom := Nat.choose (a + δ + 1) M
  have hdenom_pos : (0 : ℚ) < (denom : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : M ≤ a + δ + 1))
  have hd_pos : (0 : ℚ) < (d : ℚ) ^ (2 * k) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hden_pos : (0 : ℚ) < (denom : ℚ) * (d : ℚ) ^ (2 * k) := mul_pos hdenom_pos hd_pos
  have hfk_pos : (0 : ℚ) < ((Nat.factorial k * Nat.factorial (M + k) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  unfold s2Term
  by_cases hk3 : 3 ≤ k
  · simp only [hk3, ite_true]
    unfold uBound
    rw [mul_div_assoc', div_le_div_iff₀ hden_pos hfk_pos]
    have hnat :
        (∑ u ∈ Finset.range (k - 2),
          Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (M + 2 * k - u)) *
          (Nat.factorial k * Nat.factorial (M + k)) ≤
        2 * ((k + 1) * Nat.factorial M) * (denom * d ^ (2 * k)) := by
      rw [Finset.sum_mul]
      calc
        ∑ u ∈ Finset.range (k - 2),
            Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (M + 2 * k - u) *
              (Nat.factorial k * Nat.factorial (M + k))
          ≤ ∑ _u ∈ Finset.range (k - 2), 2 * Nat.factorial M * (denom * d ^ (2 * k)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [Finset.mem_range] at hu
            have hfm := fact_mul_fact_le_of_le M k u (by omega)
            have h1 : Nat.choose (a + 1) u * Nat.factorial u ≤ d ^ u :=
              le_trans (choose_mul_fact_le_pow (a + 1) u) (Nat.pow_le_pow_left (by omega) u)
            have h2 : Nat.choose (a + δ + 3) (M + 2 * k - u) * Nat.factorial (M + 2 * k - u) ≤
                2 * denom * Nat.factorial M * d ^ (2 * k - u) := by
              have hdesc_eq : Nat.choose (a + δ + 3) (M + 2 * k - u) * Nat.factorial (M + 2 * k - u) =
                  Nat.descFactorial (a + δ + 3) (M + 2 * k - u) := by
                have := Nat.descFactorial_eq_factorial_mul_choose (a + δ + 3) (M + 2 * k - u); linarith
              rw [hdesc_eq]
              have hsplit2 : M + 2 * k - u = 2 + (M + (2 * k - u - 2)) := by omega
              rw [hsplit2, descFactorial_add_eq]
              have htop2 : Nat.descFactorial (a + δ + 3) 2 = (a + δ + 3) * (a + δ + 2) := by
                simp [Nat.descFactorial_succ]; ring
              have hrem : a + δ + 3 - 2 = a + δ + 1 := by omega
              rw [htop2, hrem, descFactorial_add_eq]
              have hdenom_desc : Nat.descFactorial (a + δ + 1) M = denom * Nat.factorial M := by
                have := Nat.descFactorial_eq_factorial_mul_choose (a + δ + 1) M; linarith
              have hsubM : a + δ + 1 - M = d := by omega
              rw [hdenom_desc, hsubM]
              have hpow_rem := descFactorial_le_pow d (2 * k - u - 2)
              calc
                (a + δ + 3) * (a + δ + 2) * (denom * Nat.factorial M * Nat.descFactorial d (2 * k - u - 2))
                  ≤ (2 * d * d) * (denom * Nat.factorial M * d ^ (2 * k - u - 2)) :=
                    Nat.mul_le_mul hb3 (Nat.mul_le_mul_left _ hpow_rem)
                _ = 2 * denom * Nat.factorial M * (d ^ 2 * d ^ (2 * k - u - 2)) := by ring
                _ = 2 * denom * Nat.factorial M * d ^ (2 * k - u) := by
                    rw [← pow_add, show 2 + (2 * k - u - 2) = 2 * k - u by omega]
            calc
              Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (M + 2 * k - u) *
                  (Nat.factorial k * Nat.factorial (M + k))
                ≤ Nat.choose (a + 1) u * Nat.choose (a + δ + 3) (M + 2 * k - u) *
                    (Nat.factorial u * Nat.factorial (M + 2 * k - u)) :=
                  Nat.mul_le_mul_left _ hfm
              _ = (Nat.choose (a + 1) u * Nat.factorial u) *
                    (Nat.choose (a + δ + 3) (M + 2 * k - u) * Nat.factorial (M + 2 * k - u)) := by ring
              _ ≤ d ^ u * (2 * denom * Nat.factorial M * d ^ (2 * k - u)) :=
                  Nat.mul_le_mul h1 h2
              _ = 2 * Nat.factorial M * (denom * (d ^ u * d ^ (2 * k - u))) := by ring
              _ = 2 * Nat.factorial M * (denom * d ^ (2 * k)) := by
                  rw [← pow_add, show u + (2 * k - u) = 2 * k by omega]
        _ = (k - 2) * (2 * Nat.factorial M * (denom * d ^ (2 * k))) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ (k + 1) * (2 * Nat.factorial M * (denom * d ^ (2 * k))) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((k + 1) * Nat.factorial M) * (denom * d ^ (2 * k)) := by ring
    exact_mod_cast hnat
  · simp only [hk3, ite_false, Nat.cast_zero, zero_div]
    unfold uBound; positivity

/-- **`[B1]` Triangle Bound:** unconditional upper bound on `|c_k|` with zero reliance on `c_k ≥ 0`. -/
lemma abs_recCoeff_le (a δ k : ℕ) (hδ : 3 ≤ δ) (hk : k ≤ a + 3)
    (hb3 : (a + δ + 3) * (a + δ + 2) ≤ 2 * (a + 3) * (a + 3)) :
    |rank2IndepHStarCoeff (threeClassMap 3 a (a + δ)) (a + 3 - k) /
      ((Nat.choose (a + δ + 1) (δ - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k))| ≤
    3 * uBound (δ - 2) k +
      (cLowTerm a δ k : ℚ) /
        ((Nat.choose (a + δ + 1) (δ - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)) := by
  set D : ℚ := (Nat.choose (a + δ + 1) (δ - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k)
  have hD_pos : 0 < D :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos (Nat.cast_pos.mpr (by omega)) _)
  rw [rank2IndepHStarCoeff_threeClass3 a δ k hδ hk]
  have hsplit : ((s1Term a δ k : ℚ) - (s2Term a δ k : ℚ) - (cLowTerm a δ k : ℚ)) / D =
      (s1Term a δ k : ℚ) / D - (s2Term a δ k : ℚ) / D - (cLowTerm a δ k : ℚ) / D := by ring
  rw [hsplit]
  have htri1 := abs_sub ((s1Term a δ k : ℚ) / D - (s2Term a δ k : ℚ) / D) ((cLowTerm a δ k : ℚ) / D)
  have htri2 := abs_sub ((s1Term a δ k : ℚ) / D) ((s2Term a δ k : ℚ) / D)
  have h1 := s1Term_div_le_uBound a δ k hδ
  have h2 := s2Term_div_le_two_uBound a δ k hδ hb3
  have ha1 : |(s1Term a δ k : ℚ) / D| = (s1Term a δ k : ℚ) / D := abs_of_nonneg (by positivity)
  have ha2 : |(s2Term a δ k : ℚ) / D| = (s2Term a δ k : ℚ) / D := abs_of_nonneg (by positivity)
  have ha3 : |(cLowTerm a δ k : ℚ) / D| = (cLowTerm a δ k : ℚ) / D := abs_of_nonneg (by positivity)
  linarith

/-- One-step geometric decay of `uWeighted` for `order ∈ {0, 1, 2}` and all `k ≥ K + 1`. -/
lemma uWeighted_succ_le (M z₀ K order k : ℕ) (hM : 1 ≤ M) (hK : 2 ≤ K) (hord : order ≤ 2)
    (hk : K + 1 ≤ k) :
    uWeighted M z₀ order (k + 1) ≤ tailRatio M z₀ K order * uWeighted M z₀ order k := by
  unfold uWeighted uBound tailRatio
  have hpow : (z₀ : ℚ) ^ (k + 1 - order) = (z₀ : ℚ) * (z₀ : ℚ) ^ (k - order) := by
    have : k + 1 - order = (k - order) + 1 := by omega
    rw [this, pow_succ']
  have hfall : (fallCoeff order (k + 1) : ℚ) * ((k + 1 - order : ℕ) : ℚ) =
      (fallCoeff order k : ℚ) * ((k + 1 : ℕ) : ℚ) := by
    unfold fallCoeff
    rcases (show order = 0 ∨ order = 1 ∨ order = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp; ring
    · simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ite_false]
      have h1 : k + 1 - 1 = k := by omega
      have h2 : k + 1 - 2 = k - 1 := by omega
      rw [h1, h2]; push_cast; ring
  have hfact1 : (Nat.factorial (k + 1) : ℚ) = ((k + 1 : ℕ) : ℚ) * (Nat.factorial k : ℚ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfact2 : (Nat.factorial (M + (k + 1)) : ℚ) =
      ((M + k + 1 : ℕ) : ℚ) * (Nat.factorial (M + k) : ℚ) := by
    have : M + (k + 1) = (M + k) + 1 := by omega
    rw [this]; exact_mod_cast Nat.factorial_succ (M + k)
  have hpos_k1 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hpos_k1o : (0 : ℚ) < ((k + 1 - order : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hpos_Mk1 : (0 : ℚ) < ((M + k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hpos_fk : (0 : ℚ) < (Nat.factorial k : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpos_fMk : (0 : ℚ) < (Nat.factorial (M + k) : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos_Kden : (0 : ℚ) < (((K + 2) * (M + K + 2) * (K + 2 - order) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hratio_mono :
      ((k + 2 : ℕ) : ℚ) / (((k + 1) * (M + k + 1) * (k + 1 - order) : ℕ) : ℚ) ≤
      ((K + 3 : ℕ) : ℚ) / (((K + 2) * (M + K + 2) * (K + 2 - order) : ℕ) : ℚ) := by
    have hpos_kden : (0 : ℚ) < (((k + 1) * (M + k + 1) * (k + 1 - order) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    rw [div_le_div_iff₀ hpos_kden hpos_Kden]
    have hnat : (k + 2) * ((K + 2) * (M + K + 2) * (K + 2 - order)) ≤
        (K + 3) * ((k + 1) * (M + k + 1) * (k + 1 - order)) := by
      have h1 : (k + 2) * (K + 2) ≤ (K + 3) * (k + 1) := by nlinarith
      have h2 : (M + K + 2) * (K + 2 - order) ≤ (M + k + 1) * (k + 1 - order) :=
        Nat.mul_le_mul (by omega) (by omega)
      calc
        (k + 2) * ((K + 2) * (M + K + 2) * (K + 2 - order))
          = ((k + 2) * (K + 2)) * ((M + K + 2) * (K + 2 - order)) := by ring
        _ ≤ ((K + 3) * (k + 1)) * ((M + k + 1) * (k + 1 - order)) := Nat.mul_le_mul h1 h2
        _ = (K + 3) * ((k + 1) * (M + k + 1) * (k + 1 - order)) := by ring
    exact_mod_cast hnat
  have hEq :
      (fallCoeff order (k + 1) : ℚ) *
        ((((k + 1 + 1) * Nat.factorial M : ℕ) : ℚ) /
          ((Nat.factorial (k + 1) * Nat.factorial (M + (k + 1)) : ℕ) : ℚ)) *
        (z₀ : ℚ) ^ (k + 1 - order) =
      ((z₀ : ℚ) * (((k + 2 : ℕ) : ℚ) / (((k + 1) * (M + k + 1) * (k + 1 - order) : ℕ) : ℚ))) *
        ((fallCoeff order k : ℚ) *
          ((((k + 1) * Nat.factorial M : ℕ) : ℚ) /
            ((Nat.factorial k * Nat.factorial (M + k) : ℕ) : ℚ)) *
          (z₀ : ℚ) ^ (k - order)) := by
    rw [hpow]
    push_cast [hfact1, hfact2]
    have hne1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos_k1
    have hne2 : ((k + 1 - order : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos_k1o
    have hne3 : ((M + k + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos_Mk1
    have hne4 : (Nat.factorial k : ℚ) ≠ 0 := ne_of_gt hpos_fk
    have hne5 : (Nat.factorial (M + k) : ℚ) ≠ 0 := ne_of_gt hpos_fMk
    have hfall' : (fallCoeff order (k + 1) : ℚ) =
        (fallCoeff order k : ℚ) * ((k + 1 : ℕ) : ℚ) / ((k + 1 - order : ℕ) : ℚ) :=
      eq_div_of_mul_eq hne2 hfall
    rw [hfall']
    field_simp [hne1, hne2, hne3, hne4, hne5]
    push_cast; ring
  rw [hEq]
  have hrhs_eq :
      ((z₀ * (K + 3) : ℕ) : ℚ) / (((K + 2) * (M + K + 2) * (K + 2 - order) : ℕ) : ℚ) =
      (z₀ : ℚ) * (((K + 3 : ℕ) : ℚ) / (((K + 2) * (M + K + 2) * (K + 2 - order) : ℕ) : ℚ)) := by
    push_cast; ring
  rw [hrhs_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio_mono (Nat.cast_nonneg z₀))
    (by positivity)

/-- Geometric series upper bound on the `uWeighted` tail sum over `k ∈ Icc (K + 1) d`. -/
lemma sum_uWeighted_tail_le (M z₀ K order d : ℕ) (hM : 1 ≤ M) (hK : 2 ≤ K) (hord : order ≤ 2)
    (hrho : tailRatio M z₀ K order < 1) :
    ∑ k ∈ Finset.Icc (K + 1) d, uWeighted M z₀ order k ≤ tailFrac M z₀ K order := by
  set ρ := tailRatio M z₀ K order
  have hρ0 : 0 ≤ ρ := by unfold ρ tailRatio; positivity
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hrho
  have hu_nonneg : ∀ k, 0 ≤ uWeighted M z₀ order k := fun k => by unfold uWeighted uBound; positivity
  have hgeom : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, uWeighted M z₀ order (K + 1 + j) ≤
        uWeighted M z₀ order (K + 1) / (1 - ρ) := by
    have hstep_pow : ∀ j : ℕ, uWeighted M z₀ order (K + 1 + j) ≤ ρ ^ j * uWeighted M z₀ order (K + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := uWeighted_succ_le M z₀ K order (K + 1 + j) hM hK hord (by omega)
        have harg : K + 1 + (j + 1) = (K + 1 + j) + 1 := by omega
        rw [harg]
        calc
          uWeighted M z₀ order (K + 1 + j + 1) ≤ ρ * uWeighted M z₀ order (K + 1 + j) := h1
          _ ≤ ρ * (ρ ^ j * uWeighted M z₀ order (K + 1)) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (j + 1) * uWeighted M z₀ order (K + 1) := by rw [pow_succ']; ring
    intro N
    calc
      ∑ j ∈ Finset.range N, uWeighted M z₀ order (K + 1 + j)
        ≤ ∑ j ∈ Finset.range N, ρ ^ j * uWeighted M z₀ order (K + 1) :=
          Finset.sum_le_sum fun j _ => hstep_pow j
      _ = (∑ j ∈ Finset.range N, ρ ^ j) * uWeighted M z₀ order (K + 1) := by rw [← Finset.sum_mul]
      _ ≤ (1 / (1 - ρ)) * uWeighted M z₀ order (K + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (hu_nonneg (K + 1))
          rw [le_div_iff₀ h1mρ]
          have htel : (∑ j ∈ Finset.range N, ρ ^ j) * (1 - ρ) = 1 - ρ ^ N := by
            have := geom_sum_mul_neg ρ N; linarith
          rw [htel]
          have : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
          linarith
      _ = uWeighted M z₀ order (K + 1) / (1 - ρ) := by ring
  by_cases hKd : K + 1 ≤ d
  · have hre : ∑ k ∈ Finset.Icc (K + 1) d, uWeighted M z₀ order k =
        ∑ j ∈ Finset.range (d - K), uWeighted M z₀ order (K + 1 + j) := by
      refine Finset.sum_bij' (fun k _ => k - (K + 1)) (fun j _ => K + 1 + j)
        (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
        (fun j hj => by rw [Finset.mem_range] at hj; omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; congr 1; omega)
    rw [hre]; exact hgeom (d - K)
  · have hempty : Finset.Icc (K + 1) d = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    unfold tailFrac
    exact div_nonneg (hu_nonneg (K + 1)) (le_of_lt h1mρ)

/-- Uniform `1 / 10^30` bound on the 3 low-degree `C_k` terms (`k ∈ {a, a+1, a+2}`) for both
concrete (`a = 561, δ = 39, z₀ = 481`) and infinite (`a ≥ 10^15, δ = 29, z₀ = 290`) cases. -/
lemma sum_lowDeg_tail_le (a δ z₀ K order : ℕ)
    (ha : 100 ≤ a) (hδ3 : 3 ≤ δ) (hδa : δ ≤ a) (hz1 : 1 ≤ z₀) (hzd : z₀ ≤ a + 3)
    (hK : K + 1 ≤ a) (hord : order ≤ 2) :
    ∑ k ∈ Finset.Icc (K + 1) (a + 3),
      (fallCoeff order k : ℚ) *
        ((cLowTerm a δ k : ℚ) /
          ((Nat.choose (a + δ + 1) (δ - 2) : ℚ) * ((a + 3 : ℕ) : ℚ) ^ (2 * k))) *
        (z₀ : ℚ) ^ (k - order) ≤
    1 / ((10 ^ 30 : ℕ) : ℚ) := by
  set d := a + 3
  set denom := Nat.choose (a + δ + 1) (δ - 2)
  have hdenom_ge1 : (1 : ℚ) ≤ (denom : ℚ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos (by omega : δ - 2 ≤ a + δ + 1))
  have hd_ge100 : 100 ≤ d := by omega
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  let term : ℕ → ℚ := fun k =>
    (fallCoeff order k : ℚ) *
      ((cLowTerm a δ k : ℚ) / ((denom : ℚ) * (d : ℚ) ^ (2 * k))) *
      (z₀ : ℚ) ^ (k - order)
  have hsupport : ∑ k ∈ Finset.Icc (K + 1) d, term k =
      term a + term (a + 1) + term (a + 2) := by
    have hsub : ({a, a + 1, a + 2} : Finset ℕ) ⊆ Finset.Icc (K + 1) d := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]; rcases hk with rfl | rfl | rfl <;> omega
    have hsum_sub : ∑ k ∈ ({a, a + 1, a + 2} : Finset ℕ), term k = ∑ k ∈ Finset.Icc (K + 1) d, term k := by
      refine Finset.sum_subset hsub fun k _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp [term, cLowTerm]
      simp [hnot.1, hnot.2.1, hnot.2.2]
    rw [← hsum_sub, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    ring
  have hterm_le : ∀ k ∈ ({a, a + 1, a + 2} : Finset ℕ),
      term k ≤ (9 : ℚ) / (d : ℚ) ^ (a - 6) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hk_ge : a ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
    have hk_le : k ≤ a + 2 := by rcases hk with rfl | rfl | rfl <;> omega
    have hk_le_d : k ≤ d := by omega
    have hfall_le : (fallCoeff order k : ℚ) ≤ (d : ℚ) ^ 2 := by
      unfold fallCoeff
      have hnat : (if order = 0 then 1 else if order = 1 then k else k * (k - 1)) ≤ d * d := by
        split_ifs
        · nlinarith
        · nlinarith
        · have : k - 1 ≤ d := by omega
          exact Nat.mul_le_mul hk_le_d this
      exact_mod_cast (by simpa [sq] using hnat)
    have hC_le : (cLowTerm a δ k : ℚ) ≤ 9 * (d : ℚ) ^ 2 := by
      unfold cLowTerm
      have h2ad : 2 * a + δ ≤ 3 * d := by omega
      have hnat : (if k = a + 2 then 6 else if k = a + 1 then 1 + 4 * (2 * a + δ)
          else if k = a then Nat.choose (2 * a + δ) 2 else 0) ≤ 9 * (d * d) := by
        have hch2 : Nat.choose (2 * a + δ) 2 ≤ (2 * a + δ) * (2 * a + δ) := by
          rw [Nat.choose_two_right]
          exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        split_ifs
        · nlinarith
        · nlinarith
        · nlinarith
        · omega
      exact_mod_cast (by simpa [sq] using hnat)
    have hz_le : (z₀ : ℚ) ^ (k - order) ≤ (d : ℚ) ^ (a + 2) := by
      have h1 : (z₀ : ℚ) ^ (k - order) ≤ (d : ℚ) ^ (k - order) :=
        pow_le_pow_left₀ (Nat.cast_nonneg z₀) (by exact_mod_cast hzd) _
      have h2 : (d : ℚ) ^ (k - order) ≤ (d : ℚ) ^ (a + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by omega)
      exact le_trans h1 h2
    have hden_ge : (d : ℚ) ^ (2 * a) ≤ (denom : ℚ) * (d : ℚ) ^ (2 * k) := by
      calc
        (d : ℚ) ^ (2 * a) = 1 * (d : ℚ) ^ (2 * a) := (one_mul _).symm
        _ ≤ (denom : ℚ) * (d : ℚ) ^ (2 * k) :=
          mul_le_mul hdenom_ge1 (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by omega))
            (by positivity) (by positivity)
    dsimp [term]
    calc
      (fallCoeff order k : ℚ) * ((cLowTerm a δ k : ℚ) / ((denom : ℚ) * (d : ℚ) ^ (2 * k))) *
          (z₀ : ℚ) ^ (k - order)
        = (fallCoeff order k : ℚ) * (cLowTerm a δ k : ℚ) * (z₀ : ℚ) ^ (k - order) /
            ((denom : ℚ) * (d : ℚ) ^ (2 * k)) := by ring
      _ ≤ ((d : ℚ) ^ 2 * (9 * (d : ℚ) ^ 2) * (d : ℚ) ^ (a + 2)) / (d : ℚ) ^ (2 * a) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden_ge
          exact mul_le_mul (mul_le_mul hfall_le hC_le (by positivity) (by positivity))
            hz_le (by positivity) (by positivity)
      _ = 9 / (d : ℚ) ^ (a - 6) := by
          have hpow_split : (d : ℚ) ^ (2 * a) = (d : ℚ) ^ (a + 6) * (d : ℚ) ^ (a - 6) := by
            rw [← pow_add]; congr 1; omega
          have hnum_pow : (d : ℚ) ^ 2 * (9 * (d : ℚ) ^ 2) * (d : ℚ) ^ (a + 2) =
              9 * (d : ℚ) ^ (a + 6) := by
            have : (d : ℚ) ^ 2 * (d : ℚ) ^ 2 * (d : ℚ) ^ (a + 2) = (d : ℚ) ^ (a + 6) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            linarith
          rw [hnum_pow, hpow_split]
          have hne : (d : ℚ) ^ (a + 6) ≠ 0 := pow_ne_zero _ (ne_of_gt hd_pos)
          have hne2 : (d : ℚ) ^ (a - 6) ≠ 0 := pow_ne_zero _ (ne_of_gt hd_pos)
          field_simp [hne, hne2]
  change ∑ k ∈ Finset.Icc (K + 1) d, term k ≤ _
  rw [hsupport]
  have hsum3 : term a + term (a + 1) + term (a + 2) ≤ 27 / (d : ℚ) ^ (a - 6) := by
    have h1 := hterm_le a (by simp)
    have h2 := hterm_le (a + 1) (by simp)
    have h3 := hterm_le (a + 2) (by simp)
    have hsum_eq : (9 : ℚ) / (d : ℚ) ^ (a - 6) + 9 / (d : ℚ) ^ (a - 6) + 9 / (d : ℚ) ^ (a - 6) =
        27 / (d : ℚ) ^ (a - 6) := by ring
    linarith
  refine le_trans hsum3 ?_
  rw [div_le_div_iff₀ (pow_pos hd_pos _) (by norm_num)]
  have hbig : 27 * (10 ^ 30 : ℕ) ≤ d ^ (a - 6) := by
    calc
      27 * 10 ^ 30 ≤ 100 ^ 20 := by norm_num
      _ ≤ d ^ 20 := Nat.pow_le_pow_left hd_ge100 20
      _ ≤ d ^ (a - 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig_q : (27 : ℚ) * ((10 ^ 30 : ℕ) : ℚ) ≤ (d : ℚ) ^ (a - 6) := by exact_mod_cast hbig
  linarith

/-! ### 4. Pure `Int` Fixed-Point Reflection Engine & Concrete Disproof `(3e)` (`I(M(3, 561, 600))`) -/

/-- `O(log n)`-depth structurally-recursive binary-tree product and sums for instant kernel `decide`. -/
def prodTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | 0, a, _ => f a
  | _ + 1, a, 1 => f a
  | d + 1, a, len => prodTree f d a (len / 2) * prodTree f d (a + len / 2) (len - len / 2)

def sumTreeNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | 0, a, _ => f a
  | _ + 1, a, 1 => f a
  | d + 1, a, len => sumTreeNat f d a (len / 2) + sumTreeNat f d (a + len / 2) (len - len / 2)

def sumTreeInt (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | _, _, 0 => 0
  | 0, a, _ => f a
  | _ + 1, a, 1 => f a
  | d + 1, a, len => sumTreeInt f d a (len / 2) + sumTreeInt f d (a + len / 2) (len - len / 2)

def fastFact (k : ℕ) : ℕ :=
  prodTree (fun i => i + 1) 8 0 k

def fastChoose (n k : ℕ) : ℕ :=
  prodTree (fun i => n - i) 8 0 k / fastFact k

lemma prodTree_eq (f : ℕ → ℕ) (d : ℕ) :
    ∀ a len : ℕ, len ≤ 2 ^ d → prodTree f d a len = ∏ i ∈ Finset.range len, f (a + i) := by
  induction d with
  | zero =>
    intro a len hlen
    cases len with
    | zero => simp [prodTree]
    | succ len' =>
      have : len' = 0 := by omega
      subst this; simp [prodTree]
  | succ d ih =>
    intro a len hlen
    cases len with
    | zero => simp [prodTree]
    | succ len' =>
      cases len' with
      | zero => simp [prodTree]
      | succ len'' =>
        set L := len'' + 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have h1 : L / 2 ≤ 2 ^ d := by omega
        have h2 : L - L / 2 ≤ 2 ^ d := by omega
        change prodTree f d a (L / 2) * prodTree f d (a + L / 2) (L - L / 2) = _
        rw [ih a (L / 2) h1, ih (a + L / 2) (L - L / 2) h2]
        have hsplit : L = L / 2 + (L - L / 2) := by omega
        conv_rhs => rw [hsplit, Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by congr 1; omega

lemma sumTreeNat_eq (f : ℕ → ℕ) (d : ℕ) :
    ∀ a len : ℕ, len ≤ 2 ^ d → sumTreeNat f d a len = ∑ i ∈ Finset.range len, f (a + i) := by
  induction d with
  | zero =>
    intro a len hlen
    cases len with
    | zero => simp [sumTreeNat]
    | succ len' =>
      have : len' = 0 := by omega
      subst this; simp [sumTreeNat]
  | succ d ih =>
    intro a len hlen
    cases len with
    | zero => simp [sumTreeNat]
    | succ len' =>
      cases len' with
      | zero => simp [sumTreeNat]
      | succ len'' =>
        set L := len'' + 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have h1 : L / 2 ≤ 2 ^ d := by omega
        have h2 : L - L / 2 ≤ 2 ^ d := by omega
        change sumTreeNat f d a (L / 2) + sumTreeNat f d (a + L / 2) (L - L / 2) = _
        rw [ih a (L / 2) h1, ih (a + L / 2) (L - L / 2) h2]
        have hsplit : L = L / 2 + (L - L / 2) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by congr 1; omega

lemma sumTreeInt_eq (f : ℕ → ℤ) (d : ℕ) :
    ∀ a len : ℕ, len ≤ 2 ^ d → sumTreeInt f d a len = ∑ i ∈ Finset.range len, f (a + i) := by
  induction d with
  | zero =>
    intro a len hlen
    cases len with
    | zero => simp [sumTreeInt]
    | succ len' =>
      have : len' = 0 := by omega
      subst this; simp [sumTreeInt]
  | succ d ih =>
    intro a len hlen
    cases len with
    | zero => simp [sumTreeInt]
    | succ len' =>
      cases len' with
      | zero => simp [sumTreeInt]
      | succ len'' =>
        set L := len'' + 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have h1 : L / 2 ≤ 2 ^ d := by omega
        have h2 : L - L / 2 ≤ 2 ^ d := by omega
        change sumTreeInt f d a (L / 2) + sumTreeInt f d (a + L / 2) (L - L / 2) = _
        rw [ih a (L / 2) h1, ih (a + L / 2) (L - L / 2) h2]
        have hsplit : L = L / 2 + (L - L / 2) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by congr 1; omega

lemma fastFact_eq (k : ℕ) (hk : k ≤ 256) : fastFact k = Nat.factorial k := by
  unfold fastFact
  rw [prodTree_eq _ 8 0 k (by omega)]
  simp only [Nat.zero_add]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih (by omega), Nat.factorial_succ, mul_comm]

lemma fastChoose_eq (n k : ℕ) (hk : k ≤ 256) : fastChoose n k = Nat.choose n k := by
  unfold fastChoose
  rw [prodTree_eq _ 8 0 k (by omega), fastFact_eq k hk]
  simp only [Nat.zero_add]
  have hdesc : ∏ i ∈ Finset.range k, (n - i) = Nat.descFactorial n k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, mul_comm]
  rw [hdesc]
  exact (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Generic `Int.ediv` fixed-point rounding bound: `|num / den - floor(num * B / den) / B| ≤ 1 / B`. -/
lemma int_ediv_rat_bounds (num : ℤ) (den B : ℕ) (hden : 0 < den) (hB : 0 < B) :
    |(num : ℚ) / (den : ℚ) - (((num * (B : ℤ)) / (den : ℤ) : ℤ) : ℚ) / (B : ℚ)| ≤
      1 / (B : ℚ) := by
  have hden_pos_z : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden
  have hden_pos_q : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
  have hB_pos_q : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  set q : ℤ := (num * (B : ℤ)) / (den : ℤ)
  set r : ℤ := (num * (B : ℤ)) % (den : ℤ)
  have hdivmod : (den : ℤ) * q + r = num * (B : ℤ) := Int.mul_ediv_add_emod (num * (B : ℤ)) (den : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hden_pos_z)
  have hr_lt : r < (den : ℤ) := Int.emod_lt_of_pos _ hden_pos_z
  have hdiff : (num : ℚ) / (den : ℚ) - (q : ℚ) / (B : ℚ) = (r : ℚ) / ((den : ℚ) * (B : ℚ)) := by
    have hq_eq : (den : ℚ) * (q : ℚ) + (r : ℚ) = (num : ℚ) * (B : ℚ) := by exact_mod_cast hdivmod
    field_simp [ne_of_gt hden_pos_q, ne_of_gt hB_pos_q]
    linarith
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hr0) (mul_nonneg (le_of_lt hden_pos_q) (le_of_lt hB_pos_q)))]
  rw [div_le_div_iff₀ (mul_pos hden_pos_q hB_pos_q) hB_pos_q]
  have hr_q : (r : ℚ) ≤ (den : ℚ) := by exact_mod_cast le_of_lt hr_lt
  nlinarith

/-- Generic ceiling upper bound for nonnegative rationals scaled by `B`. -/
lemma nat_ediv_ceil_bound (num den B : ℕ) (hden : 0 < den) (hB : 0 < B) :
    (num : ℚ) / (den : ℚ) ≤ (((num * B / den + 1 : ℕ) : ℤ) : ℚ) / (B : ℚ) := by
  have hden_pos : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  rw [Int.cast_natCast, div_le_div_iff₀ hden_pos hB_pos]
  have hnat : num * B ≤ (num * B / den + 1) * den := by
    have hdm := Nat.div_add_mod (num * B) den
    have hlt := Nat.mod_lt (num * B) hden
    nlinarith
  exact_mod_cast hnat

/-- Unified evaluation of `recScaledPoly` and its 1st and 2nd derivatives at `z₀`. -/
lemma recScaledPoly_deriv_eval (h : Polynomial ℚ) (d : ℕ) (denom z₀ : ℚ) (order : ℕ)
    (hord : order ≤ 2) :
    (if order = 0 then (recScaledPoly h d denom).eval z₀
     else if order = 1 then (Polynomial.derivative (recScaledPoly h d denom)).eval z₀
     else (Polynomial.derivative (Polynomial.derivative (recScaledPoly h d denom))).eval z₀) =
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ k * (fallCoeff order k : ℚ) *
          (h.coeff (d - k) / (denom * (d : ℚ) ^ (2 * k))) * z₀ ^ (k - order) := by
  let a : ℕ → ℚ := fun k => (-1 : ℚ) ^ k * h.coeff (d - k) / (denom * (d : ℚ) ^ (2 * k))
  have hrec : recScaledPoly h d denom = ∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k := rfl
  rcases (show order = 0 ∨ order = 1 ∨ order = 2 by omega) with rfl | rfl | rfl
  · simp only [ite_true, fallCoeff, Nat.cast_one, mul_one, Nat.sub_zero]
    rw [hrec]
    change (Polynomial.evalRingHom z₀) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, a]
    ring
  · simp only [show ¬(1 = 0) by omega, ite_false, ite_true, fallCoeff]
    rw [hrec, map_sum]
    change (Polynomial.evalRingHom z₀) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, a]
    ring
  · simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ite_false, fallCoeff]
    rw [hrec, map_sum, map_sum]
    change (Polynomial.evalRingHom z₀) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, a]
    cases k with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero => simp
      | succ k'' =>
        have h1 : k'' + 1 + 1 - 1 = k'' + 1 := by omega
        have h2 : k'' + 1 + 1 - 2 = k'' := by omega
        rw [h1, h2]; push_cast; ring

/-- Generic Laguerre violation criterion from scaled integer interval bounds. -/
lemma laguerre_viol_of_int_bounds (Q0 Q1 Q2 : ℚ) (A0 A1 A2 E0 E1 E2 : ℤ) (B : ℕ) (hB : 0 < B)
    (h0 : |Q0 - (A0 : ℚ) / (B : ℚ)| ≤ (E0 : ℚ) / (B : ℚ))
    (h1 : |Q1 - (A1 : ℚ) / (B : ℚ)| ≤ (E1 : ℚ) / (B : ℚ))
    (h2 : |Q2 - (A2 : ℚ) / (B : ℚ)| ≤ (E2 : ℚ) / (B : ℚ))
    (hpos0 : 0 < A0 - E0) (hpos2 : 0 < A2 - E2)
    (hcert : (|A1| + E1) ^ 2 < (A0 - E0) * (A2 - E2)) :
    Q1 ^ 2 < Q0 * Q2 := by
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have hQ0_ge : ((A0 - E0 : ℤ) : ℚ) / (B : ℚ) ≤ Q0 := by
    have := (abs_le.mp h0).1; push_cast; rw [sub_div]; linarith
  have hQ2_ge : ((A2 - E2 : ℤ) : ℚ) / (B : ℚ) ≤ Q2 := by
    have := (abs_le.mp h2).1; push_cast; rw [sub_div]; linarith
  have hQ1_le : |Q1| ≤ ((|A1| + E1 : ℤ) : ℚ) / (B : ℚ) := by
    have htri := abs_sub_abs_le_abs_sub Q1 ((A1 : ℚ) / (B : ℚ))
    have habs : |(A1 : ℚ) / (B : ℚ)| = ((|A1| : ℤ) : ℚ) / (B : ℚ) := by
      rw [abs_div, abs_of_pos hB_pos, Int.cast_abs]
    rw [habs] at htri
    have h1' : |Q1| ≤ ((|A1| : ℤ) : ℚ) / (B : ℚ) + (E1 : ℚ) / (B : ℚ) := by linarith
    have hadd : (((|A1| + E1 : ℤ) : ℚ)) / (B : ℚ) = ((|A1| : ℤ) : ℚ) / (B : ℚ) + (E1 : ℚ) / (B : ℚ) := by
      push_cast; rw [add_div]
    linarith
  have hpos0_q : (0 : ℚ) < ((A0 - E0 : ℤ) : ℚ) / (B : ℚ) :=
    div_pos (by exact_mod_cast hpos0) hB_pos
  have hpos2_q : (0 : ℚ) < ((A2 - E2 : ℤ) : ℚ) / (B : ℚ) :=
    div_pos (by exact_mod_cast hpos2) hB_pos
  have hcert_q : (((|A1| + E1 : ℤ) : ℚ) / (B : ℚ)) ^ 2 <
      (((A0 - E0 : ℤ) : ℚ) / (B : ℚ)) * (((A2 - E2 : ℤ) : ℚ) / (B : ℚ)) := by
    have hsq : (((|A1| + E1 : ℤ) : ℚ)) ^ 2 < ((A0 - E0 : ℤ) : ℚ) * ((A2 - E2 : ℤ) : ℚ) := by
      exact_mod_cast hcert
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_lt_div_of_pos_right hsq (pow_pos hB_pos 2)
  have hsq1 : Q1 ^ 2 ≤ (((|A1| + E1 : ℤ) : ℚ) / (B : ℚ)) ^ 2 := by
    rw [← sq_abs Q1]
    exact pow_le_pow_left₀ (abs_nonneg Q1) hQ1_le 2
  have hprod : (((A0 - E0 : ℤ) : ℚ) / (B : ℚ)) * (((A2 - E2 : ℤ) : ℚ) / (B : ℚ)) ≤ Q0 * Q2 :=
    mul_le_mul hQ0_ge hQ2_ge (le_of_lt hpos2_q) (le_trans (le_of_lt hpos0_q) hQ0_ge)
  linarith

/-- Integer fixed-point numerator for `3 * tailFrac M z₀ K order` scaled by `B`. -/
def tailCeilInt (M z₀ K order B : ℕ) : ℤ :=
  let k := K + 1
  let rnum := z₀ * (k + 2)
  let rden := (k + 1) * (M + k + 1) * (k + 1 - order)
  let num := 3 * fallCoeff order k * (k + 1) * fastFact M * z₀ ^ (k - order) * rden
  let den := fastFact k * fastFact (M + k) * (rden - rnum)
  ((num * B / den + 1 : ℕ) : ℤ)

lemma three_mul_tailFrac_le_tailCeilInt (M z₀ K order B : ℕ)
    (hB : 0 < B) (_hord : order ≤ 2) (_hK : 2 ≤ K) (hMK : M + (K + 1) ≤ 256)
    (hratio : z₀ * (K + 3) < (K + 2) * (M + K + 2) * (K + 2 - order)) :
    3 * tailFrac M z₀ K order ≤ (tailCeilInt M z₀ K order B : ℚ) / (B : ℚ) := by
  set k := K + 1
  set rnum := z₀ * (k + 2)
  set rden := (k + 1) * (M + k + 1) * (k + 1 - order)
  have hrlt : rnum < rden := hratio
  have hrden_pos : (0 : ℚ) < (rden : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdiff_pos : (0 : ℚ) < ((rden - rnum : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hfk_pos : (0 : ℚ) < ((Nat.factorial k * Nat.factorial (M + k) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  set num := 3 * fallCoeff order k * (k + 1) * Nat.factorial M * z₀ ^ (k - order) * rden
  set den := Nat.factorial k * Nat.factorial (M + k) * (rden - rnum)
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (by omega)
  have heq : 3 * tailFrac M z₀ K order = (num : ℚ) / (den : ℚ) := by
    unfold tailFrac uWeighted uBound tailRatio
    have h1mr : 1 - (rnum : ℚ) / (rden : ℚ) = ((rden - rnum : ℕ) : ℚ) / (rden : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hrlt)]; field_simp [ne_of_gt hrden_pos]
    change 3 * (((fallCoeff order k : ℚ) *
        ((((k + 1) * Nat.factorial M : ℕ) : ℚ) / ((Nat.factorial k * Nat.factorial (M + k) : ℕ) : ℚ)) *
        (z₀ : ℚ) ^ (k - order)) / (1 - (rnum : ℚ) / (rden : ℚ))) = (num : ℚ) / (den : ℚ)
    rw [h1mr]
    dsimp [num, den]
    push_cast
    field_simp [ne_of_gt hrden_pos, ne_of_gt hdiff_pos, ne_of_gt hfk_pos]
  have hceil_eq : tailCeilInt M z₀ K order B = ((num * B / den + 1 : ℕ) : ℤ) := by
    unfold tailCeilInt
    simp only [fastFact_eq M (by omega), fastFact_eq (K + 1) (by omega), fastFact_eq (M + (K + 1)) hMK]
    rfl
  rw [heq, hceil_eq]
  exact nat_ediv_ceil_bound num den B hden_pos hB

/-- Multiplicative step for binomial coefficients (`O(1)` per term instead of `O(k)`). -/
def chooseNext (n j c : ℕ) : ℕ := c * (n - j) / (j + 1)
def choosePrev (n j c : ℕ) : ℕ := c * j / (n - j + 1)

lemma chooseNext_eq (n j : ℕ) : chooseNext n j (Nat.choose n j) = Nat.choose n (j + 1) := by
  unfold chooseNext
  have h := Nat.choose_succ_right_eq n j
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos j)]

lemma choosePrev_eq (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    choosePrev n j (Nat.choose n j) = Nat.choose n (j - 1) := by
  unfold choosePrev
  cases j with
  | zero => omega
  | succ j' =>
    have h := Nat.choose_succ_right_eq n j'
    have h1 : n - (j' + 1) + 1 = n - j' := by omega
    rw [h1, show j' + 1 - 1 = j' by omega]
    have hmul : Nat.choose n (j' + 1) * (j' + 1) = Nat.choose n j' * (n - j') := by linarith
    rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < n - j')]

/-- Single-pass `O(steps)` binomial convolution loop using `chooseNext`/`choosePrev`. -/
def convStep (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | steps + 1, s, j, c1, c2, acc =>
    convStep a b steps (s + 1) (j - 1) (chooseNext a s c1) (choosePrev b j c2) (acc + c1 * c2)

lemma convStep_eq (a b steps s j acc : ℕ) (hsteps : steps ≤ j + 1) (hjb : j ≤ b) :
    convStep a b steps s j (Nat.choose a s) (Nat.choose b j) acc =
      acc + ∑ i ∈ Finset.range steps, Nat.choose a (s + i) * Nat.choose b (j - i) := by
  induction steps generalizing s j acc with
  | zero => simp [convStep]
  | succ steps ih =>
    unfold convStep
    rw [chooseNext_eq]
    by_cases hj0 : j = 0
    · subst hj0
      have hs0 : steps = 0 := by omega
      subst hs0; simp [convStep]
    · rw [choosePrev_eq b j (by omega) hjb]
      rw [ih (s + 1) (j - 1) (acc + Nat.choose a s * Nat.choose b j) (by omega) (by omega)]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.sub_zero]
      have hcongr : ∑ i ∈ Finset.range steps, Nat.choose a (s + 1 + i) * Nat.choose b (j - 1 - i) =
          ∑ i ∈ Finset.range steps, Nat.choose a (s + (i + 1)) * Nat.choose b (j - (i + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show s + 1 + i = s + (i + 1) by omega, show j - 1 - i = j - (i + 1) by omega]
      rw [hcongr]; ring

/-- Single-pass concrete `Int` fixed-point evaluator computing `(A0, A1, A2)` together in `O(K^2)`
total `Nat` ops (zero redundant binomial recomputation!). -/
def concPassLoop (denom : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ
  | 0, _, _, _, _, _, a0, a1, a2 => (a0, a1, a2)
  | rem + 1, k, c601, c603, d2k, zk, a0, a1, a2 =>
    let j := 37 + 2 * k
    let s1 := convStep 564 601 (k + 1) 0 j 1 c601 0
    let s2 := if 3 ≤ k then convStep 562 603 (k - 2) 0 j 1 c603 0 else 0
    let val : ℤ := (s1 : ℤ) - (s2 : ℤ)
    let sg : ℤ := if k % 2 = 0 then 1 else -1
    let den : ℤ := ((denom * d2k : ℕ) : ℤ)
    let B : ℤ := ((10 ^ 20 : ℕ) : ℤ)
    let t0 : ℤ := (sg * val * (zk : ℤ) * B) / den
    let t1 : ℤ := if k = 0 then 0 else (sg * (k : ℤ) * val * ((zk / 481 : ℕ) : ℤ) * B) / den
    let t2 : ℤ := if k < 2 then 0 else (sg * ((k * (k - 1) : ℕ) : ℤ) * val * ((zk / (481 * 481) : ℕ) : ℤ) * B) / den
    let c601' := chooseNext 601 (j + 1) (chooseNext 601 j c601)
    let c603' := chooseNext 603 (j + 1) (chooseNext 603 j c603)
    concPassLoop denom rem (k + 1) c601' c603' (d2k * (564 * 564)) (zk * 481) (a0 + t0) (a1 + t1) (a2 + t2)

def concApproxTerm (denom : ℕ) (order k : ℕ) : ℤ :=
  let s1 := s1Term 561 39 k
  let s2 := s2Term 561 39 k
  let sg : ℤ := if k % 2 = 0 then 1 else -1
  let num : ℤ := sg * (fallCoeff order k : ℤ) * ((s1 : ℤ) - (s2 : ℤ)) * ((481 ^ (k - order) : ℕ) : ℤ)
  let den : ℕ := denom * 564 ^ (2 * k)
  (num * ((10 ^ 20 : ℕ) : ℤ)) / (den : ℤ)

lemma concPassLoop_eq (denom rem k : ℕ) (a0 a1 a2 : ℤ) (hbound : k + rem ≤ 47) :
    concPassLoop denom rem k (Nat.choose 601 (37 + 2 * k)) (Nat.choose 603 (37 + 2 * k))
      (564 ^ (2 * k)) (481 ^ k) a0 a1 a2 =
      (a0 + ∑ i ∈ Finset.range rem, concApproxTerm denom 0 (k + i),
       a1 + ∑ i ∈ Finset.range rem, concApproxTerm denom 1 (k + i),
       a2 + ∑ i ∈ Finset.range rem, concApproxTerm denom 2 (k + i)) := by
  induction rem generalizing k a0 a1 a2 with
  | zero => simp [concPassLoop]
  | succ rem ih =>
    unfold concPassLoop
    set j := 37 + 2 * k
    have hs1 : convStep 564 601 (k + 1) 0 j 1 (Nat.choose 601 j) 0 = s1Term 561 39 k := by
      have h := convStep_eq 564 601 (k + 1) 0 j 0 (by omega) (by omega)
      simp only [Nat.choose_zero_right, Nat.zero_add] at h
      exact h
    have hs2 : (if 3 ≤ k then convStep 562 603 (k - 2) 0 j 1 (Nat.choose 603 j) 0 else 0) =
        s2Term 561 39 k := by
      unfold s2Term
      split_ifs with hk3
      · have h := convStep_eq 562 603 (k - 2) 0 j 0 (by omega) (by omega)
        simp only [Nat.choose_zero_right, Nat.zero_add] at h
        exact h
      · rfl
    have hc1' : chooseNext 601 (j + 1) (chooseNext 601 j (Nat.choose 601 j)) =
        Nat.choose 601 (37 + 2 * (k + 1)) := by
      rw [chooseNext_eq, chooseNext_eq]; exact congrArg (Nat.choose 601) (by omega)
    have hc3' : chooseNext 603 (j + 1) (chooseNext 603 j (Nat.choose 603 j)) =
        Nat.choose 603 (37 + 2 * (k + 1)) := by
      rw [chooseNext_eq, chooseNext_eq]; exact congrArg (Nat.choose 603) (by omega)
    have hd' : 564 ^ (2 * k) * (564 * 564) = 564 ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hz' : 481 ^ k * 481 = 481 ^ (k + 1) := by rw [pow_succ]
    have ht0 : (((if k % 2 = 0 then (1 : ℤ) else -1) *
        ((s1Term 561 39 k : ℤ) - (s2Term 561 39 k : ℤ)) * ((481 ^ k : ℕ) : ℤ) * ((10 ^ 20 : ℕ) : ℤ)) /
        ((denom * 564 ^ (2 * k) : ℕ) : ℤ)) = concApproxTerm denom 0 k := by
      unfold concApproxTerm fallCoeff
      simp only [ite_true, Nat.cast_one, mul_one, Nat.sub_zero]
    have ht1 : (if k = 0 then (0 : ℤ) else
        ((if k % 2 = 0 then (1 : ℤ) else -1) * (k : ℤ) *
          ((s1Term 561 39 k : ℤ) - (s2Term 561 39 k : ℤ)) *
          (((481 ^ k / 481 : ℕ) : ℤ)) * ((10 ^ 20 : ℕ) : ℤ)) /
          ((denom * 564 ^ (2 * k) : ℕ) : ℤ)) = concApproxTerm denom 1 k := by
      unfold concApproxTerm fallCoeff
      cases k with
      | zero => simp only [ite_true, Nat.cast_zero, mul_zero, zero_mul, Int.zero_ediv,
          show ¬(1 = 0) by omega, ite_false]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ite_false, show ¬(1 = 0) by omega, ite_true,
          show k' + 1 - 1 = k' by omega]
        rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 481)]
    have ht2 : (if k < 2 then (0 : ℤ) else
        ((if k % 2 = 0 then (1 : ℤ) else -1) * ((k * (k - 1) : ℕ) : ℤ) *
          ((s1Term 561 39 k : ℤ) - (s2Term 561 39 k : ℤ)) *
          (((481 ^ k / (481 * 481) : ℕ) : ℤ)) * ((10 ^ 20 : ℕ) : ℤ)) /
          ((denom * 564 ^ (2 * k) : ℕ) : ℤ)) = concApproxTerm denom 2 k := by
      unfold concApproxTerm fallCoeff
      rcases k with _ | _ | k''
      · simp only [show (0 : ℕ) < 2 by omega, ite_true, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_false, Nat.cast_zero, mul_zero,
          zero_mul, Int.zero_ediv]
      · simp only [show (1 : ℕ) < 2 by omega, ite_true, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_false, Nat.sub_self, Nat.cast_zero,
          mul_zero, zero_mul, Int.zero_ediv]
      · simp only [show ¬(k'' + 2 < 2) by omega, ite_false, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, show k'' + 2 - 2 = k'' by omega]
        have hpow : 481 ^ (k'' + 2) = 481 ^ k'' * (481 * 481) := by rw [pow_add]; ring
        rw [hpow, Nat.mul_div_cancel _ (by omega : 0 < 481 * 481)]
    simp only [hs1, hs2, hc1', hc3', hd', hz', ht0, ht1, ht2]
    rw [ih (k + 1) _ _ _ (by omega)]
    ext <;> simp only [Finset.sum_range_succ'] <;>
    · have hc : ∀ r, ∑ x ∈ Finset.range rem, concApproxTerm denom r (k + 1 + x) =
          ∑ x ∈ Finset.range rem, concApproxTerm denom r (k + (x + 1)) := fun r =>
        Finset.sum_congr rfl fun x _ => by congr 1; omega
      rw [hc]; simp only [Nat.add_zero]; ring

def concTriple : ℤ × ℤ × ℤ :=
  let c601 := fastChoose 601 37
  let c603 := fastChoose 603 37
  concPassLoop c601 47 0 c601 c603 1 1 0 0 0

def concErrBound (order : ℕ) : ℤ :=
  tailCeilInt 37 481 46 order (10 ^ 20) + 1 + 47

def concCheckBool : Bool :=
  let res := concTriple
  let a0 := res.1
  let a1 := res.2.1
  let a2 := res.2.2
  let e0 := concErrBound 0
  let e1 := concErrBound 1
  let e2 := concErrBound 2
  decide (0 < a0 - e0 ∧ 0 < a2 - e2 ∧ (|a1| + e1) ^ 2 < (a0 - e0) * (a2 - e2))

lemma conc_int_cert_pass : concCheckBool = true := by
  decide

lemma conc_int_cert_spec :
    0 < concTriple.1 - concErrBound 0 ∧
    0 < concTriple.2.2 - concErrBound 2 ∧
    (|concTriple.2.1| + concErrBound 1) ^ 2 <
      (concTriple.1 - concErrBound 0) * (concTriple.2.2 - concErrBound 2) := by
  have h := conc_int_cert_pass
  unfold concCheckBool at h
  exact of_decide_eq_true h

/-- **Main Theorem 3 (3e):** Concrete 0/1 matroid independence polytope disproof of Conjecture 6.3
via $I(M(3, 561, 600)) \subset \mathbb{R}^{1164}$. -/
theorem concrete_disproof_3e :
    (rank2Polymatroid (threeClassMap 3 561 600)).Valid ∧
    ∃ ehr : Polynomial ℚ,
      IsEhrhartPoly (polymatroidPolytope (rank2Polymatroid (threeClassMap 3 561 600))) ehr ∧
      ehr.natDegree = 3 + 561 + 600 ∧
      ¬ IsRealRooted (hStarPoly (3 + 561 + 600) ehr) := by
  have hsurj := threeClassMap_surjective 3 561 600 (by omega) (by omega) (by omega)
  rcases rank2Indep_ehrhart_and_hStar (threeClassMap 3 561 600) (by omega) hsurj with
    ⟨hval, ehr, hehr, hdeg, hhstar⟩
  refine ⟨hval, ehr, hehr, hdeg, ?_⟩
  rw [hhstar]
  set h : Polynomial ℚ := rank2IndepHStarPoly (threeClassMap 3 561 600)
  have hdeg_h : h.natDegree ≤ 564 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    dsimp [h, rank2IndepHStarPoly]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjeq
    · subst hjeq
      exact rank2IndepHStarCoeff_threeClass3_zero_gt 561 39 r (by omega) (by omega)
    · rfl
  have hcoeff_h : ∀ r ≤ 564, h.coeff r = rank2IndepHStarCoeff (threeClassMap 3 561 600) r := by
    intro r hr
    dsimp [h, rank2IndepHStarPoly]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single r]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
    · intro j _ hjr
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro hEq; exact absurd hEq.symm hjr
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  set denom : ℚ := (Nat.choose 601 37 : ℚ)
  have hdenom_ne : denom ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have htop : h.coeff 564 = denom := by
    rw [hcoeff_h 564 (by omega)]
    exact rank2IndepHStarCoeff_threeClass3_top 561 39 (by omega) (by omega)
  refine not_isRealRooted_of_recScaled_laguerre_viol h 564 denom 481 (by omega) hdeg_h hdenom_ne htop ?_
  have hbound : ∀ order : ℕ, order ≤ 2 →
      |(if order = 0 then (recScaledPoly h 564 denom).eval 481
        else if order = 1 then (Polynomial.derivative (recScaledPoly h 564 denom)).eval 481
        else (Polynomial.derivative (Polynomial.derivative (recScaledPoly h 564 denom))).eval 481) -
       ((∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) order k : ℤ) : ℚ) /
         ((10 ^ 20 : ℕ) : ℚ)| ≤
      (concErrBound order : ℚ) / ((10 ^ 20 : ℕ) : ℚ) := by
    intro order hord
    rw [recScaledPoly_deriv_eval h 564 denom 481 order hord]
    let f : ℕ → ℚ := fun k =>
      (-1 : ℚ) ^ k * (fallCoeff order k : ℚ) *
        (h.coeff (564 - k) / (denom * (564 : ℚ) ^ (2 * k))) * (481 : ℚ) ^ (k - order)
    have hsplit : ∑ k ∈ Finset.range 565, f k =
        (∑ k ∈ Finset.range 47, f k) + ∑ k ∈ Finset.Icc 47 564, f k := by
      have hdisj : Disjoint (Finset.range 47) (Finset.Icc 47 564) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
      have hunion : Finset.range 47 ∪ Finset.Icc 47 564 = Finset.range 565 := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]
    change |(∑ k ∈ Finset.range 565, f k) - _| ≤ _
    rw [hsplit]
    have hhead : |(∑ k ∈ Finset.range 47, f k) -
        ((∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) order k : ℤ) : ℚ) /
          ((10 ^ 20 : ℕ) : ℚ)| ≤
        (47 : ℚ) / ((10 ^ 20 : ℕ) : ℚ) := by
      rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ k ∈ Finset.range 47,
            |f k - (concApproxTerm (Nat.choose 601 37) order k : ℚ) / ((10 ^ 20 : ℕ) : ℚ)|
          ≤ ∑ _k ∈ Finset.range 47, (1 : ℚ) / ((10 ^ 20 : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            have hfk_eq : f k =
                (((if k % 2 = 0 then (1 : ℤ) else -1) * (fallCoeff order k : ℤ) *
                  ((s1Term 561 39 k : ℤ) - (s2Term 561 39 k : ℤ)) *
                  ((481 ^ (k - order) : ℕ) : ℤ) : ℤ) : ℚ) /
                ((Nat.choose 601 37 * 564 ^ (2 * k) : ℕ) : ℚ) := by
              dsimp [f, denom]
              rw [hcoeff_h (564 - k) (by omega)]
              have hdec := rank2IndepHStarCoeff_threeClass3 561 39 k (by omega) (by omega)
              change (-1 : ℚ) ^ k * ↑(fallCoeff order k) *
                (rank2IndepHStarCoeff (threeClassMap 3 561 (561 + 39)) (561 + 3 - k) /
                  (↑(Nat.choose 601 37) * 564 ^ (2 * k))) * 481 ^ (k - order) = _
              rw [hdec]
              have hcl0 : cLowTerm 561 39 k = 0 := by
                unfold cLowTerm; simp [show k ≠ 563 by omega, show k ≠ 562 by omega, show k ≠ 561 by omega]
              have hsg_eq : ((if k % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℚ) = (-1 : ℚ) ^ k := by
                rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
                · simp [← two_mul, pow_mul]
                · simp [pow_succ, pow_mul]
              rw [hcl0, Nat.cast_zero, sub_zero]
              push_cast [hsg_eq]; ring
            rw [hfk_eq]
            unfold concApproxTerm
            have hden_pos : 0 < Nat.choose 601 37 * 564 ^ (2 * k) :=
              Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos (by omega) _)
            exact int_ediv_rat_bounds _ _ (10 ^ 20) hden_pos (by positivity)
        _ = (47 : ℚ) / ((10 ^ 20 : ℕ) : ℚ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have htail : |∑ k ∈ Finset.Icc 47 564, f k| ≤
        3 * tailFrac 37 481 46 order + 1 / ((10 ^ 30 : ℕ) : ℚ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm_abs : ∀ k ∈ Finset.Icc 47 564,
          |f k| ≤ 3 * uWeighted 37 481 order k +
            (fallCoeff order k : ℚ) *
              ((cLowTerm 561 39 k : ℚ) /
                ((Nat.choose (561 + 39 + 1) (39 - 2) : ℚ) * ((561 + 3 : ℕ) : ℚ) ^ (2 * k))) *
              (481 : ℚ) ^ (k - order) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have habs_c := abs_recCoeff_le 561 39 k (by omega) (by omega) (by norm_num)
        dsimp [f, denom]
        rw [hcoeff_h (564 - k) (by omega)]
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 481) _)]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habs_c (Nat.cast_nonneg (fallCoeff order k)))
          (pow_nonneg (by norm_num : (0 : ℚ) ≤ 481) (k - order))
        unfold uWeighted
        have h564q : ((561 + 3 : ℕ) : ℚ) = (564 : ℚ) := by norm_num
        rw [h564q] at hmul
        have hmul' : (fallCoeff order k : ℚ) *
            |rank2IndepHStarCoeff (threeClassMap 3 561 600) (564 - k) /
              ((Nat.choose 601 37 : ℚ) * (564 : ℚ) ^ (2 * k))| * (481 : ℚ) ^ (k - order) ≤
            (fallCoeff order k : ℚ) *
              (3 * uBound 37 k +
                (cLowTerm 561 39 k : ℚ) / ((Nat.choose 601 37 : ℚ) * (564 : ℚ) ^ (2 * k))) *
              (481 : ℚ) ^ (k - order) := hmul
        have h481 : ((481 : ℕ) : ℚ) = (481 : ℚ) := by norm_num
        rw [h481]
        linarith
      refine le_trans (Finset.sum_le_sum hterm_abs) ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := sum_uWeighted_tail_le 37 481 46 order 564 (by omega) (by omega) hord (by
        unfold tailRatio
        have hpos : (0 : ℚ) < (((46 + 2) * (37 + 46 + 2) * (46 + 2 - order) : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        rw [div_lt_one hpos]
        have hnat : 481 * (46 + 3) < (46 + 2) * (37 + 46 + 2) * (46 + 2 - order) := by
          rcases (show order = 0 ∨ order = 1 ∨ order = 2 by omega) with rfl | rfl | rfl <;> omega
        exact_mod_cast hnat)
      have h2 := sum_lowDeg_tail_le 561 39 481 46 order (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hord
      linarith
    have htail_ceil := three_mul_tailFrac_le_tailCeilInt 37 481 46 order (10 ^ 20)
      (by positivity) hord (by omega) (by omega) (by
        rcases (show order = 0 ∨ order = 1 ∨ order = 2 by omega) with rfl | rfl | rfl <;> omega)
    have hld_ceil : (1 : ℚ) / ((10 ^ 30 : ℕ) : ℚ) ≤ 1 / ((10 ^ 20 : ℕ) : ℚ) := by
      exact one_div_le_one_div_of_le (by positivity) (by norm_num)
    have htri : |(∑ k ∈ Finset.range 47, f k) + (∑ k ∈ Finset.Icc 47 564, f k) -
        ((∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) order k : ℤ) : ℚ) /
          ((10 ^ 20 : ℕ) : ℚ)| ≤
        |(∑ k ∈ Finset.range 47, f k) -
          ((∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) order k : ℤ) : ℚ) /
            ((10 ^ 20 : ℕ) : ℚ)| +
        |∑ k ∈ Finset.Icc 47 564, f k| := by
      have : (∑ k ∈ Finset.range 47, f k) + (∑ k ∈ Finset.Icc 47 564, f k) -
          ((∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) order k : ℤ) : ℚ) /
            ((10 ^ 20 : ℕ) : ℚ) =
          ((∑ k ∈ Finset.range 47, f k) -
            ((∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) order k : ℤ) : ℚ) /
              ((10 ^ 20 : ℕ) : ℚ)) +
          (∑ k ∈ Finset.Icc 47 564, f k) := by ring
      rw [this]; exact abs_add_le _ _
    have herr_eq : (concErrBound order : ℚ) / ((10 ^ 20 : ℕ) : ℚ) =
        (tailCeilInt 37 481 46 order (10 ^ 20) : ℚ) / ((10 ^ 20 : ℕ) : ℚ) +
        1 / ((10 ^ 20 : ℕ) : ℚ) + 47 / ((10 ^ 20 : ℕ) : ℚ) := by
      unfold concErrBound; push_cast; ring
    linarith
  have htrip : concTriple =
      (∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) 0 k,
       ∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) 1 k,
       ∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) 2 k) := by
    unfold concTriple
    rw [fastChoose_eq 601 37 (by omega), fastChoose_eq 603 37 (by omega)]
    have hloop := concPassLoop_eq (Nat.choose 601 37) 47 0 0 0 0 (by omega)
    simpa only [Nat.mul_zero, Nat.add_zero, pow_zero, zero_add] using hloop
  have hc := conc_int_cert_spec
  have hb0 := hbound 0 (by omega); simp only [ite_true] at hb0
  have hb1 := hbound 1 (by omega); simp only [show ¬(1 = 0) by omega, ite_false, ite_true] at hb1
  have hb2 := hbound 2 (by omega); simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ite_false] at hb2
  rw [show concTriple.1 = ∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) 0 k by rw [htrip],
      show concTriple.2.1 = ∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) 1 k by rw [htrip],
      show concTriple.2.2 = ∑ k ∈ Finset.range 47, concApproxTerm (Nat.choose 601 37) 2 k by rw [htrip]] at hc
  exact laguerre_viol_of_int_bounds _ _ _ _ _ _ _ _ _ (10 ^ 20) (by positivity)
    hb0 hb1 hb2 hc.1 hc.2.1 hc.2.2

end

end PreorderFilter

module

public import Mathlib.Tactic
public import Mathlib.Data.Fin.Tuple.Sort
public import PreorderFilter.MagicDisproof

/-!
# Preorder-Filter Polytopes — Module 4: `n = 4, 5` Shadow Certificates (`396` Sorted Tuples)

Proves `c_{n-1}(P_G) ≥ 0` for all `n ∈ {4, 5}` (`m = n`, `y = 1`, `1 ∈ P_G`):
1. Exact bitmask bijection for `d ≤ 4` (`mask_bijection_le4`) and bitwise-OR union (`orMaskAux_spec`).
2. Vertex-level reduction `vertex_contrib_eq_shadowContribInt`: every vertex `i : Fin n` with
   `2 ≤ k = |I_i|` reduces via `Tuple.sort` to a monotone Hall-valid shadow tuple of length `n - 1`
   in `Fin (2^(n - k))`.
3. Pure-kernel `decide` verification of all `396` sorted shadow tuples (`25` for `n = 4`, `371` for
   `n = 5`, `0` `native_decide`, `0` `maxHeartbeats`), yielding `cNm1_nonneg_n4` and `cNm1_nonneg_n5`.
-/

namespace PreorderFilter

@[expose] public section

open Finset Polynomial

def vec3 (a0 a1 a2 : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

def vec4 (a0 a1 a2 a3 : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

def popcount4 (x : ℕ) : ℕ :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

def finsetOfMask (d : ℕ) (m : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => m.testBit i.val

def maskOfFinset {d : ℕ} (S : Finset (Fin d)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private lemma mask_bijection_le3 : ∀ d ≤ 3,
    (∀ m : Fin (2 ^ d), maskOfFinset (finsetOfMask d m.val) = m.val) ∧
    (∀ S : Finset (Fin d), finsetOfMask d (maskOfFinset S) = S ∧ maskOfFinset S < 2 ^ d) ∧
    (∀ m : Fin (2 ^ d), popcount4 m.val = (finsetOfMask d m.val).card) ∧
    (∀ a b : Fin (2 ^ d), finsetOfMask d (a.val ||| b.val) = finsetOfMask d a.val ∪ finsetOfMask d b.val) ∧
    (∀ a b : Fin (2 ^ d), a.val &&& b.val = a.val ↔ finsetOfMask d a.val ⊆ finsetOfMask d b.val) ∧
    (∀ a b : Fin (2 ^ d), a.val &&& b.val ≠ 0 ↔ (finsetOfMask d a.val ∩ finsetOfMask d b.val).Nonempty) := by
  intro d hd; interval_cases d <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma mask_bijection_eq4 :
    (∀ m : Fin (2 ^ 4), maskOfFinset (finsetOfMask 4 m.val) = m.val) ∧
    (∀ S : Finset (Fin 4), finsetOfMask 4 (maskOfFinset S) = S ∧ maskOfFinset S < 2 ^ 4) ∧
    (∀ m : Fin (2 ^ 4), popcount4 m.val = (finsetOfMask 4 m.val).card) ∧
    (∀ a b : Fin (2 ^ 4), finsetOfMask 4 (a.val ||| b.val) = finsetOfMask 4 a.val ∪ finsetOfMask 4 b.val) ∧
    (∀ a b : Fin (2 ^ 4), a.val &&& b.val = a.val ↔ finsetOfMask 4 a.val ⊆ finsetOfMask 4 b.val) ∧
    (∀ a b : Fin (2 ^ 4), a.val &&& b.val ≠ 0 ↔ (finsetOfMask 4 a.val ∩ finsetOfMask 4 b.val).Nonempty) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma mask_bijection_le4 (d : ℕ) (hd : d ≤ 4) :
    (∀ m : Fin (2 ^ d), maskOfFinset (finsetOfMask d m.val) = m.val) ∧
    (∀ S : Finset (Fin d), finsetOfMask d (maskOfFinset S) = S ∧ maskOfFinset S < 2 ^ d) ∧
    (∀ m : Fin (2 ^ d), popcount4 m.val = (finsetOfMask d m.val).card) ∧
    (∀ a b : Fin (2 ^ d), finsetOfMask d (a.val ||| b.val) = finsetOfMask d a.val ∪ finsetOfMask d b.val) ∧
    (∀ a b : Fin (2 ^ d), a.val &&& b.val = a.val ↔ finsetOfMask d a.val ⊆ finsetOfMask d b.val) ∧
    (∀ a b : Fin (2 ^ d), a.val &&& b.val ≠ 0 ↔ (finsetOfMask d a.val ∩ finsetOfMask d b.val).Nonempty) := by
  by_cases h3 : d ≤ 3
  · exact mask_bijection_le3 d h3
  · have h4 : d = 4 := by omega
    subst h4; exact mask_bijection_eq4

def orMaskAux : {m : ℕ} → (Fin m → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, sh, vmask =>
      (if vmask.testBit 0 then sh 0 else 0) ||| orMaskAux (fun i => sh i.succ) (vmask >>> 1)

lemma orMaskAux_spec {m r : ℕ} (hr : r ≤ 4) (sh : Fin m → ℕ) (hsh : ∀ p, sh p < 2 ^ r)
    (vmask : ℕ) :
    orMaskAux sh vmask < 2 ^ r ∧
    finsetOfMask r (orMaskAux sh vmask) =
      (finsetOfMask m vmask).biUnion (fun p => finsetOfMask r (sh p)) := by
  induction m generalizing vmask with
  | zero =>
    refine ⟨Nat.two_pow_pos r, ?_⟩
    ext x; simp [orMaskAux, finsetOfMask]
  | succ m ih =>
    rcases ih (fun i => sh i.succ) (fun i => hsh i.succ) (vmask >>> 1) with ⟨hlt_t, heq_t⟩
    have hlt_h : (if vmask.testBit 0 then sh 0 else 0) < 2 ^ r := by
      split_ifs; exact hsh 0; exact Nat.two_pow_pos r
    refine ⟨Nat.or_lt_two_pow hlt_h hlt_t, ?_⟩
    have hor := (mask_bijection_le4 r hr).2.2.2.1
      ⟨if vmask.testBit 0 then sh 0 else 0, hlt_h⟩ ⟨orMaskAux (fun i => sh i.succ) (vmask >>> 1), hlt_t⟩
    dsimp only at hor
    rw [orMaskAux, hor, heq_t]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, finsetOfMask, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h0 | ⟨p, hp, hxp⟩)
      · split_ifs at h0 with hb
        · exact ⟨0, hb, h0⟩
        · simp at h0
      · refine ⟨p.succ, ?_, hxp⟩
        rw [Nat.testBit_shiftRight] at hp; simpa [Nat.add_comm] using hp
    · rintro ⟨p, hp, hxp⟩
      refine Fin.cases ?_ ?_ p hp hxp
      · intro h0 hxp0
        dsimp only [Fin.val_zero] at h0
        left; simp only [h0, ↓reduceIte]; exact hxp0
      · intro q hq hxpq; right
        refine ⟨q, ?_, hxpq⟩
        rw [Nat.testBit_shiftRight]; simpa [Nat.add_comm] using hq

def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

lemma allLt_eq_true (p : ℕ → Bool) (n : ℕ) :
    allLt p n = true ↔ ∀ i : Fin n, p i.val = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hn, hlt⟩ i
      by_cases hi : i.val = n
      · rw [hi]; exact hn
      · exact hlt ⟨i.val, by omega⟩
    · intro h
      exact ⟨h ⟨n, Nat.lt_succ_self n⟩, fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

def sumLtInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f n + sumLtInt f n

lemma sumLtInt_eq (f : ℕ → ℤ) (n : ℕ) : sumLtInt f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumLtInt]
  | succ n ih =>
    rw [sumLtInt, ih, Fin.sum_univ_castSucc, add_comm]
    rfl

def countHit : {m : ℕ} → (Fin m → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, sh, mask => (if sh 0 &&& mask != 0 then 1 else 0) + countHit (fun i => sh i.succ) mask

lemma countHit_eq {m : ℕ} (sh : Fin m → ℕ) (mask : ℕ) :
    countHit sh mask = (Finset.univ.filter fun p : Fin m => sh p &&& mask ≠ 0).card := by
  induction m with
  | zero => simp [countHit]
  | succ m ih =>
    rw [countHit, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp

def shadowHall {m : ℕ} (r : ℕ) (sh : Fin m → ℕ) : Bool :=
  allLt (fun mask => decide (popcount4 mask ≤ countHit sh mask)) (2 ^ r)

def shadowValidS {m : ℕ} (k a : ℕ) (sh : Fin m → ℕ) (smask : ℕ) : Bool :=
  allLt (fun v => !(v &&& smask == v) || decide (a + popcount4 v ≤ k + popcount4 (orMaskAux sh v))) (2 ^ m)

def shadowAltSum {m : ℕ} (k a : ℕ) (sh : Fin m → ℕ) : ℤ :=
  sumLtInt (fun s =>
    if shadowValidS k a sh s then
      if popcount4 s % 2 == 0 then 1 else -1
    else 0) (2 ^ m)

def shadowContribLoop {m : ℕ} (k : ℕ) (sh : Fin m → ℕ) : ℕ → ℤ
  | 0 => 0
  | a + 1 =>
      (if 2 ≤ a + 1 then ((k.factorial / ((a + 1) * a) : ℕ) : ℤ) * shadowAltSum k (a + 1) sh else 0) +
        shadowContribLoop k sh a

lemma shadowContribLoop_eq {m : ℕ} (k : ℕ) (sh : Fin m → ℕ) (b : ℕ) :
    shadowContribLoop k sh b =
      ∑ a ∈ Finset.Icc 2 b, ((k.factorial / (a * (a - 1)) : ℕ) : ℤ) * shadowAltSum k a sh := by
  induction b with
  | zero => simp [shadowContribLoop]
  | succ b ih =>
    rw [shadowContribLoop, ih]
    by_cases hb : 2 ≤ b + 1
    · simp only [hb, ↓reduceIte]
      have hIcc : Finset.Icc 2 (b + 1) = insert (b + 1) (Finset.Icc 2 b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    · simp only [hb, ↓reduceIte, zero_add]
      have h1 : Finset.Icc 2 (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : Finset.Icc 2 b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, h2]

def shadowContribInt {m : ℕ} (n k : ℕ) (sh : Fin m → ℕ) : ℤ :=
  (if n % 2 == 0 then (1 : ℤ) else -1) * shadowContribLoop k sh k

/-- Exact vertex-level reduction of `cNm1Formula G` to `shadowContribInt` on the sorted shadow tuple. -/
lemma vertex_contrib_eq_shadowContribInt {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (G : BipartiteGraph n n) (h1 : MinkowskiPolytopeContainsOne G) (i : Fin n)
    (hk2 : 2 ≤ (G.neighbors i).card) :
    let k := (G.neighbors i).card
    let r := n - k
    ∃ sh : Fin (n - 1) → ℕ,
      Monotone sh ∧ (∀ p, sh p < 2 ^ r) ∧ shadowHall r sh = true ∧
      (k.factorial : ℚ) * ((-1 : ℚ) ^ n *
        ∑ a ∈ Finset.Icc 2 k, ((a * (a - 1) : ℕ) : ℚ)⁻¹ *
          ∑ S ∈ ((Finset.univ.erase i).powerset.filter fun S =>
            IsDraconian G (fun j => if j = i then a else if j ∈ S then 1 else 0)),
            (-1 : ℚ) ^ S.card) = (shadowContribInt n k sh : ℚ) := by
  classical
  set k := (G.neighbors i).card
  set r := n - k
  have hkn : k ≤ n := by simpa [k] using Finset.card_le_univ (G.neighbors i)
  have hm_le4 : n - 1 ≤ 4 := by omega
  have hr_le3 : r ≤ 3 := by omega
  have hcardR : Fintype.card {x : Fin n // x ∉ G.neighbors i} = r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcardL : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eR : {x : Fin n // x ∉ G.neighbors i} ≃ Fin r := Fintype.equivOfCardEq (by simp [hcardR])
  let eL : {j : Fin n // j ≠ i} ≃ Fin (n - 1) := Fintype.equivOfCardEq (by simp [hcardL])
  let sh0 : Fin (n - 1) → ℕ := fun p =>
    maskOfFinset (Finset.univ.filter fun t : Fin r => (eR.symm t).val ∈ G.neighbors (eL.symm p).val)
  let π : Equiv.Perm (Fin (n - 1)) := Tuple.sort sh0
  let sh : Fin (n - 1) → ℕ := sh0 ∘ π
  let eL' : {j : Fin n // j ≠ i} ≃ Fin (n - 1) := eL.trans π.symm
  have hsh_lt : ∀ p : Fin (n - 1), sh p < 2 ^ r := fun p =>
    ((mask_bijection_le4 r (by omega)).2.1 _).2
  have hsh_fin : ∀ p : Fin (n - 1),
      finsetOfMask r (sh p) =
        Finset.univ.filter fun t : Fin r => (eR.symm t).val ∈ G.neighbors (eL'.symm p).val := fun p =>
    ((mask_bijection_le4 r (by omega)).2.1 _).1
  refine ⟨sh, Tuple.monotone_sort sh0, hsh_lt, ?_, ?_⟩
  · -- Prove `shadowHall r sh = true` from a matching `f : Fin n → Fin n` witnessing `1 ∈ P_G`.
    rcases (minkowskiPolytopeContainsOne_iff_exists_matching G).mp h1 with ⟨f, hfinj, hfmem⟩
    rw [shadowHall, allLt_eq_true]
    intro mask
    simp only [decide_eq_true_eq, countHit_eq]
    let g : Fin r → Fin (n - 1) := fun t =>
      eL' ⟨f (eR.symm t).val, fun hfi => by
        have hm := hfmem (eR.symm t).val
        rw [hfi] at hm
        exact (eR.symm t).property hm⟩
    have hginj : Function.Injective g := by
      intro t1 t2 h
      have h1' := congrArg Subtype.val (eL'.injective h)
      exact eR.symm.injective (Subtype.ext (hfinj h1'))
    have hsub : (finsetOfMask r mask.val).image g ⊆
        Finset.univ.filter (fun p : Fin (n - 1) => sh p &&& mask.val ≠ 0) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ((mask_bijection_le4 r (by omega)).2.2.2.2.2
        ⟨sh (g t), hsh_lt (g t)⟩ mask).mpr ⟨t, Finset.mem_inter.mpr ⟨?_, ht⟩⟩⟩
      rw [hsh_fin (g t), Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsym : (eL'.symm (g t)).val = f (eR.symm t).val := by
        dsimp only [g]; rw [Equiv.symm_apply_apply]
      rw [hsym]; exact hfmem (eR.symm t).val
    rw [(mask_bijection_le4 r (by omega)).2.2.1 mask]
    calc (finsetOfMask r mask.val).card
        = ((finsetOfMask r mask.val).image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ (Finset.univ.filter fun p : Fin (n - 1) => sh p &&& mask.val ≠ 0).card :=
          Finset.card_le_card hsub
  · -- Prove exact rational identity after multiplying by `k!`.
    have hsign : (-1 : ℚ) ^ n = (((if n % 2 == 0 then (1 : ℤ) else -1) : ℤ) : ℚ) := by
      rcases Nat.even_or_odd n with hev | hodd
      · rw [Nat.even_iff.mp hev]; simp [Even.neg_one_pow hev]
      · rw [Nat.odd_iff.mp hodd]; simp [Odd.neg_one_pow hodd]
    unfold shadowContribInt
    rw [shadowContribLoop_eq, Int.cast_mul, ← hsign, ← mul_assoc, mul_comm (k.factorial : ℚ),
      mul_assoc, Finset.mul_sum]
    congr 1
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    have ha_dvd : a * (a - 1) ∣ k.factorial := by
      have hd1 : a * (a - 1) ∣ a.factorial := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha.1
        rw [show 2 + b - 1 = b + 1 by omega, show 2 + b = b + 2 by omega,
          Nat.factorial_succ, Nat.factorial_succ]
        exact ⟨b.factorial, by ring⟩
      exact dvd_trans hd1 (Nat.factorial_dvd_factorial ha.2)
    have ha_ne : ((a * (a - 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < a * (a - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast Nat.ne_of_gt this
    have hfac_q : (k.factorial : ℚ) * ((a * (a - 1) : ℕ) : ℚ)⁻¹ =
        (((k.factorial / (a * (a - 1)) : ℕ) : ℤ) : ℚ) := by
      rw [Int.cast_natCast, mul_inv_eq_iff_eq_mul₀ ha_ne]
      exact_mod_cast (Nat.div_mul_cancel ha_dvd).symm
    rw [← mul_assoc, hfac_q, Int.cast_mul]
    congr 1
    unfold shadowAltSum
    rw [sumLtInt_eq, Int.cast_sum]
    let validMask : Finset (Fin (2 ^ (n - 1))) :=
      Finset.univ.filter fun s => shadowValidS k a sh s.val = true
    have hrhs : ∑ s : Fin (2 ^ (n - 1)),
        ((if shadowValidS k a sh s.val = true then if popcount4 s.val % 2 == 0 then (1 : ℤ) else -1 else 0 : ℤ) : ℚ) =
        ∑ s ∈ validMask, (-1 : ℚ) ^ (finsetOfMask (n - 1) s.val).card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hv : shadowValidS k a sh s.val = true
      · simp only [hv, ↓reduceIte]
        rw [← (mask_bijection_le4 (n - 1) hm_le4).2.2.1 s]
        rcases Nat.even_or_odd (popcount4 s.val) with hev | hodd
        · rw [Nat.even_iff.mp hev]; simp [Even.neg_one_pow hev]
        · have hm1 : popcount4 s.val % 2 = 1 := Nat.odd_iff.mp hodd
          rw [hm1]; simp [Odd.neg_one_pow hodd]
      · simp [hv]
    rw [hrhs]
    refine (Finset.sum_bij
      (fun (s : Fin (2 ^ (n - 1))) _ => (finsetOfMask (n - 1) s.val).image (fun p => (eL'.symm p).val))
      ?_ ?_ ?_ ?_).symm
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hv_ok : ∀ v : Fin (2 ^ (n - 1)), v.val &&& s.val = v.val →
          a + popcount4 v.val ≤ k + popcount4 (orMaskAux sh v.val) := by
        have h := (allLt_eq_true _ _).mp hs.2
        intro v hv
        have h1 := h v
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at h1
        exact h1.resolve_left (not_not.mpr hv)
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => ?_, fun U => ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨(eL'.symm p).property, Finset.mem_univ _⟩
      · dsimp only
        by_cases hiU : i ∈ U
        · let V : Finset (Fin (n - 1)) :=
            Finset.univ.filter fun p => (eL'.symm p).val ∈ U ∧ p ∈ finsetOfMask (n - 1) s.val
          have hVsub : V ⊆ finsetOfMask (n - 1) s.val := fun p hp => (Finset.mem_filter.mp hp).2.2
          have hVm_lt : maskOfFinset V < 2 ^ (n - 1) := ((mask_bijection_le4 (n - 1) hm_le4).2.1 V).2
          have hVm_eq : finsetOfMask (n - 1) (maskOfFinset V) = V :=
            ((mask_bijection_le4 (n - 1) hm_le4).2.1 V).1
          have hband : maskOfFinset V &&& s.val = maskOfFinset V :=
            ((mask_bijection_le4 (n - 1) hm_le4).2.2.2.2.1 ⟨maskOfFinset V, hVm_lt⟩ s).mpr (by rw [hVm_eq]; exact hVsub)
          have hineq := hv_ok ⟨maskOfFinset V, hVm_lt⟩ hband
          rw [(mask_bijection_le4 (n - 1) hm_le4).2.2.1 ⟨maskOfFinset V, hVm_lt⟩, hVm_eq] at hineq
          rcases orMaskAux_spec (by omega) sh hsh_lt (maskOfFinset V) with ⟨hor_lt, hor_eq⟩
          rw [(mask_bijection_le4 r (by omega)).2.2.1 ⟨orMaskAux sh (maskOfFinset V), hor_lt⟩,
            hor_eq, hVm_eq] at hineq
          have hsum_eq : (∑ j ∈ U, if j = i then a else
              if j ∈ (finsetOfMask (n - 1) s.val).image (fun p => (eL'.symm p).val) then 1 else 0) =
              a + V.card := by
            rw [← Finset.add_sum_erase _ _ hiU]
            simp only [↓reduceIte]
            congr 1
            have hbi : (U.erase i).filter
                (fun j => j ∈ (finsetOfMask (n - 1) s.val).image (fun p => (eL'.symm p).val)) =
                V.image (fun p => (eL'.symm p).val) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, V,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨_, hjU⟩, p, hp, rfl⟩; exact ⟨p, ⟨hjU, hp⟩, rfl⟩
              · rintro ⟨p, ⟨hjU, hp⟩, rfl⟩; exact ⟨⟨(eL'.symm p).property, hjU⟩, p, hp, rfl⟩
            calc ∑ j ∈ U.erase i, (if j = i then a else
                  if j ∈ (finsetOfMask (n - 1) s.val).image (fun p => (eL'.symm p).val) then 1 else 0)
                = ∑ j ∈ U.erase i, if j ∈ (finsetOfMask (n - 1) s.val).image (fun p => (eL'.symm p).val)
                    then 1 else 0 := Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
              _ = ((U.erase i).filter fun j => j ∈ (finsetOfMask (n - 1) s.val).image
                    (fun p => (eL'.symm p).val)).card := by rw [← Finset.card_filter]
              _ = (V.image fun p => (eL'.symm p).val).card := by rw [hbi]
              _ = V.card := Finset.card_image_of_injective V fun p1 p2 h => eL'.symm.injective (Subtype.ext h)
          have hbi_ge : k + (V.biUnion fun p => finsetOfMask r (sh p)).card ≤
              (U.biUnion G.neighbors).card := by
            let B := (V.biUnion fun p => finsetOfMask r (sh p)).image (fun t => (eR.symm t).val)
            have hdisj : Disjoint (G.neighbors i) B := Finset.disjoint_right.mpr fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact (eR.symm t).property
            have hsubU : G.neighbors i ∪ B ⊆ U.biUnion G.neighbors := Finset.union_subset
              (fun x hx => Finset.mem_biUnion.mpr ⟨i, hiU, hx⟩) fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
                rcases Finset.mem_biUnion.mp ht with ⟨p, hpV, htp⟩
                rw [hsh_fin p, Finset.mem_filter] at htp
                exact Finset.mem_biUnion.mpr ⟨(eL'.symm p).val, (Finset.mem_filter.mp hpV).2.1, htp.2⟩
            have hc := Finset.card_le_card hsubU
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ fun t1 t2 h => eR.symm.injective (Subtype.ext h)] at hc
            exact hc
          omega
        · have hle1 := square_containsOne_all_subset_draconian G h1
            ((finsetOfMask (n - 1) s.val).image (fun p => (eL'.symm p).val)) U
          refine le_trans (Finset.sum_le_sum fun j hj => ?_) hle1
          have hji : j ≠ i := fun h => hiU (h ▸ hj)
          simp [hji]
    · intro s1 _ s2 _ heq
      have hfin_eq : finsetOfMask (n - 1) s1.val = finsetOfMask (n - 1) s2.val := by
        ext p
        have hmem : (eL'.symm p).val ∈ (finsetOfMask (n - 1) s1.val).image (fun q => (eL'.symm q).val) ↔
            (eL'.symm p).val ∈ (finsetOfMask (n - 1) s2.val).image (fun q => (eL'.symm q).val) := by
          rw [heq]
        simp only [Finset.mem_image] at hmem
        constructor
        · intro h1; rcases hmem.mp ⟨p, h1, rfl⟩ with ⟨q, hq, hqp⟩
          have := eL'.symm.injective (Subtype.ext hqp); subst this; exact hq
        · intro h2; rcases hmem.mpr ⟨p, h2, rfl⟩ with ⟨q, hq, hqp⟩
          have := eL'.symm.injective (Subtype.ext hqp); subst this; exact hq
      have hval := (mask_bijection_le4 (n - 1) hm_le4).1 s1
      have hval2 := (mask_bijection_le4 (n - 1) hm_le4).1 s2
      ext; rw [← hval, hfin_eq, hval2]
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      let S' : Finset (Fin (n - 1)) := Finset.univ.filter fun p => (eL'.symm p).val ∈ S
      have hS_lt := ((mask_bijection_le4 (n - 1) hm_le4).2.1 S').2
      have hS_fin := ((mask_bijection_le4 (n - 1) hm_le4).2.1 S').1
      have hS_img : S'.image (fun p => (eL'.symm p).val) = S := by
        ext x; simp only [Finset.mem_image, S', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hx
          have hxi : x ≠ i := (Finset.mem_erase.mp (hS.1 hx)).1
          exact ⟨eL' ⟨x, hxi⟩, by simpa using hx, by simp⟩
      refine ⟨⟨maskOfFinset S', hS_lt⟩, ?_, by rw [hS_fin, hS_img]⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [shadowValidS, allLt_eq_true]
      intro v
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
      by_cases hv_sub : v.val &&& maskOfFinset S' = v.val
      · right
        have hVsub : finsetOfMask (n - 1) v.val ⊆ S' := by
          rw [← hS_fin]; exact ((mask_bijection_le4 (n - 1) hm_le4).2.2.2.2.1 v ⟨maskOfFinset S', hS_lt⟩).mp hv_sub
        let U : Finset (Fin n) := insert i ((finsetOfMask (n - 1) v.val).image fun p => (eL'.symm p).val)
        have hi_not : i ∉ (finsetOfMask (n - 1) v.val).image (fun p => (eL'.symm p).val) := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro p _; exact (eL'.symm p).property
        have hDr := hS.2 U
        have hsumU : (∑ j ∈ U, if j = i then a else if j ∈ S then 1 else 0) =
            a + (finsetOfMask (n - 1) v.val).card := by
          rw [Finset.sum_insert hi_not]; simp only [↓reduceIte]; congr 1
          rw [Finset.sum_image fun p1 _ p2 _ h => eL'.symm.injective (Subtype.ext h)]
          calc ∑ p ∈ finsetOfMask (n - 1) v.val, (if (eL'.symm p).val = i then a else if (eL'.symm p).val ∈ S then 1 else 0)
              = ∑ _p ∈ finsetOfMask (n - 1) v.val, (1 : ℕ) := Finset.sum_congr rfl fun p hp => by
                have hne : (eL'.symm p).val ≠ i := (eL'.symm p).property
                have hmS : (eL'.symm p).val ∈ S := (Finset.mem_filter.mp (hVsub hp)).2
                simp [hne, hmS]
            _ = (finsetOfMask (n - 1) v.val).card := by simp
        rcases orMaskAux_spec (by omega) sh hsh_lt v.val with ⟨hor_lt, hor_eq⟩
        have hbi_eq : U.biUnion G.neighbors =
            G.neighbors i ∪ ((finsetOfMask (n - 1) v.val).biUnion fun p => finsetOfMask r (sh p)).image
              (fun t => (eR.symm t).val) := by
          ext x; simp only [U, Finset.biUnion_insert, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · rintro (hxi | ⟨j, ⟨p, hp, rfl⟩, hxj⟩)
            · exact Or.inl hxi
            · by_cases hxi : x ∈ G.neighbors i
              · exact Or.inl hxi
              · right; refine ⟨eR ⟨x, hxi⟩, ⟨p, hp, ?_⟩, by simp⟩
                rw [hsh_fin p, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hxj⟩
          · rintro (hxi | ⟨t, ⟨p, hp, htp⟩, rfl⟩)
            · exact Or.inl hxi
            · right; rw [hsh_fin p, Finset.mem_filter] at htp
              exact ⟨(eL'.symm p).val, ⟨p, hp, rfl⟩, htp.2⟩
        have hdisj : Disjoint (G.neighbors i)
            (((finsetOfMask (n - 1) v.val).biUnion fun p => finsetOfMask r (sh p)).image
              (fun t => (eR.symm t).val)) := Finset.disjoint_right.mpr fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact (eR.symm t).property
        have hcard_bi : (U.biUnion G.neighbors).card =
            k + ((finsetOfMask (n - 1) v.val).biUnion fun p => finsetOfMask r (sh p)).card := by
          rw [hbi_eq, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ fun t1 t2 h => eR.symm.injective (Subtype.ext h)]
        rw [(mask_bijection_le4 (n - 1) hm_le4).2.2.1 v,
          (mask_bijection_le4 r (by omega)).2.2.1 ⟨orMaskAux sh v.val, hor_lt⟩, hor_eq]
        dsimp only at hDr; rw [hsumU, hcard_bi] at hDr; exact hDr
      · exact Or.inl hv_sub
    · intro s _
      rw [Finset.card_image_of_injective _ fun p1 p2 h => eL'.symm.injective (Subtype.ext h)]

/-! ### Pure-Kernel `decide` Certificates for All `396` Sorted Shadow Tuples (`n = 4`: `25`, `n = 5`: `371`) -/

private lemma shadow_n4_k2 : ∀ s0 s1 s2 : Fin 4, s0 ≤ s1 → s1 ≤ s2 →
    shadowHall 2 (vec3 s0.val s1.val s2.val) = true →
    0 ≤ shadowContribInt 4 2 (vec3 s0.val s1.val s2.val) := by decide

private lemma shadow_n4_k3 : ∀ s0 s1 s2 : Fin 2, s0 ≤ s1 → s1 ≤ s2 →
    shadowHall 1 (vec3 s0.val s1.val s2.val) = true →
    0 ≤ shadowContribInt 4 3 (vec3 s0.val s1.val s2.val) := by decide

private lemma shadow_n4_k4 : 0 ≤ shadowContribInt 4 4 (vec3 0 0 0) := by decide

private lemma shadow_n5_k2_0 : ∀ s1 s2 s3 : Fin 8, s1 ≤ s2 → s2 ≤ s3 →
    shadowHall 3 (vec4 0 s1.val s2.val s3.val) = true →
    0 ≤ shadowContribInt 5 2 (vec4 0 s1.val s2.val s3.val) := by decide

private lemma shadow_n5_k2_1 : ∀ s1 s2 s3 : Fin 8, 1 ≤ s1.val → s1 ≤ s2 → s2 ≤ s3 →
    shadowHall 3 (vec4 1 s1.val s2.val s3.val) = true →
    0 ≤ shadowContribInt 5 2 (vec4 1 s1.val s2.val s3.val) := by decide

private lemma shadow_n5_k2_23 : ∀ s0 s1 s2 s3 : Fin 8, 2 ≤ s0.val → s0.val ≤ 3 →
    s0 ≤ s1 → s1 ≤ s2 → s2 ≤ s3 →
    shadowHall 3 (vec4 s0.val s1.val s2.val s3.val) = true →
    0 ≤ shadowContribInt 5 2 (vec4 s0.val s1.val s2.val s3.val) := by decide

private lemma shadow_n5_k2_hi : ∀ s0 s1 s2 s3 : Fin 8, 4 ≤ s0.val →
    s0 ≤ s1 → s1 ≤ s2 → s2 ≤ s3 →
    shadowHall 3 (vec4 s0.val s1.val s2.val s3.val) = true →
    0 ≤ shadowContribInt 5 2 (vec4 s0.val s1.val s2.val s3.val) := by decide

private lemma shadow_n5_k3 : ∀ s0 s1 s2 s3 : Fin 4, s0 ≤ s1 → s1 ≤ s2 → s2 ≤ s3 →
    shadowHall 2 (vec4 s0.val s1.val s2.val s3.val) = true →
    0 ≤ shadowContribInt 5 3 (vec4 s0.val s1.val s2.val s3.val) := by decide

private lemma shadow_n5_k4 : ∀ s0 s1 s2 s3 : Fin 2, s0 ≤ s1 → s1 ≤ s2 → s2 ≤ s3 →
    shadowHall 1 (vec4 s0.val s1.val s2.val s3.val) = true →
    0 ≤ shadowContribInt 5 4 (vec4 s0.val s1.val s2.val s3.val) := by decide

private lemma shadow_n5_k5 : 0 ≤ shadowContribInt 5 5 (vec4 0 0 0 0) := by decide

theorem cNm1_nonneg_n4 (G : BipartiteGraph 4 4) (h1 : MinkowskiPolytopeContainsOne G) :
    0 ≤ (magicPoly 4 (pgEhrhartPoly G (fun _ => 1))).coeff 3 := by
  rw [show (3 : ℕ) = 4 - 1 by rfl, (magicPoly_unit_coeff_top_and_pred G (by omega) h1).2]
  unfold cNm1Formula
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hk2 : 2 ≤ (G.neighbors i).card
  · rcases vertex_contrib_eq_shadowContribInt (by omega) (by omega) G h1 i hk2 with
      ⟨sh, hmono, hlt, hhall, hmul⟩
    have hsh_eq : sh = vec3 (sh 0) (sh 1) (sh 2) := by ext p; fin_cases p <;> rfl
    have hkn : (G.neighbors i).card ≤ 4 := by simpa using Finset.card_le_univ (G.neighbors i)
    have hfac_pos : (0 : ℚ) < ((G.neighbors i).card.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos _
    have hnonneg_int : (0 : ℤ) ≤ shadowContribInt 4 (G.neighbors i).card sh := by
      rw [hsh_eq] at hlt hhall ⊢
      have hm01 : sh 0 ≤ sh 1 := hmono (by decide)
      have hm12 : sh 1 ≤ sh 2 := hmono (by decide)
      set k := (G.neighbors i).card
      have hlt' : ∀ p, vec3 (sh 0) (sh 1) (sh 2) p < 2 ^ (4 - k) := hlt
      interval_cases k
      · exact shadow_n4_k2 ⟨sh 0, hlt' 0⟩ ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ hm01 hm12 hhall
      · exact shadow_n4_k3 ⟨sh 0, hlt' 0⟩ ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ hm01 hm12 hhall
      · have h0 : sh 0 = 0 := by have := hlt' 0; simp only [vec3] at this; omega
        have h1' : sh 1 = 0 := by have := hlt' 1; simp only [vec3] at this; omega
        have h2 : sh 2 = 0 := by have := hlt' 2; simp only [vec3] at this; omega
        rw [h0, h1', h2]; exact shadow_n4_k4
    have hq : (0 : ℚ) ≤ (shadowContribInt 4 (G.neighbors i).card sh : ℚ) := by exact_mod_cast hnonneg_int
    rw [← hmul] at hq
    exact nonneg_of_mul_nonneg_right hq hfac_pos
  · have hemp : Finset.Icc 2 (G.neighbors i).card = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, mul_zero]

theorem cNm1_nonneg_n5 (G : BipartiteGraph 5 5) (h1 : MinkowskiPolytopeContainsOne G) :
    0 ≤ (magicPoly 5 (pgEhrhartPoly G (fun _ => 1))).coeff 4 := by
  rw [show (4 : ℕ) = 5 - 1 by rfl, (magicPoly_unit_coeff_top_and_pred G (by omega) h1).2]
  unfold cNm1Formula
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hk2 : 2 ≤ (G.neighbors i).card
  · rcases vertex_contrib_eq_shadowContribInt (by omega) (by omega) G h1 i hk2 with
      ⟨sh, hmono, hlt, hhall, hmul⟩
    have hsh_eq : sh = vec4 (sh 0) (sh 1) (sh 2) (sh 3) := by ext p; fin_cases p <;> rfl
    have hkn : (G.neighbors i).card ≤ 5 := by simpa using Finset.card_le_univ (G.neighbors i)
    have hfac_pos : (0 : ℚ) < ((G.neighbors i).card.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_pos _
    have hnonneg_int : (0 : ℤ) ≤ shadowContribInt 5 (G.neighbors i).card sh := by
      rw [hsh_eq] at hlt hhall ⊢
      have hm01 : sh 0 ≤ sh 1 := hmono (by decide)
      have hm12 : sh 1 ≤ sh 2 := hmono (by decide)
      have hm23 : sh 2 ≤ sh 3 := hmono (by decide)
      set k := (G.neighbors i).card
      have hlt' : ∀ p, vec4 (sh 0) (sh 1) (sh 2) (sh 3) p < 2 ^ (5 - k) := hlt
      interval_cases k
      · have hs0 : sh 0 < 8 := hlt' 0
        have hcase : sh 0 = 0 ∨ sh 0 = 1 ∨ (2 ≤ sh 0 ∧ sh 0 ≤ 3) ∨ 4 ≤ sh 0 := by omega
        rcases hcase with h0 | h1' | ⟨h2, h3⟩ | h4
        · rw [h0] at hhall ⊢
          exact shadow_n5_k2_0 ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ ⟨sh 3, hlt' 3⟩ hm12 hm23 hhall
        · rw [h1'] at hhall hm01 ⊢
          exact shadow_n5_k2_1 ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ ⟨sh 3, hlt' 3⟩ hm01 hm12 hm23 hhall
        · exact shadow_n5_k2_23 ⟨sh 0, hlt' 0⟩ ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ ⟨sh 3, hlt' 3⟩
            h2 h3 hm01 hm12 hm23 hhall
        · exact shadow_n5_k2_hi ⟨sh 0, hlt' 0⟩ ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ ⟨sh 3, hlt' 3⟩
            h4 hm01 hm12 hm23 hhall
      · exact shadow_n5_k3 ⟨sh 0, hlt' 0⟩ ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ ⟨sh 3, hlt' 3⟩
          hm01 hm12 hm23 hhall
      · exact shadow_n5_k4 ⟨sh 0, hlt' 0⟩ ⟨sh 1, hlt' 1⟩ ⟨sh 2, hlt' 2⟩ ⟨sh 3, hlt' 3⟩
          hm01 hm12 hm23 hhall
      · have h0 : sh 0 = 0 := by have := hlt' 0; simp only [vec4] at this; omega
        have h1' : sh 1 = 0 := by have := hlt' 1; simp only [vec4] at this; omega
        have h2 : sh 2 = 0 := by have := hlt' 2; simp only [vec4] at this; omega
        have h3 : sh 3 = 0 := by have := hlt' 3; simp only [vec4] at this; omega
        rw [h0, h1', h2, h3]; exact shadow_n5_k5
    have hq : (0 : ℚ) ≤ (shadowContribInt 5 (G.neighbors i).card sh : ℚ) := by exact_mod_cast hnonneg_int
    rw [← hmul] at hq
    exact nonneg_of_mul_nonneg_right hq hfac_pos
  · have hemp : Finset.Icc 2 (G.neighbors i).card = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, mul_zero]

end

end PreorderFilter

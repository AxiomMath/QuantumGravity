import QG.Canonical.BlackHoles.BindingRanges
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Five- and six-leg shape patches for Volume V, `sp:V:install`. The sets are in the
labelled, normalized configuration space. The physical fibre construction supplies the
disintegrated measures and Fock isometries. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators

namespace QG.Scalar.Binding

private def areaMinor {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  a 0 * b 1 - a 1 * b 0

private def det3 {R : Type*} [CommRing R] (m : Fin 3 → Fin 3 → R) : R :=
  m 0 0 * m 1 1 * m 2 2 - m 0 0 * m 1 2 * m 2 1 -
    m 0 1 * m 1 0 * m 2 2 + m 0 1 * m 1 2 * m 2 0 +
    m 0 2 * m 1 0 * m 2 1 - m 0 2 * m 1 1 * m 2 0

private def tetraDet {R : Type*} [CommRing R] (y : Fin 4 → Fin 3 → R) : R :=
  det3 fun i j => y i.succ j - y 0 j

/-- Signed affine volume in the standard coordinates, with no factor of six. -/
def vacancyOrientation (p : Shell 4) : ℝ := tetraDet fun i => (p i).ofLp

private theorem orientation_independent {p : Shell 4} (hp : vacancyOrientation p ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
  apply (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))).mp
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (p i.succ).ofLp j - (p 0).ofLp j
  have hm : M.det ≠ 0 := by
    rwa [Matrix.det_fin_three]
  have hM := Matrix.linearIndependent_rows_of_det_ne_zero hm
  convert hM using 1
  funext i j
  change (p (finSuccAboveEquiv (0 : Fin 4) i).val - p 0).ofLp j = M i j
  simp [M, finSuccAboveEquiv_apply]

private theorem triple_of_quad {n : ℕ} (hn : 3 < n) {p : Shell n}
    (hq : ∀ a : Fin 4 → Fin n, Function.Injective a → AffineIndependent ℝ (p ∘ a))
    (a : Fin 3 → Fin n) (ha : Function.Injective a) : AffineIndependent ℝ (p ∘ a) := by
  obtain ⟨d, hd⟩ : ∃ d, d ∉ range a := by
    by_contra! h
    have hsurj : Function.Surjective a := h
    have := Fintype.card_le_of_surjective a hsurj
    simp only [Fintype.card_fin] at this
    omega
  let b : Fin 4 → Fin n := Fin.snoc a d
  have hb : Function.Injective b := by
    intro i j
    refine Fin.lastCases (motive := fun i => b i = b j → i = j) ?_ (fun i => ?_) i
    · refine Fin.lastCases (motive := fun j => b (Fin.last 3) = b j → Fin.last 3 = j) ?_ (fun j => ?_) j
      · simp
      · intro he
        exact (hd ⟨j, by simpa only [b, Fin.snoc_last, Fin.snoc_castSucc] using he.symm⟩).elim
    · refine Fin.lastCases (motive := fun j => b i.castSucc = b j → i.castSucc = j) ?_ (fun j => ?_) j
      · intro he
        exact (hd ⟨i, by simpa only [b, Fin.snoc_last, Fin.snoc_castSucc] using he⟩).elim
      · intro he
        exact congrArg Fin.castSucc (ha (by simpa only [b, Fin.snoc_castSucc] using he))
  convert (hq b hb).comp_embedding (Fin.castSuccEmb (n := 3)) using 1
  funext i
  change p (a i) = p (b i.castSucc)
  have he : (Fin.snoc (α := fun _ : Fin 4 => Fin n) a d) i.castSucc = a i :=
    @Fin.snoc_castSucc 3 (fun _ : Fin 4 => Fin n) d a i
  exact congrArg p he.symm

private def fiveRaw : Fin 5 → Fin 3 → ℤ :=
  ![![1001, -1, 2], ![308, 954, 2], ![-806, 590, 2], ![-808, -591, 3], ![305, -952, -9]]

private def sixRaw : Fin 6 → Fin 3 → ℤ :=
  ![![997, -1, 3], ![500, 869, -1], ![-500, 868, -3], ![-997, -2, 2], ![-498, -863, -1], ![498, -871, 0]]

private def lengthSq (v : Fin 3 → ℤ) : ℤ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private def RawCertificate {n : ℕ} (v : Fin n → Fin 3 → ℤ) : Prop :=
  (∀ a, ∑ i, v i a = 0) ∧ (∀ i, 996 ^ 2 ≤ lengthSq (v i) ∧ lengthSq (v i) ≤ 1004 ^ 2) ∧
  (∀ i j, i ≠ j → lengthSq (v i) ≠ lengthSq (v j) ∧ areaMinor (v i) (v j) ≠ 0) ∧
  ∀ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l →
    tetraDet ![v i, v j, v k, v l] ≠ 0

private instance {n : ℕ} (v : Fin n → Fin 3 → ℤ) : Decidable (RawCertificate v) := by
  unfold RawCertificate
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fiveRaw_cert : RawCertificate fiveRaw := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem sixRaw_cert : RawCertificate sixRaw := by decide

private def rawShape {n : ℕ} (v : Fin n → Fin 3 → ℤ) : Shell n :=
  fun i => WithLp.toLp 2 fun k => (v i k : ℝ)

private def totalLength {n : ℕ} (y : Shell n) : ℝ := ∑ i, ‖y i‖

private def normalized {n : ℕ} (y : Shell n) : Shell n :=
  fun i => (totalLength y)⁻¹ • y i

private theorem rawShape_sum {n : ℕ} {v : Fin n → Fin 3 → ℤ} (h : RawCertificate v) :
    ∑ i, rawShape v i = 0 := by
  ext k
  change (∑ i, rawShape v i).ofLp k = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ i, (v i k : ℝ) = 0
  exact_mod_cast h.1 k

private theorem rawShape_norm_sq {n : ℕ} (v : Fin n → Fin 3 → ℤ) (i : Fin n) :
    ‖rawShape v i‖ ^ 2 = (lengthSq (v i) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (v i 0 : ℝ) ^ 2 + (v i 1 : ℝ) ^ 2 + (v i 2 : ℝ) ^ 2 = (lengthSq (v i) : ℝ)
  norm_cast

private theorem rawShape_norm_bound {n : ℕ} {v : Fin n → Fin 3 → ℤ} (h : RawCertificate v) (i : Fin n) :
    (996 : ℝ) ≤ ‖rawShape v i‖ ∧ ‖rawShape v i‖ ≤ 1004 := by
  have h₁ : (996 : ℝ) ^ 2 ≤ (lengthSq (v i) : ℝ) := by exact_mod_cast (h.2.1 i).1
  have h₂ : (lengthSq (v i) : ℝ) ≤ (1004 : ℝ) ^ 2 := by exact_mod_cast (h.2.1 i).2
  rw [← rawShape_norm_sq] at h₁ h₂
  exact ⟨le_of_sq_le_sq h₁ (norm_nonneg _), le_of_sq_le_sq h₂ (by norm_num)⟩

private theorem rawShape_orientation {n : ℕ} {v : Fin n → Fin 3 → ℤ} (h : RawCertificate v)
    (a : Fin 4 → Fin n) (ha : Function.Injective a) :
    vacancyOrientation (rawShape v ∘ a) ≠ 0 := by
  have hq := h.2.2.2 (a 0) (a 1) (a 2) (a 3)
    ⟨ha.ne (by decide), ha.ne (by decide), ha.ne (by decide),
      ha.ne (by decide), ha.ne (by decide), ha.ne (by decide)⟩
  unfold vacancyOrientation tetraDet det3 at *
  norm_num only [rawShape, Function.comp_apply, WithLp.ofLp_toLp] at *
  exact_mod_cast hq

private theorem areaMinor_smul (a b : ℝ) (u v : Space3) :
    areaMinor (a • u).ofLp (b • v).ofLp = a * b * areaMinor u.ofLp v.ofLp := by
  simp only [areaMinor, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem orientation_smul (a : ℝ) (p : Shell 4) :
    vacancyOrientation (fun i => a • p i) = a ^ 3 * vacancyOrientation p := by
  simp only [vacancyOrientation, tetraDet, det3, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem norm_normalized {n : ℕ} {y : Shell n} (hy : 0 < totalLength y) (i : Fin n) :
    ‖normalized y i‖ = ‖y i‖ / totalLength y := by
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy), div_eq_inv_mul, mul_comm]

private theorem normalized_sum {n : ℕ} {y : Shell n} (h : ∑ i, y i = 0) :
    ∑ i, normalized y i = 0 := by
  simp only [normalized, ← Finset.smul_sum, h, smul_zero]

private theorem normalized_total {n : ℕ} {y : Shell n} (h : 0 < totalLength y) :
    totalLength (normalized y) = 1 := by
  simp only [totalLength, norm_normalized h, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

/-- The strict local inequalities on a normalized shape. -/
def VacancyRegular {n : ℕ} (y : Shell n) : Prop :=
  (∀ i, ‖y i‖ ∈ Ioo (165 / 1000 : ℝ) (24 / 100)) ∧
  Pairwise (fun i j => ‖y i‖ ≠ ‖y j‖ ∧ ‖y j‖ • y i ≠ ‖y i‖ • y j) ∧
  (∀ a : Fin 3 → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)) ∧
  ∀ a : Fin 4 → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)

private theorem VacancyRegular.balanced {n : ℕ} {y : Shell n} (hr : VacancyRegular y)
    (hc : ∑ i, y i = 0) (ht : totalLength y = 1) : balanced y := by
  refine ⟨hc, ht, fun i => (hr.1 i).1, ?_, hr.2.2.1, hr.2.2.2⟩
  intro i j hij
  refine ⟨(hr.2.1 hij).1, ?_⟩
  intro he
  have hi : 0 < ‖y i‖ := (by norm_num : (0 : ℝ) < 165 / 1000).trans (hr.1 i).1
  have hj : 0 < ‖y j‖ := (by norm_num : (0 : ℝ) < 165 / 1000).trans (hr.1 j).1
  apply (hr.2.1 hij).2
  have he' := congrArg (fun z : Space3 => (‖y i‖ * ‖y j‖) • z) he
  simp only [smul_smul] at he'
  rw [show (‖y i‖ * ‖y j‖) * ‖y i‖⁻¹ = ‖y j‖ by field_simp,
    show (‖y i‖ * ‖y j‖) * ‖y j‖⁻¹ = ‖y i‖ by field_simp] at he'
  exact he'

private theorem rawShape_total_bound {n : ℕ} {v : Fin n → Fin 3 → ℤ} (h : RawCertificate v) :
    (n : ℝ) * 996 ≤ totalLength (rawShape v) ∧ totalLength (rawShape v) ≤ (n : ℝ) * 1004 := by
  constructor
  · simpa [totalLength] using Finset.sum_le_sum
      (fun i (_ : i ∈ Finset.univ) => (rawShape_norm_bound h i).1)
  · simpa [totalLength] using Finset.sum_le_sum
      (fun i (_ : i ∈ Finset.univ) => (rawShape_norm_bound h i).2)

private theorem rawShape_regular {n : ℕ} (hn : n = 5 ∨ n = 6) {v : Fin n → Fin 3 → ℤ}
    (h : RawCertificate v) : VacancyRegular (normalized (rawShape v)) := by
  obtain ⟨hl, hu⟩ := rawShape_total_bound h
  have hS : 0 < totalLength (rawShape v) := by
    rcases hn with hn | hn <;> norm_num [hn] at hl <;> linarith
  have hquad (a : Fin 4 → Fin n) (ha : Function.Injective a) :
      AffineIndependent ℝ (normalized (rawShape v) ∘ a) := by
    apply orientation_independent
    change vacancyOrientation (fun i => (totalLength (rawShape v))⁻¹ • rawShape v (a i)) ≠ 0
    rw [orientation_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hS.ne')) (rawShape_orientation h a ha)
  have hn' : 3 < n := by omega
  refine ⟨?_, ?_, triple_of_quad hn' hquad, hquad⟩
  · intro i
    rw [mem_Ioo, norm_normalized hS]
    constructor
    · apply (lt_div_iff₀ hS).2
      have hb := (rawShape_norm_bound h i).1
      rcases hn with hn | hn <;> norm_num [hn] at hu <;> linarith
    · apply (div_lt_iff₀ hS).2
      have hb := (rawShape_norm_bound h i).2
      rcases hn with hn | hn <;> norm_num [hn] at hl <;> linarith
  · intro i j hij
    obtain ⟨hnorm, harea⟩ := h.2.2.1 i j hij
    constructor
    · simp only [norm_normalized hS, ne_eq, div_left_inj' hS.ne']
      intro he
      have he' := congrArg (fun t : ℝ => t ^ 2) he
      rw [rawShape_norm_sq, rawShape_norm_sq] at he'
      exact hnorm (by exact_mod_cast he')
    · let y := normalized (rawShape v)
      have hnrm (k : Fin n) : ‖y k‖ ≠ 0 := by
        rw [norm_normalized hS]
        exact div_ne_zero (by linarith [(rawShape_norm_bound h k).1]) hS.ne'
      have hm : areaMinor (rawShape v i).ofLp (rawShape v j).ofLp ≠ 0 := by
        unfold areaMinor at *
        change ((v i 0 : ℝ) * v j 1 - (v i 1 : ℝ) * v j 0) ≠ 0
        exact_mod_cast harea
      have hmy : areaMinor (y i).ofLp (y j).ofLp ≠ 0 := by
        change areaMinor ((totalLength (rawShape v))⁻¹ • rawShape v i).ofLp
          ((totalLength (rawShape v))⁻¹ • rawShape v j).ofLp ≠ 0
        rw [areaMinor_smul]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero hS.ne') (inv_ne_zero hS.ne')) hm
      intro he
      have he' := congrArg (fun z : Space3 => areaMinor z.ofLp (‖y i‖ • y j).ofLp) he
      change areaMinor (‖y j‖ • y i).ofLp (‖y i‖ • y j).ofLp =
        areaMinor (‖y i‖ • y j).ofLp (‖y i‖ • y j).ofLp at he'
      rw [areaMinor_smul, areaMinor_smul] at he'
      have hzero : areaMinor (y j).ofLp (y j).ofLp = 0 := by unfold areaMinor; ring
      rw [hzero, mul_zero] at he'
      exact (mul_ne_zero (mul_ne_zero (hnrm j) (hnrm i)) hmy) he'

def vacancyFive : Shell 5 := normalized (rawShape fiveRaw)

def vacancySix : Shell 6 := normalized (rawShape sixRaw)

private theorem vacancyNearEqual_seed {n : ℕ} (hn : 0 < n)
    {v : Fin n → Fin 3 → ℤ} (hv : RawCertificate v) :
    ∀ i, (99 / 100 : ℝ) / n < ‖normalized (rawShape v) i‖ ∧
      ‖normalized (rawShape v) i‖ < (101 / 100 : ℝ) / n := by
  obtain ⟨hlo, hhi⟩ := rawShape_total_bound hv
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < totalLength (rawShape v) := (mul_pos hN (by norm_num)).trans_le hlo
  intro i
  obtain ⟨hloi, hhii⟩ := rawShape_norm_bound hv i
  rw [norm_normalized hL]
  constructor
  · apply (div_lt_div_iff₀ hN hL).2
    nlinarith only [hN, mul_le_mul_of_nonneg_left hloi hN.le, hhi]
  · apply (div_lt_div_iff₀ hL hN).2
    nlinarith only [hN, mul_le_mul_of_nonneg_right hhii hN.le, hlo]

/-- The normalized five-leg seed stays within one percent of equal lengths. -/
theorem vacancyFive_nearEqual (i : Fin 5) :
    (99 / 100 : ℝ) / 5 < ‖vacancyFive i‖ ∧ ‖vacancyFive i‖ < (101 / 100 : ℝ) / 5 :=
  vacancyNearEqual_seed (by decide) fiveRaw_cert i

/-- The normalized six-leg seed stays within one percent of equal lengths. -/
theorem vacancySix_nearEqual (i : Fin 6) :
    (99 / 100 : ℝ) / 6 < ‖vacancySix i‖ ∧ ‖vacancySix i‖ < (101 / 100 : ℝ) / 6 :=
  vacancyNearEqual_seed (by decide) sixRaw_cert i

theorem vacancyFive_regular : VacancyRegular vacancyFive :=
  rawShape_regular (Or.inl rfl) fiveRaw_cert

theorem vacancySix_regular : VacancyRegular vacancySix :=
  rawShape_regular (Or.inr rfl) sixRaw_cert

private theorem rawShape_balanced {n : ℕ} (hn : n = 5 ∨ n = 6) {v : Fin n → Fin 3 → ℤ}
    (h : RawCertificate v) : balanced (normalized (rawShape v)) := by
  apply (rawShape_regular hn h).balanced (normalized_sum (rawShape_sum h))
  apply normalized_total
  have hl := (rawShape_total_bound h).1
  rcases hn with hn | hn <;> norm_num [hn] at hl <;> linarith

theorem vacancyFive_balanced : balanced vacancyFive := rawShape_balanced (Or.inl rfl) fiveRaw_cert

theorem vacancySix_balanced : balanced vacancySix := rawShape_balanced (Or.inr rfl) sixRaw_cert

/-- Reflection preserves every strict shape margin and affine independence. -/
theorem vacancyRegular_neg {n : ℕ} {y : Shell n} (h : VacancyRegular y) :
    VacancyRegular (-y) := by
  have ha {m : ℕ} (a : Fin m → Fin n) (ha : AffineIndependent ℝ (y ∘ a)) :
      AffineIndependent ℝ ((-y) ∘ a) := by
    let u : ℝˣ := Units.mk0 (-1) (by norm_num)
    have he : (u • (y ∘ a)) = ((-y) ∘ a) := by
      funext i
      simp [u, Units.smul_def]
    exact he ▸ ha.smul ℝ
  refine ⟨fun i => ?_, ?_, fun a hi => ha a (h.2.2.1 a hi), fun a hi => ha a (h.2.2.2 a hi)⟩
  · simpa only [Pi.neg_apply, norm_neg] using h.1 i
  · intro i j hij
    simpa only [Pi.neg_apply, norm_neg, smul_neg, ne_eq, neg_inj] using h.2.1 hij

private theorem isOpen_forall_finite {I X : Type*} [Finite I] [TopologicalSpace X]
    {P : I → X → Prop} (h : ∀ i, IsOpen {x | P i x}) :
    IsOpen {x | ∀ i, P i x} := by
  convert isOpen_iInter_of_finite (s := fun i => {x | P i x}) h using 1
  ext x
  simp

private theorem isOpen_imp {X : Type*} [TopologicalSpace X] {P : Prop} {Q : X → Prop}
    (h : IsOpen {x | Q x}) : IsOpen {x | P → Q x} := by
  by_cases hp : P <;> simp [hp, h]

/-- All strict vacancy conditions persist in an ambient neighbourhood. -/
theorem vacancyRegular_isOpen (n : ℕ) : IsOpen {y : Shell n | VacancyRegular y} := by
  have hc (i : Fin n) : Continuous fun y : Shell n => ‖y i‖ := (continuous_apply i).norm
  have hn : IsOpen {y : Shell n | ∀ i, ‖y i‖ ∈ Ioo (165 / 1000 : ℝ) (24 / 100)} :=
    isOpen_forall_finite fun i => isOpen_Ioo.preimage (hc i)
  have hp : IsOpen {y : Shell n | Pairwise (fun i j => ‖y i‖ ≠ ‖y j‖ ∧ ‖y j‖ • y i ≠ ‖y i‖ • y j)} := by
    apply isOpen_forall_finite
    intro i
    apply isOpen_forall_finite
    intro j
    apply isOpen_imp
    exact (isClosed_eq (hc i) (hc j)).isOpen_compl.inter
      (isClosed_eq ((hc j).smul (continuous_apply i)) ((hc i).smul (continuous_apply j))).isOpen_compl
  have ha (m : ℕ) :
      IsOpen {y : Shell n | ∀ a : Fin m → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)} := by
    apply isOpen_forall_finite
    intro a
    apply isOpen_imp
    have hopen : IsOpen {p : Shell m | AffineIndependent ℝ p} :=
      isOpen_setOfPred_affineIndependent
    exact hopen.preimage (f := fun y : Shell n => y ∘ a) (continuous_pi fun i => continuous_apply (a i))
  exact hn.inter (hp.inter ((ha 3).inter (ha 4)))

/-- Total momentum zero and total radial length one define the normalized shape space. -/
def normalizedShapeSpace (n : ℕ) : Set (Shell n) :=
  {y | (∑ i, y i) = 0 ∧ totalLength y = 1}

private theorem totalLength_continuous {n : ℕ} : Continuous (totalLength (n := n)) := by
  unfold totalLength
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm

theorem normalizedShapeSpace_closed (n : ℕ) : IsClosed (normalizedShapeSpace n) := by
  exact (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
    (isClosed_eq totalLength_continuous continuous_const)

/-- A shape with the radius margins has all canonical geometry after restriction
to the normalized shape space. -/
theorem balanced_of_mem_normalized {n : ℕ} {y : Shell n}
    (hy : y ∈ normalizedShapeSpace n) (hr : VacancyRegular y) : balanced y :=
  hr.balanced hy.1 hy.2

/-- At zero total momentum every normalized admissible shape has a
representative at any positive input energy scale. -/
theorem vacancy_rest {n : ℕ} {y : Shell n} (hy : y ∈ normalizedShapeSpace n)
    (hreg : VacancyRegular y) (c : Constants) {r : ℝ} (hr : 0 < r) :
    let k : Shell n := fun i => r • y i
    shape k = y ∧ BH.Body.energy c k = c.length * r ∧ BH.Body.momentum c k = 0 ∧
      scalarLegs c k (fun _ => sc) := by
  intro k
  have hsum : ∑ i, k i = 0 := by
    change ∑ i, r • y i = 0
    rw [← Finset.smul_sum, hy.1, smul_zero]
  have hnorm : ∑ j, ‖k j‖ = r := by
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← Finset.mul_sum]
    change r * totalLength y = r
    rw [hy.2, mul_one]
  have he : BH.Body.energy c k = c.length * r := by
    simp only [BH.Body.energy, BH.frequency, ← Finset.mul_sum, hnorm]
  have hs : centred k = k := by funext i; simp [centred, hsum]
  refine ⟨?_, he, ?_, ?_⟩
  · unfold shape
    rw [hs, hnorm]
    funext i
    change r⁻¹ • r • y i = y i
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · simp [BH.Body.momentum, hsum]
  · intro i
    refine ⟨rfl, ?_⟩
    rw [he]
    have hl : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
    have hratio : BH.frequency c (k i) / (c.length * r) = ‖y i‖ := by
      simp only [BH.frequency, k, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      field_simp [hl.ne', hr.ne']
    rw [hratio]
    exact ⟨(by norm_num : (1 / 10 : ℝ) < 165 / 1000).trans (hreg.1 i).1, (hreg.1 i).2⟩

/-- The reflected mates also lie in the normalized shape space. -/
theorem patch_normalized {n : ℕ} {P : Patch n} {y : Shell n} (hy : y ∈ P.shapes) :
    y ∈ normalizedShapeSpace n := by
  rcases hy with hy | ⟨z, hz, rfl⟩
  · exact ⟨(P.geometry y hy).1, (P.geometry y hy).2.1⟩
  · obtain ⟨hs, hn, _⟩ := P.geometry z hz
    refine ⟨?_, ?_⟩
    · change ∑ i, -z i = 0
      rw [Finset.sum_neg_distrib, hs, neg_zero]
    · simpa only [totalLength, Pi.neg_apply, norm_neg] using hn

private theorem orientation_neg (p : Shell 4) : vacancyOrientation (-p) = -vacancyOrientation p := by
  simp only [vacancyOrientation, tetraDet, det3, Pi.neg_apply, WithLp.ofLp_neg, Pi.neg_apply]
  ring

private theorem orientation_comp_continuous {n : ℕ} (a : Fin 4 → Fin n) :
    Continuous (fun y : Shell n => vacancyOrientation (y ∘ a)) := by
  have hc (i : Fin n) (j : Fin 3) : Continuous (fun y : Shell n => (y i).ofLp j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp (continuous_apply i)
  simp only [vacancyOrientation, tetraDet, det3, Function.comp_apply]
  fun_prop (disch := exact hc _ _)

private theorem rawShape_normalized_orientation {n : ℕ} (hn : n = 5 ∨ n = 6)
    {v : Fin n → Fin 3 → ℤ} (h : RawCertificate v) (a : Fin 4 → Fin n) (ha : Function.Injective a) :
    vacancyOrientation (normalized (rawShape v) ∘ a) ≠ 0 := by
  have hl := (rawShape_total_bound h).1
  have ht : 0 < totalLength (rawShape v) := by
    rcases hn with hn | hn <;> norm_num [hn] at hl <;> linarith
  change vacancyOrientation (fun i => (totalLength (rawShape v))⁻¹ • rawShape v (a i)) ≠ 0
  rw [orientation_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht.ne')) (rawShape_orientation h a ha)

theorem vacancyFive_orientation (a : Fin 4 → Fin 5) (ha : Function.Injective a) :
    vacancyOrientation (vacancyFive ∘ a) ≠ 0 :=
  rawShape_normalized_orientation (Or.inl rfl) fiveRaw_cert a ha

theorem vacancySix_orientation (a : Fin 4 → Fin 6) (ha : Function.Injective a) :
    vacancyOrientation (vacancySix ∘ a) ≠ 0 :=
  rawShape_normalized_orientation (Or.inr rfl) sixRaw_cert a ha

private def tilt {n : ℕ} (y : Shell n) (i j : Fin n) (t : ℝ) : Shell n :=
  fun k => y k + (if k = i then t • y i else 0) - (if k = j then t • y i else 0)

private theorem tilt_sum {n : ℕ} (y : Shell n) (i j : Fin n) (t : ℝ) :
    ∑ k, tilt y i j t k = ∑ k, y k := by
  classical
  simp [tilt, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem tilt_zero {n : ℕ} (y : Shell n) (i j : Fin n) : tilt y i j 0 = y := by
  ext k a
  simp [tilt]

private theorem tilt_first_norm {n : ℕ} (y : Shell n) {i j : Fin n} (hij : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖tilt y i j t i‖ = (1 + t) * ‖y i‖ := by
  have he : tilt y i j t i = (1 + t) • y i := by simp [tilt, hij, add_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

private theorem tilt_total_pos {n : ℕ} {y : Shell n} {i j : Fin n} (hij : i ≠ j)
    (hy : 0 < ‖y i‖) {t : ℝ} (ht : 0 ≤ t) : 0 < totalLength (tilt y i j t) := by
  have hp : 0 < ‖tilt y i j t i‖ := by rw [tilt_first_norm y hij ht]; positivity
  exact hp.trans_le (Finset.single_le_sum (f := fun k => ‖tilt y i j t k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

private theorem tilt_total_le {n : ℕ} (y : Shell n) (i j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    totalLength (tilt y i j t) ≤ totalLength y + 2 * t * ‖y i‖ := by
  have he (k : Fin n) :
      ‖tilt y i j t k‖ ≤ ‖y k‖ + (if k = i then ‖t • y i‖ else 0) +
        (if k = j then ‖t • y i‖ else 0) := by
    unfold tilt
    calc
      _ ≤ ‖y k + (if k = i then t • y i else 0)‖ + ‖if k = j then t • y i else 0‖ :=
        norm_sub_le _ _
      _ ≤ _ := by
        simpa only [apply_ite norm, norm_zero] using
          add_le_add_left (norm_add_le (y k) (if k = i then t • y i else 0))
            ‖if k = j then t • y i else 0‖
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => he k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hs
  unfold totalLength
  linarith

private theorem normalized_continuousAt {n : ℕ} {y : Shell n} (h : totalLength y ≠ 0) :
    ContinuousAt (normalized (n := n)) y :=
  continuousAt_pi.mpr fun i =>
    (totalLength_continuous.continuousAt.inv₀ h).smul (continuous_apply i).continuousAt

private theorem tilt_continuous {n : ℕ} (y : Shell n) (i j : Fin n) :
    Continuous (tilt y i j) := by
  apply continuous_pi
  intro k
  have hc (l : Fin n) : Continuous (fun t : ℝ => if k = l then t • y i else 0) := by
    by_cases h : k = l
    · have hsmul : Continuous (fun t : ℝ => t • y i) := by fun_prop
      simpa only [ite_eq_left h] using hsmul
    · simp only [ite_eq_right h]
      exact continuous_const
  exact (continuous_const.add (hc i)).sub (hc j)

private theorem normalized_tilt_zero {n : ℕ} {y : Shell n} (i j : Fin n)
    (hy : totalLength y = 1) : normalized (tilt y i j 0) = y := by
  rw [tilt_zero]
  funext k
  change (totalLength y)⁻¹ • y k = y k
  rw [hy, inv_one, one_smul]

private theorem norm_first_increases {n : ℕ} {y : Shell n} {i j : Fin n} (hij : i ≠ j)
    (hy : totalLength y = 1) (hlo : 0 < ‖y i‖) (hhi : ‖y i‖ < 1 / 2) {t : ℝ}
    (ht : 0 < t) : ‖y i‖ < ‖normalized (tilt y i j t) i‖ := by
  have hp := tilt_total_pos hij hlo ht.le
  rw [norm_normalized hp, lt_div_iff₀ hp, tilt_first_norm y hij ht.le]
  have hu := tilt_total_le y i j ht.le
  rw [hy] at hu
  have h := mul_le_mul_of_nonneg_left hu hlo.le
  have hs := mul_pos (mul_pos ht hlo) (show 0 < 1 - 2 * ‖y i‖ by linarith)
  nlinarith

private def splitBorder (a b : ℝ) (k : ℕ) : ℝ := a + (b - a) / ((k : ℝ) + 1)

private theorem splitBorder_anti {a b : ℝ} (hab : a < b) : StrictAnti (splitBorder a b) := by
  intro i j hij
  unfold splitBorder
  exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.mpr hab) (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hij 1)) a

private theorem splitBorder_interval {a b : ℝ} (hab : a < b) (k : ℕ) :
    Ioo (splitBorder a b (k + 1)) (splitBorder a b k) ⊆ Icc a b := by
  intro t ht
  have hleft : a < splitBorder a b (k + 1) :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (by positivity))
  have hright : splitBorder a b k ≤ b := by
    have h0 : splitBorder a b 0 = b := by norm_num [splitBorder]
    exact ((splitBorder_anti hab).antitone (Nat.zero_le k)).trans h0.le
  exact ⟨hleft.le.trans ht.1.le, ht.2.le.trans hright⟩

private theorem splitIntervals_disjoint {a b : ℝ} (hab : a < b) {k l : ℕ} (h : k ≠ l) :
    Disjoint (Ioo (splitBorder a b (k + 1)) (splitBorder a b k))
      (Ioo (splitBorder a b (l + 1)) (splitBorder a b l)) := by
  apply Set.disjoint_left.mpr
  intro t hk hl
  rcases lt_or_gt_of_ne h with hkl | hlk
  · exact not_lt_of_ge ((splitBorder_anti hab).antitone hkl) (hk.1.trans hl.2)
  · exact not_lt_of_ge ((splitBorder_anti hab).antitone hlk) (hl.1.trans hk.2)

private theorem disjoint_neg_of_same_orientation {n : ℕ} {a : Fin 4 → Fin n} {s : ℝ}
    {S T : Set (Shell n)} (hS : ∀ y ∈ S, 0 < s * vacancyOrientation (y ∘ a))
    (hT : ∀ y ∈ T, 0 < s * vacancyOrientation (y ∘ a)) :
    Disjoint S ((fun y : Shell n => -y) '' T) := by
  apply Set.disjoint_left.mpr
  rintro _ hz ⟨q, hq, rfl⟩
  have h₁ := hS (-q) hz
  have h₂ := hT q hq
  change 0 < s * vacancyOrientation (-(q ∘ a)) at h₁
  rw [orientation_neg, mul_neg, neg_pos] at h₁
  exact not_lt_of_ge h₂.le h₁

/-- In every open neighbourhood of a regular normalized shape with a nonzero
orientation, there are countably many disjoint patches, including all reflected
mates. Each chosen side is nonempty and open in the normalized shape space. -/
theorem vacancyPatchesNear {n : ℕ} {y : Shell n} (hy : y ∈ normalizedShapeSpace n)
    (hr : VacancyRegular y) {a : Fin 4 → Fin n} (ha : Function.Injective a)
    (hori : vacancyOrientation (y ∘ a) ≠ 0) {U : Set (Shell n)} (hU : IsOpen U) (hyU : y ∈ U) :
    ∃ P : ℕ → Patch n, Pairwise (fun k l => Disjoint (P k).shapes (P l).shapes) ∧
      ∀ k, (P k).side.Nonempty ∧ (P k).side ⊆ U ∧
        ∃ V, IsOpen V ∧ (P k).side = normalizedShapeSpace n ∩ V := by
  let i := a 0
  let j := a 1
  have hij : i ≠ j := ha.ne (by decide)
  have hnorm : 0 < ‖y i‖ := (by norm_num : (0 : ℝ) < 165 / 1000).trans (hr.1 i).1
  have hsmall : ‖y i‖ < 1 / 2 := by linarith [(hr.1 i).2]
  let s := vacancyOrientation (y ∘ a)
  let V := U ∩ {z : Shell n | VacancyRegular z} ∩ {z : Shell n | 0 < s * vacancyOrientation (z ∘ a)}
  have hV : IsOpen V := (hU.inter (vacancyRegular_isOpen n)).inter
    (isOpen_lt continuous_const (continuous_const.mul (orientation_comp_continuous a)))
  have hyV : y ∈ V := ⟨⟨hyU, hr⟩, mul_self_pos.mpr hori⟩
  let path (t : ℝ) := normalized (tilt y i j t)
  have path_zero : path 0 = y := normalized_tilt_zero i j hy.2
  have hpc {t : ℝ} (ht : 0 ≤ t) : ContinuousAt path t :=
    (normalized_continuousAt (tilt_total_pos hij hnorm ht).ne').comp (tilt_continuous y i j).continuousAt
  have he : {t | path t ∈ V} ∈ nhds (0 : ℝ) :=
    (hpc le_rfl).eventually (hV.eventually_mem (by simpa only [path_zero] using hyV))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let τ := ε / 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : path t ∈ V := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [τ]; linarith)
  have hpN {t : ℝ} (ht : 0 ≤ t) : path t ∈ normalizedShapeSpace n := by
    refine ⟨normalized_sum ?_, normalized_total (tilt_total_pos hij hnorm ht)⟩
    rw [tilt_sum]
    exact hy.1
  let f (t : ℝ) := ‖path t i‖
  have hf : ContinuousOn f (Icc (0 : ℝ) τ) := fun t ht =>
    (((continuous_apply i).continuousAt.comp (hpc ht.1)).norm).continuousWithinAt
  have hgap : f 0 < f τ := by
    dsimp only [f]
    rw [path_zero]
    exact norm_first_increases hij hy.2 hnorm hsmall hτ
  let W (k : ℕ) :=
    V ∩ {z : Shell n | ‖z i‖ ∈ Ioo (splitBorder (f 0) (f τ) (k + 1)) (splitBorder (f 0) (f τ) k)}
  have hW (k : ℕ) : IsOpen (W k) := hV.inter (isOpen_Ioo.preimage (continuous_apply i).norm)
  let S (k : ℕ) := normalizedShapeSpace n ∩ W k
  have hs (k : ℕ) : ∀ z ∈ S k, 0 < s * vacancyOrientation (z ∘ a) := fun z hz => hz.2.1.2
  let P (k : ℕ) : Patch n :=
    ⟨S k, (normalizedShapeSpace_closed n).measurableSet.inter (hW k).measurableSet,
      disjoint_neg_of_same_orientation (hs k) (hs k),
      fun z hz => balanced_of_mem_normalized hz.1 hz.2.1.1.2⟩
  refine ⟨P, ?_, fun k => ⟨?_, fun z hz => hz.2.1.1.1, W k, hW k, rfl⟩⟩
  · intro k l hkl
    have hd : Disjoint (S k) (S l) := by
      apply Set.disjoint_left.mpr
      exact fun z hk hl => Set.disjoint_left.mp (splitIntervals_disjoint hgap hkl) hk.2.2 hl.2.2
    have hlr := disjoint_neg_of_same_orientation (hs k) (hs l)
    have hrl := disjoint_neg_of_same_orientation (hs l) (hs k)
    apply Set.disjoint_left.mpr
    rintro z (hk | ⟨w, hw, rfl⟩) hl
    · rcases hl with hl | hl
      · exact Set.disjoint_left.mp hd hk hl
      · exact Set.disjoint_left.mp hlr hk hl
    · rcases hl with hl | ⟨q, hq, hqw⟩
      · exact Set.disjoint_left.mp hrl hl ⟨w, hw, rfl⟩
      · have he : q = w := neg_injective hqw
        exact Set.disjoint_left.mp hd hw (he ▸ hq)
  · have hlt := splitBorder_anti hgap (Nat.lt_succ_self k)
    obtain ⟨r, hr⟩ : (Ioo (splitBorder (f 0) (f τ) (k + 1)) (splitBorder (f 0) (f τ) k)).Nonempty :=
      nonempty_Ioo.mpr hlt
    obtain ⟨t, ht, hft⟩ :=
      intermediate_value_Icc hτ.le hf (splitBorder_interval hgap k hr)
    refine ⟨path t, hpN ht.1, hpath ht, ?_⟩
    change f t ∈ Ioo (splitBorder (f 0) (f τ) (k + 1)) (splitBorder (f 0) (f τ) k)
    rwa [hft]

private theorem fivePatchesExist :
    ∃ P : ℕ → Patch 5, Pairwise (fun k l => Disjoint (P k).shapes (P l).shapes) ∧
      ∀ k, (P k).side.Nonempty ∧ (P k).side ⊆ {y | VacancyRegular y} ∧
        ∃ V, IsOpen V ∧ (P k).side = normalizedShapeSpace 5 ∩ V := by
  let a : Fin 4 → Fin 5 := Fin.castSucc
  exact vacancyPatchesNear ⟨vacancyFive_balanced.1, vacancyFive_balanced.2.1⟩ vacancyFive_regular
    (Fin.castSucc_injective 4) (vacancyFive_orientation a (Fin.castSucc_injective 4))
    (vacancyRegular_isOpen 5) vacancyFive_regular

private theorem sixPatchesExist :
    ∃ P : ℕ → Patch 6, Pairwise (fun k l => Disjoint (P k).shapes (P l).shapes) ∧
      ∀ k, (P k).side.Nonempty ∧ (P k).side ⊆ {y | VacancyRegular y} ∧
        ∃ V, IsOpen V ∧ (P k).side = normalizedShapeSpace 6 ∩ V := by
  let a : Fin 4 → Fin 6 := Fin.castLE (by decide)
  have ha : Function.Injective a := Fin.castLE_injective _
  exact vacancyPatchesNear ⟨vacancySix_balanced.1, vacancySix_balanced.2.1⟩ vacancySix_regular
    ha (vacancySix_orientation a ha) (vacancyRegular_isOpen 6) vacancySix_regular

/-- The geometry of the vacancy patches exists for any assigned strips. -/
def shapeVacancy {c : Constants} (x : Realized c) (I : Set ℝ) (k : ℕ) : Vacancy x I :=
  ⟨fivePatchesExist.choose k, sixPatchesExist.choose k⟩

theorem shapeVacancy_apart {c : Constants} (x : Realized c) (I J : Set ℝ) {k l : ℕ} (h : k ≠ l) :
    (shapeVacancy x I k).apart (shapeVacancy x J l) :=
  ⟨fivePatchesExist.choose_spec.1 h, sixPatchesExist.choose_spec.1 h⟩

private theorem patch_regular_of_side {n : ℕ} {P : Patch n}
    (h : P.side ⊆ {y | VacancyRegular y}) : ∀ y ∈ P.shapes, VacancyRegular y := by
  intro y hy
  rcases hy with hy | ⟨z, hz, rfl⟩
  · exact h hy
  · exact vacancyRegular_neg (h hz)

theorem shapeVacancy_regular {c : Constants} (x : Realized c) (I : Set ℝ) (k : ℕ) :
    (∀ y ∈ (shapeVacancy x I k).five.shapes, VacancyRegular y) ∧
      (∀ y ∈ (shapeVacancy x I k).six.shapes, VacancyRegular y) :=
  ⟨patch_regular_of_side (fivePatchesExist.choose_spec.2 k).2.1,
    patch_regular_of_side (sixPatchesExist.choose_spec.2 k).2.1⟩

theorem shapeVacancy_relative_open {c : Constants} (x : Realized c) (I : Set ℝ) (k : ℕ) :
    (∃ V, IsOpen V ∧ (shapeVacancy x I k).five.side = normalizedShapeSpace 5 ∩ V) ∧
      (∃ V, IsOpen V ∧ (shapeVacancy x I k).six.side = normalizedShapeSpace 6 ∩ V) :=
  ⟨(fivePatchesExist.choose_spec.2 k).2.2, (sixPatchesExist.choose_spec.2 k).2.2⟩

theorem shapeVacancy_nonempty {c : Constants} (x : Realized c) (I : Set ℝ) (k : ℕ) :
    (shapeVacancy x I k).five.side.Nonempty ∧ (shapeVacancy x I k).six.side.Nonempty :=
  ⟨(fivePatchesExist.choose_spec.2 k).1, (sixPatchesExist.choose_spec.2 k).1⟩

end QG.Scalar.Binding

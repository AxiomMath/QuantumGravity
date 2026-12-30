import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators ENNReal InnerProductSpace Classical

namespace QG.Scalar.Binding

/-- A shape whose centred lengths lie within one percent of equal lengths. -/
def vacancyNearEqual (n : ℕ) : Set (Shell n) :=
  {y | ∀ i, (99 / 100 : ℝ) / n < ‖y i‖ ∧ ‖y i‖ < (101 / 100 : ℝ) / n}

/-- The near-equal shape ensures the physical leg margins on the entire
canonical momentum cone. -/
theorem vacancyNearEqual_scalarLegs {n : ℕ} (hn : n = 5 ∨ n = 6) (c : Constants)
    (k : Shell n) (hy : shape k ∈ normalizedShapeSpace n) (he : shape k ∈ vacancyNearEqual n)
    (hcone : ‖(vacancyTotals c k).2‖ < (vacancyTotals c k).1 / 10) :
    scalarLegs c k (fun _ => sc) := by
  let y := shape k
  let N : ℝ := n
  let M : Space3 := N⁻¹ • ∑ j, k j
  let s := ∑ i, ‖centred k i‖
  let E := ∑ i, ‖k i‖
  have hN : 0 < N := by rcases hn with h | h <;> simp [N, h]
  have hNrange : 5 ≤ N ∧ N ≤ 6 := by rcases hn with h | h <;> norm_num [N, h]
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hEn : BH.Body.energy c k = c.length * E := by
    simp only [BH.Body.energy, BH.frequency, Finset.mul_sum, E]
  have hp : ‖∑ i, k i‖ < E / 10 := by
    change ‖c.length • ∑ i, k i‖ < BH.Body.energy c k / 10 at hcone
    rw [hEn, norm_smul, Real.norm_of_nonneg hL.le, mul_div_assoc] at hcone
    exact lt_of_mul_lt_mul_left hcone hL.le
  have hE : 0 < E := by linarith [norm_nonneg (∑ i, k i)]
  have hySum : ∑ i, y i = 0 := hy.1
  have hyNorm : ∑ i, ‖y i‖ = 1 := hy.2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => norm_nonneg (centred k i)
  have hs' : s ≠ 0 := by
    intro hz
    have hzero (i : Fin n) : y i = 0 := by
      change s⁻¹ • centred k i = 0
      rw [hz, inv_zero, zero_smul]
    simp [hzero] at hyNorm
  have hk (i : Fin n) : k i = s • y i + M := by
    have hcent : s • y i = centred k i := by
      change s • s⁻¹ • centred k i = centred k i
      rw [smul_smul, mul_inv_cancel₀ hs', one_smul]
    rw [hcent]
    exact (sub_add_cancel _ _).symm
  have hM : N * ‖M‖ < E / 10 := by
    rw [show ‖M‖ = N⁻¹ * ‖∑ i, k i‖ by
      simp only [M, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]]
    rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hlower : E ≤ s + N * ‖M‖ := by
    calc
      E ≤ ∑ i, (‖centred k i‖ + ‖M‖) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [centred, sub_add_cancel, M, N] using norm_add_le (centred k i) M
      _ = s + N * ‖M‖ := by simp [Finset.sum_add_distrib, s, N, nsmul_eq_mul]
  have hSq : 1 ≤ N * ∑ i, ‖y i‖ ^ 2 := by
    simpa [hyNorm, N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => ‖y i‖)
  have hUpper : s ≤ (101 / 100 : ℝ) * E := by
    have hpoint (i : Fin n) : N * ‖y i‖ ≤ (101 / 100 : ℝ) := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hN).1 (he i).2).le
    calc
      s ≤ s * (N * ∑ i, ‖y i‖ ^ 2) := by simpa using mul_le_mul_of_nonneg_left hSq hs
      _ = ∑ i, ⟪k i, N • y i⟫_ℝ := by
        simp_rw [hk, real_inner_smul_right, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
          hySum, inner_zero_right, add_zero]
        ring
      _ ≤ (101 / 100 : ℝ) * E := by
        change _ ≤ (101 / 100 : ℝ) * ∑ i, ‖k i‖
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        apply (real_inner_le_norm _ _).trans
        rw [norm_smul, Real.norm_of_nonneg hN.le, mul_comm (101 / 100 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hpoint i) (norm_nonneg _)
  intro i
  refine ⟨rfl, ?_⟩
  have hiUpper : ‖k i‖ ≤ s * ‖y i‖ + ‖M‖ := by
    rw [hk i]
    simpa only [norm_smul, Real.norm_of_nonneg hs] using norm_add_le (s • y i) M
  have hiLower : s * ‖y i‖ ≤ ‖k i‖ + ‖M‖ := by
    have hsub : k i - M = s • y i := by rw [hk i, add_sub_cancel_right]
    simpa only [hsub, norm_smul, Real.norm_of_nonneg hs] using norm_sub_le (k i) M
  have hiSmall : (99 / 100 : ℝ) < N * ‖y i‖ := by
    rw [mul_comm]
    exact (div_lt_iff₀ hN).1 (he i).1
  have hiBig : N * ‖y i‖ ≤ (101 / 100 : ℝ) := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hN).1 (he i).2).le
  have hi1 := mul_le_mul_of_nonneg_left hiLower hN.le
  have hi2 := mul_le_mul_of_nonneg_left hiUpper hN.le
  have hsmall := mul_le_mul_of_nonneg_left hiSmall.le hs
  have hbig := mul_le_mul_of_nonneg_left hiBig hs
  rw [mem_Ioo, BH.frequency, hEn, mul_div_mul_left _ _ hL.ne',
    lt_div_iff₀ hE, div_lt_iff₀ hE]
  constructor
  · by_contra! h
    have hlim : N * ‖k i‖ ≤ (6 / 10 : ℝ) * E :=
      (mul_le_mul_of_nonneg_left h hN.le).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hNrange.2) hE.le])
    have hleft : s * (99 / 100 : ℝ) ≤ N * ‖k i‖ + N * ‖M‖ := by
      calc
        _ ≤ s * (N * ‖y i‖) := hsmall
        _ = N * (s * ‖y i‖) := by ring
        _ ≤ N * (‖k i‖ + ‖M‖) := hi1
        _ = _ := mul_add _ _ _
    linarith only [hleft, hlim, hlower, hM, hE]
  · by_contra! h
    have hlim : (5 * (24 / 100 : ℝ)) * E ≤ N * ‖k i‖ := by
      exact (by nlinarith [mul_nonneg (sub_nonneg.mpr hNrange.1) hE.le] :
        (5 * (24 / 100 : ℝ)) * E ≤ N * (24 / 100 * E)).trans
        (mul_le_mul_of_nonneg_left h hN.le)
    nlinarith only [hi2, hbig, hUpper, hM, hlim, hE]

theorem vacancyNearEqual_isOpen (n : ℕ) : IsOpen (vacancyNearEqual n) := by
  rw [show vacancyNearEqual n = ⋂ i : Fin n,
      {y : Shell n | (99 / 100 : ℝ) / n < ‖y i‖ ∧ ‖y i‖ < (101 / 100 : ℝ) / n} by
    ext y
    simp only [vacancyNearEqual, mem_ofPred_eq, mem_iInter]]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i).norm).inter
      (isOpen_lt (continuous_apply i).norm continuous_const)

private theorem vacancyNearEqual_of_saturation {n : ℕ} {y : Shell n}
    (hy : y ∈ vacancySaturation (vacancyNearEqual n)) :
    y ∈ vacancyNearEqual n := by
  obtain ⟨R, π, h⟩ := hy
  intro i
  simpa only [vacancyAct_norm, Equiv.apply_symm_apply] using h (π.symm i)

private theorem vacancyNearEqual_neg {n : ℕ} {y : Shell n} (hy : y ∈ vacancyNearEqual n) :
    -y ∈ vacancyNearEqual n := by
  intro i
  simpa only [Pi.neg_apply, norm_neg] using hy i

/-- A canonical orbit family with near-equal centred lengths on every
side and reflected mate. -/
structure VacancyNearEqualFamily (n : ℕ) extends VacancyOrbitFamily n where
  nearEqual : ∀ j y, y ∈ (patch j).shapes → y ∈ vacancyNearEqual n

private theorem vacancyNearEqualFamily_exists {n : ℕ} (hn : 4 ≤ n) {y : Shell n}
    (hy : y ∈ normalizedShapeSpace n) (hr : VacancyRegular y)
    (ho : ∀ a : Fin 4 → Fin n, Function.Injective a → vacancyOrientation (y ∘ a) ≠ 0)
    (he : y ∈ vacancyNearEqual n) : Nonempty (VacancyNearEqualFamily n) := by
  obtain ⟨O, hO⟩ := vacancyOrbitFamilyNear hn hy hr ho (vacancyNearEqual_isOpen n) he
  refine ⟨⟨O, ?_⟩⟩
  intro j z hz
  rcases hz with hz | ⟨w, hw, rfl⟩
  · exact vacancyNearEqual_of_saturation (hO j hz)
  · exact vacancyNearEqual_neg (vacancyNearEqual_of_saturation (hO j hw))

def vacancyNearEqualFive : VacancyNearEqualFamily 5 :=
  Classical.choice (vacancyNearEqualFamily_exists (by decide)
    ⟨vacancyFive_balanced.1, vacancyFive_balanced.2.1⟩ vacancyFive_regular
    vacancyFive_orientation vacancyFive_nearEqual)

def vacancyNearEqualSix : VacancyNearEqualFamily 6 :=
  Classical.choice (vacancyNearEqualFamily_exists (by decide)
    ⟨vacancySix_balanced.1, vacancySix_balanced.2.1⟩ vacancySix_regular
    vacancySix_orientation vacancySix_nearEqual)

/-- Canonical vacancies with the moving physical leg margin selected once
on the full cone for both particle counts. -/
def vacancyNearEqualPatch {c : Constants} (x : Realized c) (I : Set ℝ) (j : ℕ) : Vacancy x I :=
  ⟨vacancyNearEqualFive.patch j, vacancyNearEqualSix.patch j⟩

theorem vacancyNearEqualPatch_apart {c : Constants} (x : Realized c) (I J : Set ℝ)
    {k l : ℕ} (h : k ≠ l) :
    (vacancyNearEqualPatch x I k).apart (vacancyNearEqualPatch x J l) :=
  ⟨vacancyNearEqualFive.apart h, vacancyNearEqualSix.apart h⟩

namespace VacancyNearEqualFamily

/-- The physical insertion in the near-equal family satisfies the
canonical wave read throughout the strip and cone. -/
theorem physicalInsert_wave {m : ℕ} [NeZero m] (O : VacancyNearEqualFamily (m + 1))
    (hm : m + 1 = 5 ∨ m + 1 = 6) {c : Constants} (x : Realized c) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    (O.patch j).wave x I (O.toVacancyOrbitFamily.physicalInsert x j hI f) := by
  apply O.toVacancyOrbitFamily.physicalInsert_wave x j hI _ f
  intro k hk hz
  exact vacancyNearEqual_scalarLegs hm c k (patch_normalized hk) (O.nearEqual j _ hk) hz.2

end VacancyNearEqualFamily

theorem vacancyNearEqualFive_reads {c : Constants} (x : Realized c) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    (vacancyNearEqualPatch x I j).reads (vacancyNearEqualFive.toVacancyOrbitFamily.physicalInsert x j hI f) := by
  let O := vacancyNearEqualFive.toVacancyOrbitFamily
  refine ⟨fun n hn _ => O.physicalInsert_other x j hI f n hn,
    vacancyNearEqualFive.physicalInsert_wave (Or.inl rfl) x j hI f, ?_⟩
  have hzero := O.physicalInsert_other x j hI f 6 (by decide)
  filter_upwards [hzero] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

theorem vacancyNearEqualSix_reads {c : Constants} (x : Realized c) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    (vacancyNearEqualPatch x I j).reads (vacancyNearEqualSix.toVacancyOrbitFamily.physicalInsert x j hI f) := by
  let O := vacancyNearEqualSix.toVacancyOrbitFamily
  refine ⟨fun n _ hn => O.physicalInsert_other x j hI f n hn,
    ?_, vacancyNearEqualSix.physicalInsert_wave (Or.inr rfl) x j hI f⟩
  have hzero := O.physicalInsert_other x j hI f 5 (by decide)
  filter_upwards [hzero] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

end QG.Scalar.Binding

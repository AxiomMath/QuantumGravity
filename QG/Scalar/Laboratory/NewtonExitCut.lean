import QG.Spectral.Powers
import QG.Spectral.Continuous

/-! Truncating the incident vector at the exit of a Newton wait. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Spectral
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false

/-- The shifted first-energy graph controls the norm discarded at the cutoff
and the retained vector has explicit bounds at all nonnegative orders. -/
theorem newton_exit_cut {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L * δ) {v : H.E}
    (hv : ‖v‖ ≤ 2) (hg : E.graphBound 1 v (L * δ^2)) :
    let u := E.P (Set.Iic (L * δ)) v
    ‖v - u‖ ≤ δ ∧ ∀ p : ℝ, 0 ≤ p → E.graphBound p u (2 * (2 * (L * δ))^p) := by
  intro u
  let d := L * δ
  have hd : 0 < d := zero_lt_one.trans_le hL
  have hi := indBB (measurableSet_Iic (a := d))
  have ho := indBB (measurableSet_Ioi (a := d))
  constructor
  · have hsum : ind (Iic d) + ind (Ioi d) = (1 : ℝ → ℂ) := by
      ext a
      by_cases ha : a ≤ d
      · simp [ind, ha, not_lt_of_ge ha]
      · simp [ind, ha, lt_of_not_ge ha]
    have hadd : v = u + E.P (Ioi d) v := by
      simpa only [hsum, boundedOne, boundedInd E measurableSet_Iic,
        boundedInd E measurableSet_Ioi, u, d] using boundedAdd E hi ho v
    have hComp : v - u = E.P (Ioi d) v :=
      sub_eq_iff_eq_add.mpr (hadd.trans (add_comm _ _))
    obtain ⟨w, hw, hwNorm⟩ := hg
    have hShift : 0 < 1 + d := by positivity
    have hdom : ∀ᵐ a ∂E.law v, ‖ind (Ioi d) a‖ ≤ (1 + d)⁻¹ * ‖powerSymbol 1 a‖ := by
      apply ae_of_all
      intro a
      by_cases ha : a ∈ Ioi d
      · have hda : d < a := ha
        have hle : 1 + d ≤ 1 + a := by linarith
        rw [ind, indicator_of_mem ha, Pi.one_apply, norm_one, powerSymbol, Real.rpow_one,
          Complex.norm_real, Real.norm_of_nonneg (hShift.le.trans hle), ← div_eq_inv_mul,
          le_div_iff₀ hShift, one_mul]
        exact hle
      · rw [ind, indicator_of_notMem ha, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hShift.le) (norm_nonneg _)
    obtain ⟨y, hy, hyNorm⟩ :=
      graphOfDomination ho.1 (powerMeas 1) hw (inv_nonneg.mpr hShift.le) hdom
    rw [graphUnique hy (graphBounded E ho v), boundedInd E measurableSet_Ioi] at hyNorm
    rw [hComp]
    calc
      _ ≤ (1 + d)⁻¹ * ‖w‖ := hyNorm
      _ ≤ (1 + d)⁻¹ * (L * δ^2) := mul_le_mul_of_nonneg_left hwNorm (inv_nonneg.mpr hShift.le)
      _ ≤ δ := by
        rw [← div_eq_inv_mul, div_le_iff₀ hShift]
        calc
          L * δ^2 = δ * d := by dsimp only [d]; ring
          _ ≤ δ * (1 + d) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
  · intro p hp
    have hCut : ∀ᵐ a ∂E.law u, a ∈ Iic d := by
      change ∀ᵐ a ∂E.law (E.P (Iic d) v), a ∈ Iic d
      rw [projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic
    have hPow : 0 ≤ (2 * d)^p := Real.rpow_nonneg (mul_nonneg zero_le_two hd.le) p
    have hdom : ∀ᵐ a ∂E.law u, ‖powerSymbol p a‖ ≤ (2 * d)^p * ‖(1 : ℝ → ℂ) a‖ := by
      filter_upwards [positiveAE hE u, hCut] with a ha had
      have hBase : 0 ≤ 1 + a := by positivity
      simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase p),
        Pi.one_apply, norm_one, mul_one]
      exact Real.rpow_le_rpow hBase (by linarith [show a ≤ d from had, show 1 ≤ d from hL]) hp
    obtain ⟨y, hy, hyNorm⟩ := graphOfDomination (powerMeas p) bbOne.1 (graphOne E u) hPow hdom
    have hContract : ‖E.P (Iic d)‖ ≤ 1 := by
      rw [← boundedInd E measurableSet_Iic]
      apply boundedNorm E hi zero_le_one
      intro a
      by_cases ha : a ∈ Iic d <;> simp [ind, ha]
    have huNorm : ‖u‖ ≤ 2 :=
      ((E.P (Iic d)).le_of_opNorm_le hContract v).trans (by simpa only [one_mul] using hv)
    refine ⟨y, hy, hyNorm.trans ?_⟩
    simpa only [mul_comm ((2 * d)^p) 2] using mul_le_mul_of_nonneg_left huNorm hPow

end QG.Scalar.Laboratory

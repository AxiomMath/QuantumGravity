import QG.Scalar.Scattering.DatedPackets.FastTensorGap
import QG.Scalar.Scattering.DatedPackets.FastShearAnnular

/-! The joined all-tensor row. The real shear gives the half-sum
of the two reflected coefficients. The lowering gap row uses the
adjoint of the screened raising coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields

def fastTensorShear (c : Constants) (a b d : Axis × Axis) (z : Space3 × Space3) : ℂ :=
  (fastShearScreen c a b d z + conj (fastShearScreen c a b d (-z))) / 2

def fastTensorKernel (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b d : Axis × Axis) (α β : ℂ) (L : ℝ) (z : Space3 × Space3) : ℂ :=
  α * (rareShearFilter cut L z : ℂ) * fastTensorShear c a b d z +
    β * (rareGapFilter cut D L z : ℂ) * conj (fastTensorGap c a b d z)

theorem fastTensorKernel_measurable (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b d : Axis × Axis) (α β : ℂ) (L : ℝ) :
    Measurable (fastTensorKernel c cut D a b d α β L) := by
  have hm := fastShearScreen_measurable c a b d
  have hs : Measurable (fastTensorShear c a b d) :=
    (hm.add (Complex.continuous_conj.measurable.comp (hm.comp measurable_neg))).div_const 2
  exact ((measurable_const.mul (rareShearFilter_measurable cut L).complex_ofReal).mul hs).add
    ((measurable_const.mul (rareGapFilter_measurable cut D L).complex_ofReal).mul
      (Complex.continuous_conj.measurable.comp (fastTensorGap_measurable c a b d)))

theorem fastTensorKernel_limit (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b d : Axis × Axis) (α β : ℂ) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    ∀ᵐ z ∂volume, Tendsto (fun n => fastTensorKernel c cut D a b d α β (L n) z) atTop
      (𝓝 (α * fastTensorShear c a b d z + β * conj (fastTensorGap c a b d z))) := by
  filter_upwards [rareShearFilter_tendsto_ae cut L hL,
    rareGapFilter_tendsto_ae cut D L hL] with z hs hg
  have h₁ := (hs.ofReal.const_mul α).mul_const (fastTensorShear c a b d z)
  have h₂ := (hg.ofReal.const_mul β).mul_const (conj (fastTensorGap c a b d z))
  simpa only [fastTensorKernel, Complex.ofReal_one, mul_one] using h₁.add h₂

/-- The estimate is uniform over both moving filters, also at zero gap. -/
theorem fastTensorKernel_price (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ (a b d : Axis × Axis) (α β : ℂ) (L : ℝ) (z : Space3 × Space3),
      ‖z.1‖ ∈ Set.Icc δ R → ‖z.2‖ ∈ Set.Icc δ R → z.1 + z.2 ≠ 0 →
      ‖fastTensorKernel c cut D a b d α β L z‖ ≤
        (‖α‖ + ‖β‖) * C / Real.sqrt ‖z.1 + z.2‖ := by
  obtain ⟨A,hA,hs⟩ := fastShear_annular c hδ hR
  obtain ⟨B,_,hg⟩ := fastTensorGap_annular c hδ hR
  let C := max A B
  refine ⟨C,hA.trans (le_max_left _ _),fun a b d α β L z h₁ h₂ h₃ => ?_⟩
  let q := Real.sqrt ‖z.1+z.2‖
  have hm : ‖fastShearScreen c a b d (-z)‖ ≤ A / q := by
    have eq : (-z).1 + (-z).2 = -(z.1+z.2) := by simp [add_comm]
    simpa only [eq, norm_neg] using (hs (-z) (by simpa) (by simpa)
      (by rw [eq, neg_ne_zero]; exact h₃)).2 a b d
  have hS : ‖fastTensorShear c a b d z‖ ≤ C / q := by
    rw [fastTensorShear, norm_div, Complex.norm_ofNat]
    refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj, mul_two]
    have he : A / q ≤ C / q := div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    exact add_le_add (((hs z h₁ h₂ h₃).2 a b d).trans he) (hm.trans he)
  have hG : ‖conj (fastTensorGap c a b d z)‖ ≤ C / q := by
    rw [Complex.norm_conj]
    exact (hg a b d z h₁ h₂ h₃).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have he (γ v : ℂ) (r : ℝ) (hr : ‖r‖ ≤ 1) (hv : ‖v‖ ≤ C / q) :
      ‖γ * (r : ℂ) * v‖ ≤ ‖γ‖ * C / q := by
    rw [norm_mul, norm_mul, Complex.norm_real, mul_div_assoc]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hr) hv (norm_nonneg _) (norm_nonneg _)
  rw [fastTensorKernel, add_mul, add_div]
  exact (norm_add_le _ _).trans (add_le_add
    (he _ _ _ (rareShearFilter_contract cut L z) hS)
    (he _ _ _ (rareGapFilter_contract cut D L z) hG))

end QG.Scalar.Scattering

import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauTransfer
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A real even Schwartz weight with the literal unit Fourier plateau. -/

noncomputable section

open Set Metric MeasureTheory Function
open scoped Classical ContDiff FourierTransform SchwartzMap InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open Recognition

private def wickVertexPlateauBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * Real.pi)
  rOut := 2 / (2 * Real.pi)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)

private def wickVertexPlateauFourierBump : 𝓢(ℝ, ℂ) :=
  (wickVertexPlateauBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp wickVertexPlateauBump.contDiff)

private theorem wickVertexPlateauFourierBump_apply (x : ℝ) :
    wickVertexPlateauFourierBump x = (wickVertexPlateauBump x : ℂ) := rfl

private theorem wickVertexPlateauFourierBump_even :
    (fun x : ℝ => wickVertexPlateauFourierBump (-x)) = wickVertexPlateauFourierBump := by
  funext x
  simp only [wickVertexPlateauFourierBump_apply, ContDiffBump.neg]

/-- One fixed averaging window. Its inverse Fourier transform in the spectral-wave
convention equals one through frequency one and vanishes outside frequency two. -/
def wickVertexPlateauWindow : 𝓢(ℝ, ℂ) := 𝓕 wickVertexPlateauFourierBump

private theorem wickVertexPlateauWindow_integral (s : ℝ) :
    (∫ t, wickVertexPlateauWindow t * wave t s) =
      wickVertexPlateauFourierBump (s / (2 * Real.pi)) := by
  calc
    _ = 𝓕⁻ (wickVertexPlateauWindow : ℝ → ℂ) (s / (2 * Real.pi)) := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      apply ae_of_all
      intro t
      have h : 2 * Real.pi * ⟪t, s / (2 * Real.pi)⟫_ℝ = t * s := by
        rw [Real.inner_apply]
        field_simp [Real.pi_ne_zero]
      dsimp only
      rw [h, wave, smul_eq_mul, mul_comm Complex.I, mul_comm (wickVertexPlateauWindow t)]
    _ = _ := by rw [← SchwartzMap.fourierInv_coe, wickVertexPlateauWindow,
      FourierTransform.fourierInv_fourier_eq]

theorem wickVertexPlateauWindow_integrable : Integrable wickVertexPlateauWindow :=
  wickVertexPlateauWindow.integrable

theorem wickVertexPlateauWindow_even (t : ℝ) : wickVertexPlateauWindow (-t) = wickVertexPlateauWindow t := by
  simp only [wickVertexPlateauWindow, SchwartzMap.fourier_coe]
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg,
    wickVertexPlateauFourierBump_even]

theorem wickVertexPlateauWindow_real (t : ℝ) : conj (wickVertexPlateauWindow t) = wickVertexPlateauWindow t := by
  let F : ℝ → ℂ := wickVertexPlateauFourierBump
  change conj (wickVertexPlateauWindow t) = _
  have hF : conj (𝓕 F t) = 𝓕⁻ F t := by
    rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      F, wickVertexPlateauFourierBump_apply]
    congr 2
    push_cast
    ring
  change conj (𝓕 F t) = 𝓕 F t
  rw [hF, Real.fourierInv_eq_fourier_comp_neg, show (fun x => F (-x)) = F from
    wickVertexPlateauFourierBump_even]

theorem wickVertexPlateauWindow_one (s : ℝ) (hs : |s| ≤ 1) :
    (∫ t, wickVertexPlateauWindow t * wave t s) = 1 := by
  rw [wickVertexPlateauWindow_integral, wickVertexPlateauFourierBump_apply,
    wickVertexPlateauBump.one_of_mem_closedBall, Complex.ofReal_one]
  have hπ : 0 < 2 * Real.pi := by positivity
  change dist (s / (2 * Real.pi)) 0 ≤ 1 / (2 * Real.pi)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hπ]
  exact div_le_div_of_nonneg_right hs hπ.le

theorem wickVertexPlateauWindow_zero (s : ℝ) (hs : 2 ≤ |s|) :
    (∫ t, wickVertexPlateauWindow t * wave t s) = 0 := by
  rw [wickVertexPlateauWindow_integral, wickVertexPlateauFourierBump_apply]
  have h : s / (2 * Real.pi) ∉ support (wickVertexPlateauBump : ℝ → ℝ) := by
    rw [wickVertexPlateauBump.support_eq, mem_ball]
    change ¬ dist (s / (2 * Real.pi)) 0 < 2 / (2 * Real.pi)
    have hπ : 0 < 2 * Real.pi := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hπ]
    exact not_lt_of_ge (div_le_div_of_nonneg_right hs hπ.le)
  rw [notMem_support.mp h, Complex.ofReal_zero]

end QG.Scalar.Fields

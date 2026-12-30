import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.ScalarModel.BlackHoles.ScalarSample

/-! The added vector's physical momentum is read from its centre transform. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

set_option autoImplicit false

variable {c : Constants} (x : Realized c) {μ : Measure Front.Fine}

local notation "ν" => (μ.prod (volume : Measure Space3))

/-- The translation diagonals identify the physical momentum law with the
centre-momentum marginal of the squared L² density. -/
theorem lineAdded_momentumLaw (v : x.H.E) (g : Lp x.H.E 2 ν)
    (hDiag : ∀ Y : Space3, ⟪v, Canonical.SpatialInput.translate x Y v⟫_ℂ =
      ∫ q, cis (-⟪Y, q.2⟫_ℝ) * ((‖g q‖ ^ 2 : ℝ) : ℂ) ∂ν) :
    (momentumSpectral x).law v =
      (Measure.withDensity ν (fun q => ENNReal.ofReal (‖g q‖ ^ 2))).map Prod.snd := by
  let f (q : Front.Fine × Space3) : ℂ := ‖g q‖
  have hfNorm (q : Front.Fine × Space3) : ‖f q‖ = ‖g q‖ := by
    change ‖(↑‖g q‖ : ℂ)‖ = ‖g q‖
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hf : MemLp f 2 ν :=
    (Lp.memLp g).congr_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).norm)
      (ae_of_all _ fun q => (hfNorm q).symm)
  have hWeight : Measure.withDensity ν (fun q => ENNReal.ofReal (‖g q‖ ^ 2)) = Recognition.weight ν f := by
    simp only [Recognition.weight, hfNorm]
  rw [hWeight]
  let := (momentumSpectral x).finite v
  let := weightFinite hf
  have hc (Y : Space3) : (∫ k, lineCharacters.val Y k ∂(momentumSpectral x).law v) =
      ∫ k, lineCharacters.val Y k ∂(Recognition.weight ν f).map Prod.snd := by
    rw [← boundedDiag _ (lineCharacters.bb Y) v, lineCharacters_translate,
      integral_map measurable_snd.aemeasurable (lineCharacters.bb Y).1.aestronglyMeasurable,
      weightIntegral hf, hDiag Y]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      change cis (-⟪Y, q.2⟫_ℝ) * ((‖g q‖ ^ 2 : ℝ) : ℂ) = (‖f q‖ ^ 2 : ℝ) •
        cis (-⟪Y, q.2⟫_ℝ)
      rw [hfNorm, Complex.real_smul, mul_comm]
  apply Measure.ext_of_charFun
  funext Y
  have hphase (k : Space3) :
      lineCharacters.val (-Y) k = Complex.exp ((↑⟪k, Y⟫_ℝ : ℂ) * Complex.I) := by
    change cis (-⟪-Y, k⟫_ℝ) = _
    rw [inner_neg_left, neg_neg, real_inner_comm Y, cis, mul_comm]
  simpa only [charFun_apply, hphase] using hc (-Y)

/-- A measurable almost-everywhere momentum support of the added centre
transform fixes the original added vector under the corresponding cut. -/
theorem lineAdded_cut_fixed (v : x.H.E) (g : Lp x.H.E 2 ν)
    (hDiag : ∀ Y : Space3, ⟪v, Canonical.SpatialInput.translate x Y v⟫_ℂ =
      ∫ q, cis (-⟪Y, q.2⟫_ℝ) * ((‖g q‖ ^ 2 : ℝ) : ℂ) ∂ν)
    {U : Set Space3} (hU : MeasurableSet U)
    (hSupport : ∀ᵐ q ∂ν, g q ≠ 0 → q.2 ∈ U) :
    QG.Scalar.Binding.RowMomentum.cut x U v = v := by
  change (momentumSpectral x).P U v = v
  apply projectionFixed (momentumSpectral x) hU
  rw [ae_iff]
  change (momentumSpectral x).law v Uᶜ = 0
  rw [lineAdded_momentumLaw x v g hDiag, Measure.map_apply measurable_snd hU.compl,
    withDensity_apply _ (measurable_snd hU.compl)]
  calc
    _ = ∫⁻ _ : Front.Fine × Space3 in Prod.snd ⁻¹' Uᶜ, 0 ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hSupport, ae_restrict_mem (measurable_snd hU.compl)]
        with q hq hOutside
      have hqZero : g q = 0 := not_ne_iff.mp fun hn => hOutside (hq hn)
      simp [hqZero]
    _ = 0 := lintegral_zero

end QG.Scalar.Integration.RegisteredClockBlocks

import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledFourier

/-! The exterior calibration pairing with an integrable interior weight. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields

set_option autoImplicit false

/-- Integrating the shifted momentum pairing against the interior weight gives
the inverse Fourier pairing multiplied by the interior phase average. -/
theorem orbit_calibration_fourier
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f g : Space3 → ℂ} (hf₁ : Integrable f) (hg₁ : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    {H : X → ℂ} (hH : Integrable H μ) {d : X → Space3} (hd : Measurable d) :
    Integrable (fun p : X × Space3 => conj (f p.2) * g (p.2 - d p.1) * H p.1)
      (μ.prod volume) ∧
    Integrable (fun b => conj (responseCalibrationInstalledInverseFourier f b) *
      responseCalibrationInstalledInverseFourier g b * (∫ x, cis ⟪d x,b⟫_ℝ * H x ∂μ)) ∧
    (∫ p : X × Space3, conj (f p.2) * g (p.2 - d p.1) * H p.1 ∂(μ.prod volume)) =
      ∫ b, conj (responseCalibrationInstalledInverseFourier f b) *
        responseCalibrationInstalledInverseFourier g b * (∫ x, cis ⟪d x,b⟫_ℝ * H x ∂μ) := by
  let ρ := μ.prod (volume : Measure Space3)
  let M (p : X × Space3) := conj (f p.2) * g (p.2 - d p.1) * H p.1
  let P (b : Space3) := conj (responseCalibrationInstalledInverseFourier f b) *
    responseCalibrationInstalledInverseFourier g b
  let phase (p : X × Space3) := cis ⟪d p.1,p.2⟫_ℝ
  let A (p : X × Space3) := P p.2 * (phase p * H p.1)
  have hShift : MeasurePreserving (fun p : X × Space3 => (p.1, p.2 - d p.1)) ρ ρ := by
    apply (MeasurePreserving.id μ).skew_product (g := fun x k => k - d x)
      (measurable_snd.sub (hd.comp measurable_fst))
    exact ae_of_all _ fun x => by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure Space3) (-d x)).map_eq
  have hf : AEStronglyMeasurable (fun p : X × Space3 => f p.2) ρ :=
    hf₁.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hg : AEStronglyMeasurable (fun p : X × Space3 => g (p.2 - d p.1)) ρ :=
    hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_snd.comp hShift.quasiMeasurePreserving)
  have hHm : AEStronglyMeasurable (fun p : X × Space3 => H p.1) ρ :=
    hH.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst
  have hM : Integrable M ρ := by
    have hfSq := hH.norm.mul_prod (hf₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    have hgSq := hShift.integrable_comp_of_integrable
      (hH.norm.mul_prod (hg₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))
    refine (hfSq.add hgSq).mono' ((hf.star.mul hg).mul hHm) (ae_of_all _ fun p => ?_)
    simp only [M, norm_mul, Complex.norm_conj, Pi.add_apply, Function.comp_apply]
    calc
      _ ≤ (‖f p.2‖ ^ 2 + ‖g (p.2 - d p.1)‖ ^ 2) * ‖H p.1‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [sq_nonneg (‖f p.2‖ - ‖g (p.2 - d p.1)‖),
          sq_nonneg ‖f p.2‖, sq_nonneg ‖g (p.2 - d p.1)‖]
      _ = _ := by ring
  have hP : Integrable P := by
    simpa only [P, inner_zero_left, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
      (responseCalibration_installedOutside_shiftPair hf₁ hg₁ hf₂ hg₂ 0).1
  have hPhase : Measurable phase := by
    have hi : Measurable (fun p : X × Space3 => ⟪d p.1,p.2⟫_ℝ) :=
      (hd.comp measurable_fst).inner measurable_snd
    unfold phase cis
    exact ((Complex.measurable_ofReal.comp hi).const_mul Complex.I).cexp
  have hA : Integrable A ρ := by
    have hPm : AEStronglyMeasurable (fun p : X × Space3 => P p.2) ρ :=
      hP.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
    refine (hH.norm.mul_prod hP.norm).mono' (hPm.mul (hPhase.aestronglyMeasurable.mul hHm))
      (ae_of_all _ fun p => ?_)
    have hNorm : ‖phase p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [show ‖A p‖ = ‖P p.2‖ * (‖phase p‖ * ‖H p.1‖) by simp only [A, norm_mul],
      hNorm, one_mul, mul_comm]
  have hPosition (b : Space3) :
      (∫ x, A (x,b) ∂μ) = P b * (∫ x, cis ⟪d x,b⟫_ℝ * H x ∂μ) := by
    exact integral_const_mul (P b) (fun x => cis ⟪d x,b⟫_ℝ * H x)
  refine ⟨hM, hA.integral_prod_right.congr (ae_of_all _ hPosition), ?_⟩
  change (∫ p, M p ∂ρ) = ∫ b, P b * (∫ x, cis ⟪d x,b⟫_ℝ * H x ∂μ)
  simp_rw [← hPosition]
  rw [← integral_prod_symm A hA, integral_prod A hA, integral_prod M hM]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hSection (b : Space3) : A (x,b) =
      (conj (responseCalibrationInstalledInverseFourier f b) *
        (cis ⟪d x,b⟫_ℝ * responseCalibrationInstalledInverseFourier g b)) * H x := by
    dsimp only [A, P, phase, Prod.fst, Prod.snd]
    ring
  simp_rw [M, hSection, integral_mul_const]
  rw [(responseCalibration_installedOutside_shiftPair hf₁ hg₁ hf₂ hg₂ (d x)).2]

end QG.Scalar.Dynamics.Einstein

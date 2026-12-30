import QG.Scalar.Measurements.Area.Modular.AreaWickScaledFibre

/-! One weighted outgoing contraction of the physical white Wick tensor. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Laboratory

/-- The original momentum-plane contraction before reordering the two
outgoing slots. The third momentum is fixed by their sum. -/
def areaWickScaledColumn (L : ℝ) (K : Shell 3 → Spins 3 → ℂ)
    (f : Amp) (a : Spins 3) (j : Fin 3) (q : Space3 × Space3) : ℝ :=
  (1 + ‖planeTriple q j‖) *
    ‖rareReturn_dilatedShell L (fun k => K k a) (planeTriple q) * f q.1 (a 0)‖^2

/-- The inverse-length fibre price integrates against a single incoming
ordinary momentum moment. This also proves integrability of the exact
weighted square on spatial Lebesgue measure, for either outgoing slot. -/
theorem areaWick_scaled_column_bound (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ} (hMeas : ∀ a, Measurable (fun k => K k a))
    (hK : ∀ k a, ‖K k a‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) (a : Spins 3)
    (hPrice : Integrable (fun u : Space3 => (1 + ‖u‖)^3 * ‖f u (a 0)‖^2))
    (j : Fin 3) :
    Integrable (areaWickScaledColumn L K f a j) ∧
      (∫ q, areaWickScaledColumn L K f a j q) ≤
        (24576 * Real.pi * C^2 * (2 * 9^5 * (1 + Real.log L)^5 / L^2)) *
          ∫ u : Space3, (1 + ‖u‖)^3 * ‖f u (a 0)‖^2 := by
  let A := 24576 * Real.pi * C^2 * (2 * 9^5 * (1 + Real.log L)^5 / L^2)
  let F := areaWickScaledColumn L K f a j
  let M (u : Space3) := A * ((1 + ‖u‖)^3 * ‖f u (a 0)‖^2)
  change Integrable F ∧ (∫ q, F q) ≤ A * _
  let μ : Measure Space3 := volume
  have hV : (volume : Measure (Space3 × Space3)) = μ.prod μ := Measure.volume_eq_prod _ _
  have hM : Integrable M := hPrice.const_mul A
  have hPlane : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> dsimp [planeTriple] <;> fun_prop
  have hFM : AEStronglyMeasurable F (μ.prod μ) := by
    rw [← hV]
    have hWeight : Measurable (fun q : Space3 × Space3 => 1 + ‖planeTriple q j‖) :=
      measurable_const.add ((measurable_pi_apply j).comp hPlane).norm
    have hMul := ((rareReturn_dilatedShell_measurable L (hMeas a)).comp hPlane).aestronglyMeasurable.mul
      ((hf.1 (a 0)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (plane_leg_quasiMeasurePreserving 0))
    exact hWeight.aestronglyMeasurable.mul (hMul.norm.pow 2)
  have hF₀ (q : Space3 × Space3) : 0 ≤ F q := by dsimp [F, areaWickScaledColumn]; positivity
  have hEach (u : Space3) : Integrable (fun v => F (u,v)) ∧ (∫ v, F (u,v)) ≤ M u := by
    obtain ⟨hInt, hB⟩ := areaWick_scaled_halfEnergy_fibre cut hC hMeas hK hZero hL u a j
    let G (v : Space3) := (1 + ‖planeTriple (u,v) j‖) *
      ‖rareReturn_dilatedShell L (fun k => K k a) (planeTriple (u,v))‖^2
    have hE : (fun v => F (u,v)) = fun v => G v * ‖f u (a 0)‖^2 := by
      funext v
      simp only [F, G, areaWickScaledColumn, norm_mul, mul_pow, mul_assoc]
    rw [hE]
    refine ⟨hInt.mul_const _, ?_⟩
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right hB (sq_nonneg _)).trans_eq ?_
    dsimp [M, A]
    ring
  have hAbs : (fun u : Space3 => ∫ v : Space3, ‖F (u,v)‖) = fun u => ∫ v, F (u,v) := by
    funext u
    exact integral_congr_ae (ae_of_all _ fun v => Real.norm_of_nonneg (hF₀ (u,v)))
  have hInner : Integrable (fun u : Space3 => ∫ v : Space3, F (u,v)) := by
    refine hM.mono' hFM.integral_prod_right' (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun v => hF₀ (u,v))]
    exact (hEach u).2
  have hF : Integrable F := by
    rw [hV, integrable_prod_iff hFM, hAbs]
    exact ⟨ae_of_all _ fun u => (hEach u).1, hInner⟩
  refine ⟨hF, ?_⟩
  calc
    _ = ∫ u : Space3, ∫ v : Space3, F (u,v) := integral_prod _ (hV ▸ hF)
    _ ≤ ∫ u : Space3, M u := integral_mono hInner hM fun u => (hEach u).2
    _ = _ := integral_const_mul _ _

private theorem areaWick_label_thirdMoment {f : Amp} (hf : Amplitude f) (h₂ : X 2 f)
    (a : Component) : Integrable (fun u : Space3 => (1 + ‖u‖)^3 * ‖f u a‖^2) := by
  have h₂int := ((h₂.1 a).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (8 : ℝ)
  have hm : AEStronglyMeasurable (fun u : Space3 => (1 + ‖u‖)^3 * ‖f u a‖^2) volume :=
    ((continuous_const.add continuous_norm).pow 3).aestronglyMeasurable.mul
      ((hf.1 a).aestronglyMeasurable.norm.pow 2)
  refine h₂int.mono' hm (ae_of_all _ fun u => ?_)
  change ‖(1 + ‖u‖)^3 * ‖f u a‖^2‖ ≤ 8 * ‖(xWeight 2 f) u a‖^2
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖u‖)^3 * ‖f u a‖^2)]
  change _ ≤ 8 * ‖(bracket u ^ 2) • f u a‖^2
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show bracket u ^ 2 = 1 + ‖u‖^2 from Real.sq_sqrt (by positivity)]
  by_cases hu : ‖u‖ ≤ 1
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖u‖)
      (by linarith : 1 + ‖u‖ ≤ 2) 3
    nlinarith only [h, sq_nonneg (‖u‖^2)]
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖u‖)
      (by linarith [le_of_not_ge hu] : 1 + ‖u‖ ≤ 2 * ‖u‖) 3
    have hu₄ : ‖u‖^3 ≤ ‖u‖^4 := pow_le_pow_right₀ (le_of_not_ge hu) (by decide)
    nlinarith only [h, hu₄, sq_nonneg ‖u‖]

/-- The kernel of the actual cut shear supplies the one-output half-energy
contractions together with its exact undilated trilinear evaluation. -/
theorem areaWick_actual_scaled_columns {c : Constants} (A : Shear c) :
    ∃ (D : ℝ) (K : Shell 3 → Spins 3 → ℂ), 0 < D ∧
      (∀ u v w : realFrameSpace, A.A u v w =
        (∑ i : Spins 3, ∫ q, spinTriple (i 0) (i 1) (i 2) (fun k => K k i)
          (frameRep u) (frameRep v) (frameRep w) q).re) ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f → X 2 f → ∀ a j,
        Integrable (areaWickScaledColumn L K f a j) ∧
          (∫ q, areaWickScaledColumn L K f a j q) ≤
            D * (1 + Real.log L)^5 / L^2 * ∫ u : Space3, (1 + ‖u‖)^3 * ‖f u (a 0)‖^2 := by
  obtain ⟨C, K, hC, hMeas, _, hK, _, hZero, hEval⟩ := rareReturn_supported_shear A
  refine ⟨24576 * Real.pi * C^2 * (2 * 9^5), K, by positivity [Real.pi_pos], hEval, ?_⟩
  intro L hL f hf h₂ a j
  obtain ⟨hi, hb⟩ := areaWick_scaled_column_bound A.cut hC.le hMeas hK hZero hL hf a
    (areaWick_label_thirdMoment hf h₂ _) j
  refine ⟨hi, hb.trans_eq ?_⟩
  ring

end QG.Scalar.Laboratory

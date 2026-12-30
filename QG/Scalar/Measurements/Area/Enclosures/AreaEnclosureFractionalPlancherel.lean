import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFractionalKernel
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFractionalStrip
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockHilbertPlancherel

/-! The zero-extension half norm in the original angular-valued carrier. -/

noncomputable section
open Filter Function MeasureTheory Set QG.ScalarModel QG.Scalar.Evaporation
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier

private theorem enclosure_transform_diff {H : Hilbert} {q : ℝ → H.E} (hq : Integrable q)
    (p h : ℝ) : TerminalSpectatorTail.transform (fun x => q (x+h) - q x) p =
      (cis (-p*h)-1) • TerminalSpectatorTail.transform q p := by
  have hRight := measurePreserving_add_right (volume : Measure ℝ) h
  have hqT : Integrable fun x => q (x+h) := hRight.integrable_comp_of_integrable hq
  have hi {f : ℝ → H.E} (hf : Integrable f) : Integrable (fun x => cis (p*x) • f x) := by
    have hc : Continuous fun x : ℝ => cis (p*x) := by unfold cis; fun_prop
    refine hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simp [cis, norm_smul, Complex.norm_exp]
  let f (x : ℝ) := cis (p*x) • q x
  have he (x : ℝ) : cis (p*x) • q (x+h) = cis (-p*h) • f (x+h) := by
    rw [smul_smul]
    congr 1
    unfold cis
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 2
    ring
  unfold TerminalSpectatorTail.transform
  simp only [smul_sub]
  rw [integral_sub (hi hqT) (hi hq)]
  have hShift : (∫ x : ℝ, cis (p*x) • q (x+h)) =
      cis (-p*h) • ∫ x : ℝ, f x := by
    simp only [he, integral_smul, integral_add_right_eq_self f]
  rw [hShift, sub_smul, one_smul, smul_sub, smul_comm (√(2 * Real.pi))⁻¹ (cis (-p*h))]

private theorem enclosure_fractional_translation {H : Hilbert} {q : ℝ → H.E}
    (hq : StronglyMeasurable q) : areaEnclosureFractionalEnergy q =
      ∫⁻ h : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (‖q (x+h) - q x‖^2 / h^2) := by
  let F (z : ℝ × ℝ) := ENNReal.ofReal (‖q z.1 - q z.2‖^2/(z.1-z.2)^2)
  have hF : Measurable F := (((((hq.comp_measurable measurable_fst).sub
    (hq.comp_measurable measurable_snd)).norm.measurable).pow_const 2).div
      ((measurable_fst.sub measurable_snd).pow_const 2)).ennreal_ofReal
  have hMap := measurePreserving_add_prod (volume : Measure ℝ) volume
  have he : (fun z : ℝ × ℝ => F (z.1+z.2,z.2)) = fun z =>
      ENNReal.ofReal (‖q (z.2+z.1)-q z.2‖^2/z.1^2) := by
    funext z
    simp [F, add_comm z.1 z.2]
  calc
    _ = ∫⁻ z : ℝ × ℝ, F (z.1+z.2,z.2) ∂(volume.prod volume) :=
      (hMap.lintegral_comp hF).symm
    _ = _ := by
      have hMeasure : AEMeasurable (fun z : ℝ × ℝ => F (z.1+z.2,z.2))
          (volume.prod volume) := (hF.comp hMap.measurable).aemeasurable
      rw [he] at hMeasure ⊢
      exact lintegral_prod _ hMeasure

/-- The zero-extended difference form on Lebesgue measure is exactly the
absolute-frequency form. The coefficient space is the full original
separable complex Hilbert space, and the identity holds in `ℝ≥0∞`. -/
theorem areaEnclosureFractional_plancherel {H : Hilbert} {q : ℝ → H.E}
    (hq : StronglyMeasurable q) (hi : Integrable q) (h₂ : MemLp q 2 volume) :
    areaEnclosureFractionalEnergy q = ∫⁻ p : ℝ,
      ENNReal.ofReal (2*Real.pi*|p| * ‖TerminalSpectatorTail.transform q p‖^2) := by
  let F := TerminalSpectatorTail.transform q
  have hF := TerminalSpectatorTail.transform_continuous hi
  have hSlice (h : ℝ) :
      (∫⁻ x, ENNReal.ofReal (‖q (x+h)-q x‖^2/h^2)) =
      ∫⁻ p, ENNReal.ofReal (areaEnclosureDifferenceKernel p h * ‖F p‖^2) := by
    let qh (x : ℝ) := q (x+h)-q x
    have hMp := measurePreserving_add_right (volume : Measure ℝ) h
    have hqI : Integrable qh := (hMp.integrable_comp_of_integrable hi).sub hi
    have hq₂ : MemLp qh 2 volume := (h₂.comp_measurePreserving hMp).sub h₂
    obtain ⟨hh₂, hPl⟩ := ClockHilbertPlancherel.transform_plancherel hq₂ hqI
    have hfI : Integrable (fun p => ‖TerminalSpectatorTail.transform qh p‖^2) :=
      (memLp_two_iff_integrable_sq_norm hh₂.aestronglyMeasurable).mp hh₂
    have hqSq : Integrable (fun x => ‖qh x‖^2) :=
      (memLp_two_iff_integrable_sq_norm hq₂.aestronglyMeasurable).mp hq₂
    have hFreq (p : ℝ) : areaEnclosureDifferenceKernel p h * ‖F p‖^2 =
        ‖TerminalSpectatorTail.transform qh p‖^2/h^2 := by
      change _ = ‖TerminalSpectatorTail.transform (fun x => q (x+h)-q x) p‖^2/h^2
      rw [enclosure_transform_diff hi, norm_smul, mul_pow]
      unfold areaEnclosureDifferenceKernel F cis
      have he : Complex.I * (↑(-p*h) : ℂ) = -Complex.I * (↑(p*h) : ℂ) := by
        push_cast
        ring
      rw [he]
      ring
    change (∫⁻ x, ENNReal.ofReal (‖qh x‖^2/h^2)) = _
    simp only [hFreq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hqSq.div_const _) (ae_of_all _ fun _ => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal (hfI.div_const _) (ae_of_all _ fun _ => by positivity),
      integral_div, integral_div, hPl]
  rw [enclosure_fractional_translation hq]
  simp only [hSlice]
  have hKernel : Measurable fun z : ℝ × ℝ =>
      ENNReal.ofReal (areaEnclosureDifferenceKernel z.2 z.1 * ‖F z.2‖^2) := by
    have hnum : Continuous (fun z : ℝ × ℝ =>
        ‖Complex.exp (-Complex.I * ((z.2*z.1 : ℝ) : ℂ)) - 1‖^2) := by fun_prop
    have hk := hnum.measurable.div ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).pow_const 2)
    have hnorm := (hF.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).norm.pow 2
    exact (hk.mul hnorm.measurable).ennreal_ofReal
  rw [lintegral_lintegral_swap hKernel.aemeasurable]
  apply lintegral_congr
  intro p
  simp_rw [mul_comm (areaEnclosureDifferenceKernel p _) (‖F p‖^2),
    ENNReal.ofReal_mul (sq_nonneg ‖F p‖)]
  rw [lintegral_const_mul _ (by unfold areaEnclosureDifferenceKernel; fun_prop),
    areaEnclosureDifferenceKernel_lintegral, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- For an original compact interval profile the physical negative-frequency
transform satisfies the same exact energy law. -/
theorem areaEnclosureCompactFourier_fractional {H : Hilbert} {a b : ℝ} {q : ℝ → H.E}
    (hq : StronglyMeasurable q) (hi : Integrable q) (h₂ : MemLp q 2 volume)
    (hSupp : support q ⊆ Icc a b) :
    areaEnclosureFractionalEnergy q = ∫⁻ p : ℝ,
      ENNReal.ofReal (2*Real.pi*|p| * ‖areaEnclosureCompactFourier a b q (p : ℂ)‖^2) := by
  have hFour (p : ℝ) : areaEnclosureCompactFourier a b q (p : ℂ) =
      TerminalSpectatorTail.transform q (-p) := by
    unfold areaEnclosureCompactFourier TerminalSpectatorTail.transform
    congr 1
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ Icc a b
      · rw [indicator_of_mem hx]
        unfold enclosurePhase cis
        congr 2
        push_cast
        ring
      · rw [indicator_of_notMem hx]
        change 0 = cis (-p*x) • q x
        rw [show q x = 0 from notMem_support.mp (fun h => hx (hSupp h)), smul_zero]
  rw [areaEnclosureFractional_plancherel hq hi h₂]
  let A (p : ℝ) := ENNReal.ofReal (2*Real.pi*|p| * ‖TerminalSpectatorTail.transform q p‖^2)
  have hA : Measurable A := by
    have hT := TerminalSpectatorTail.transform_continuous hi
    exact Measurable.ennreal_ofReal (by fun_prop)
  calc
    _ = ∫⁻ p : ℝ, A (-p) := ((Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hA).symm
    _ = _ := by simp only [A, abs_neg, hFour]

end QG.Scalar.Laboratory

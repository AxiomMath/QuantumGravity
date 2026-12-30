import QG.Scalar.Fields.SplitStress.LabSplitSinglePhase

/-! Common time and centre average of an absolutely integrable coherent matrix entry. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Canonical.AppliedStress (timeBump centerBump)
open private flightPhase flightPhase_norm from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private centerPhase_integral from QG.Scalar.Fields.SplitStress.LabSplitPhases

theorem phase_average {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {ω : X → ℝ} {m : X → Space3} {z : X → ℂ}
    (hω : Measurable ω) (hm : Measurable m) (hz : Integrable z)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) :
    let P (p : ℝ × Space3) := ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      ∫ x, flightPhase (ω x) p.1 * labSplitTranslationPhase (m x) p.2 * z x
    Integrable P ∧ (∫ p, P p) =
      ∫ x, labSplitTimeFactor R ρ (ω x) * labSplitCenterFactor R ρ r (m x) * z x := by
  intro P
  let T (t : ℝ) := (timeBump R ρ t : ℂ)
  let B (a : Space3) := (centerBump R ρ r a : ℂ)
  let W (p : ℝ × Space3) := T p.1 * B p.2
  let F (u : (ℝ × Space3) × X) := flightPhase (ω u.2) u.1.1
  let A (u : (ℝ × Space3) × X) := labSplitTranslationPhase (m u.2) u.1.2
  let J (u : (ℝ × Space3) × X) := W u.1 * (F u * A u) * z u.2
  have hT : Integrable T := by
    simpa [T] using labSplitTimeFactor_integrable R hρ 0
  have hB : Integrable B := by
    dsimp only [B]
    rw [← funext (labSplit_centerFormula R hρ r)]
    exact Complex.ofRealCLM.integrable_comp ((labSplitSpace R ρ hρ r).integrable (μ := volume))
  have hW : Integrable W := by
    rw [Measure.volume_eq_prod]
    exact hT.mul_prod hB
  have ht : Measurable (fun u : (ℝ × Space3) × X => u.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun u : (ℝ × Space3) × X => u.1.2) :=
    measurable_snd.comp measurable_fst
  have hF : Measurable F :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hω.comp measurable_snd).mul ht)))
  have hA : Measurable A :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hm.comp measurable_snd).inner ha)))
  have hJ : Integrable J ((volume : Measure (ℝ × Space3)).prod (volume : Measure X)) := by
    refine (hW.norm.mul_prod hz.norm).mono'
      ((hW.aestronglyMeasurable.comp_fst.mul (hF.mul hA).aestronglyMeasurable).mul
        hz.aestronglyMeasurable.comp_snd) (Eventually.of_forall fun u => ?_)
    simp only [J, F, A, norm_mul, flightPhase_norm, labSplitTranslationPhase_norm, mul_one, le_rfl]
  have hP (p : ℝ × Space3) : (∫ x, J (p, x)) = P p := by
    dsimp only [P]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [J, W, F, A, T, B, Complex.ofReal_mul]
      ring
  have hAverage (x : X) : (∫ p : ℝ × Space3, J (p, x)) =
      labSplitTimeFactor R ρ (ω x) * labSplitCenterFactor R ρ r (m x) * z x := by
    let τ (t : ℝ) := T t * flightPhase (ω x) t
    let σ (a : Space3) := B a * labSplitTranslationPhase (m x) a
    have hFactor (p : ℝ × Space3) : J (p, x) = (τ p.1 * σ p.2) * z x := by
      simp only [J, W, F, A, τ, σ]
      ring
    simp_rw [hFactor]
    rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul τ σ]
    change (labSplitTimeFactor R ρ (ω x) *
      (∫ a, (centerBump R ρ r a : ℂ) * labSplitTranslationPhase (m x) a)) * z x = _
    rw [centerPhase_integral R hρ]
    rfl
  refine ⟨by simpa only [hP] using hJ.integral_prod_left, ?_⟩
  calc
    (∫ p, P p) = ∫ u, J u ∂(volume : Measure (ℝ × Space3)).prod volume := by
      rw [integral_prod _ hJ]
      simp only [hP]
    _ = _ := by
      rw [integral_prod_symm _ hJ]
      simp only [hAverage]

end QG.Scalar.Measurements.Laboratory

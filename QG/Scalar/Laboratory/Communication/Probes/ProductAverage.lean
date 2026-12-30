import QG.Scalar.Laboratory.Communication.Probes.PhaseAverage

/-! Fourier factors of two entries evaluated at the same time and centre. -/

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
open private flightPhase from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private translationPhase_add from QG.Scalar.Fields.SplitStress.LabSplitPhases

theorem product_average {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {ω : X → ℝ} {m : X → Space3} {z : X → ℂ}
    {ν : Y → ℝ} {l : Y → Space3} {w : Y → ℂ}
    (hω : Measurable ω) (hm : Measurable m) (hz : Integrable z)
    (hν : Measurable ν) (hl : Measurable l) (hw : Integrable w)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) :
    let P (p : ℝ × Space3) := ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      ((∫ x, flightPhase (ω x) p.1 * labSplitTranslationPhase (m x) p.2 * z x) *
       (∫ y, flightPhase (ν y) p.1 * labSplitTranslationPhase (l y) p.2 * w y))
    Integrable P ∧ (∫ p, P p) =
      ∫ q : X × Y, labSplitTimeFactor R ρ (ω q.1 + ν q.2) *
        labSplitCenterFactor R ρ r (m q.1 + l q.2) * (z q.1 * w q.2) := by
  intro P
  let Ω (q : X × Y) := ω q.1 + ν q.2
  let M (q : X × Y) := m q.1 + l q.2
  let Z (q : X × Y) := z q.1 * w q.2
  have hΩ : Measurable Ω := (hω.comp measurable_fst).add (hν.comp measurable_snd)
  have hM : Measurable M := (hm.comp measurable_fst).add (hl.comp measurable_snd)
  have hZ : Integrable Z := by
    rw [Measure.volume_eq_prod]
    exact hz.mul_prod hw
  have hPhase (a b u : ℝ) : flightPhase (a + b) u = flightPhase a u * flightPhase b u := by
    simp only [flightPhase, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hP : P = fun p => ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      ∫ q : X × Y, flightPhase (Ω q) p.1 * labSplitTranslationPhase (M q) p.2 * Z q := by
    funext p
    dsimp only [P]
    congr 1
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [Ω, M, Z, hPhase, translationPhase_add]
    ring
  rw [hP]
  exact phase_average hΩ hM hZ R hρ r

end QG.Scalar.Measurements.Laboratory

import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceProbes
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet
import QG.Scalar.Fields.Operators.LabelDual

/-! White covectors for the actual translated scalar and tensor screen. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativePairCoherent
open ScalarModel.BH (Schedule)
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {s : Schedule} {j : ℕ}

private def physicalTrace_screenVec (z : Amp) (hz : Amplitude z) : screenSpace :=
  ⟨ampLp z, by
    filter_upwards [frameRep_ampLp hz, hz.2] with k he hk
    rwa [he]⟩

/-- The real and imaginary quadratures are represented by the original
translated probe and its complex quarter-turn, with the same norm price
in the real screened amplitude Hilbert space. -/
theorem physicalTrace_white_probe (S : Stage s j) (a : Fin S.count × Bool) :
    ∃ p : PhysicalTraceReadout (volume : Measure Space3) screenSpace,
      p.price = normAmp (S.probe a.1) ∧
      ∀ y w, ⟪p.vector y, w⟫_ℝ = physicalTraceProbe S a y (frameRep w) := by
  let q := S.probe a.1
  have hq : Amplitude q := (S.probes a.1).1.1
  let c : ℂ := if a.2 then Complex.I else 1
  let f (y : Space3) := c • DS.translate (-y) q
  have hAmp (y : Space3) : Amplitude (f y) :=
    amplitude_smul c (amplitude_translated hq (-y))
  let v (y : Space3) : screenSpace := physicalTrace_screenVec (f y) (hAmp y)
  have hCont : Continuous v := by
    apply Continuous.subtype_mk
    have ht := (ampLp_translate_continuous hq).comp continuous_neg
    have he (y : Space3) : (v y : RealFrameAmbient) = c • ampLp (DS.translate (-y) q) :=
      ampLp_smul c (amplitude_translated hq _)
    exact (ht.const_smul c).congr fun y => (he y).symm
  have hNorm (y : Space3) : ‖v y‖ = normAmp q := by
    change ‖ampLp (f y)‖ = _
    dsimp only [f]
    rw [ampLp_smul c (amplitude_translated hq _), norm_smul,
      ampLp_norm (amplitude_translated hq _), normAmp_translate_exact]
    cases h : a.2 <;> simp [c, h]
  refine ⟨⟨v, hCont.aestronglyMeasurable, normAmp q, Real.sqrt_nonneg _, fun y => (hNorm y).le⟩,
    rfl, fun y w => ?_⟩
  change (⟪ampLp (f y), (w : RealFrameAmbient)⟫_ℂ).re = _
  have hPair := ampLp_inner (hAmp y) (screen_valid w)
  rw [screen_rep w] at hPair
  rw [hPair]
  dsimp only [f]
  rw [physicalTraceProbe, ← pairAmp_translate_probe, pair_smul_left]
  cases h : a.2 <;> simp [c, h, q, physicalTraceQuadrature, Complex.mul_re]

end QG.Scalar.Fields

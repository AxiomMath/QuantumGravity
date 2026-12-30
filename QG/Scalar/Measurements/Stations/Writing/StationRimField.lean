import QG.Scalar.Measurements.Stations.Writing.StationRimFourier
import QG.Scalar.Measurements.Stations.Writing.StationRimCost

/-! The bounded rim command and its strong continuity on the original field. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private rimSymbol from QG.Scalar.Measurements.Stations.Writing.StationRimCost
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

def stationRimField (D : Canonical.PilotSettings.Design) (w : Field x)
    (d : ℝ) (g : Amp) : Op x.H :=
  (w.freeΦ g).bounded (fun r => ↑(d * D.saturation (r/d)))

theorem stationRimField_bound (D : Canonical.PilotSettings.Design) (w : Field x)
    {d B : ℝ} (hd : 1 ≤ d) (hB : ∀ z, |D.saturation z| ≤ B) (f : Amp) :
    IsSelfAdjoint (stationRimField D w d f) ∧ ‖stationRimField D w d f‖ ≤ d*B := by
  let φ (r : ℝ) : ℂ := (d * D.saturation (r/d) : ℝ)
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hBound (r : ℝ) : ‖φ r‖ ≤ d*B := by
    simpa only [φ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd₀] using
      mul_le_mul_of_nonneg_left (hB (r/d)) hd₀
  have hφ : IsBoundedBorel φ := by
    have hc : Continuous φ := Complex.continuous_ofReal.comp
      (continuous_const.mul ((D.saturationSmooth 0).continuous.comp (continuous_id.div_const d)))
    exact ⟨hc.measurable, d*B, hBound⟩
  change IsSelfAdjoint ((w.freeΦ f).bounded φ) ∧ ‖(w.freeΦ f).bounded φ‖ ≤ d*B
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_,
    boundedNorm (w.freeΦ f) hφ (mul_nonneg hd₀ ((abs_nonneg _).trans (hB 0))) hBound⟩
  rw [boundedAdj (w.freeΦ f) hφ]
  congr 1
  funext r
  simp only [Pi.star_apply, φ, Complex.star_def, Complex.conj_ofReal]

theorem stationRimField_limit (D : Canonical.PilotSettings.Design) (w : Field x)
    {d : ℝ} (hd : 1 ≤ d) {f : Amp} (hf : Amplitude f)
    {α : Type} {l : Filter α} [l.IsCountablyGenerated] {g : α → Amp}
    (hg : ∀ i, Amplitude (g i)) (ht : Tendsto (fun i => normAmp (g i - f)) l (𝓝 0))
    (v : x.H.E) : Tendsto (fun i => stationRimField D w d (g i) v) l (𝓝 (stationRimField D w d f v)) := by
  let S := originalSectors x
  let τ (ξ : ℝ) := 2 * Real.pi * ξ / d
  let integrand (a : Amp) (ξ : ℝ) := (𝓕 (rimSymbol D)) ξ • S.displacement (τ ξ • a) v
  have hFormula (a : Amp) (ha : Amplitude a) :
      Integrable (integrand a) ∧ stationRimField D w d a v = (d : ℂ) • ∫ ξ, integrand a ξ := by
    have hStone : Stone (w.freeΦ a) (fun t : ℝ => S.displacement (t • a)) := by
      apply stoneOfGroup
      intro t z
      have h := (w.ordinary a ha).1 t z
      dsimp only at h
      rw [physicalWeyl_eq x.F (Fields.line_valid ha t)] at h
      exact h
    have hSymbol : (fun r => (↑(d * D.saturation (r/d)) : ℂ)) =
        fun r => (d : ℂ) * rimSymbol D (r/d) := by
      funext r
      rw [Complex.ofReal_mul]
      rfl
    rw [stationRimField, hSymbol]
    exact stationRimFourier hStone (rimSymbol D) (zero_lt_one.trans_le hd) v
  have hAmplitude := (ampLp_tendsto hg hf).mpr ht
  have hIntegral : Tendsto (fun i => ∫ ξ, integrand (g i) ξ) l (𝓝 (∫ ξ, integrand f ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ‖(𝓕 (rimSymbol D)) ξ‖ * ‖v‖)
      (Eventually.of_forall fun i => (hFormula (g i) (hg i)).1.aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ fun ξ => ?_)
      ((𝓕 (rimSymbol D)).integrable.norm.mul_const ‖v‖)
      (ae_of_all _ fun ξ => ?_)
    · simp only [integrand, norm_smul, LinearIsometryEquiv.norm_map, le_refl]
    · have hScaled : Tendsto (fun i => ampLp (τ ξ • g i)) l (𝓝 (ampLp (τ ξ • f))) := by
        simp only [amp_real_smul, ampLp_smul _ (hg _), ampLp_smul _ hf]
        exact tendsto_const_nhds.smul hAmplitude
      exact tendsto_const_nhds.smul (S.displacement_tendsto
        (fun i => Fields.line_valid (hg i) (τ ξ)) (Fields.line_valid hf (τ ξ)) hScaled v)
  rw [(hFormula f hf).2]
  exact (tendsto_const_nhds.smul hIntegral).congr fun i => (hFormula (g i) (hg i)).2.symm

end QG.Scalar.Measurements.Stations

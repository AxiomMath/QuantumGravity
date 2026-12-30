import QG.Scalar.Measurements.Stations.Rays.StationCutEnergyDense
import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular

/-! Extend station skew readings to the graph domain of the energy multiplier. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open private amp_toEnergy_ae from QG.Scalar.Geometry.Flow.ReadingFirst

set_option autoImplicit false

theorem stationCutExtend (c : Constants) {v : Amp} (hv : Amplitude v)
    {L : amplitudeSpace → ℝ} (hc : Continuous L)
    (h : ∀ f (hf : Annular f), L (amplitudePoint (stationAnnularEnergy c hf).1) =
      -2 * (pairAmp f v).im)
    {u : Amp} (hu : Amplitude u) (hw : Amplitude (toEnergy c u)) :
    L (amplitudePoint hw) = -2 * (pairAmp u v).im := by
  obtain ⟨f, hf, hBase, hEnergy⟩ := stationCutEnergyDense c hu hw
  have hPoint : Tendsto (fun n => amplitudePoint (hf n).1) atTop (𝓝 (amplitudePoint hu)) :=
    tendsto_subtype_rng.mpr hBase
  have hEnergyPoint : Tendsto (fun n => amplitudePoint (stationAnnularEnergy c (hf n)).1)
      atTop (𝓝 (amplitudePoint hw)) :=
    tendsto_subtype_rng.mpr hEnergy
  have hFixed : Tendsto (fun _ : ℕ => amplitudePoint hv) atTop (𝓝 (amplitudePoint hv)) :=
    tendsto_const_nhds
  have hPair : Tendsto (fun n => pairAmp (f n) v) atTop (𝓝 (pairAmp u v)) := by
    simpa only [amplitudePoint_inner] using hPoint.inner (𝕜 := ℂ) hFixed
  have hSkew : Tendsto (fun n => -2 * (pairAmp (f n) v).im) atTop
      (𝓝 (-2 * (pairAmp u v).im)) :=
    ((Complex.continuous_im.tendsto _).comp hPair).const_mul (-2)
  exact tendsto_nhds_unique ((hc.tendsto _).comp hEnergyPoint)
    (hSkew.congr fun n => (h (f n) (hf n)).symm)

theorem stationCutRepresentative (c : Constants) {u : Amp} (hw : Amplitude (toEnergy c u)) :
    toAmp c (frameRep (amplitudePoint hw).val) =ᵐ[volume] u := by
  have hRep : frameRep (amplitudePoint hw).val =ᵐ[volume] toEnergy c u := frameRep_ampLp hw
  filter_upwards [hRep, amp_toEnergy_ae c u] with k hk hCancel
  change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • frameRep (amplitudePoint hw).val k = u k
  rw [hk]
  exact hCancel

end QG.Scalar.Measurements.Stations

import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Measurements.Stations.Waves.StationWaveConj
import QG.Scalar.Measurements.Stations.Waves.StationWaveMoments
import QG.Scalar.Measurements.Stations.Waves.StationWaveProjection
import QG.Scalar.Measurements.Stations.Waves.StationWaveShell
import QG.Scalar.Measurements.Stations.Waves.StationWaveSigns
import QG.Scalar.Measurements.Stations.Waves.StationWaveSummable

/-! The two off-time regions and the signed source estimate on the time lattice. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Complex-linear extension of the monochromatic tests after taking the
real physical label. The time and spatial cutoffs are part of the test. -/
abbrev StationWaveColumns :=
  ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] QG.Scalar.Laboratory.FaceOneBody

/-- The two portions of `sp:III:char-offtime` used for the positive array. The fixed period
is T and the physical shell weight is 1+b|p|. -/
structure StationWaveOffTime (b T A δ : ℝ) (K : StationWaveColumns) : Prop where
  sign : ∀ i : ModeIndex × ℤ, 0 ≤ i.2 → ∀ x,
    ‖K i x‖ ≤ A * ‖x‖ / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13
  shell : ∀ H : ℝ, 1 ≤ H → ∀ i : ModeIndex × ℤ,
    |Records.dialCenteredFreq T i.2| < δ*H → ∀ x,
      ‖stationWaveProjection b H (K i x).val‖ ≤
        A * ‖x‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13

/-- Comparison with the complex conjugate on a finite negative list. This is the quadratic
estimate from the classical part of `sp:III:char-wrong`. -/
def StationWaveSigned (B : ℝ) (K : StationWaveColumns) : Prop :=
  ∀ (S : Finset (ModeIndex × ℤ)), (∀ i ∈ S, i.2 < 0) →
    ∀ x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ),
      ‖∑ i ∈ S, K i (x i)‖^2 ≤
        ‖∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (x i))‖^2 +
          B * ∑ i ∈ S, stationWaveCost x i

/-- Sum the original monochromatic tests in the screen subspace. The
squared high-shell bound is uniform in the period, map and source once
the comparison constants and the normalized moments have been fixed. -/
theorem stationWaveOffTime_bound {A B C δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ D > (0:ℝ), ∀ {b T N Q : ℝ} {K : StationWaveColumns},
      StationWaveOffTime b T A δ K → StationWaveSigned B K → 1 ≤ N → 0 ≤ Q →
      ∀ x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ),
        let f := stationWaveCost x
        let w := fun i : ModeIndex × ℤ => (Records.dialCenteredFreq T i.2)^18 * f i
        let y := fun i => K i (x i)
        (Summable f ∧ (∑' i, f i) ≤ C * Q) →
        (Summable w ∧ (∑' i, w i) ≤ C * N^18 * Q) →
        Summable y ∧ ∀ z, HasSum y z → ∀ H : ℝ, N ≤ H →
          ‖stationWaveProjection b H z.val‖^2 ≤ D * (N/H)^18 * Q := by
  obtain ⟨R,hR,hSign⟩ := stationWaveSigns hA hB
  obtain ⟨M,hL,hLow⟩ := stationWaveSeparated
  obtain ⟨D,hD,hShell⟩ := stationWaveShell hR.le (mul_nonneg hL.le (sq_nonneg A)) hC hδ
  refine ⟨D,hD,?_⟩
  intro b T N Q K hOff hSigned hN hQ x f w y h₀ h₉
  let r (i : ModeIndex × ℤ) := ‖x i‖
  let v (i : ModeIndex × ℤ) := K (i.1,-i.2) (stationWaveConj (x i))
  have hv (i : ModeIndex × ℤ) (hi : i.2 < 0) :
      ‖v i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 := by
    simpa only [v, r, Int.cast_neg, abs_neg, LinearIsometry.norm_map] using
      hOff.sign (i.1,-i.2) (neg_nonneg.mpr hi.le) (stationWaveConj (x i))
  have hList : ∀ S : Finset (ModeIndex × ℤ), ‖∑ i ∈ S, y i‖^2 ≤ R * ∑ i ∈ S, f i :=
    hSign y v r (fun i hi => hOff.sign i hi (x i)) hv (fun S hS => hSigned S hS x)
  refine ⟨(stationWaveSummable h₀.1 hList).1,?_⟩
  intro z hz H hH
  let P : QG.Scalar.Laboratory.FaceOneBody →L[ℂ] RealFrameAmbient :=
    (stationWaveProjection b H).comp (QG.Scalar.Laboratory.faceOneBodyBand univ).subtypeL
  have hHigh (S : Finset (ModeIndex × ℤ)) :
      ‖∑ i ∈ S, P (y i)‖^2 ≤ R * ∑ i ∈ S, f i := by
    rw [← map_sum]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (stationWaveProjection_contract b H (∑ i ∈ S, y i).val) 2).trans (hList S)
  have hf (i : ModeIndex × ℤ) : 0 ≤ f i := by
    dsimp only [f,stationWaveCost]
    positivity
  exact hShell hN hH hQ (fun i => Records.dialCenteredFreq T i.2) f
    (fun i => P (y i)) (P z) hf h₀ h₉ hHigh
    (fun S hS => hLow (hN.trans hH) hA S (fun i => P (y i)) r
      (fun i hi => hOff.shell H (hN.trans hH) i (hS i hi) (x i))) (P.hasSum hz)

end QG.Scalar.Measurements.Stations

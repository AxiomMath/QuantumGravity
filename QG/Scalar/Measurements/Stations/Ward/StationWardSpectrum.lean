import QG.Scalar.Measurements.Stations.Ward.StationWardDual
import QG.Scalar.Measurements.Stations.Ward.StationWardCoreSum
import QG.Scalar.Measurements.Stations.Ward.StationWardWindowMoment

/-! Both orders of the loaded path from the two signed readings on the annular core. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A real probe against a complexified source tests both time signs. -/
def StationWardCoefficientRead (K : StationWardColumns) (g : RealFrameAmbient)
    (Y : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ (i : ModeIndex × ℤ) (x : Lp ℂ 2 (volume : Measure ℝ)), StationWaveAnnular x →
    (⟪Y i,x⟫_ℂ).re =
      (⟪g,K i x⟫_ℂ).im + (⟪g,K (i.1,-i.2) (stationWaveConj x)⟫_ℂ).im

theorem stationWardSpectrum {T R A B : ℝ}
    (hT : 0 < T) (hR : 1 < R) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ L > (0:ℝ), ∀ {K : StationWardColumns}, StationWardExclusion R A K →
      StationWardResponse T B K → ∀ (g : RealFrameAmbient)
      (P V : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
      (∀ j, Continuous (V j)) → (∀ j t, HasDerivAt (P j) (V j t) t) →
      (∀ j, P j 0 = 0 ∧ P j T = 0) → StationWardCoefficientRead K g (stationWaveCoeff hT P) →
      ∀ J : Finset ModeIndex,
        (StationWardDomain g → (∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖P j t‖^2 + ‖V j t‖^2) ≤
          L * ‖stationWardUp g‖^2) ∧
        (∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖P j t‖^2) ≤ L * ‖stationWardDown g‖^2 := by
  obtain ⟨D,hD,synth⟩ := stationWardCoreSum hT hR hA hB
  obtain ⟨E,hE,moment⟩ := stationWardWindowMoment hT
  have hE₀ := zero_lt_one.trans_le hE
  refine ⟨E*(4*D),by positivity,?_⟩
  intro K exclude response g P V hV hPV endpt reading J
  have weights := synth exclude response
  constructor
  · intro hg
    rw [mul_assoc E]
    apply (moment P V hV hPV endpt J _).1
    intro S
    let w (k : ℤ) := 1+|(k:ℝ)|
    refine stationWardDual (by positivity) S (stationWaveCoeff hT P) (fun i => w i.2)
      (fun i _ => by dsimp [w]; positivity) ?_
    intro x hx
    have h := stationWardReflect hD.le w (fun k => by simp [w])
      (fun i z => stationWardDown (K i z)) (fun L y hy => (weights L y hy).2)
      (stationWardUp g) S x hx
    refine le_trans (le_of_eq (congrArg (fun z : ℝ => z^2) ?_)) h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reading i _ (hx i),hg.left,hg.left]
  · refine le_trans ((moment P V hV hPV endpt J (4*D*‖stationWardDown g‖^2)).2 ?_) ?_
    · intro S
      have hSum : (∑ i ∈ S, (1:ℝ)^2 * ‖stationWaveCoeff hT P i‖^2) ≤
          4*D*‖stationWardDown g‖^2 := by
        apply stationWardDual (by positivity) S (stationWaveCoeff hT P) (fun _ => 1)
          (fun _ _ => zero_lt_one)
        intro x hx
        have h := stationWardReflect hD.le (fun _ => 1) (fun _ => rfl)
          (fun i z => stationWardUp (K i z))
          (fun L y hy => by simpa only [div_one] using (weights L y hy).1)
          (stationWardDown g) S x hx
        refine le_trans (le_of_eq (congrArg (fun z : ℝ => z^2) ?_)) h
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [reading i _ (hx i),(exclude.domain i _ (hx i)).right,
          (exclude.domain (i.1,-i.2) _ (hx i).conj).right]
      simpa only [one_pow,one_mul] using hSum
    · rw [mul_assoc E]
      exact le_mul_of_one_le_left (by positivity) hE

end QG.Scalar.Measurements.Stations

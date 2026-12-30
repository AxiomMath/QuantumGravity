import QG.Scalar.Measurements.Stations.Waves.StationWaveWard
import QG.Scalar.Measurements.Stations.Waves.StationWaveList
import QG.Scalar.Measurements.Stations.Waves.StationWaveResponse
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbeIntegral

/-! The signed estimate from the two physical readings on the larger cone. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationWickIncident_zero from QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The signed comparison constant is uniform before the mark and the list.
The same homogeneous Ward field tests the two retarded minus advanced
solutions and the columns of the symplectic frame. -/
theorem stationWaveSigned_of_ward {R : ℝ} (hR : 1 ≤ R) :
    ∃ L > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {q C : ℝ} {z : Label} {D : Canonical.Null.Diamond e q z} {H : Harmonics}
      (V : Canonical.Null.Inverse H D true C) {b t a l d : ℝ} (ha : a < l), l < d →
      ∀ {I : Band} {X X₀ g : ℝ → ℝ} {u v χ : ℝ × ℝ → ℝ},
        StationWaveCone a d D.B X u v → StationWaveControl d a R 0 u v →
        StationWaveWindow a l d χ →
      ∀ {W : Label → ModeIndex → ℝ × ℝ → ℝ}, StationWaveWard d a u v W →
        StationWaveReading V (stationWaveFace d X W) →
      ∀ (T : Tangent) (K : StationWaveColumns) (P : StationWaveProbes I X₀ b t a l u v g),
        P.tests c T ha K →
        (∀ p m, m.type = .odd → ∀ s,
          ⇑(P.path p m s) =ᵐ[volume] fun r => stationWaveLoad χ (W p m) (s,r)) →
        StationWaveSigned L K := by
  obtain ⟨L,hL,hResponse⟩ := stationWaveResponse hR
  refine ⟨2*L,by positivity,?_⟩
  intro c x e q C z D H V b t a l d ha hl I X X₀ g u v χ hCone hBox hχ W hW hRead T K P hTest hPath
  apply stationWaveList V ha hL T K P.path P.continuous hTest
  intro m w hw hAxis F hF hRep
  by_cases hm : m.type = .odd
  · have had := ha.trans hl
    obtain ⟨Y,U,k,hY,hU,hk⟩ := hCone.force had hχ m (Complex.reCLM.contDiff.comp hw)
      (fun s h => hAxis s (tsupport_comp_subset Complex.zero_re w h))
    obtain ⟨Z,A,j,hZ,hA,hj⟩ := hCone.force had hχ m (Complex.imCLM.contDiff.comp hw)
      (fun s h => hAxis s (tsupport_comp_subset Complex.zero_im w h))
    obtain ⟨J,hJ,hNorm,hFlux⟩ := hResponse ha hl hBox hχ hw hAxis hF hRep hY hZ
    refine ⟨k ∘ X,j ∘ X,J,hk,hj,hJ,hNorm,(hU.pair hCone had hA).trans hFlux,?_⟩
    intro p
    have hField := hW p m hm
    have hTrace := hCone.trace hField
    have hPair := stationWaveProbeIntegral ha hl hχ hw hAxis hF hRep hY hZ hField
      (P.continuous p m) (fun s _ => hPath p m hm s)
    exact ⟨(hRead.edge p hm hTrace hk).trans
        ((hU.mixed hCone had hField (G := stationWaveFace d X W p m) (fun _ _ => rfl)).symm.trans
          hPair.1),
      (hRead.edge p hm hTrace hj).trans
        ((hA.mixed hCone had hField (G := stationWaveFace d X W p m) (fun _ _ => rfl)).symm.trans
          hPair.2)⟩
  · have hZero : StationWaveEdge D.B 0 := ⟨fun _ _ => contDiffAt_const,rfl,rfl⟩
    refine ⟨0,0,0,hZero,hZero,continuousOn_const,?_,?_,?_⟩
    · simpa using mul_nonneg (sq_nonneg L)
        (intervalIntegral.integral_nonneg_of_forall ha.le (fun s => sq_nonneg ‖F s‖))
    · simp
    · intro p
      have hSingle : stationWaveSingle m D.B 0 = 0 := by
        funext j
        simp [stationWaveSingle]
      dsimp only
      rw [hSingle,realFrame_pair_congr EventuallyEq.rfl (stationWickIncident_zero V)]
      simp [P.odd p m hm,pairAmp]

end QG.Scalar.Measurements.Stations

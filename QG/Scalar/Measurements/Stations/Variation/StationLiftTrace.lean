import QG.Scalar.Measurements.Stations.Variation.StationLiftAnnulus
import QG.Scalar.Measurements.Stations.Variation.StationLiftAffine
import QG.Scalar.Measurements.Stations.Variation.StationLiftCut
import QG.Scalar.Measurements.Stations.Variation.StationLiftForward
import QG.Scalar.Measurements.Stations.Waves.StationWaveWard

/-! The fixed physical lift of an annular Cauchy pair to the affine face. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The coefficient cap alone fixes M. The affine trace and its inverse
are the same for all label tests. N sets the width of the half estimate. -/
theorem stationLift_trace {B : ℝ} (hB : 1 ≤ B) :
    ∃ M > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
      (V : Canonical.Null.Inverse H D true C)
      {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {W : Label → ModeIndex → ℝ × ℝ → ℝ},
      0 < b → StationWaveControl b 0 B 0 u v →
      StationWaveCone 0 b D.B X u v → StationWaveWard b 0 u v W →
      StationWaveReading V (stationWaveFace b X W) →
      ∀ {K N : ℝ}, 0 < K → 0 < N →
      (∀ s ∈ Ioo 0 D.B, K⁻¹ ≤ deriv X s ∧ deriv X s ≤ K) →
      ∀ (m : ModeIndex), m.type = .odd → ∀ {f p : ℝ → ℝ} {E : ℝ},
        ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 b →
        ContDiff ℝ ∞ p → tsupport p ⊆ Ioo 0 b →
        (∫ x in (0:ℝ)..b, (p x)^2 + (deriv f x)^2 +
          (1 + angular m / x^2) * (f x)^2) ≤ E →
        ∃ k, StationWaveEdge D.B k ∧
          (∀ w : Label, (∫ x in (0:ℝ)..b, W w m (0,x) * p x -
            stationWaveTime (W w m) 1 (0,x) * f x) =
            2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B k))).im) ∧
          let g := (Ioo 0 D.B).indicator k
          ENNReal.ofReal (1/(2*Real.pi)) *
            (∫⁻ t : ℝ × ℝ, ENNReal.ofReal (((g t.1-g t.2)/(t.1-t.2))^2)) ≤
          ENNReal.ofReal (K * (N * (M * E / (1+(m.degree:ℝ))^2) + N⁻¹ * (M * E))) := by
  obtain ⟨M,hM,hForward⟩ := stationLift_forward hB
  refine ⟨M,hM,?_⟩
  intro c x e b C z D H V X u v W hb hControl hCone hWard hRead K N hK hN hJac m hm f p E hf hs hp ht he
  obtain ⟨U,hU,hEdge,hData⟩ := hCone.annulus hb m hf hs hp ht
  obtain ⟨hi,hCut⟩ := stationLift_cut hb m hf hs hp hData
  have hCost := (hForward hb hControl m U hU hi).trans
    (mul_le_mul_of_nonneg_left (hCut.trans_le he) hM.le)
  let k := fun x => U (b-x,x)
  have hRim : X D.B = b := hCone.rim.trans (sub_zero _)
  obtain ⟨hAffine,hHalf⟩ := StationWaveEdge.affine_half hb hCone.length hK
    (by positivity : 0 < 1+(m.degree:ℝ)) hN hCone.coord hCone.smooth hCone.tip hRim
    hJac hEdge hCost
  refine ⟨k ∘ X,hAffine,?_,hHalf⟩
  intro w
  have hTest := hWard w m hm
  rw [hRead.edge w hm (hCone.trace hTest) hAffine,
    ← stationWaveFullAffine hb hCone.length hCone.coord
      (fun s hs => (hCone.smooth s hs).differentiableAt_one) hCone.tip hCone.rim hU hTest
      (F := k ∘ X) (G := stationWaveFace b X W w m) (fun _ _ => rfl) (fun _ _ => rfl),
    stationWaveAdvancedForm,sub_zero]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun r hr => ?_
  rw [uIoc_of_le hb.le] at hr
  rw [(hData r hr).1,(hData r hr).2]

end QG.Scalar.Measurements.Stations

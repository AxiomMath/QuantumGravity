import QG.Scalar.Measurements.Stations.Waves.StationWaveTest
import QG.Scalar.Measurements.Stations.Waves.StationWaveMoments
import QG.Scalar.Measurements.Stations.Waves.StationWaveReadSum
import QG.Scalar.Measurements.Stations.Waves.StationWaveParseval
import QG.Scalar.Measurements.Stations.Waves.StationWaveConj

/-! Identification of the Fourier sum by physical label tests. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The direct and reflected Fourier tests identify the unconditional sum
with the geometric image of the physical one-body vector. -/
theorem stationWaveIdentify {c : Constants} {a l : ℝ} (ha : a < l)
    (T : Tangent) (K : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] QG.Scalar.Laboratory.FaceOneBody)
    (P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hP : ∀ w m, Continuous (P w m))
    (hTest : ∀ (w : Label) (i : ModeIndex × ℤ) (x : Lp ℂ 2 (volume : Measure ℝ)),
      (⟪stationWaveTest c T w,K i x⟫_ℂ).im +
        (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj x)⟫_ℂ).im =
      (⟪stationWaveCoeff ha (P w) i,x⟫_ℂ).re)
    (h : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (hc : ∀ m, Continuous (h m))
    {f : Amp} (hf : Amplitude f)
    (hRead : ∀ w : Label, HasSum (fun m => ∫ s in a..l, ⟪P w m s,h m s⟫_ℝ)
      (2 * (pairAmp (amplitude c.hbar w) f).im))
    (hs : Summable (fun i => K i (stationWaveCoeff ha h i))) :
    HasSum (fun i => K i (stationWaveCoeff ha h i))
      (QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct f) (Geometry.DifferenceProof.mapValid T.continuous.1 hf)) := by
  let : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure ℝ)) := InnerProductSpace.complexToReal
  have hInner (u v : Lp ℝ 2 (volume : Measure ℝ)) :
      (⟪stationWaveComplex u,stationWaveComplex v⟫_ℂ).re = ⟪u,v⟫_ℝ :=
    stationWaveComplex.inner_map_map u v
  let y := fun i => K i (stationWaveCoeff ha h i)
  have hy : HasSum y (∑' i, y i) := hs.hasSum
  have hIdentify : (∑' i, y i) =
      QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct f) (Geometry.DifferenceProof.mapValid T.continuous.1 hf) := by
    apply stationWaveTest_separates c T hf
    intro w
    have hRows (m : ModeIndex) : HasSum (fun n : ℤ =>
        (⟪stationWaveTest c T w,y (m,n)⟫_ℂ).im + (⟪stationWaveTest c T w,y (m,-n)⟫_ℂ).im)
        (∫ s in a..l, ⟪P w m s,h m s⟫_ℝ) := by
      have hParseval : HasSum (fun n : ℤ =>
          (⟪stationWaveCoeff ha (P w) (m,n),stationWaveCoeff ha h (m,n)⟫_ℂ).re)
          (∫ s in a..l, ⟪P w m s,h m s⟫_ℝ) := by
        simpa only [stationWaveCoeff, Function.comp_apply, hInner] using
          stationWaveParseval ha (stationWaveComplex.continuous.comp (hP w m))
            (stationWaveComplex.continuous.comp (hc m))
      refine hParseval.congr_fun (fun n => ?_)
      have hConj : stationWaveConj (stationWaveCoeff ha h (m,n)) = stationWaveCoeff ha h (m,-n) :=
        stationWaveConj_coeff ha (hc m) n
      have hPair := hTest w (m,n) (stationWaveCoeff ha h (m,n))
      rw [hConj] at hPair
      exact hPair
    exact (stationWaveReadSum hy (stationWaveTest c T w) _ hRows).unique (hRead w)
  exact hIdentify ▸ hy

end QG.Scalar.Measurements.Stations

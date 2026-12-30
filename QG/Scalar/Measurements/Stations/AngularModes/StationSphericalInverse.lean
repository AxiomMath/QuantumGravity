import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalWard
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalRegular
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalCurl
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalResponse
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalPair
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalLabel
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalDiagonal
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalTests
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalSingle
import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor
import QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation

/-! Spherical identification of the inverse from its physical Wronskians. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory Boson
open Barriers (modes)
open private faceSigma_test_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ C : ℝ} {χ : Test} {θ : Param}

/-- Each odd face column pairs with the test modes by an orthogonal
intertwiner. The two actions on the indices have opposite orientations. -/
theorem stationSpherical_intertwine
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → StationSphericalWard D →
    ∀ V : Inverse modes D true C, StationWaveReading V (stationProbeFace D) →
    ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo 0 D.B →
    ∀ v : ℝ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ioi 0 →
    let Y := fun m : ModeIndex => V.f (fun k => if k = m then g else 0)
    let F := fun i m => (pairAmp (BH.mode modes i v) (Y m)).im
    ∀ i m : ModeIndex, m.type = .odd →
      (∀ R : QG.Scalar.Binding.VacancyRotation,
        (∑ k, QG.Scalar.Microscopic.partnerAngularRotation modes i.degree R.val.symm i.component k *
          F {i with component := k} m) =
        ∑ l, QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component l *
          F i {m with component := l}) ∧
      QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity i * F i m =
        -((-1 : ℝ)^m.degree) * F i m := by
  intro D E hWard V hRead g hg hs v hv hc ht Y F i m hm
  obtain ⟨_,w,hw⟩ := stationSpherical_label c i hv hc ht
  have hY : Amplitude (Y m) := (V.norm _ (faceSigma_test_energy (positive := true)
    D.regular.2.2.2.2.2.2.1 m hg hs).1).1
  constructor
  · intro R
    obtain ⟨w',hw',hMix⟩ := hWard R.val w
    have hReg := stationSpherical_regular P hχ hz E w
    have hCurl := stationSpherical_curl D modes m (faceWardVariation D w).1
      (faceWardVariation D w').1 (fun a ha u => (hReg a ha u).1)
      (fun a ha u l => (hReg a ha u).2 modes {m with component := l} hm) R hMix
    have hPair := stationSpherical_response P hχ hz E V hRead w w' m
      (fun l => {m with component := l}) (QG.Scalar.Microscopic.partnerAngularRotation modes m.degree R.val m.component)
      hm (fun _ => hm) hCurl g hg hs
    rw [hw',hw,stationSpherical_pair_mode R i hv hc hY] at hPair
    exact hPair
  · let U := LinearIsometryEquiv.neg ℝ (E := Space3)
    obtain ⟨w',hw',hMix⟩ := hWard U w
    have hCurl := stationSpherical_curl_neg D modes m (faceWardVariation D w).1
      (faceWardVariation D w').1 hMix
    have hPair := stationSpherical_response P hχ hz E V hRead w w' m
      (fun _ : Unit => m) (fun _ => -((-1 : ℝ)^m.degree)) hm (fun _ => hm)
      (fun a ha => by simpa using hCurl a ha) g hg hs
    rw [hw',hw,stationSpherical_pair_neg] at hPair
    simpa only [Fintype.sum_unique] using hPair

/-- Only the input harmonic survives in the Cartesian amplitude.
A radial coefficient suffices even for a real inverse. -/
theorem stationSpherical_inverse
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → StationSphericalWard D →
    ∀ V : Inverse modes D true C, StationWaveReading V (stationProbeFace D) →
    ∀ I : Band, I.B ≤ D.B → stationOddSpherical V I := by
  intro D E hWard V hRead I hB j hj g hg hs hD
  have ht : tsupport g ⊆ Ioo 0 D.B :=
    hs.trans (Ioo_subset_Ioo (sub_nonneg.mpr I.inside.2.le) hB)
  let Y := fun m : ModeIndex => V.f (fun k => if k = m then g else 0)
  have hY : Amplitude (Y j) := (V.norm _ hD.1).1
  apply stationSpherical_single hY j
  intro i hne
  apply stationSpherical_tests hY i
  intro v hv hc hv₀
  let F := fun i m => (pairAmp (BH.mode modes i v) (Y m)).im
  have h := stationSpherical_intertwine P hχ hz E hWard V hRead g hg ht v hv hc hv₀
  exact stationSpherical_diagonal modes F (fun i m hm => (h i m hm).1)
    (fun i m hm => (h i m hm).2) i j hj hne

end QG.Scalar.Measurements.Stations

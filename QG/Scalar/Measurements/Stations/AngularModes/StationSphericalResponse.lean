import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalWronskian
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeWard

/-! A relation on the physical Ward curl gives the same relation on compact probe readings. -/

noncomputable section

open Set
open scoped BigOperators Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory
open Barriers (modes)
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false

theorem stationSpherical_response {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ C : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∀ (V : Canonical.Null.Inverse modes D true C),
    StationWaveReading V (stationProbeFace D) →
    ∀ {α : Type} [Fintype α] (w w' : Label) (j : ModeIndex) (k : α → ModeIndex)
      (A : α → ℝ), j.type = .odd → (∀ i, (k i).type = .odd) →
    (∀ a ∈ D.patch, stationProbeCurl D modes j (faceWardVariation D w').1 a =
      ∑ i, A i * stationProbeCurl D modes (k i) (faceWardVariation D w).1 a) →
    ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ Ioo 0 D.B →
      (pairAmp (amplitude c.hbar w') (V.f (fun m => if m = j then v else 0))).im =
        ∑ i, A i * (pairAmp (amplitude c.hbar w) (V.f (fun m => if m = k i then v else 0))).im := by
  intro D E V hRead α _ w w' j k A hj hk h v hv hs
  have hFace : ∀ s ∈ Ioo 0 D.B, stationProbeFace D w' j s =
      ∑ i, A i * stationProbeFace D w (k i) s := by
    rw [← stationFluxAffine_image D]
    rintro _ ⟨r, hr, rfl⟩
    have hr' : r ∈ Ioc 0 D.rim := Ioo_subset_Ioc_self hr
    have hAt : (0,r) ∈ D.patch := ⟨P.zero_u, P.arc (Ioo_subset_Icc_self hr), hr.1⟩
    rw [stationProbeCut P hχ hz E w' j hj r hr', h (0,r) hAt]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (A i * ·) (stationProbeCut P hχ hz E w (k i) (hk i) r hr').symm
  obtain ⟨J,R,S,hR,hS,hWard⟩ := E.probeGreen w
  have hRep (i : α) : ∃ F : ℝ → ℝ, (∀ t ∈ Icc 0 D.B, ContDiffAt ℝ 1 F t) ∧
      EqOn (stationProbeFace D w (k i)) F (Ioo 0 D.B) := by
    obtain ⟨F,hF,hMatch⟩ := P.stationProbeRegular hχ hz hR hS modes (k i) (hk i)
    rw [hWard] at hMatch
    refine ⟨F,hF,?_⟩
    rw [← stationFluxAffine_image D]
    rintro _ ⟨r,hr,rfl⟩
    rw [stationProbeFace_eval D w (k i) (Ioo_subset_Icc_self hr),
      hMatch r (Ioo_subset_Ioc_self hr)]
  have hInt := stationSpherical_wronskian D.regular.2.2.2.2.2.2.1 A
    (fun i => stationProbeFace D w (k i)) (stationProbeFace D w' j) v hRep hv hFace
  rw [hRead w' j hj v hv hs] at hInt
  have hEach (i : α) := hRead w (k i) (hk i) v hv hs
  simp only [hEach] at hInt
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [hInt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end QG.Scalar.Measurements.Stations

import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpace
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalAction
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalBox

/-! The physical inverse, followed by an equivariant return, takes a
retained real column into its complex angular subspace. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Classical

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.Null
open Geometry.DifferenceProof (amplitudeReal amplitudeSum mapValid)
open private faceSigma_test_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ cap C : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

theorem StationProbeBox.angular (R : StationProbeBox B cap) (hτ : 0 < τ)
    (hs : cap ≤ stationSphericalCap e hτ) {θ : Param} (hθ : θ ∈ closedBall p B.r)
    (V : Inverse modes (B.D θ) true C) (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ht : tsupport g ⊆ Ioo 0 (B.D θ).B)
    (j : ModeIndex) (hj : j.type = .odd) :
    let Y := fun m : ModeIndex => V.f (fun k => if k = m then g else 0)
    StationAngularFamily modes j.degree (fun i => Y {j with component := i}) := by
  obtain ⟨P,hz,hD,_⟩ := R.signed θ hθ
  have hWard := (stationSpherical_ward e hτ).choose_spec.2 hχ hz ((R.size θ hθ).trans_le hs) P
  have hAct := stationSpherical_action (C := C) P hχ hz
  rw [hD] at hWard hAct
  have h := hAct (R.family θ hθ).toStationEquatorFamily hWard V hV g hg ht
  intro Y
  refine ⟨fun i => ?_,fun i => h {j with component := i} hj⟩
  exact (V.norm _ (faceSigma_test_energy (positive := true)
    (B.D θ).regular.2.2.2.2.2.2.1 {j with component := i} hg ht).1).1

theorem StationProbeBox.azimuth_image (R : StationProbeBox B cap) (hτ : 0 < τ)
    (hs : cap ≤ stationSphericalCap e hτ) {θ : Param} (hθ : θ ∈ closedBall p B.r)
    (V : Inverse modes (B.D θ) true C) (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (A : StationAzimuthBasis modes) {q : Finset ℕ} {S : Set ℝ}
    {v : ModeIndex → ℝ} (hv : A.retain S v = v)
    (ho : ∀ m, m.type ≠ .odd ∨ m.degree ∉ q → v m = 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ht : tsupport g ⊆ Ioo 0 (B.D θ).B)
    {T : Amp → Amp} (hT : StationRotationMap T) :
    ampLp (T (V.f (stationColumnProfile v g))) ∈ A.space q S := by
  let Y := fun m : ModeIndex => V.f (fun k => if k = m then g else 0)
  let U (l : StationOddDegrees q) (i : Fin (2*l.val+1)) := T (Y (stationOddMode l i))
  let w (l : StationOddDegrees q) (i : Fin (2*l.val+1)) := v (stationOddMode l i)
  have hU (l : StationOddDegrees q) : StationAngularFamily modes l.val (U l) :=
    (R.angular hτ hs hθ V hV hg ht (stationOddMode l 0) rfl).map hT
  have hw (l : StationOddDegrees q) : (A.project S l.val).mulVec (w l) = w l :=
    funext fun i => congrFun hv (stationOddMode l i)
  have ha (l : StationOddDegrees q) : Amplitude (∑ i, w l i • U l i) :=
    amplitudeSum Finset.univ fun i _ => amplitudeReal _ ((hU l).1 i)
  obtain ⟨hf,he⟩ := stationSpherical_expansion V hT.1 q v ho hg ht
  rw [ampLp_congr (mapValid hT.1 hf) (amplitudeSum Finset.univ fun l _ => ha l) he,
    ampLp_sum _ _ ha]
  exact Submodule.sum_mem _ fun l _ =>
    A.space_mem (Finset.mem_filter.mp l.property).1 (hU l) (hw l)

end QG.Scalar.Measurements.Stations

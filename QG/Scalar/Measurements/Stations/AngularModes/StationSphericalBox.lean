import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalInverse
import QG.Scalar.Measurements.Stations.Optics.StationOpticalGraph

/-! Uniform spherical identification for the signed boxes and the returned writer axes. -/

noncomputable section

open Set Metric MeasureTheory

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical.Stations Canonical.Null Canonical.StationSources
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ cap C : ℝ} {p : Param}
  {B : SeedBox e hχ b τ p}

/-- Choose the size on the signed strip, before either radius or the seed. -/
def stationSphericalCap (e : Canonical.Background x) (hτ : 0 < τ) : ℝ :=
  (stationSpherical_ward e hτ).choose

theorem stationSphericalCap_pos (e : Canonical.Background x) (hτ : 0 < τ) :
    0 < stationSphericalCap e hτ :=
  (stationSpherical_ward e hτ).choose_spec.1

theorem StationProbeBox.spherical (R : StationProbeBox B cap) (hτ : 0 < τ)
    (hs : cap ≤ stationSphericalCap e hτ) (θ : Param) (hθ : θ ∈ closedBall p B.r)
    (V : Inverse modes (B.D θ) true C) (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ (B.D θ).B) : stationOddSpherical V I := by
  obtain ⟨P,hz,hD,_⟩ := R.signed θ hθ
  have hWard := (stationSpherical_ward e hτ).choose_spec.2 hχ hz ((R.size θ hθ).trans_le hs) P
  have h := stationSpherical_inverse (C := C) P hχ hz
  rw [hD] at hWard h
  exact h (R.family θ hθ).toStationEquatorFamily hWard V hV I hI

/-- The returned installed axes use the data annulus of the original
degree estimate, including the inverse-transported installation error. -/
theorem StationProbeBox.writer (R : StationProbeBox B cap) (hτ : 0 < τ)
    (hs : cap ≤ stationSphericalCap e hτ)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8)
    {w : Field x} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {E : Code k C₅} {L C₀ : ℝ} :
    let P := B.prior hτ V I hI
    ∀ {A : Slots P k} {θ : P.box} (W : Writer w S P A E θ L C₀), 0 < L →
    ∀ {K ε η : ℝ}, 0 ≤ K →
    (∀ f, Amplitude f → normAmp ((S [(P.z θ.val,2*W.σ)]).inverse f) ≤ K * normAmp f) →
    (∀ i (s : Bool), axisError b L ε (if s then W.T.p i else W.T.q i) (W.ideal (i,s))) →
    ∀ band : Annulus, stationDegreeList (P.right θ.val θ.property) P.layer band.band η
      (fun i s => (P.right θ.val θ.property).f (A.sample θ i s)) →
    η + K*ε ≤ W.approximationError → ∀ i : k.Ports,
    let G := (S [(P.z θ.val,2*W.σ)]).inverse
    angularTail modes W.approximationError band (G (dilate L⁻¹ (W.T.q i))) ∧
      angularTail modes W.approximationError band (G (dilate L⁻¹ (W.T.p i))) := by
  intro P A θ W hL K ε η hK hInv hErr band hDegree hBudget i
  have hSph := R.spherical hτ hs θ.val θ.property (V θ.val θ.property) (hV θ.val θ.property) I
    (hI.trans (B.rim_lower (B.covers θ.property)).le)
  have hAmp (j : k.Ports) (s : Bool) :
      Amplitude ((P.right θ.val θ.property).f (A.sample θ j s)) :=
    ((P.right θ.val θ.property).norm _ (A.shape θ j s).1.1).1
  exact stationWriterDataTail W hL hK hInv hErr band (hDegree.angular hSph hAmp) hBudget i

end QG.Scalar.Measurements.Stations

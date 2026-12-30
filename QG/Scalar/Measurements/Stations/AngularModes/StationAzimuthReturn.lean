import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthProjection
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior

/-! One uniform bound for both of the registered singleton maps, used at
independently chosen dates and members of the prior. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.Null Canonical.Stations
open QG.Scalar.Geometry (TangentBound)
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {χ : Test} {b K : ℝ}

def StationAngularTransport (S : History → Tangent) (P : Prior e χ b modes) (K : ℝ) : Prop :=
  ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, let U := S [(P.z θ.val,t)]
    TangentBound K U ∧ StationRotationMap U.direct ∧ StationRotationMap U.inverse

variable {hχ : Completion χ} {τ cap C : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

theorem StationProbeBox.angularTransport (R : StationProbeBox B cap)
    {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hSize : cap ≤ min e.small (e.time/τ))
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    ∃ K ≥ 1, StationAngularTransport S (B.prior hτ V I hI) K := by
  let P := B.prior hτ V I hI
  obtain ⟨K,hK,h⟩ := stationPrior_transport hF
  refine ⟨K,hK,?_⟩
  intro θ t ht U
  have ht' : |t| ≤ τ := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (show τ/2 ≤ τ by linarith)
  have hRot := R.rotations hS hτ hSize θ.val θ.property θ.val θ.property t ht'
  exact ⟨((h (P := P) θ).1 t ht).1,⟨U.continuous.1,fun L _ hf => (hRot L hf).1⟩,
    ⟨U.continuous.2,fun L _ hf => (hRot L hf).2.1⟩⟩

/-- The predicted and true members and the two dates are all free.
The physical column uses the inverse fixed at the predicted member. -/
theorem StationProbeBox.projectReturn (R : StationProbeBox B cap)
    (hτ : 0 < τ) (hs : cap ≤ stationSphericalCap e hτ)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    StationAngularTransport S P K →
    ∀ {ι : Type} [Fintype ι] {q : Finset ℕ} {A : StationAzimuthBasis modes}
      {D : ι → Set ℝ} {η : ℝ} {f : ι → Bool → Amp} (θ : P.box),
      stationAzimuthList (P.right θ.val θ.property) P.layer A q D η f →
      ∀ (β : P.box) (t u : ℝ), t ∈ Icc 0 P.time → u ∈ Icc 0 P.time →
      ∀ i s, let a := (S [(P.z θ.val,t)]).direct (f i s)
        let v := ampLp ((S [(P.z β.val,u)]).inverse a)
        ‖v - (A.space q (D i)).starProjection v‖ ≤ K*K*η := by
  intro P hT ι _ q A D η f θ h β t u ht hu
  obtain ⟨h₁,hd,_⟩ := hT θ t ht
  obtain ⟨h₂,_,hi⟩ := hT β u hu
  have hK : 0 ≤ K := zero_le_one.trans h₁.1
  apply R.project hτ hs θ.property (hV _ _) (hI.trans (B.rim_lower (B.covers θ.property)).le)
    h (hi.comp hd) (mul_nonneg hK hK)
  intro a ha
  rw [mul_assoc]
  exact (h₂.2 _ (mapValid hd.1 ha)).2.trans (mul_le_mul_of_nonneg_left (h₁.2 a ha).1 hK)

end QG.Scalar.Measurements.Stations

import QG.Scalar.Fields.Flight.Instruments.FlightDirectLimit
import QG.Scalar.Fields.Flight.Instruments.FlightFittedLimit
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthReturn

/-! The fitted mark comparison also gives compactness of the *outgoing*
tangent images on the actual closed interval of operation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem flight_direct_image {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {hτ : 0 < τ}
    (fit : StationFittedMarks w S B hτ) {F : Sectors x.H} (hF : x.F = F.fock c.hbar)
    {C : ℝ} (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) {M : ℝ}
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f) :
    let P := B.prior hτ A I hI
    StationAngularTransport S P M →
    ∃ K : Set Amp, IsCompact (ampLp '' K) ∧ (∀ f ∈ K, Amplitude f) ∧
      ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ∀ f ∈ D, (S [(P.z θ.val,t)]).direct f ∈ K := by
  intro P hS
  let dates := ↥(Metric.closedBall p B.r) × ↥(Icc 0 P.time)
  let U := fun (i : dates) => S [(B.z i.1.val,i.2.val)]
  let V := {a : Amp | ∃ (i : dates) (f : Amp), f ∈ D ∧ a = (U i).direct f}
  let _ : CompactSpace ↥(Metric.closedBall p B.r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace ↥(Icc 0 P.time) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hDate (i : dates) : i.2.val ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans i.2.property.1,
      i.2.property.2.trans (show τ/2 ≤ τ by linarith only [hτ])⟩
  refine ⟨V,?_,?_,fun θ t ht f hf => ⟨(θ,⟨t,ht⟩),f,hf,rfl⟩⟩
  · apply flight_image_compact hD (fun i : dates => (U i).direct)
    intro i j hi f g hf hg hm
    have hBound (n : ℕ) (a : Amp) (ha : Amplitude a) :
        normAmp ((U (i n)).inverse a) ≤ M * normAmp a :=
      ((hS (i n).1 (i n).2.val (i n).2.property).1.2 a ha).2
    refine flight_direct_limit hBound ?_ (fun n => hd _ (hf n)) (hd g hg) hm
    have hθ := (continuous_fst.tendsto j).comp hi
    have ht := (continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto j).comp hi)
    exact flight_fitted_limit fit hF hθ ht (fun n => hDate (i n)) (hDate j)
  · rintro _ ⟨i,f,hf,rfl⟩
    exact mapValid (U i).continuous.1 (hd f hf)

end QG.Scalar.Fields

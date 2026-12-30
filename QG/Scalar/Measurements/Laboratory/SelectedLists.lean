import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest
import QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing

/-! The announced flight columns already belong to the labelled stock. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private Sections readFrame readFrame_apply from QG.Scalar.Laboratory.Communication.Controllers.Interaction
open private incidentPacket mixedList from QG.Scalar.Laboratory.Communication.WorkingSpace.PreflightLists

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem readFrame_adjoint_selected (D : Labels x j) (hj : 2 ≤ j) (y : Sections x) :
    D.U ((readFrame D hj).adjoint y) = (readFrame D hj).adjoint y := by
  apply selected_of_highColumn (v := ⇑y)
  refine ⟨Lp.memLp y, fun w => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [readFrame_apply D hj w] with X hX
  rw [hX]

/-- The selector fixes every component of each list in the flight request. -/
theorem flightRequest_selected (D : Labels x j) (hj : 2 ≤ j) (E : Envelopes)
    (d : Op x.H) (hs : IsSelfAdjoint d) (hd : ‖d‖ ≤ physicalS j)
    {I : Type} [Finite I] (τ : I → State x.H) {V : Set (Op x.H)} (hV : IsCompact V) :
    ∀ z ∈ (flightRequest D hj E d hs hd τ hV).lists, ∀ i, D.U (z i) = z i := by
  intro z hz i
  change z ∈ ⋃ k, mixedList D hj E d (τ k) '' _ at hz
  obtain ⟨k, p, _, rfl⟩ := mem_iUnion.mp hz
  let y := dialFlow x j d p.2.2 ((p.1.compLpL 2 (volume : Measure Forty))
    (dialFlow x j d (p.2.1 + physicalS j) (incidentPacket x E j ((τ k).vec i))))
  change D.U ((readFrame D hj).adjoint y) = (readFrame D hj).adjoint y
  exact readFrame_adjoint_selected D hj y

end QG.Scalar.Measurements.Laboratory

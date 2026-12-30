import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftMoment
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp

/-! Fixed-scale moment bounds for the station logarithm. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson Boson.TensorTests QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mat" => Matrix Component Component ℂ
variable {I K : Set (Time)} {U : Out} {V : In} {J : FourierLp →L[ℝ] FourierLp}

theorem flight_frame_time_high_log
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {u : amplitudeSpace} {B : ℝ}, 0 ≤ B →
      (∀ i, FlightFrameMoment 2 0 m (U u i) B) →
      ∀ j, FlightFrameMoment 2 0 m (U ((-pilotGrazingLogOp (p t)) u) j) (C * B) := by
  classical
  let f (i : Component) : Time → Function3 := flightFrameScale i • p
  have hf (i : Component) : FlightFrameCoefficient I (f i) := hp.scale (flightFrameScale i)
  choose C hC hPosition using fun i =>
    (FlightFrameAtInfinity.vanishing (hf i)).moment hI hK hKI m
  have hScreen (i j : Component) :
      Measurable (fun k => screenCoordinate i k j) ∧
        ∃ D : ℝ, ∀ k, ‖screenCoordinate i k j‖ ≤ D :=
    ⟨(flight_frame_band_screen i j).1, (flight_frame_band_screen i j).2.1⟩
  choose hMeas D hD using hScreen
  have hDNonneg (i j : Component) : 0 ≤ D i j := (norm_nonneg _).trans (hD i j 0)
  let price (j : Component) : ℝ := ∑ i, D i j * C i
  have hPrice (j : Component) : 0 ≤ price j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hDNonneg i j) (hC i)
  refine ⟨∑ j, price j, Finset.sum_nonneg (fun j _ => hPrice j), ?_⟩
  intro t ht u B hB hu j
  let w (i : Component) := flightFramePositionOp (fun x => (f i t x : ℂ)) (J (U u i))
  have hAction : pilotGrazingLogOp (p t) u = V w :=
    flight_frame_log_action hU hV hJ hI hp (hKI ht) (pilotGrazingLogOp_kernel hI hp (hKI ht)).1 u
  have hProjected :
      FlightFrameMoment 2 0 m (U (pilotGrazingLogOp (p t) u) j) (price j * B) := by
    dsimp only [price]
    rw [hAction, flight_frame_slot_projection hU hV, Finset.sum_mul]
    apply FlightFrameMoment.sum Finset.univ
    intro i _
    have hMate : FlightFrameMoment 2 0 m (J (U u i)) B := by
      simpa only [neg_zero] using (hu i).mate hJ
    have hRow : FlightFrameMoment 2 0 m (w i) (C i * B) :=
      hPosition i t ht le_rfl hMate
    rw [mul_assoc]
    exact hRow.momentum (hMeas i j) (hD i j)
  have hBudget : price j ≤ ∑ a, price a :=
    Finset.single_le_sum (fun a _ => hPrice a) (Finset.mem_univ j)
  have hPositive := hProjected.mono (mul_le_mul_of_nonneg_right hBudget hB)
  rw [neg_apply, map_neg, Pi.neg_apply]
  simpa only [neg_smul, one_smul, norm_neg, norm_one, one_mul] using hPositive.smul (-1 : ℂ)

end QG.Scalar.Fields

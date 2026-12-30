import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

/-! Translation in a single slot. The velocity acts once on the
polynomial after the central carrier phase has been removed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Z₀" => (Complex.I • (1 : Matrix Axis Axis ℂ))
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

def flightFrameTimeDrift (l : ℝ) (y p : Space3) (P : Poly) (a : Component)
    (v : Space3) : Slots :=
  ∑ i, (-Complex.I * (v i:ℂ)) •
    Pi.single a (flightFrameTimeCarrier l y p (pilotGrazingD Z₀ i P))

theorem flight_frame_time_drift {l : ℝ} (hl : 0 < l) (P : Poly) (a : Component)
    {y : ℝ → Space3} {v : Space3} {s : ℝ} (hy : HasDerivAt y v s) (p : Space3) :
    let z := fun t => (Pi.single a (flightFrameTimeCarrier l (y t) p P) : Slots)
    HasDerivAt z ((-Complex.I * ((l^2 * ⟪p,v⟫_ℝ : ℝ):ℂ)) • z s +
      (l:ℂ) • flightFrameTimeDrift l (y s) p P a v) s := by
  intro z
  let J := ContinuousLinearMap.single ℂ (fun _ : Component => FourierLp) a
  have hz := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (flight_frame_time_carrier_deriv hl P hy p)
  refine hz.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars',map_add,map_smul,map_sum,
    real_inner_smul_left,flightFrameTimeDrift,Finset.smul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_smul,mul_comm (-Complex.I),mul_assoc]
  rfl

theorem flight_frame_time_slot (P : Poly) (M : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3, ∀ a : Component,
      let z := (Pi.single a (flightFrameTimeCarrier l y p P) : Slots)
      ‖z‖ ≤ C ∧ ∀ i, FlightFrameMoment l p M (z i) C := by
  obtain ⟨C,hC,h⟩ := flight_frame_time_carrier_moment P M
  refine ⟨C,hC,?_⟩
  intro l hl y p a z
  have hC₀ := zero_le_one.trans hC
  have hz (i) : FlightFrameMoment l p M (z i) C := by
    dsimp only [z]
    by_cases hi : i = a
    · rw [hi,Pi.single_eq_same]
      exact h hl y p
    rw [Pi.single_eq_of_ne hi]
    exact FlightFrameMoment.zero.mono hC₀
  exact ⟨(pi_norm_le_iff_of_nonneg hC₀).mpr fun i => (hz i).norm,hz⟩

end QG.Scalar.Fields

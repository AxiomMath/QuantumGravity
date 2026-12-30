import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenOp
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeError
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetAction

/-! The two Fourier equations in canonical complex coordinates.
The phase correction enters after the real tangent map. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ

variable {l : ℝ}

def flightFrameTrialJet (l : ℝ) (u : Slots) (a : Trial) : (Index) → FourierLp :=
  flightFrameAct (flightFrameFreeColumn false l) u +
    flightFrameAct (flightFrameFreeColumn true l) (fun i => flightFrameJ (u i)) +
    flightFrameAct (flightFrameAuxColumn l) a

def flightFrameCharge (l : ℝ) (Y : (Index) → FourierLp) (w : Slots)
    (s : Bool) : Slots :=
  let σ := if s then -Complex.I else Complex.I
  flightFrameAct flightFrameScreenOp (fun i =>
    flightFrameAct (flightFrameFreeColumn s l)ᴴ Y i -
      (2 * σ * ((l:ℂ)⁻¹)^2) • flightFrameBandCut l (if s then flightFrameJ (w i) else w i))

theorem flight_frame_trial_read (c : Constants) (hl : 2 ≤ l) (z : Space3 → Jet)
    (u : Slots) (a : Trial) :
    let b := Real.sqrt c.hbar / Real.sqrt 2
    let X := flightFrameTrialJet l u a
    let Y := flightFrameAct (flightFrameJetMatrix c z l) X
    let f := flightFrameJetSpectrum l (flightFrameRestoredQ c l u) (flightFrameRestoredP c l u)
      ((b/l:ℝ) • a)
    (∀ i, flightFrameJetScale l i • flightFrameLoad c z f i = ((b*l:ℝ):ℂ) • Y i) ∧
      (∑ i, ‖f i‖) ≤ |b| * l * ∑ i, ‖X i‖ := by
  intro b X Y f
  have hf : f = fun i => ((b*l:ℝ):ℂ) • flightFrameJetScale l i • X i :=
    funext (flight_frame_jet_action c hl u a)
  rw [hf]
  refine ⟨flight_frame_load_action c l z X _,?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_le_one.trans hl₁
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hl₀,
    flightFrameJetScale,norm_pow,norm_inv]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (inv_nonneg.mpr hl₀)
      (inv_le_one_of_one_le₀ hl₁))) (by positivity)

theorem flight_frame_charge (c : Constants) (hl : 2 ≤ l) (H Y : (Index) → FourierLp)
    (w : Slots) (s : Bool) :
    let b := Real.sqrt c.hbar / Real.sqrt 2
    let σ := if s then -Complex.I else Complex.I
    let u := fun i => H (.inl i) - flightFrameRestoredQ c l w i
    let v := fun i => flightFrameLoadForce l H (.inl i) + flightFrameRestoredP c l w i
    (∀ i, flightFrameJetScale l i • H i = ((b*l:ℝ):ℂ) • Y i) →
    flightFrameAct flightFrameScreenOp (fun i => σ • flightFrameP l (u i) +
      ((l:ℂ)⁻¹)^2 • flightFrameQ l (v i)) =
      ((b*l:ℝ):ℂ) • flightFrameCharge l Y w s := by
  intro b σ u v he
  let d := ((b*l:ℝ):ℂ)
  have hT : (fun i => flightFrameJetScale l i • H i) = d • Y := funext he
  let G := (flightFrameFreeColumn s l)ᴴ
  unfold flightFrameCharge
  rw [← (flight_frame_act_linear flightFrameScreenOp _ 0 d).2]
  apply congrArg (flightFrameAct flightFrameScreenOp)
  funext j
  refine (flight_frame_free_error c hl H w s j).trans ?_
  rw [hT,(flight_frame_act_linear G Y 0 d).2,Pi.smul_apply,Pi.smul_apply,smul_sub]

end QG.Scalar.Fields

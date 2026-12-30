import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeForce
import QG.Scalar.Fields.Flight.Columns.FlightFrameFourierTests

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

theorem flight_frame_free_error (c : Constants) {l : ℝ} (hl : 2 ≤ l)
    (H : (Index) → FourierLp) (w : Slots) (s : Bool) (i : Component) :
    let σ := if s then -Complex.I else Complex.I
    let v := if s then flightFrameJ (w i) else w i
    let P := H (.inl i) - flightFrameRestoredQ c l w i
    let F := flightFrameLoadForce l H (.inl i) + flightFrameRestoredP c l w i
    let T := fun j => flightFrameJetScale l j • H j
    let b := Real.sqrt c.hbar / Real.sqrt 2
    σ • flightFrameP l P + ((l:ℂ)⁻¹)^2 • flightFrameQ l F =
      flightFrameAct (flightFrameFreeColumn s l)ᴴ T i -
        ((b*l:ℝ):ℂ) • (2 * σ * ((l:ℂ)⁻¹)^2) • flightFrameBandCut l v := by
  intro σ v P F T b
  let ε : ℂ := ((l : ℂ)⁻¹)^2
  let B := ((b * l : ℝ) : ℂ)
  have hReal (r : ℝ) (x : FourierLp) : r • x = (r : ℂ) • x :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) r x
  have hRatio : ((b / l : ℝ) : ℂ) = B * ε := by
    have hlNe : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    dsimp only [B, ε]
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp
  obtain ⟨_, _, _, _, _, hPQ, hQP, _, _, _⟩ := flight_frame_power_algebra hl
  have cutPQ (x : FourierLp) : flightFrameP l (flightFrameQ l x) = flightFrameBandCut l x :=
    congrArg (fun A : Op => A x) hPQ
  have cutQP (x : FourierLp) : flightFrameQ l (flightFrameP l x) = flightFrameBandCut l x :=
    congrArg (fun A : Op => A x) hQP
  have hReadQ : flightFrameP l (flightFrameRestoredQ c l w i) =
      (B * ε) • flightFrameBandCut l (w i + flightFrameJ (w i)) := by
    change flightFrameP l ((b / l : ℝ) • flightFrameQ l (w i + flightFrameJ (w i))) = _
    rw [hReal, map_smul, cutPQ, hRatio]
  have hReadP : flightFrameQ l (flightFrameRestoredP c l w i) =
      B • (-Complex.I • flightFrameBandCut l (w i - flightFrameJ (w i))) := by
    change flightFrameQ l ((b * l : ℝ) •
      (-Complex.I • flightFrameP l (w i - flightFrameJ (w i)))) = _
    rw [hReal, map_smul, map_smul, cutQP]
  have hCorrection :
      σ • ((B * ε) • flightFrameBandCut l (w i + flightFrameJ (w i))) -
        ε • (B • (-Complex.I • flightFrameBandCut l (w i - flightFrameJ (w i)))) =
          B • (2 * σ * ε) • flightFrameBandCut l v := by
    simp only [map_add, map_sub]
    cases s <;> simp [σ, v] <;> module
  have hFree : flightFrameAct (flightFrameFreeColumn s l)ᴴ T i =
      σ • flightFrameP l (H (.inl i)) + ε • flightFrameQ l (flightFrameLoadForce l H (.inl i)) :=
    flight_frame_free_force hl H s i
  change σ • flightFrameP l P + ε • flightFrameQ l F =
    flightFrameAct (flightFrameFreeColumn s l)ᴴ T i - B • (2 * σ * ε) • flightFrameBandCut l v
  rw [hFree, ← hCorrection]
  dsimp only [P, F]
  rw [map_sub, map_add, smul_sub, smul_add, hReadQ, hReadP]
  abel

end QG.Scalar.Fields

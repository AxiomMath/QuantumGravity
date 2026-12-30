import QG.Scalar.Fields.Flight.Columns.FlightFrameAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix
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

theorem flight_frame_jet_action (c : Constants) {l : ℝ} (hl : 2 ≤ l)
    (u : Slots) (a : Trial) :
    let B := Real.sqrt c.hbar / Real.sqrt 2
    let X := flightFrameAct (flightFrameFreeColumn false l) u +
      flightFrameAct (flightFrameFreeColumn true l) (fun i => flightFrameJ (u i)) +
      flightFrameAct (flightFrameAuxColumn l) a
    let f := flightFrameJetSpectrum l (flightFrameRestoredQ c l u)
      (flightFrameRestoredP c l u) ((B/l : ℝ) • a)
    ∀ i, f i = ((B*l:ℝ):ℂ) • flightFrameJetScale l i • X i := by
  intro B X f
  have hFree (s : Bool) (v : Slots) (i : Index) :
      flightFrameAct (flightFrameFreeColumn s l) v i =
        match i with
        | .inl j => (if s then Complex.I else -Complex.I) • flightFrameP l (v j)
        | .inr (.inl j,none) => flightFrameQ l (v j)
        | .inr (.inl j,some r) => flightFrameBandD l r (flightFrameQ l (v j))
        | .inr (.inr _,_) => 0 := by
    rcases i with j | ⟨j | j, _ | r⟩
    · rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · cases s <;> simp [flightFrameFreeColumn]
      · intro k _ hkj
        simp [flightFrameFreeColumn, hkj.symm]
    · rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [flightFrameFreeColumn]
      · intro k _ hkj
        simp [flightFrameFreeColumn, hkj.symm]
    · rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [flightFrameFreeColumn]
      · intro k _ hkj
        simp [flightFrameFreeColumn, hkj.symm]
    · simp [flightFrameAct, flightFrameFreeColumn]
    · simp [flightFrameAct, flightFrameFreeColumn]
  have hAux (i : Index) : flightFrameAct (flightFrameAuxColumn l) a i =
        match i with
        | .inr (.inr j,none) => a j
        | .inr (.inr j,some r) => flightFrameBandD l r (a j)
        | _ => 0 := by
    rcases i with j | ⟨j | j, _ | r⟩
    · simp [flightFrameAct, flightFrameAuxColumn]
    · simp [flightFrameAct, flightFrameAuxColumn]
    · simp [flightFrameAct, flightFrameAuxColumn]
    · rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [flightFrameAuxColumn]
      · intro k _ hkj
        simp [flightFrameAuxColumn, hkj.symm]
    · rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [flightFrameAuxColumn]
      · intro k _ hkj
        simp [flightFrameAuxColumn, hkj.symm]
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hValue (b : ℂ) : b * (l : ℂ) * ((l : ℂ)^2)⁻¹ = b / l := by
    field_simp
  have hRate (b : ℂ) : (l : ℂ)^2 * (b / l) = b * l := by
    field_simp
  have hReal (r : ℝ) (v : FourierLp) : r • v = (r : ℂ) • v :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) r v
  rintro (j | ⟨j | j, _ | r⟩)
  · simp [f, X, hFree, hAux, flightFrameJetSpectrum, flightFrameRestoredP, flightFrameJetScale,
      flightFrameJetWeight, hReal, B, smul_sub]
  · simp [f, X, hFree, hAux, flightFrameJetSpectrum, flightFrameRestoredQ, flightFrameJetScale,
      flightFrameJetWeight, hReal, smul_smul, hValue, B]
  · simp [f, X, hFree, hAux, flightFrameJetSpectrum, flightFrameRestoredQ, flightFrameJetScale,
      flightFrameJetWeight, hReal, smul_smul, hRate, B]
  · simp [f, X, hFree, hAux, flightFrameJetSpectrum, flightFrameJetScale,
      flightFrameJetWeight, hReal, smul_smul, hValue]
  · simp [f, X, hFree, hAux, flightFrameJetSpectrum, flightFrameJetScale,
      flightFrameJetWeight, hReal, smul_smul, hRate]

theorem flight_frame_load_action (c : Constants) (l : ℝ) (z : Space3 → Jet)
    (X : (Index) → FourierLp) (b : ℂ) (i : Index) :
    let f := fun j => b • flightFrameJetScale l j • X j
    flightFrameJetScale l i • flightFrameLoad c z f i =
      b • flightFrameAct (flightFrameJetMatrix c z l) X i := by
  intro f
  simp only [f, flightFrameLoad, flightFrameAct, flightFrameJetMatrix, Matrix.of_apply,
    map_smul, _root_.smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_left_comm (flightFrameJetScale l i) b]

end QG.Scalar.Fields

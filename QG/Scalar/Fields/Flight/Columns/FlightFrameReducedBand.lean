import QG.Scalar.Fields.Flight.Columns.FlightFrameSchur
import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenOp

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

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

local notation "JetOp" => Matrix (Index) (Index) (Op)
local notation "Data" => (Index) → FourierLp

variable {K : Set E}


theorem flight_frame_reduced_band (c : Constants) (y : Space3 → Jet) (G : Space3 → DensityValues)
    (m : ℕ) (s b : Bool) {l : ℝ} (hl : 2 ≤ l) (v : Slots) (i : Component) :
    let Y := flightFrameAct (flightFrameReduced c y G m s b l) v
    flightFrameBandCut l (Y i) = Y i := by
  obtain ⟨_, hP, hQ, _, _, _, _, hCP, hCQ, _⟩ := flight_frame_power_algebra hl
  have hCPApply (u : FourierLp) : flightFrameBandCut l (flightFrameP l u) = flightFrameP l u :=
    congrArg (fun (A : Op) => A u) hCP
  have hCQApply (u : FourierLp) : flightFrameBandCut l (flightFrameQ l u) = flightFrameQ l u :=
    congrArg (fun (A : Op) => A u) hCQ
  have hScale (z : ℂ) (u : FourierLp) :
      flightFrameBandCut l (star (z • flightFrameP l) u) = star (z • flightFrameP l) u := by
    simp only [star_smul, hP, _root_.smul_apply, map_smul, hCPApply]
  have hStarZero : star (0 : Op) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hEntry (j : Index) (u : FourierLp) :
      flightFrameBandCut l ((flightFrameFreeColumn s l)ᴴ i j u) =
        (flightFrameFreeColumn s l)ᴴ i j u := by
    change flightFrameBandCut l (star (flightFrameFreeColumn s l j i) u) =
      star (flightFrameFreeColumn s l j i) u
    rcases j with a | ⟨a, o⟩
    · by_cases ha : a = i
      · simp only [flightFrameFreeColumn, Matrix.of_apply, ite_eq_left ha]
        exact hScale _ _
      · simp [flightFrameFreeColumn, ha, hStarZero]
    · rcases a with a | a
      · rcases o with _ | r
        · by_cases ha : a = i
          · simp only [flightFrameFreeColumn, Matrix.of_apply, ite_eq_left ha, hQ]
            exact hCQApply _
          · simp [flightFrameFreeColumn, ha, hStarZero]
        · by_cases ha : a = i
          · simp only [flightFrameFreeColumn, Matrix.of_apply, ite_eq_left ha, star_mul, hQ]
            exact hCQApply _
          · simp [flightFrameFreeColumn, ha, hStarZero]
      · cases o <;> simp [flightFrameFreeColumn, hStarZero]
  have hAct (u : Index → FourierLp) :
      flightFrameBandCut l (flightFrameAct (flightFrameFreeColumn s l)ᴴ u i) =
        flightFrameAct (flightFrameFreeColumn s l)ᴴ u i := by
    simp only [flightFrameAct, map_sum, hEntry]
  simp only [flightFrameReduced, flightFrameSchur, Matrix.mul_assoc, flight_frame_act_sub,
    flight_frame_act_mul, Pi.sub_apply, map_sub, hAct]

theorem flight_frame_cut_contraction {l : ℝ} (hl : 2 ≤ l) (u : FourierLp) :
    ‖flightFrameBandCut l u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  filter_upwards [flight_frame_band_cut hl u] with k hk
  change flightFrameBandCut l u k = S.indicator (⇑u) k at hk
  rw [hk]
  by_cases h : k ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

end QG.Scalar.Fields

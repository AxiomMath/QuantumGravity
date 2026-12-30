import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandAdjoint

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

theorem flight_frame_aux_column (hI : IsOpen I) :
    FlightFrameJetColumn I 1 flightFrameAuxColumn flightFrameAuxPlane := by
  have hZero (d : ℝ) :
      FlightFramePrincipal I d (fun _ _ => (0 : Op)) (fun _ _ _ => 0) (fun _ => 0) :=
    FlightFramePrincipal.zero hI
  have hStarZero : star (0 : Op) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hOne : FlightFramePrincipal I 0 (fun _ _ => (1 : Op)) (fun _ _ _ => 1) (fun _ => 1) :=
    FlightFramePrincipal.one hI
  have hBand (r : Axis) :
      FlightFramePrincipal I 1 (fun _ l => flightFrameBandD l r)
        (fun _ _ k => (k r : ℂ) * Complex.I) (fun k => (k r : ℂ) * Complex.I) :=
    ⟨_, (flight_frame_cut_gradient hI).2 r, fun _ _ _ _ _ => rfl⟩
  have hBandAdj (r : Axis) :
      FlightFramePrincipal I 1 (fun _ l => star (flightFrameBandD l r))
        (fun _ _ k => conj ((k r : ℂ) * Complex.I)) (fun k => conj ((k r : ℂ) * Complex.I)) := by
    refine ((hBand r).scale hI (-1)).congr ?_ ?_ ?_
    · intro _ _ l hl
      rw [ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℂ
      intro u
      change ⟪u, (flightFrameBandD l r).adjoint v⟫_ℂ = ⟪u, (-1 : ℂ) • flightFrameBandD l r v⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, neg_one_smul]
      exact (flight_frame_band_skew hl r).1 u v
    · intro _ _ _ k _
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_one_mul]
    · intro k _
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_one_mul]
  intro i j
  rcases i with i | ⟨i, r⟩
  · simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hStarZero] using
      And.intro (hZero 1) (hZero 1)
  · rcases i with i | i
    · cases r with
      | none =>
          simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hStarZero] using
            And.intro (hZero 0) (hZero 0)
      | some r =>
          simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hStarZero] using
            And.intro (hZero 1) (hZero 1)
    · cases r with
      | none =>
          by_cases hij : i = j
          · simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hij, hStarZero] using
              And.intro hOne hOne
          · simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hij, hStarZero] using
              And.intro (hZero 0) (hZero 0)
      | some r =>
          by_cases hij : i = j
          · simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hij, hStarZero] using
              And.intro (hBand r) (hBandAdj r)
          · simpa [flightFrameAuxColumn, flightFrameAuxPlane, flightFrameJetWeight, hij, hStarZero] using
              And.intro (hZero 1) (hZero 1)

theorem flight_frame_aux_real {l : ℝ} (hl : 2 ≤ l) :
    (flightFrameAuxColumn l).map flightFrameFlip = flightFrameAuxColumn l := by
  have hOne : flightFrameFlip (1 : Op) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [flight_frame_flip_apply, one_apply_eq_self, one_apply_eq_self]
    exact flight_frame_J.1.2.2.1 u
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply]
  rcases i with i | ⟨i, r⟩
  · simp [flightFrameAuxColumn]
  · rcases i with i | i
    · cases r <;> simp [flightFrameAuxColumn]
    · cases r with
      | none => by_cases hij : i = j <;> simp [flightFrameAuxColumn, hij, hOne]
      | some r =>
          by_cases hij : i = j <;>
            simp [flightFrameAuxColumn, hij, (flight_frame_band_skew hl r).2.1]

end QG.Scalar.Fields

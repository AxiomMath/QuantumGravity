import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn
import QG.Scalar.Fields.Flight.Columns.FlightFramePowerAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlipStar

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

theorem flight_frame_free_column (hI : IsOpen I) (s : Bool) :
    FlightFrameJetColumn I (1/2) (flightFrameFreeColumn s) (flightFrameFreePlane s) := by
  let a (k : Space3) : ℂ := Real.sqrt ‖k‖
  let b (k : Space3) : ℂ := (a k)⁻¹
  let d (r : Axis) (k : Space3) : ℂ := (k r : ℂ) * Complex.I
  let σ : ℂ := if s then Complex.I else -Complex.I
  obtain ⟨ha, haHom, hb, hbHom⟩ := flight_frame_half_power
  have hP : FlightFramePrincipal I (1/2) (fun _ l => flightFrameP l) (fun _ _ k => a k) a :=
    ⟨_, flight_frame_cut_expansion hI ha haHom (by norm_num), fun _ _ _ _ _ => rfl⟩
  have hQ : FlightFramePrincipal I (-(1/2)) (fun _ l => flightFrameQ l) (fun _ _ k => b k) b :=
    ⟨_, flight_frame_cut_expansion hI hb hbHom (by norm_num), fun _ _ _ _ _ => rfl⟩
  have hD (r : Axis) : FlightFramePrincipal I 1 (fun _ l => flightFrameBandD l r)
      (fun _ _ k => d r k) (d r) :=
    ⟨_, (flight_frame_cut_gradient hI).2 r, fun _ _ _ _ _ => rfl⟩
  have hStars (l : ℝ) (hl : 2 ≤ l) : star (flightFrameP l) = flightFrameP l ∧
      star (flightFrameQ l) = flightFrameQ l ∧ ∀ r, star (flightFrameBandD l r) = -flightFrameBandD l r := by
    obtain ⟨_, hP, hQ, _, _, _, _, _, _, hD⟩ := flight_frame_power_algebra hl
    exact ⟨hP, hQ, hD⟩
  have hPAdj : FlightFramePrincipal I (1/2) (fun _ l => star (flightFrameP l))
      (fun _ _ k => conj (a k)) (fun k => conj (a k)) :=
    hP.congr (fun _ _ l hl => (hStars l hl).1)
      (fun _ _ _ _ _ => Complex.conj_ofReal _) (fun _ _ => Complex.conj_ofReal _)
  have hQAdj : FlightFramePrincipal I (-(1/2)) (fun _ l => star (flightFrameQ l))
      (fun _ _ k => conj (b k)) (fun k => conj (b k)) := by
    have hReal (k : Space3) : conj (b k) = b k := by
      simp only [b, a, map_inv₀, Complex.conj_ofReal]
    exact hQ.congr (fun _ _ l hl => (hStars l hl).2.1)
      (fun _ _ _ k _ => hReal k) (fun k _ => hReal k)
  have hDAdj (r : Axis) : FlightFramePrincipal I 1 (fun _ l => star (flightFrameBandD l r))
      (fun _ _ k => conj (d r k)) (fun k => conj (d r k)) := by
    have hImaginary (k : Space3) : conj (d r k) = (-1) * d r k := by
      simp only [d, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_one_mul]
    refine ((hD r).scale hI (-1)).congr ?_
      (fun _ _ _ k _ => hImaginary k) (fun k _ => hImaginary k)
    intro t ht l hl
    exact ((hStars l hl).2.2 r).trans (neg_one_smul ℂ (flightFrameBandD l r)).symm
  have hZero (e : ℝ) : FlightFramePrincipal I e (fun _ _ => (0 : Op))
      (fun _ _ _ => 0) (fun _ => 0) := .zero hI
  have hStarZero : star (0 : Op) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hZeroAdj (e : ℝ) : FlightFramePrincipal I e (fun _ _ => star (0 : Op))
      (fun _ _ _ => 0) (fun _ => 0) :=
    (hZero e).congr (fun _ _ _ _ => hStarZero) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
  have hValueDegree : (2 : ℝ)⁻¹ - 1 = -(2⁻¹) := by norm_num
  have hDerivativeDegree : (1 : ℝ) + -(1/2) = 1/2 := by norm_num
  have hDerivativeAdjDegree : (-(1/2) : ℝ) + 1 = 1/2 := by norm_num
  intro i j
  rcases i with u | ⟨u, o⟩
  · by_cases hu : u = j
    · cases s <;> simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane, hu, σ, a,
        star_smul, Complex.star_def, map_mul] using
        And.intro (hP.scale hI σ) (hPAdj.scale hI (conj σ))
    · simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane, hu] using
        And.intro (hZero (1/2)) (hZeroAdj (1/2))
  · rcases u with u | u
    · rcases o with _ | r
      · by_cases hu : u = j
        · simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane,
            hu, a, b, hValueDegree] using And.intro hQ hQAdj
        · simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane,
            hu, hValueDegree] using And.intro (hZero (-(1/2))) (hZeroAdj (-(1/2)))
      · by_cases hu : u = j
        · have hForward := (hD r).mul hQ hI
          have hAdjoint := hQAdj.mul (hDAdj r) hI
          rw [hDerivativeDegree] at hForward
          rw [hDerivativeAdjDegree] at hAdjoint
          simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane,
            hu, a, b, d, star_mul, map_mul, Pi.mul_def, mul_comm] using And.intro hForward hAdjoint
        · simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane, hu] using
            And.intro (hZero (1/2)) (hZeroAdj (1/2))
    · cases o
      · simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane,
          hValueDegree] using And.intro (hZero (-(1/2))) (hZeroAdj (-(1/2)))
      · simpa [flightFrameJetWeight, flightFrameFreeColumn, flightFrameFreePlane] using
          And.intro (hZero (1/2)) (hZeroAdj (1/2))

theorem flight_frame_free_flip {l : ℝ} (hl : 2 ≤ l) (s : Bool) :
    (flightFrameFreeColumn s l).map flightFrameFlip = flightFrameFreeColumn (!s) l := by
  obtain ⟨_, _, _, hP, hQ, _, _, _, _, _⟩ := flight_frame_power_algebra hl
  have hD (r : Axis) : flightFrameFlip (flightFrameBandD l r) = flightFrameBandD l r :=
    (flight_frame_band_skew hl r).2.1
  ext i j : 1
  rcases i with u | ⟨u, o⟩
  · by_cases hu : u = j <;> cases s <;>
      simp [flightFrameFreeColumn, hu, flight_frame_flip_scale, hP, Complex.conj_I]
  · rcases u with u | u
    · rcases o with _ | r
      · by_cases hu : u = j <;> simp [flightFrameFreeColumn, hu, hQ]
      · by_cases hu : u = j <;> simp [flightFrameFreeColumn, hu, flight_frame_flip_mul, hQ, hD]
    · cases o <;> simp [flightFrameFreeColumn]

end QG.Scalar.Fields

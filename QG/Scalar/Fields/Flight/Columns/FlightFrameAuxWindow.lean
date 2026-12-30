import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxPrincipal
import QG.Scalar.Fields.Flight.Columns.FlightFrameInverseWindow
import QG.Scalar.Fields.Flight.Columns.FlightFrameInverseDegree
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix

/-! Band-truncated quantization of the real symmetric plane
inverse. The coefficient is even in momentum on the entire
signed chart. -/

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

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameAuxWindow (c : Constants) (H : Space3 → DensityValues)
    (l : ℝ) : AuxMatrix :=
  Matrix.of fun i j => flightFrameInverseWindow (fun x k => flightFramePlaneN c (H x) k i j) l

theorem flight_frame_plane_kn (c : Constants) {P : DensityValues}
    (h : ∃ ψ > (0:ℝ), P.metric = ψ^4 • (1:Mat3)) (k : Space3) (hk : k ≠ 0) :
    flightFramePlaneK c P k * flightFramePlaneN c P k = 1 := by
  obtain ⟨ψ,hψ,hP⟩ := h
  let M := flightFramePlaneMatrix c P (fun i => k i)
  have hn : (fun i => k i) ≠ (0:Axis → ℝ) := fun h => hk (PiLp.ext fun i => congrFun h i)
  have he := Matrix.mul_nonsing_inv M (flight_frame_plane_nonsingular c P hψ hP _ hn)
  apply Matrix.ext
  intro i j
  simpa only [flightFramePlaneK,flightFramePlaneN,Matrix.mul_apply,Matrix.map_apply,
    Matrix.one_apply,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite,Complex.ofReal_one,
    Complex.ofReal_zero,M] using congrArg (fun R : Matrix AuxiliarySlot AuxiliarySlot ℝ =>
      (R i j:ℂ)) he

theorem flight_frame_aux_window (hI : IsOpen I) (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j)) :
    let N := fun t => flightFrameAuxWindow c (H t)
    FlightFrameMatrix I (-2) N (fun t x => flightFramePlaneN c (H t x))
      (flightFramePlaneN c flatValues) ∧
    ∀ t ∈ I, ∀ {l : ℝ}, 2 ≤ l → star (N t l) = N t l ∧ (N t l).map flightFrameFlip = N t l ∧
      ∀ i j, flightFrameBandCut l * N t l i j = N t l i j := by
  intro N
  let F := fun i j t x k => flightFramePlaneN c (H t x) k i j
  have hInv (i j) := flight_frame_inverse_degree c hH i j (hN i j)
  constructor
  · intro i j
    exact (hInv i j).1.inverse_window hI (fun _ _ _ _ _ => Complex.conj_ofReal _)
      (fun _ _ => Complex.conj_ofReal _)
  intro t ht l hl
  have hReal (i j) : star (N t l i j) = N t l i j ∧ flightFrameFlip (N t l i j) = N t l i j ∧
      flightFrameBandCut l * N t l i j = N t l i j := by
    apply (hN i j).inverse_window_real hI ht _ hl
    intro x k hk
    simp only [flightFramePlaneN,Matrix.map_apply,Complex.conj_ofReal,((hInv i j).2 t ht x k hk).1]
  refine ⟨?_,Matrix.ext fun i j => (hReal i j).2.1,fun i j => (hReal i j).2.2⟩
  apply Matrix.ext
  intro i j
  change star (N t l j i) = N t l i j
  rw [(hReal j i).1]
  have hSymm : flightFrameWindowOp (F j i t) l = flightFrameWindowOp (F i j t) l :=
    flight_frame_window_congr (fun x k hk => congrArg Complex.ofReal ((hInv i j).2 t ht x k hk).2.1) l
  change flightFrameInverseWindow (F j i t) l = flightFrameInverseWindow (F i j t) l
  unfold flightFrameInverseWindow
  rw [hSymm]

end QG.Scalar.Fields

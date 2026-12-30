import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxWindow
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxHessian
import QG.Scalar.Fields.Flight.Columns.FlightFrameSolvePrice
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrixFlip

/-! A real symmetric trial inverse on the signed chart. Iteration
controls the actual constraint equation and retains exact support
in the sharp restoration band. -/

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

def flightFrameConstraint (c : Constants) (z : Space3 → Jet)
    (H : Space3 → DensityValues) (m : ℕ) (l : ℝ) : AuxMatrix :=
  flightFrameApproxInverse (flightFrameAuxHessian c z l) (flightFrameAuxWindow c H l) (m+1)

theorem flight_frame_constraint (hI : IsOpen I) (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j)) (m : ℕ) :
    let L := fun t => flightFrameAuxHessian c (z t)
    let S := fun t => flightFrameConstraint c (z t) (H t) m
    FlightFrameMatrix I (-2) S (fun t x => flightFramePlaneN c (H t x))
      (flightFramePlaneN c flatValues) ∧
    (∀ {K : Set E}, IsCompact K → K ⊆ I → ∀ i j,
      FlightFrameApproximation K (2*(m+1)) (fun t l => (1 - L t l * S t l) i j) 0) ∧
    ∀ t ∈ I, ∀ {l : ℝ}, 2 ≤ l → star (S t l) = S t l ∧ (S t l).map flightFrameFlip = S t l ∧
      ∀ u i, flightFrameBandCut l (flightFrameAct (S t l) u i) = flightFrameAct (S t l) u i := by
  intro L S
  have hL := flight_frame_aux_hessian hI hH hz hA
  obtain ⟨hW,hReal⟩ := flight_frame_aux_window hI hH hN
  obtain ⟨hS,hErr⟩ := hL.solve hW hI (fun t ht x => flight_frame_plane_kn c (hH t ht x))
    (flight_frame_plane_kn c (P := flatValues) ⟨1,one_pos,by simp [flatValues]⟩) m
  refine ⟨hS,hErr,?_⟩
  intro t ht l hl
  have hd (x) : 0 < (DensityValues.ofCoords (z t x).1).metric.det := by
    obtain ⟨a,ha⟩ := hz t ht x
    rw [ha]
    exact flight_frame_jet_det (hH t ht x)
  obtain ⟨hJet,hJ⟩ := flight_frame_jet_real hI hA ht hd l
  have hs : star (L t l) = L t l := by
    let D := flightFrameAuxColumn l
    let A := flightFrameJetMatrix c (z t) l
    change Aᴴ = A at hJet
    change (Dᴴ * (A * D))ᴴ = Dᴴ * (A * D)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hJet,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hf : (L t l).map flightFrameFlip = L t l := by
    unfold L flightFrameAuxHessian
    rw [flight_frame_matrix_flip_mul,flight_frame_matrix_flip_mul,
      flight_frame_matrix_flip_star,flight_frame_aux_real hl,hJ]
  obtain ⟨hw,hw',hBand⟩ := hReal t ht hl
  let N := flightFrameAuxWindow c (H t) l
  refine ⟨(flight_frame_solve_algebra _ N (m+1)).2.1 hs hw,
    flight_frame_solve_real _ _ hf hw' _,?_⟩
  intro u i
  let D := ∑ j ∈ Finset.range (m+1), (1 - L t l * N)^j
  change flightFrameBandCut l (flightFrameAct (N * D) u i) = flightFrameAct (N * D) u i
  rw [flight_frame_act_mul,flightFrameAct,map_sum]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (hBand i j) (flightFrameAct D u j)

end QG.Scalar.Fields

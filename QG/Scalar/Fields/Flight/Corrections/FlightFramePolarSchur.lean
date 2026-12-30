import QG.Scalar.Fields.Flight.Corrections.FlightFrameModeEquation
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolarLog
import QG.Scalar.Fields.Flight.Columns.FlightFrameSchur

/-! The inverse logarithmic map and its adjoint diagonalize the
leading symbol of the actual reduced Hessian on the projected range. -/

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

open Boson.TensorTests

local notation "Entries" => Component → ℝ
local notation "Rate" => (Index) → ℝ
local notation "Mat" => Matrix Component Component ℂ

open scoped Matrix

local notation "FreePlane" => Matrix (Index) Component ℂ
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ

private theorem schur_modes (M : Matrix (Index) (Index) ℂ) (D : AuxPlane)
    (N : Matrix AuxiliarySlot AuxiliarySlot ℂ) (F : Bool → FreePlane)
    (U V : Bool → Mat) :
    flightFrameSchur M D N (∑ s, F s * U s) (∑ b, F b * V b) =
      ∑ s, ∑ b, (U s)ᴴ * flightFrameSchur M D N (F s) (F b) * V b := by
  simp only [flightFrameSchur,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,
    Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

theorem flight_frame_polar_schur (c : Constants) (z : Space3 → Jet) (x : Space3)
    (H : DensityValues) (hψ : 0 < flightFrameRoot H)
    (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) (hz : z x = (H.coords,A.entry))
    {k : Space3} (hk : k ≠ 0) (s b : Bool) :
    let ψ := flightFrameRoot H
    (∑ u, ∑ v, flightFramePolar ψ k s u *
        flightFramePlaneReduced c z (fun _ => H) u v x k * flightFramePolar ψ k v b) =
      if s = b then
        (2 * flightFrameCone H (flightFramePolarity b • k)) • flightFrameProjector k else 0 := by
  intro ψ
  let M := flightFrameJetPrincipal c z x
  let D := flightFrameAuxPlane k
  let N := flightFramePlaneN c H k
  have h := schur_modes M D N (fun u => flightFrameFreePlane u k)
    (fun u => flightFramePolar ψ k u s) (fun v => flightFramePolar ψ k v b)
  have hs (u) : (flightFramePolar ψ k u s)ᴴ = flightFramePolar ψ k s u :=
    (flight_frame_polar_projector ψ k u s).2.2
  simp only [hs] at h
  refine h.symm.trans ?_
  obtain ⟨hD,hF⟩ := flight_frame_mode_equation c z x H hψ hH A hz hk
  change flightFrameSchur M D N (flightFrameModes ψ k s) (flightFrameModes ψ k b) = _
  unfold flightFrameSchur
  rw [hD b,Matrix.mul_zero,Matrix.mul_zero,sub_zero,hF s b]

end QG.Scalar.Fields

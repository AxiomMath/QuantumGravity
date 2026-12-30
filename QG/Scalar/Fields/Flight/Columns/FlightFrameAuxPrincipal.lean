import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetPlane
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn

/-! In the constraint row the factors −i and i cancel. The
remaining matrix is precisely the real plane form used in the
pointwise solve, extended complex linearly. -/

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

def flightFramePlaneK (c : Constants) (H : DensityValues) (k : Space3) : AuxValues :=
  (flightFramePlaneMatrix c H (fun i => k i)).map Complex.ofReal

def flightFramePlaneN (c : Constants) (H : DensityValues) (k : Space3) : AuxValues :=
  (flightFramePlaneMatrix c H (fun i => k i))⁻¹ |>.map Complex.ofReal

private theorem aux_contract (k : Space3) (a : AuxiliarySlot) (f : (Index) → ℂ) :
    (∑ i, flightFrameAuxPlane k i a * f i) = f (.inr (.inr a,none)) +
      ∑ b, (k b:ℂ) * Complex.I * f (.inr (.inr a,some b)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_option,flightFrameAuxPlane,Matrix.of_apply,zero_mul,Finset.sum_const_zero,zero_add,
    ite_mul,one_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i b =>
    if i = a then (k b:ℂ)*Complex.I*f (.inr (.inr i,some b)) else 0)]
  simp

private theorem aux_dual (k : Space3) (a : AuxiliarySlot) (f : (Index) → ℂ) :
    (∑ i, conj (flightFrameAuxPlane k i a) * f i) = f (.inr (.inr a,none)) +
      ∑ b, (k b:ℂ) * (-Complex.I) * f (.inr (.inr a,some b)) := by
  simpa only [map_sum,map_mul,map_add,starRingEnd_self_apply,Complex.conj_ofReal,
      Complex.conj_I] using congrArg conj (aux_contract k a (fun i => conj (f i)))

theorem flight_frame_aux_principal (c : Constants) {z : Space3 → Jet} (x k : Space3)
    {H : DensityValues} (h : 0 < H.metric.det) {A : DensityRates}
    (hz : z x = (H.coords,A.entry)) :
    let D := flightFrameAuxPlane k
    Dᴴ * (flightFrameJetPrincipal c z x * D) = flightFramePlaneK c H k := by
  intro D
  let M := flightFrameJetPrincipal c z x
  let r (a : AuxiliarySlot) (b : Option Axis) : Index := .inr (.inr a,b)
  have hr (a : AuxiliarySlot) (i : Index) : M (r a none) i = 0 ∧ M i (r a none) = 0 := by
    simp [M,r,flightFrameJetPrincipal,flightFrameJetWeight]
  have hEntry (u v : AuxiliarySlot) (a b : Axis) :
      M (r u (some a)) (r v (some b)) =
      (flightFrameJetEntry c (fun _ => (H.coords,A.entry)) (r u (some a)) (r v (some b)) 0:ℂ) := by
    simp only [M,r,flightFrameJetPrincipal,flightFrameJetWeight,zero_add,ite_true,Matrix.of_apply,
      flightFrameJetEntry,hz]
  have hCol (i : Index) (j : AuxiliarySlot) :
      (M * D) i j = ∑ b, (k b:ℂ) * Complex.I * M i (r j (some b)) := by
    rw [Matrix.mul_apply]
    simp_rw [mul_comm (M i _)]
    rw [aux_contract k j (M i)]
    rw [(hr j i).2,zero_add]
  apply Matrix.ext
  intro i j
  change (Dᴴ * (M * D)) i j = (flightFramePlaneMatrix c H (fun a => k a) i j:ℂ)
  have hz' : (M * D) (r i none) j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [(hr i u).1,zero_mul]
  rw [Matrix.mul_apply]
  exact (aux_dual k i (fun u => (M * D) u j)).trans (by
    rw [hz',zero_add,← flight_frame_jet_plane c h A k i j]
    simp only [hCol,Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hEntry i j a b,← mul_assoc,← mul_assoc]
    dsimp only [r]
    ring_nf
    simp [Complex.I_sq])

end QG.Scalar.Fields

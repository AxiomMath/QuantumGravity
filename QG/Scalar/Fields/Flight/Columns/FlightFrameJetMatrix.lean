import QG.Scalar.Fields.Flight.Corrections.FlightFramePrincipal
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetFlat
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlipStar

/-! The band restoration puts one factor l⁻² on each value
index. Flat value entries vanish, so this factor can be absorbed
at the correct homogeneous degree with zero leading term. -/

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

def flightFrameJetScale (l : ℝ) (i : Index) : ℂ :=
  ((l:ℂ)⁻¹)^(2*flightFrameJetWeight i)

def flightFrameJetMatrix (c : Constants) (z : Space3 → Jet) (l : ℝ) : Matrix (Index) (Index) (Op) :=
  Matrix.of fun i j => (flightFrameJetScale l i * flightFrameJetScale l j) •
    flightFramePositionOp (fun x => (flightFrameJetEntry c z i j x : ℂ))

def flightFrameJetPrincipal (c : Constants) (z : Space3 → Jet) (x : Space3) :
    Matrix (Index) (Index) ℂ :=
  Matrix.of fun i j => if flightFrameJetWeight i + flightFrameJetWeight j = 0
    then (flightFrameJetEntry c z i j x : ℂ) else 0

theorem flight_frame_jet_matrix {c : Constants} {z : E → Space3 → Jet}
    (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) (i j : Index) :
    let z₀ := fun _ : Space3 => (flatValues.coords,(0 : RateIndex → ℝ))
    let v := flightFrameJetWeight i + flightFrameJetWeight j
    FlightFramePrincipal I v (fun t l => flightFrameJetMatrix c (z t) l i j)
      (fun t x _ => flightFrameJetPrincipal c (z t) x i j)
      (fun _ => flightFrameJetPrincipal c z₀ 0 i j) := by
  intro z₀ v
  let P := fun (t : E) (_ : ℝ) => flightFramePositionOp (fun x => (flightFrameJetEntry c (z t) i j x:ℂ))
  let S := fun (t : E) (x _ : Space3) => (flightFrameJetEntry c (z t) i j x:ℂ)
  have h : FlightFramePrincipal I 0 P S (fun _ => (flightFrameJetEntry c z₀ i j 0:ℂ)) :=
    ⟨_,(hA i j).expansion hI,fun _ _ _ _ _ => rfl⟩
  have he (t : E) (l : ℝ) :
      flightFrameJetMatrix c (z t) l i j = ((l:ℂ)⁻¹)^(2*v) • P t l := by
    simp only [v,flightFrameJetMatrix,Matrix.of_apply,flightFrameJetScale,Nat.mul_add,pow_add,P]
  by_cases hv : v = 0
  · simp only [he,hv,Nat.mul_zero,pow_zero,one_smul,Nat.cast_zero]
    refine h.congr (fun _ _ _ _ => rfl) ?_ ?_
    · intro t _ x _ _
      exact ite_eq_left hv
    intro k _
    exact ite_eq_left hv
  have hf := flight_frame_jet_flat c i j (Nat.pos_of_ne_zero hv)
  change flightFrameJetEntry c z₀ i j 0 = 0 at hf
  rw [hf] at h
  simp only [Complex.ofReal_zero] at h
  have hd := h.delay (m := v) (Nat.pos_of_ne_zero hv)
  rw [zero_add] at hd
  refine hd.congr (fun t _ l _ => he t l) ?_ ?_
  · intro t _ x _ _
    exact ite_eq_right hv
  intro k _
  exact ite_eq_right hv

theorem flight_frame_jet_real {c : Constants} {z : E → Space3 → Jet}
    (hI : IsOpen I) (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    {t : E} (ht : t ∈ I) (h : ∀ x, 0 < (DensityValues.ofCoords (z t x).1).metric.det)
    (l : ℝ) :
    let H := flightFrameJetMatrix c (z t) l
    star H = H ∧ H.map flightFrameFlip = H := by
  intro H
  have hEntry (i j : Index) :
      let A := flightFramePositionOp (fun x => (flightFrameJetEntry c (z t) i j x : ℂ))
      star A = A ∧ flightFrameFlip A = A := by
    obtain ⟨C,_,hC⟩ := (hA i j).multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨hs,_,hB,_⟩ := hC t (mem_singleton _)
    exact flight_frame_real_position hs.continuous.measurable (M := C)
      fun x => (Complex.norm_real _).symm.trans_le (hB x)
  have hScale (i : Index) : conj (flightFrameJetScale l i) = flightFrameJetScale l i := by
    simp only [flightFrameJetScale,map_pow,map_inv₀,Complex.conj_ofReal]
  constructor
  · apply Matrix.ext
    intro i j
    have hs (x : Space3) := flight_frame_jet_symmetry c (h x) j i
    change star (H j i) = H i j
    simp only [H,flightFrameJetMatrix,Matrix.of_apply,star_smul,Complex.star_def,
      map_mul,hScale,(hEntry i j).1,hs,mul_comm (flightFrameJetScale l j)]
  apply Matrix.ext
  intro i j
  change flightFrameFlip (H i j) = H i j
  simp only [H,flightFrameJetMatrix,Matrix.of_apply,flight_frame_flip_scale,
    map_mul,hScale,(hEntry i j).2]

end QG.Scalar.Fields

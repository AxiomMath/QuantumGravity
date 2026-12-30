import QG.Scalar.Fields.Flight.Columns.FlightFrameAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection
import QG.Scalar.Fields.Flight.Columns.FlightFramePowerAlgebra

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

open Boson.TensorTests

def flightFrameScreenOp : Block :=
  Matrix.of fun i j => flightFrameMomentumOp (fun k => screenCoordinate j k i)

open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks
open private screenCoordinate_conj screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private star_of_pairing from QG.Scalar.Fields.Flight.Columns.FlightFramePowerAlgebra

theorem flight_frame_screen_op {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (u : Slots) :
    flightFrameAct flightFrameScreenOp u = U (V u) := by
  funext i
  exact (flight_frame_slot_projection hU hV u i).symm


theorem flight_frame_screen_op_commute {l : ℝ} (hl : 2 ≤ l) (u : Slots) (i : Component) :
    let S := flightFrameAct flightFrameScreenOp
    S (fun j => flightFrameP l (u j)) i = flightFrameP l (S u i) ∧
    S (fun j => flightFrameQ l (u j)) i = flightFrameQ l (S u i) ∧
    S (fun j => flightFrameBandCut l (u j)) i = flightFrameBandCut l (S u i) := by
  intro S
  have hComm {a : Space3 → ℂ} {M : ℝ} (ha : Measurable a) (hM : ∀ k, ‖a k‖ ≤ M)
      (v : Slots) (b : Component) :
      S (fun j => flightFrameMomentumOp a (v j)) b = flightFrameMomentumOp a (S v b) := by
    change (∑ j, flightFrameMomentumOp (fun k => screenCoordinate j k b)
      (flightFrameMomentumOp a (v j))) = flightFrameMomentumOp a
        (∑ j, flightFrameMomentumOp (fun k => screenCoordinate j k b) (v j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hm, ⟨C, hC⟩, _, _, _⟩ := flight_frame_band_screen j b
    let s : Space3 → ℂ := fun k => screenCoordinate j k b
    change (flightFrameMomentumOp s ∘L flightFrameMomentumOp a) (v j) =
      (flightFrameMomentumOp a ∘L flightFrameMomentumOp s) (v j)
    rw [flight_frame_momentum_mul (f := s) hm hC ha hM,
      flight_frame_momentum_mul (g := s) ha hM hm hC, mul_comm s a]
  obtain ⟨ha, haHom, hb, hbHom⟩ := flight_frame_half_power
  obtain ⟨_, _, hP⟩ := flight_frame_cut_power ha haHom (by norm_num)
  obtain ⟨_, _, hQ⟩ := flight_frame_cut_power hb hbHom (by norm_num)
  have hPComm (v : Slots) : S (fun j => flightFrameP l (v j)) i = flightFrameP l (S v i) :=
    hComm (hP l hl).1 (hP l hl).2.1 v i
  have hQComm (v : Slots) : S (fun j => flightFrameQ l (v j)) i = flightFrameQ l (S v i) :=
    hComm (hQ l hl).1 (hQ l hl).2.1 v i
  refine ⟨hPComm u, hQComm u, ?_⟩
  obtain ⟨_, _, _, _, _, hPQ, _, _, _, _⟩ := flight_frame_power_algebra hl
  rw [← hPQ]
  change S (fun j => flightFrameP l (flightFrameQ l (u j))) i = flightFrameP l (flightFrameQ l (S u i))
  rw [hPComm, hQComm]


theorem flight_frame_screen_op_exact :
    star flightFrameScreenOp = flightFrameScreenOp ∧
    flightFrameScreenOp.map flightFrameFlip = flightFrameScreenOp ∧
    flightFrameScreenOp * flightFrameScreenOp = flightFrameScreenOp := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change star (flightFrameMomentumOp (fun k => screenCoordinate i k j)) =
      flightFrameMomentumOp (fun k => screenCoordinate j k i)
    obtain ⟨hm, ⟨C, hC⟩, _, _, _⟩ := flight_frame_band_screen i j
    have hSymbol : (fun k => conj (screenCoordinate i k j)) = fun k => screenCoordinate j k i :=
      funext fun k => (screenCoordinate_conj i j k).trans (screenCoordinate_symmetric i j k)
    apply star_of_pairing
    intro u v
    simpa only [hSymbol] using flight_frame_momentum_adjoint hm hC u v
  · apply Matrix.ext
    intro i j
    change flightFrameFlip (flightFrameMomentumOp (fun k => screenCoordinate j k i)) =
      flightFrameMomentumOp (fun k => screenCoordinate j k i)
    obtain ⟨hm, ⟨C, hC⟩, _, _, _⟩ := flight_frame_band_screen j i
    have hSymbol : (fun k => conj (screenCoordinate j (-k) i)) = fun k => screenCoordinate j k i :=
      funext (screenCoordinate_conj_neg j i)
    apply ContinuousLinearMap.ext
    intro u
    rw [flight_frame_flip_apply]
    simpa only [hSymbol, flight_frame_J.1.2.2.1] using
      flight_frame_momentum_mate hm hC flight_frame_J.1.1 (flightFrameJ u)
  · obtain ⟨U, V, hU, hV, hVU⟩ := flight_frame_slots
    have hId (u : Slots) : flightFrameAct (flightFrameScreenOp * flightFrameScreenOp) u =
        flightFrameAct flightFrameScreenOp u := by
      rw [flight_frame_act_mul, flight_frame_screen_op hU hV (flightFrameAct flightFrameScreenOp u),
        flight_frame_screen_op hU hV u, hVU]
    apply Matrix.ext
    intro i j
    apply ContinuousLinearMap.ext
    intro v
    let u : Slots := fun k => if k = j then v else 0
    have hSingle (A : Block) : flightFrameAct A u i = A i j v := by
      rw [flightFrameAct, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [u]
      · intro k _ hkj
        simp [u, hkj]
    simpa only [hSingle] using congrFun (hId u) i

end QG.Scalar.Fields

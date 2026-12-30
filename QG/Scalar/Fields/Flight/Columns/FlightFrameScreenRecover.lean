import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenOp
import QG.Scalar.Fields.Flight.Columns.FlightFramePowerRecover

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
open private radial_screen_coordinate_norm_le_one from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorSymbol

theorem flight_frame_screen_recover :
    ∃ C ≥ (1:ℝ), ∀ {l L : ℝ}, 2 ≤ l → 0 ≤ L → ∀ u v : Slots,
    (∀ i, ‖u i - flightFrameBandCut l (u i)‖ ≤ L) →
    (∀ i, ‖v i - flightFrameBandCut l (v i)‖ ≤ L) →
    (∀ (s : Bool) (i : Component), ‖flightFrameAct flightFrameScreenOp (fun j =>
      (if s then -Complex.I else Complex.I) • flightFrameP l (u j) +
        ((l:ℂ)⁻¹)^2 • flightFrameQ l (v j)) i‖ ≤ L) →
    (∀ i, ‖flightFrameAct flightFrameScreenOp u i‖ ≤ C*l^4*L) ∧
    (∀ i, ‖flightFrameAct flightFrameScreenOp v i‖ ≤ C*l^4*L) := by
  obtain ⟨D, hD, hRecover⟩ := flight_frame_power_recover
  let K : ℝ := Fintype.card Component
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨D + K, hD.trans (le_add_of_nonneg_right hK), ?_⟩
  intro l L hl hL u v hu hv hTest
  let S := flightFrameAct flightFrameScreenOp
  have hAdd (x y : Slots) : S (x+y) = S x + S y :=
    (flight_frame_act_linear flightFrameScreenOp x y 1).1
  have hSmul (z : ℂ) (x : Slots) : S (z • x) = z • S x :=
    (flight_frame_act_linear flightFrameScreenOp x 0 z).2
  have hSigns (i : Component) (s : Bool) :
      ‖(if s then -Complex.I else Complex.I) • flightFrameP l (S u i) +
        ((l:ℂ)⁻¹)^2 • flightFrameQ l (S v i)‖ ≤ L := by
    have h := hTest s i
    change ‖S ((if s then -Complex.I else Complex.I) • (fun j => flightFrameP l (u j)) +
      ((l:ℂ)⁻¹)^2 • (fun j => flightFrameQ l (v j))) i‖ ≤ L at h
    have hPu : S (fun j => flightFrameP l (u j)) i = flightFrameP l (S u i) :=
      (flight_frame_screen_op_commute hl u i).1
    have hQv : S (fun j => flightFrameQ l (v j)) i = flightFrameQ l (S v i) :=
      (flight_frame_screen_op_commute hl v i).2.1
    rw [hAdd, hSmul, hSmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hPu, hQv] at h
    exact h
  have hEntry (i j : Component) : ‖flightFrameScreenOp i j‖ ≤ 1 :=
    (flight_frame_momentum_op (measurable_screenCoordinate j i)
      (fun k => radial_screen_coordinate_norm_le_one k j i)).1
  have hScreen (w : Slots) (hw : ∀ j, ‖w j‖ ≤ L) (i : Component) : ‖S w i‖ ≤ K * L := by
    change ‖∑ j, flightFrameScreenOp i j (w j)‖ ≤ K * L
    calc
      _ ≤ ∑ j, ‖flightFrameScreenOp i j (w j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Component, L := Finset.sum_le_sum fun j _ =>
        ((flightFrameScreenOp i j).le_opNorm (w j)).trans (by
          simpa only [one_mul] using mul_le_mul (hEntry i j) (hw j) (norm_nonneg _) zero_le_one)
      _ = K * L := by simp [K, nsmul_eq_mul]
  have hL4 : 1 ≤ l^4 := one_le_pow₀ (by linarith)
  have hScaled : K * L ≤ K * l^4 * L := by
    apply mul_le_mul_of_nonneg_right _ hL
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL4 hK
  have hRestore (w : Slots) (hw : ∀ j, ‖w j - flightFrameBandCut l (w j)‖ ≤ L)
      (i : Component) (hCut : ‖flightFrameBandCut l (S w i)‖ ≤ D*l^4*L) :
      ‖S w i‖ ≤ (D+K)*l^4*L := by
    let Cw : Slots := fun j => flightFrameBandCut l (w j)
    have hCComm : S Cw i = flightFrameBandCut l (S w i) :=
      (flight_frame_screen_op_commute hl w i).2.2
    have hSub : S w i - flightFrameBandCut l (S w i) = S (w - Cw) i := by
      rw [← hCComm]
      apply sub_eq_iff_eq_add.mpr
      rw [← Pi.add_apply, ← hAdd, sub_add_cancel]
    calc
      ‖S w i‖ = ‖(S w i - flightFrameBandCut l (S w i)) + flightFrameBandCut l (S w i)‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖S w i - flightFrameBandCut l (S w i)‖ + ‖flightFrameBandCut l (S w i)‖ := norm_add_le _ _
      _ ≤ K * L + D*l^4*L := by
        rw [hSub]
        exact add_le_add (hScreen (w - Cw) hw i) hCut
      _ ≤ K*l^4*L + D*l^4*L := add_le_add hScaled le_rfl
      _ = (D+K)*l^4*L := by rw [add_mul, add_mul, add_comm (D*l^4*L)]
  have hCut (i : Component) := hRecover hl hL (S u i) (S v i) (hSigns i)
  exact ⟨fun i => hRestore u hu i (hCut i).1, fun i => hRestore v hv i (hCut i).2⟩

end QG.Scalar.Fields

import QG.Scalar.Fields.Flight.Columns.FlightFrameReducedBand
import QG.Scalar.Fields.Flight.Columns.FlightFrameCandidate
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

def flightFrameDynamic (R : Bool → Bool → Block) (s : Bool) : Block :=
  (-Complex.I / 2) • (S * R false s * S)

private theorem frame_defect_cost_of_rows {l : ℝ} (hl : 2 ≤ l)
    (R : Bool → Bool → Block) (v w : Slots)
    (hv : flightFrameAct S v = v) (hw : flightFrameAct S w = w)
    (hRealR : ∀ a b, (R a b).map flightFrameFlip = R (!a) (!b))
    (hBand : ∀ (b : Bool) (u : Slots) (j : Component),
      flightFrameBandCut l (flightFrameAct (R false b) u j) = flightFrameAct (R false b) u j)
    (s : Bool) (i : Component) :
    ‖flightFrameDefect R l v w s i‖ ≤
      2 * ‖(flightFrameRealAct (flightFrameDynamic R) v - ((l : ℂ)⁻¹)^2 • w) i‖ := by
  let C := flightFrameBandCut l
  let J (u : Slots) : Slots := fun j => flightFrameJ (u j)
  let q : ℂ := ((l : ℂ)⁻¹)^2
  let g := flightFrameRealAct (R false) v
  let e := flightFrameRealAct (flightFrameDynamic R) v - q • w
  have hvJ : flightFrameAct S (J v) = J v := by
    rw [show flightFrameAct S (J v) = J (flightFrameAct S v) from flight_frame_screen_flip v, hv]
  have hScreenMul (b : Bool) (u : Slots) (hu : flightFrameAct S u = u) :
      flightFrameAct (S * R false b * S) u =
        flightFrameAct S (flightFrameAct (R false b) u) := by
    rw [Matrix.mul_assoc, flight_frame_act_mul, flight_frame_act_mul, hu]
  have hDynamic : flightFrameRealAct (flightFrameDynamic R) v =
      (-Complex.I / 2) • flightFrameAct S g := by
    change flightFrameAct (flightFrameDynamic R false) v +
        flightFrameAct (flightFrameDynamic R true) (J v) =
      (-Complex.I / 2) • flightFrameAct S
        (flightFrameAct (R false false) v + flightFrameAct (R false true) (J v))
    simp only [flightFrameDynamic, flight_frame_act_smul, hScreenMul false v hv,
      hScreenMul true (J v) hvJ, (flight_frame_act_linear S _ _ 1).1, smul_add]
  have hG : (fun j => C (g j)) = g := by
    funext j
    change C (flightFrameAct (R false false) v j + flightFrameAct (R false true) (J v) j) =
      flightFrameAct (R false false) v j + flightFrameAct (R false true) (J v) j
    rw [map_add, hBand, hBand]
  have hScreenBand (u : Slots) :
      flightFrameAct S (fun j => C (u j)) i = C (flightFrameAct S u i) :=
    (flight_frame_screen_op_commute hl u i).2.2
  have hCG : C (flightFrameAct S g i) = flightFrameAct S g i := by
    rw [← hScreenBand, hG]
  have hSub (u x : Slots) :
      flightFrameAct S (u - x) i = flightFrameAct S u i - flightFrameAct S x i := by
    simp only [flightFrameAct, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  have hScalar : (2 * Complex.I) * (-Complex.I / 2) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  have hError : e i = (-Complex.I / 2) • flightFrameAct S g i - q • w i :=
    congrArg (fun x : Slots => (x - q • w) i) hDynamic
  have hCutError : C (e i) = (-Complex.I / 2) • flightFrameAct S g i - q • C (w i) :=
    (congrArg (fun u : FourierLp => C u) hError).trans
      ((C.map_sub _ _).trans (congrArg₂ (fun a b : FourierLp => a - b)
        ((C.map_smul _ _).trans (congrArg (fun u : FourierLp => (-Complex.I / 2) • u) hCG))
        (C.map_smul q (w i))))
  have hFalse : flightFrameDefect R l v w false i = (2 * Complex.I) • C (e i) := by
    let W : Slots := fun j => C (w j)
    have hCW : flightFrameAct S W i = C (w i) :=
      (hScreenBand w).trans (congrArg (fun u : Slots => C (u i)) hw)
    have hScale : flightFrameAct S ((2 * Complex.I * q) • W) i =
        (2 * Complex.I * q) • flightFrameAct S W i :=
      congrFun (flight_frame_act_linear S W w (2 * Complex.I * q)).2 i
    have hFactor : (2 * Complex.I) • ((-Complex.I / 2) • flightFrameAct S g i) =
        flightFrameAct S g i :=
      (smul_smul _ _ _).trans ((congrArg (fun a : ℂ => a • flightFrameAct S g i) hScalar).trans
        (one_smul ℂ (flightFrameAct S g i)))
    calc
      _ = flightFrameAct S (g - (2 * Complex.I * q) • W) i := rfl
      _ = flightFrameAct S g i - flightFrameAct S ((2 * Complex.I * q) • W) i := hSub _ _
      _ = flightFrameAct S g i - (2 * Complex.I * q) • C (w i) :=
        congrArg (fun u : FourierLp => flightFrameAct S g i - u)
          (hScale.trans (congrArg (fun u : FourierLp => (2 * Complex.I * q) • u) hCW))
      _ = (2 * Complex.I) • ((-Complex.I / 2) • flightFrameAct S g i - q • C (w i)) :=
        ((smul_sub _ _ _).trans (congrArg₂ (fun a b : FourierLp => a - b)
          hFactor (smul_smul (2 * Complex.I) q (C (w i))))).symm
      _ = (2 * Complex.I) • C (e i) :=
        congrArg (fun u : FourierLp => (2 * Complex.I) • u) hCutError.symm
  have hFlip (b : Bool) (u : Slots) (j : Component) :
      flightFrameJ (flightFrameAct (R false b) u j) =
        flightFrameAct (R true (!b)) (J u) j := by
    have h : (R false b).map flightFrameFlip = R true (!b) := hRealR false b
    exact (flight_frame_act_flip (R false b) u j).trans
      (congrArg (fun A : Block => flightFrameAct A (J u) j) h)
  have hJC (u : FourierLp) : flightFrameJ (C u) = C (flightFrameJ u) := by
    have h := congrArg (fun (A : Op) => A (flightFrameJ u)) (flight_frame_band_self hl).2.1
    simpa only [flight_frame_flip_apply, flight_frame_J.1.2.2.1] using h
  have hConj : conj (2 * Complex.I * q) = 2 * (-Complex.I) * q := by
    simp only [q, map_mul, Complex.conj_ofNat, Complex.conj_I, map_pow, map_inv₀, Complex.conj_ofReal]
  have hJJ : J (J v) = v := funext fun j => flight_frame_J.1.2.2.1 (v j)
  have hRow (j : Component) :
      flightFrameJ (g j) =
        flightFrameAct (R true false) v j + flightFrameAct (R true true) (J v) j := by
    change flightFrameJ (flightFrameAct (R false false) v j +
      flightFrameAct (R false true) (J v) j) = _
    have hRowFalse : flightFrameJ (flightFrameAct (R false true) (J v) j) =
        flightFrameAct (R true false) v j :=
      (hFlip true (J v) j).trans
        (congrArg (fun u : Slots => flightFrameAct (R true false) u j) hJJ)
    exact ((map_add flightFrameJ _ _).trans
      (congrArg₂ (fun a b : FourierLp => a + b) (hFlip false v j) hRowFalse)).trans
      (add_comm _ _)
  have hTrue : flightFrameDefect R l v w true i =
      flightFrameJ (flightFrameDefect R l v w false i) := by
    let f : Slots := g - (2 * Complex.I * q) • (fun j => C (w j))
    have hScreenJ : flightFrameAct S (J f) i = J (flightFrameAct S f) i :=
      congrFun (flight_frame_screen_flip f) i
    change flightFrameAct S (fun j =>
        (flightFrameAct (R true false) v j + flightFrameAct (R true true) (J v) j) -
          (2 * (-Complex.I) * q) • C (J w j)) i = J (flightFrameAct S f) i
    refine Eq.trans ?_ hScreenJ
    apply congrArg (fun u => flightFrameAct S u i)
    funext j
    change _ = flightFrameJ (g j - (2 * Complex.I * q) • C (w j))
    exact ((map_sub flightFrameJ _ _).trans (congrArg₂ (fun a b : FourierLp => a - b)
      (hRow j) ((flight_frame_J.2 _ _).trans
        (congrArg₂ (fun a : ℂ => fun u : FourierLp => a • u) hConj (hJC (w j)))))).symm
  have hTwo : ‖(2 : ℂ)‖ = 2 := Complex.norm_natCast 2
  have hNorm : ‖(2 : ℂ) * Complex.I‖ = 2 :=
    (norm_mul _ _).trans ((congrArg (‖(2 : ℂ)‖ * ·) Complex.norm_I).trans
      ((mul_one _).trans hTwo))
  have hCost : ‖flightFrameDefect R l v w false i‖ ≤ 2 * ‖e i‖ := by
    calc
      _ = ‖(2 * Complex.I) • C (e i)‖ := congrArg (fun u : FourierLp => ‖u‖) hFalse
      _ = ‖(2 : ℂ) * Complex.I‖ * ‖C (e i)‖ := norm_smul _ _
      _ = 2 * ‖C (e i)‖ := congrArg (· * ‖C (e i)‖) hNorm
      _ ≤ 2 * ‖e i‖ :=
        mul_le_mul_of_nonneg_left (flight_frame_cut_contraction hl (e i)) (by norm_num)
  change ‖flightFrameDefect R l v w s i‖ ≤ 2 * ‖e i‖
  cases s
  · exact hCost
  · have h := (congrArg (fun u : FourierLp => ‖u‖) hTrue).trans (flight_frame_J.1.2.2.2 _)
    exact h.le.trans hCost

theorem flight_frame_defect_cost (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) {l : ℝ} (hl : 2 ≤ l) (v w : Slots) (hv : flightFrameAct S v = v) (hw : flightFrameAct S w = w)
    (hReal : ∀ a b, (flightFrameReduced c z H m a b l).map flightFrameFlip =
        flightFrameReduced c z H m (!a) (!b) l)
    (s : Bool) (i : Component) :
    let R := fun a b => flightFrameReduced c z H m a b l
    ‖flightFrameDefect R l v w s i‖ ≤
      2 * ‖(flightFrameRealAct (flightFrameDynamic R) v - ((l:ℂ)⁻¹)^2 • w) i‖ := by
  intro R
  exact frame_defect_cost_of_rows hl R v w hv hw hReal
    (fun b u j => flight_frame_reduced_band c z H m false b hl u j) s i

end QG.Scalar.Fields

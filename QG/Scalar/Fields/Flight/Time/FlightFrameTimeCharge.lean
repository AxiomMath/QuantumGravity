import QG.Scalar.Fields.Flight.Columns.FlightFrameChargePrice
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrixFlip

/-! A screened correction for both signs of the forced charge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

private theorem timeCharge_free_band {l : ℝ} (hl : 2 ≤ l) (s : Bool)
    (Y : (Index) → FourierLp) (j : Component) :
    flightFrameBandCut l (flightFrameAct (flightFrameFreeColumn s l)ᴴ Y j) =
      flightFrameAct (flightFrameFreeColumn s l)ᴴ Y j := by
  obtain ⟨_, hP, hQ, _, _, _, _, hCP, hCQ, _⟩ := flight_frame_power_algebra hl
  let C := flightFrameBandCut l
  have hBandP (v : FourierLp) : C (flightFrameP l v) = flightFrameP l v :=
    congrArg (fun A : FourierLp →L[ℂ] FourierLp => A v) hCP
  have hBandQ (v : FourierLp) : C (flightFrameQ l v) = flightFrameQ l v :=
    congrArg (fun A : FourierLp →L[ℂ] FourierLp => A v) hCQ
  have hStarZero : star (0 : FourierLp →L[ℂ] FourierLp) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hEntry (i : Index) (v : FourierLp) :
      C ((flightFrameFreeColumn s l)ᴴ j i v) = (flightFrameFreeColumn s l)ᴴ j i v := by
    change C (star (flightFrameFreeColumn s l i j) v) = star (flightFrameFreeColumn s l i j) v
    rcases i with a | ⟨a, r⟩
    · by_cases h : a = j
      · cases s <;> simp [flightFrameFreeColumn, h, star_smul, hP, hBandP]
      · simp [flightFrameFreeColumn, h, hStarZero]
    · rcases a with a | a
      · cases r with
        | none =>
          by_cases h : a = j
          · simp [flightFrameFreeColumn, h, hQ, hBandQ]
          · simp [flightFrameFreeColumn, h, hStarZero]
        | some r =>
          by_cases h : a = j
          · simp only [flightFrameFreeColumn, Matrix.of_apply, h, ite_true, star_mul, hQ]
            exact hBandQ _
          · simp [flightFrameFreeColumn, h, hStarZero]
      · cases r <;> simp [flightFrameFreeColumn, hStarZero]
  change C (flightFrameAct (flightFrameFreeColumn s l)ᴴ Y j) = _
  simp only [flightFrameAct, map_sum, hEntry]

def flightFrameTimeCharge (V : In) (l : ℝ) (Y : (Index) → FourierLp) : amplitudeSpace :=
  V ((-Complex.I/2) • flightFrameAct (flightFrameFreeColumn false l)ᴴ Y)

theorem flight_frame_time_charge {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {l : ℝ} (hl : 2 ≤ l) (Y : (Index) → FourierLp) (hY : ∀ i, flightFrameJ (Y i) = Y i) :
    ∀ s, flightFrameCharge l Y (U ((l^2 : ℝ) • flightFrameTimeCharge V l Y)) s = 0 := by
  let C := flightFrameBandCut l
  let S := flightFrameAct flightFrameScreenOp
  let F (s : Bool) := flightFrameAct (flightFrameFreeColumn s l)ᴴ Y
  let w := U ((l^2 : ℝ) • flightFrameTimeCharge V l Y)
  let α (s : Bool) : ℂ := (l : ℂ)^2 * (if s then Complex.I/2 else -Complex.I/2)
  let β (s : Bool) : ℂ := 2 * (if s then -Complex.I else Complex.I) * ((l : ℂ)⁻¹)^2
  have hScale (z : ℂ) (v : Slots) : S (z • v) = z • S v :=
    (flight_frame_act_linear flightFrameScreenOp v v z).2
  have hSub (v u : Slots) : S (v - u) = S v - S u := by
    funext i
    simp only [S, flightFrameAct, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  have hIdem (v : Slots) : S (S v) = S v := by
    simp only [S, ← flight_frame_act_mul, flight_frame_screen_op_exact.2.2]
  have hBand (s : Bool) (i : Component) : C (S (F s) i) = S (F s) i := by
    rw [← (flight_frame_screen_op_commute hl (F s) i).2.2]
    exact congrFun (congrArg S (funext (timeCharge_free_band hl s Y))) i
  have hW : w = α false • S (F false) := by
    let v := V ((-Complex.I/2) • F false)
    have hReal : (l^2 : ℝ) • v = ((↑(l^2) : ℂ) • v) :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) (l^2) v
    change U ((l^2 : ℝ) • v) = _
    rw [hReal, map_smul]
    dsimp only [v]
    rw [← flight_frame_screen_op hU hV]
    change ((↑(l^2) : ℂ) • S ((-Complex.I/2) • F false)) = _
    rw [hScale, smul_smul]
    simp [α]
  have hConj : conj (α false) = α true := by simp [α, map_div₀, map_ofNat]
  have hFlip (i : Component) : flightFrameJ (F false i) = F true i := by
    simp only [F, flight_frame_act_flip, flight_frame_matrix_flip_star,
      flight_frame_free_flip hl, Bool.not_false, hY]
  have hScreenFlip (v : Slots) (i : Component) :
      flightFrameJ (S v i) = S (fun j => flightFrameJ (v j)) i := by
    simp only [S, flight_frame_act_flip, flight_frame_screen_op_exact.2.1]
  have hSign (s : Bool) : (fun i => if s then flightFrameJ (w i) else w i) =
      α s • S (F s) := by
    cases s
    · exact hW
    · funext i
      change flightFrameJ (w i) = α true • S (F true) i
      rw [hW, Pi.smul_apply, flight_frame_J.2, hConj, hScreenFlip]
      simp only [hFlip]
  have hCut (s : Bool) : (fun i => C (if s then flightFrameJ (w i) else w i)) =
      α s • S (F s) := by
    funext i
    have h : (if s then flightFrameJ (w i) else w i) = (α s • S (F s)) i :=
      congrFun (hSign s) i
    rw [h, Pi.smul_apply, map_smul, hBand]
  have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hInv : ((l : ℂ)⁻¹)^2 * (l : ℂ)^2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hl₀, one_pow]
  have hCancel (s : Bool) : β s * α s = 1 := by
    cases s <;> simp only [α, β, Bool.false_eq_true, ite_false, ite_true] <;>
      calc
        _ = -(Complex.I * Complex.I) * (((l : ℂ)⁻¹)^2 * (l : ℂ)^2) := by ring
        _ = 1 := by rw [Complex.I_mul_I, neg_neg, one_mul, hInv]
  intro s
  change S (F s - β s • (fun i => C (if s then flightFrameJ (w i) else w i))) = 0
  rw [hCut, hSub, hScale, hScale, hIdem, smul_smul, hCancel, one_smul, sub_self]

end QG.Scalar.Fields

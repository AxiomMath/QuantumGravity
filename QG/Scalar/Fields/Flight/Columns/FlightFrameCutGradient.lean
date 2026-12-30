import QG.Scalar.Fields.Flight.Columns.FlightFrameCutExpansion

/-! The spatial derivative at frequency scale l², on the very same
sharp band as the two restored data. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet

def flightFrameBandCut (l : ℝ) : Op :=
  flightFrameMomentumOp (flightFrameCutMultiplier (fun _ => 1) l)

def flightFrameBandD (l : ℝ) (i : Axis) : Op :=
  flightFrameMomentumOp (flightFrameCutMultiplier (fun k => (k i:ℂ) * Complex.I) l)

private theorem axis_multiplier (i : Axis) :
    let a := fun k : Space3 => (k i : ℂ) * Complex.I
    ContDiffOn ℝ ∞ a {0}ᶜ ∧ FlightFrameHomogeneous 1 a := by
  refine ⟨?_,?_⟩
  · exact ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i).contDiff).mul
      contDiff_const).contDiffOn
  intro r _ k _
  simp only [Real.rpow_one,PiLp.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,
    mul_assoc]

private theorem unit_multiplier :
    FlightFrameHomogeneous 0 (fun _ => 1) := by
  intro r _ k _
  rw [Real.rpow_zero,one_smul]

theorem flight_frame_band_cut {l : ℝ} (hl : 2 ≤ l) (u : FourierLp) :
    ⇑(flightFrameBandCut l u) =ᵐ[volume]
      {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator (⇑u) := by
  obtain ⟨_,_,h⟩ := flight_frame_cut_power contDiffOn_const unit_multiplier (by norm_num)
  filter_upwards [(flight_frame_momentum_op (h l hl).1 (h l hl).2.1).2 u] with k hk
  refine hk.trans ?_
  by_cases hmem : k ∈ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4}
  · rw [flightFrameCutMultiplier,indicator_of_mem hmem,indicator_of_mem hmem,one_mul]
  rw [flightFrameCutMultiplier,indicator_of_notMem hmem,indicator_of_notMem hmem,zero_mul]

theorem flight_frame_band_D {l : ℝ} (hl : 2 ≤ l) (i : Axis) (u : FourierLp) :
    ⇑((l:ℂ)^2 • flightFrameBandD l i u) =ᵐ[volume] derivWeight i (flightFrameBandCut l u) := by
  obtain ⟨hs,hd⟩ := axis_multiplier i
  obtain ⟨_,_,h⟩ := flight_frame_cut_power hs hd (by norm_num)
  filter_upwards [Lp.coeFn_smul ((l:ℂ)^2) (flightFrameBandD l i u),
    (flight_frame_momentum_op (h l hl).1 (h l hl).2.1).2 u,flight_frame_band_cut hl u]
    with k hm hk hc
  change flightFrameBandD l i u k = _ at hk
  rw [hm,Pi.smul_apply,smul_eq_mul,hk,derivWeight,hc,flightFrameCutMultiplier]
  by_cases hmem : k ∈ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4}
  · have hl' : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [indicator_of_mem hmem,indicator_of_mem hmem,PiLp.smul_apply,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
    field_simp
  rw [indicator_of_notMem hmem,indicator_of_notMem hmem,zero_mul,mul_zero,mul_zero]

theorem flight_frame_cut_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) :
    FlightFrameExpansion I 0 (fun _ => flightFrameBandCut)
      (flightFrameLeading (fun _ _ _ => 1)) (fun _ => 1) ∧
    ∀ i, FlightFrameExpansion I 1 (fun _ l => flightFrameBandD l i)
      (flightFrameLeading (fun _ _ k => (k i:ℂ) * Complex.I)) (fun k => (k i:ℂ) * Complex.I) :=
  ⟨flight_frame_cut_expansion hI contDiffOn_const unit_multiplier (by norm_num),
    fun i => flight_frame_cut_expansion hI (axis_multiplier i).1 (axis_multiplier i).2
      (by norm_num)⟩

end QG.Scalar.Fields

import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateCarrier
import QG.Scalar.Fields.Flight.Columns.FlightFramePrincipalAdjoint
import QG.Scalar.Fields.Flight.Corrections.FlightFramePrincipal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTestBound

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

theorem FlightFramePrincipal.rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {A B : E → ℝ → Op} {d : ℝ} {F G : E → Space3 → Space3 → ℂ}
    {a b : Space3 → ℂ}
    (h : FlightFramePrincipal I d A F a) (g : FlightFramePrincipal I d B G b) (hI : IsOpen I)
    {t : E} (ht : t ∈ I) (R : Rot)
    (hAB : FlightFrameTestBound {t} 1 (fun q l u =>
      A q l (flightFrameRotateLp R (u sc)) - flightFrameRotateLp R (B q l (u sc))))
    (p : Space3) (hp : ‖p‖ = 1) (x : Space3) :
    F t (R x) (R p) = G t x p := by
  obtain ⟨U, hU, hF⟩ := h
  obtain ⟨V, hV, hG⟩ := g
  obtain ⟨T, hT, hTPos⟩ := flight_frame_carrier
  have hpR : ‖R p‖ = 1 := (R.norm_map p).trans hp
  obtain ⟨hf, ⟨M, hM⟩, hLimitA⟩ := hU.carrier hI ht T hT hTPos (R p) hpR
  obtain ⟨hg, ⟨K, hK⟩, hLimitB⟩ := hV.carrier hI ht T hT hTPos p hp
  obtain ⟨N, C, _, hTest⟩ := hAB
  let f : Space3 → ℂ := fun y => U 0 t y (R p)
  let g : Space3 → ℂ := fun y => V 0 t y p
  let P := flightFramePositionOp (f ∘ R)
  let Q := flightFramePositionOp g
  let rot := flightFrameRotateLp R
  let S (l : ℝ) := T (l ^ 2 • p)
  let SR (l : ℝ) := T (l ^ 2 • R p)
  have hShift (l : ℝ) (v : FourierLp) : rot (S l v) = SR l (rot v) := by
    dsimp only [rot, S, SR]
    rw [flight_frame_rotate_carrier hT, map_smul]
  have hSame (z : 𝓢(Space3, ℂ)) : P (z.toLp 2 volume) = Q (z.toLp 2 volume) := by
    let z₀ := z.toLp 2 volume
    obtain ⟨w, hw⟩ := flight_frame_rotate_schwartz R z
    obtain ⟨L, hL, hMoment⟩ := flight_frame_carrier_moment T hT z N
    let A₀ (l : ℝ) := A t l (rot (S l z₀))
    let B₀ (l : ℝ) := rot (B t l (S l z₀))
    let P₀ (l : ℝ) := rot (S l (P z₀))
    let Q₀ (l : ℝ) := rot (S l (Q z₀))
    have hInput (l : ℝ) : rot (S l z₀) = SR l (w.toLp 2 volume) :=
      (hShift l z₀).trans (congrArg (SR l) hw)
    have hTarget (l : ℝ) : P₀ l = SR l (flightFramePositionOp f (w.toLp 2 volume)) := by
      calc
        P₀ l = SR l (rot (P z₀)) := hShift l (P z₀)
        _ = SR l (flightFramePositionOp f (rot z₀)) :=
          congrArg (SR l) (flight_frame_rotate_position R hf.measurable hM z₀).symm
        _ = _ := congrArg (fun v => SR l (flightFramePositionOp f v)) hw
    have hErrA : Tendsto (fun l => ‖A₀ l - P₀ l‖) atTop (𝓝 0) := by
      refine (hLimitA w).congr fun l => ?_
      change _ = ‖A t l (rot (S l z₀)) - P₀ l‖
      rw [hInput, hTarget]
    have hErrB : Tendsto (fun l => ‖B₀ l - Q₀ l‖) atTop (𝓝 0) := by
      refine (hLimitB z).congr fun l => ?_
      change ‖B t l (S l z₀) - S l (Q z₀)‖ =
        ‖rot (B t l (S l z₀)) - rot (S l (Q z₀))‖
      rw [← map_sub, rot.norm_map]
    have hDecay : Tendsto (fun l : ℝ => C * L * l⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0)).const_mul (C * L)
    have hSum : Tendsto (fun l => ‖A₀ l - P₀ l‖ + (C * L * l⁻¹ + ‖B₀ l - Q₀ l‖))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hErrA.add (hDecay.add hErrB)
    have hZero : ‖P z₀ - Q z₀‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hSum ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with l hl
      have hMiddle : ‖A₀ l - B₀ l‖ ≤ C * L * l⁻¹ := by
        simpa only [pow_one] using
          hTest t (mem_singleton t) hl p (by rw [hp]; norm_num) (by rw [hp]; norm_num)
            (u := fun _ => S l z₀) hL (fun _ => hMoment p l (le_trans (by norm_num) hl))
      have hDistance : ‖P₀ l - Q₀ l‖ = ‖P z₀ - Q z₀‖ := by
        simp only [P₀, Q₀, ← map_sub, rot.norm_map, (S l).norm_map]
      rw [← hDistance]
      calc
        ‖P₀ l - Q₀ l‖ ≤ ‖P₀ l - A₀ l‖ + ‖A₀ l - Q₀ l‖ := by
          simpa only [dist_eq_norm] using dist_triangle (P₀ l) (A₀ l) (Q₀ l)
        _ ≤ ‖P₀ l - A₀ l‖ + (‖A₀ l - B₀ l‖ + ‖B₀ l - Q₀ l‖) := by
          apply add_le_add le_rfl
          simpa only [dist_eq_norm] using dist_triangle (A₀ l) (B₀ l) (Q₀ l)
        _ ≤ ‖A₀ l - P₀ l‖ + (C * L * l⁻¹ + ‖B₀ l - Q₀ l‖) := by
          rw [norm_sub_rev (P₀ l) (A₀ l)]
          exact add_le_add le_rfl (add_le_add hMiddle le_rfl)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hZero)
  have hfR : Continuous (f ∘ R) := hf.comp R.continuous
  have hgConj : Continuous (fun y => conj (g y)) := Complex.continuous_conj.comp hg
  have hgConjBound (y : Space3) : ‖conj (g y)‖ ≤ K := by
    simpa only [Complex.norm_conj] using hK y
  have hSymbol := flight_frame_position_dual hfR hgConj ⟨M, fun y => hM (R y)⟩
    ⟨K, hgConjBound⟩ fun u v => by
      change ⟪P (u.toLp 2 volume), v.toLp 2 volume⟫_ℂ =
        ⟪u.toLp 2 volume, flightFramePositionOp (fun y => conj (g y)) (v.toLp 2 volume)⟫_ℂ
      rw [hSame u]
      exact flight_frame_position_adjoint hg.measurable hK (u.toLp 2 volume) (v.toLp 2 volume)
  have hp₀ : p ≠ 0 := norm_pos_iff.mp (by rw [hp]; exact zero_lt_one)
  have hpR₀ : R p ≠ 0 := norm_pos_iff.mp (by rw [hpR]; exact zero_lt_one)
  rw [← hF t ht (R x) (R p) hpR₀, ← hG t ht x p hp₀]
  change (f ∘ R) x = g x
  simpa only [starRingEnd_self_apply] using congrArg conj (hSymbol x)

end QG.Scalar.Fields

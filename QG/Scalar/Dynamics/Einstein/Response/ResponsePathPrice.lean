import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveBounds
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseFixedSmooth
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseFixedDerivatives
import QG.Scalar.Dynamics.Einstein.Response.ResponsePathEquation

/-! Uniform estimates for strength derivatives of signed quadratic
flows in a fixed label norm. Integrate and differentiate in the
continuous path space before evaluating the signed endpoint. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem response_fixed_price {D : ℝ} (hD : 0 ≤ D) :
    ∃ K ≥ (0:ℝ), ∀ {G u : ℝ} (B : E →L[ℝ] E →L[ℝ] E) {x z : ℝ → E},
      ‖B‖ ≤ G → ResponseCurveBound G D x u →
      (∀ᶠ t in 𝓝 u, z t = x t + B (z t) (z t)) →
      (∀ᶠ t in 𝓝 u, 4 * ‖B‖ * ‖z t‖ < 1) →
      ‖z u‖ ≤ 2 * D * |u| → ResponseCurveBound G K z u := by
  let P := 2*D
  let Q := 2*(D+2*P^2)
  let R := 2*(D+6*P*Q)
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨P+Q+R, by positivity, ?_⟩
  intro G u B x z hB hx he hs hVal
  have hG := (norm_nonneg B).trans hB
  have hz := response_fixed_smooth B hx.smooth he hs
  obtain ⟨hd,hd₂,hd₃⟩ := response_fixed_derivatives B hx.smooth hz he hs.self_of_nhds.le
  have hp : ‖iteratedDeriv 1 z u‖ ≤ P := hd.trans (by unfold P; gcongr; exact hx.first)
  have hq : ‖iteratedDeriv 2 z u‖ ≤ Q * G := hd₂.trans (calc
    _ ≤ 2 * (D*G + 2*G*P^2) := by gcongr; exact hx.second
    _ = Q * G := by unfold Q; ring)
  have hr : ‖iteratedDeriv 3 z u‖ ≤ R * G^2 := hd₃.trans (calc
    _ ≤ 2 * (D*G^2 + 6*G*P*(Q*G)) := by gcongr; exact hx.third
    _ = R * G^2 := by unfold R; ring)
  have hp' : P ≤ P+Q+R := by linarith only [hQ,hR]
  exact ⟨hz,hVal.trans (mul_le_mul_of_nonneg_right hp' (abs_nonneg _)),hp.trans hp',
    hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hP,hR]) hG),
    hr.trans (mul_le_mul_of_nonneg_right (by linarith only [hP,hQ]) (sq_nonneg _))⟩

private abbrev Interval := Icc (-1:ℝ) 1

local instance : CompactSpace (Icc (-1:ℝ) 1) := inferInstance

private def responseConstantPath : E →L[ℝ] C(Interval,E) :=
  (show E →ₗ[ℝ] C(Interval,E) from
    { toFun := ContinuousMap.const Interval
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1
        (fun v => (ContinuousMap.norm_le _ (by positivity)).2 fun _ => (one_mul ‖v‖).ge)

theorem response_path_price {D : ℝ} (hD : 0 ≤ D) :
    ∃ K ≥ (0:ℝ), ∀ {G u : ℝ} (B : E →L[ℝ] E →L[ℝ] E) {x : ℝ → E} {f : ℝ → ℝ → E},
      ‖B‖ ≤ G → ResponseCurveBound G D x u →
      (∀ᶠ t in 𝓝 u, f t 0 = x t ∧ 8 * D * G * |t| < 1 ∧
        ∀ s ∈ Icc (-1:ℝ) 1, ‖f t s‖ ≤ 2 * D * |t| ∧
          HasDerivAt (f t) (B (f t s) (f t s)) s) →
      ∀ s ∈ Icc (-1:ℝ) 1, ResponseCurveBound G K (fun t => f t s) u := by
  classical
  obtain ⟨K,hK,hFixed⟩ := response_fixed_price (E := C(Interval,E)) hD
  refine ⟨K,hK,?_⟩
  intro G u B x f hB hx h s hs
  obtain ⟨A,hA,hEq⟩ := response_path_integral B
  let z (t : ℝ) : C(Interval,E) :=
    if hc : ContinuousOn (f t) Interval then ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩ else 0
  have hPath : ∀ᶠ t in 𝓝 u,
      (∀ q : Interval, z t q = f t q) ∧
      z t = responseConstantPath (x t) + A (z t) (z t) ∧
      4 * ‖A‖ * ‖z t‖ < 1 ∧ ‖z t‖ ≤ 2 * D * |t| := by
    filter_upwards [h] with t ht
    have hc : ContinuousOn (f t) Interval :=
      fun q hq => (ht.2.2 q hq).2.continuousAt.continuousWithinAt
    have hz (q : Interval) : z t q = f t q := by
      unfold z
      rw [dite_eq_left hc]
      rfl
    have hn : ‖z t‖ ≤ 2 * D * |t| :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun q => (congrArg norm (hz q)).le.trans
        (ht.2.2 _ q.2).1
    refine ⟨hz,?_,?_,hn⟩
    · rw [← ht.1]
      exact hEq (f t) (z t) hz (fun v hv => (ht.2.2 v hv).2)
    · calc
        _ ≤ 4 * G * (2 * D * |t|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hA.trans hB) (by norm_num)) hn
            (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg B).trans hB))
        _ = 8 * D * G * |t| := by ring
        _ < 1 := ht.2.1
  have hConst : ResponseCurveBound G D (fun t => responseConstantPath (x t)) u := by
    have hOne (v : E) : ‖responseConstantPath v‖ ≤ 1 * ‖v‖ :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun _ => (one_mul ‖v‖).ge
    simpa only [one_mul] using hx.map responseConstantPath hOne zero_le_one
  have hPrice := hFixed A (hA.trans hB) hConst (hPath.mono fun _ ht => ht.2.1)
    (hPath.mono fun _ ht => ht.2.2.1) hPath.self_of_nhds.2.2.2
  let ev : C(Interval,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨s,hs⟩
  have hEval (p : C(Interval,E)) : ‖ev p‖ ≤ 1 * ‖p‖ := by
    rw [one_mul]
    exact p.norm_coe_le_norm _
  have hout := hPrice.map ev hEval zero_le_one
  rw [one_mul] at hout
  exact hout.congr (hPath.mono fun _ ht => ht.1 ⟨s,hs⟩)

end QG.Scalar.Dynamics.Einstein

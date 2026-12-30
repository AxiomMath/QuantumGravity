import QG.Scalar.Measurements.Area.Traces.TensorPacket
import QG.Scalar.Measurements.Area.Traces.TensorDuality
import QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

/-! Real primitives of spatial Fourier packets on the whole line. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private packetPlane packetPlane_continuous freePacket freePacket_data
  from QG.Scalar.Measurements.Area.Traces.TensorPacket
open private expPhase_deriv from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

set_option autoImplicit false

private def stationRay_packetRate (k : Space3) : ℂ :=
  (((2 * ‖k‖ : ℝ) : ℂ) * Complex.I)

private theorem stationRay_packetRate_continuous : Continuous stationRay_packetRate := by
  unfold stationRay_packetRate
  fun_prop

private theorem stationRay_freePacket_hasDeriv {w : Space3 → ℂ}
    (hw : Continuous w) (hc : HasCompactSupport w) (x : ℝ) :
    HasDerivAt (freePacket w) (freePacket (fun k => w k * stationRay_packetRate k) x) x := by
  let m := stationRay_packetRate
  let a (k : Space3) := w k * m k
  let P (t : ℝ) (k : Space3) := w k * packetPlane k t
  let D (t : ℝ) (k : Space3) := a k * packetPlane k t
  change HasDerivAt (fun t : ℝ => ∫ k : Space3, P t k) (∫ k : Space3, D x k) x
  have ha : Continuous a := hw.mul stationRay_packetRate_continuous
  have hPhase (t : ℝ) : Continuous (fun k : Space3 => packetPlane k t) := by
    have hEmbed : Continuous (fun k : Space3 => (k,t)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def, Function.uncurry] using packetPlane_continuous.comp hEmbed
  have hP (t : ℝ) : Continuous (P t) := hw.mul (hPhase t)
  have hPI : Integrable (P x) := (hP x).integrable_of_hasCompactSupport hc.mul_right
  have hD : Continuous (D x) := ha.mul (hPhase x)
  have hB : Integrable (fun k => ‖a k‖) := (ha.integrable_of_hasCompactSupport hc.mul_right).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := (volume : Measure Space3))
    (F := P) (F' := D) (bound := fun k => ‖a k‖) univ_mem
    (Eventually.of_forall fun t => (hP t).aestronglyMeasurable) hPI hD.aestronglyMeasurable
    ?_ hB ?_).2
  · refine ae_of_all _ fun k t _ => ?_
    change ‖a k * packetPlane k t‖ ≤ ‖a k‖
    rw [norm_mul, packetPlane, QG.Scalar.Barriers.norm_cis, mul_one]
  · refine ae_of_all _ fun k t _ => ?_
    simpa only [P, D, packetPlane, a, m, stationRay_packetRate, Complex.ofReal_neg, neg_neg, mul_assoc]
      using (expPhase_deriv (-(2*‖k‖)) t).const_mul (w k)

private theorem stationRay_freePacket_smooth {w : Space3 → ℂ}
    (hw : Continuous w) (hc : HasCompactSupport w) : ContDiff ℝ ∞ (freePacket w) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing w with
  | zero =>
    exact contDiff_zero.mpr (freePacket_data (hw.integrable_of_hasCompactSupport hc)).1
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (stationRay_freePacket_hasDeriv hw hc x).differentiableAt, by simp, ?_⟩
    rw [show deriv (freePacket w) = freePacket (fun k => w k * stationRay_packetRate k) from
      funext fun x => (stationRay_freePacket_hasDeriv hw hc x).deriv]
    exact ih (hw.mul stationRay_packetRate_continuous) hc.mul_right

/-- A compact spatial density supplies a smooth real primitive whose
derivative pairs against the normalized Fourier transform on the line. -/
theorem stationRayPacket {w : Space3 → ℂ} (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
      (∫ x, deriv h x * g x) = (∫ k : Space3, w k * transform1 g (2*‖k‖)).im := by
  let s : ℂ := Real.sqrt (2*Real.pi)
  let U (x : ℝ) := freePacket w (-x) / s
  let V (x : ℝ) := (U x).im
  let h (x : ℝ) := ∫ t in (0:ℝ)..x, V t
  have hU : ContDiff ℝ ∞ U :=
    ((stationRay_freePacket_smooth hw hc).comp contDiff_id.neg).div_const s
  have hV : ContDiff ℝ ∞ V := Complex.imCLM.contDiff.comp hU
  have hDeriv (x : ℝ) : HasDerivAt h (V x) x :=
    intervalIntegral.integral_hasDerivAt_right (hV.continuous.intervalIntegrable 0 x)
      (hV.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hV.continuous.continuousAt
  refine ⟨h, contDiff_infty_iff_deriv.mpr ⟨fun x => (hDeriv x).differentiableAt, ?_⟩, ?_⟩
  · rwa [show deriv h = V from funext fun x => (hDeriv x).deriv]
  intro g hg hgs
  have hgI : Integrable g := hg.integrable_of_hasCompactSupport hgs
  let F (p : Space3 × ℝ) :=
    w p.1 * (packetPlane p.1 (-p.2) * (g p.2 : ℂ) / s)
  have hJoint : Integrable F ((volume : Measure Space3).prod volume) := by
    have hPhase : Continuous (fun p : Space3 × ℝ => packetPlane p.1 (-p.2)) :=
      packetPlane_continuous.comp (continuous_fst.prodMk continuous_snd.neg)
    have hF : Continuous F := (hw.comp continuous_fst).mul
      ((hPhase.mul (Complex.continuous_ofReal.comp (hg.comp continuous_snd))).div_const s)
    apply hF.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (hc.prod hgs)
    intro p hp
    by_cases hk : p.1 ∈ tsupport w
    · have hx : p.2 ∉ tsupport g := fun hx => hp ⟨hk, hx⟩
      simp [F, image_eq_zero_of_notMem_tsupport hx]
    · simp [F, image_eq_zero_of_notMem_tsupport hk]
  have hLine : Integrable (fun x : ℝ => U x * (g x : ℂ)) :=
    (hU.continuous.mul (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport
      (hgs.comp_left Complex.ofReal_zero).mul_left
  have hSwap : (∫ x : ℝ, U x * (g x : ℂ)) = ∫ k : Space3, w k * transform1 g (2*‖k‖) := by
    calc
      _ = ∫ x : ℝ, ∫ k : Space3, F (k,x) := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        change (∫ k : Space3, w k * packetPlane k (-x)) / s * (g x : ℂ) = _
        rw [← integral_div, ← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun k => by dsimp [F]; ring
      _ = ∫ k : Space3, ∫ x : ℝ, F (k,x) := (integral_integral_swap hJoint).symm
      _ = _ := by
        apply integral_congr_ae
        refine ae_of_all _ fun k => ?_
        simp only [F, integral_const_mul, integral_div, transform1_of_integrable hgI, s,
          packetPlane, mul_neg, neg_mul]
  calc
    (∫ x, deriv h x * g x) = ∫ x, (U x * (g x : ℂ)).im := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [(hDeriv x).deriv, V, Complex.mul_im]
    _ = (∫ x, U x * (g x : ℂ)).im := (integral_im (𝕜 := ℂ) hLine)
    _ = _ := congrArg Complex.im hSwap

end QG.Scalar.Measurements.Stations

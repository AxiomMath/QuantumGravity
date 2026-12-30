import QG.Scalar.Dynamics.Einstein.MarkedWords.CutWeights
import QG.Scalar.Fields.Reconstruction.ProbeInfrared

/-! Weighted contraction of the probe kernel on the original momentum plane. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Removal Fields
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open private firstLeg_apply from QG.Boson.Removal.Spin
open private measurable_probeRemovalWeight from QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem probe_plane_envelope_mem : MemLp probePlaneEnvelope 2 volume := by
  have hMeas : Measurable probePlaneEnvelope := by unfold probePlaneEnvelope; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable]
  let S (k : Space3) := probePlaneEnvelope k ^ 2
  have hSquare (k : Space3) : probePlaneEnvelope k ^ 2 = ‖k‖^(-5/2 : ℝ)/(1+‖k‖)^2 := by
    unfold probePlaneEnvelope
    rw [div_pow, ← Real.rpow_natCast (‖k‖^(-5/4 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hS : Measurable S := hMeas.pow_const 2
  let B := Metric.ball (0 : Space3) 2
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hIn : IntegrableOn S B volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5 / 2)
      (by norm_num) (by norm_num) _ hS.aestronglyMeasurable
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_of_nonneg (sq_nonneg (probePlaneEnvelope k)), one_mul, hSquare,
      show -(5/2 : ℝ) = -5/2 by norm_num]
    exact div_le_self (Real.rpow_nonneg (norm_nonneg _) _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hRef : Integrable (fun k : Space3 => (1 + ‖k‖) ^ (-4 : ℝ)) volume :=
    integrable_one_add_norm (by norm_num [Space3, finrank_euclideanSpace])
  have hOut : IntegrableOn S Bᶜ volume := by
    refine ((hRef.const_mul 4).integrableOn (s := Bᶜ)).mono' hS.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB.compl] with k hk
    have hRadius : 2 ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
    have hOne : 1 ≤ ‖k‖ := (by norm_num : (1 : ℝ) ≤ 2).trans hRadius
    have hPos := zero_lt_one.trans_le hOne
    have hPower : ‖k‖^(-5/2 : ℝ) ≤ (‖k‖^2)⁻¹ := by
      calc
        _ ≤ ‖k‖ ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
        _ = _ := by norm_num [Real.rpow_neg hPos.le]
    have hTail : (‖k‖^2)⁻¹ ≤ 4/(1+‖k‖)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (‖k‖^2)⁻¹ * (2*‖k‖)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) 2) (inv_nonneg.mpr (sq_nonneg _))
        _ = _ := by
          rw [mul_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hPos.ne'), mul_one]
          norm_num
    rw [Real.norm_of_nonneg (sq_nonneg (probePlaneEnvelope k)), hSquare]
    calc
      _ ≤ (4/(1+‖k‖)^2)/(1+‖k‖)^2 := div_le_div_of_nonneg_right (hPower.trans hTail) (by positivity)
      _ = _ := by
        rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖k‖), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, div_div, ← pow_add]
        rfl
  have h := hIn.union hOut
  rw [union_compl_self, integrableOn_univ] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private theorem probe_weight_ge_one (m : ℕ) (k : Space3) : 1 ≤ probeRemovalWeight m k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))

/-- Absorb the contracted-leg weight into the incident label before taking
its component on the momentum plane. The retained weights are used on
both legs, with the envelope integrated against the original volume. -/
theorem weighted_probe_plane (m d : ℕ) :
    ∃ C > (0 : ℝ), ∀ a : Component, ∀ {D : ℝ}, 0 ≤ D → ∀ {K : Shell 3 → ℂ}, Measurable K →
      (∀ k, ‖K k‖ * probeRemovalWeight m (k 1) * probeRemovalWeight m (k 2) ≤
        D * probeRemovalWeight d (k 0) * probePlaneEnvelope (k 1)) →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (probeRemovalWeight d) f) →
      let F := firstLeg a K f
      MemLp F 2 volume ∧ MemLp (costPlane m F) 2 volume ∧
        (∫ p, ‖costPlane m F p‖ ^ 2) ≤ (C * D * normAmp (weightAmp (probeRemovalWeight d) f))^2 := by
  let I := ∫ k, probePlaneEnvelope k ^ 2
  let C := Real.sqrt I + 1
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 < C := by unfold C; positivity
  have hPrice : I ≤ C^2 := by
    unfold C
    nlinarith only [Real.sq_sqrt hI, Real.sqrt_nonneg I]
  refine ⟨C, hC, ?_⟩
  intro a D hD K hKm hBound f hf hw
  let W := probeRemovalWeight m
  let V := probeRemovalWeight d
  let g := weightAmp V f
  let J (k : Shell 3) := K k * (W (k 1) : ℂ) * (W (k 2) : ℂ) / (V (k 0) : ℂ)
  have hW (k : Space3) : 0 ≤ W k := zero_le_one.trans (probe_weight_ge_one m k)
  have hV (k : Space3) : 0 < V k := zero_lt_one.trans_le (probe_weight_ge_one d k)
  have hJm : Measurable J := by
    exact ((hKm.mul ((measurable_probeRemovalWeight m).comp (measurable_pi_apply 1)).complex_ofReal).mul
      ((measurable_probeRemovalWeight m).comp (measurable_pi_apply 2)).complex_ofReal).div
      ((measurable_probeRemovalWeight d).comp (measurable_pi_apply 0)).complex_ofReal
  have hJ (k : Shell 3) : ‖J k‖ ≤ D * probePlaneEnvelope (k 1) := by
    dsimp only [J]
    simp only [norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hW _), Real.norm_of_nonneg (hV _).le]
    apply (div_le_iff₀ (hV _)).mpr
    exact (hBound k).trans_eq (by unfold V; ring)
  have hEq : costPlane m (firstLeg a K f) = firstLeg a J g := by
    funext p
    rw [costPlane, firstLeg_apply, firstLeg_apply]
    let q : Shell 3 := ![-p.1-p.2,p.1,p.2]
    change K q * f (-p.1-p.2) a * (W p.1 : ℂ) * (W p.2 : ℂ) =
      (K q * (W p.1 : ℂ) * (W p.2 : ℂ) / (V (-p.1-p.2) : ℂ)) *
        ((V (-p.1-p.2) : ℂ) * f (-p.1-p.2) a)
    have h0 : (V (-p.1-p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hV _).ne'
    rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ h0]
    ring
  obtain ⟨hJg, hNorm⟩ := firstLeg_mem_bound a hJm (probe_plane_envelope_mem.const_mul D) hJ hw
  have hCost : MemLp (costPlane m (firstLeg a K f)) 2 volume := hEq ▸ hJg
  have hUnweighted : MemLp (firstLeg a K f) 2 volume := by
    apply hCost.norm.mono' (firstLeg_meas a hKm hf)
    apply ae_of_all
    intro p
    change ‖firstLeg a K f p‖ ≤ ‖firstLeg a K f p * (W p.1 : ℂ) * (W p.2 : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW _), mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (probe_weight_ge_one m _) (probe_weight_ge_one m _))
  refine ⟨hUnweighted, hCost, ?_⟩
  change (∫ p, ‖costPlane m (firstLeg a K f) p‖^2) ≤ (C*D*normAmp g)^2
  rw [hEq]
  refine hNorm.trans ?_
  simp_rw [mul_pow, integral_const_mul]
  calc
    _ ≤ (D^2*I)*normAmp g^2 := mul_le_mul_of_nonneg_left (component_sq_le a hw) (by positivity)
    _ ≤ (D^2*C^2)*normAmp g^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrice (sq_nonneg D)) (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein

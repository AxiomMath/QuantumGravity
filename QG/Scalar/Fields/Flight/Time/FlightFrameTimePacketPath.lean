import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacketPrice

/-! Continuity of a frequency packet with a varying input and multiplier. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private time_packet_meas from QG.Scalar.Fields.Flight.Time.FlightFrameTimePacket

set_option autoImplicit false
set_option maxHeartbeats 600000

theorem flight_frame_time_packet_path {I : Set ℝ} {d : ℝ → Space3 → ℂ}
    {g : Axis → ℝ → FourierLp} (hc : ∀ i, ContinuousOn (g i) I)
    (hg : ∀ t ∈ I, ∀ i, derivWeight i (d t) =ᵐ[volume] ⇑(g i t))
    (hd : ∀ t ∈ I, Measurable (d t))
    (hi : ∀ t ∈ I, Integrable (fun k => (1+‖k‖)^11 * ‖d t k‖))
    (f : ℝ → Space3 → ℂ)
    (hf : ∀ t ∈ I, Measurable (f t)) (ht : ∀ k, ContinuousOn (fun t => f t k) I)
    (hb : ∀ t ∈ I, ∀ k, ‖f t k‖ ≤ 1+‖k‖) (ξ : Space3) :
    ContinuousOn (fun t => flightFrameTimePacket (fun k => f t k * d t k) ξ) I := by
  obtain ⟨A, _, hDom⟩ := flight_frame_time_dominated
  obtain ⟨p, C, _, hPrice⟩ := flight_frame_time_packet_price 0
  let M (k : Space3) := (flightFrameTimeMass k 1 ξ : ℂ)
  let D := A / (1+‖ξ‖)^4
  let B (u : ℝ) (k : Space3) := D * ((1+‖k‖)^11 * ‖d u k‖)
  have hM : Measurable M :=
    time_packet_meas.comp (f := fun k : Space3 => (ξ, k)) (measurable_const.prodMk measurable_id)
  have hMeas (t u : ℝ) (htI : t ∈ I) (hu : u ∈ I) :
      AEStronglyMeasurable (fun k => M k * (f t k * d u k)) volume :=
    (hM.mul ((hf t htI).mul (hd u hu))).aestronglyMeasurable
  have hBound (t u : ℝ) (htI : t ∈ I) (k : Space3) :
      ‖M k * (f t k * d u k)‖ ≤ B u k := by
    have hKernel : ‖M k‖ ≤ D * (1+‖k‖)^10 := by
      change ‖(flightFrameTimeMass k 1 ξ : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hDom k 1 (right_mem_Icc.mpr zero_le_one) ξ).1.trans_eq
        (div_mul_eq_mul_div A ((1+‖ξ‖)^4) ((1+‖k‖)^10)).symm
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (D * (1+‖k‖)^10) * ((1+‖k‖) * ‖d u k‖) :=
        mul_le_mul hKernel (mul_le_mul_of_nonneg_right (hb t htI k) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hKernel)
      _ = B u k := by simp only [B, pow_succ, mul_assoc]
  have hBI (u : ℝ) (hu : u ∈ I) : Integrable (B u) := (hi u hu).const_mul D
  have hInt (t u : ℝ) (htI : t ∈ I) (hu : u ∈ I) :
      Integrable (fun k => M k * (f t k * d u k)) :=
    (hBI u hu).mono' (hMeas t u htI hu) (Eventually.of_forall (hBound t u htI))
  intro t₀ h₀
  let Y (t : ℝ) := flightFrameTimePacket (fun k => f t k * d t k) ξ
  let Z (t : ℝ) := flightFrameTimePacket (fun k => f t k * d t₀ k) ξ
  have hFrozen : ContinuousOn Z I := by
    change ContinuousOn (fun t => ∫ k, M k * (f t k * d t₀ k)) I
    exact continuousOn_of_dominated (bound := B t₀)
      (fun t h => hMeas t t₀ h h₀) (fun t h => Eventually.of_forall (hBound t t₀ h)) (hBI t₀ h₀)
      (Eventually.of_forall fun k => continuousOn_const.mul ((ht k).mul continuousOn_const))
  have hError (t : ℝ) (htI : t ∈ I) : Y t - Z t =
      flightFrameTimePacket (fun k => f t k * (d t k - d t₀ k)) ξ := by
    change (∫ k, M k * (f t k * d t k)) - (∫ k, M k * (f t k * d t₀ k)) =
      ∫ k, M k * (f t k * (d t k - d t₀ k))
    rw [← integral_sub (hInt t t htI htI) (hInt t t₀ htI h₀)]
    exact integral_congr_ae (Eventually.of_forall fun k => by simp only [mul_sub])
  have hDiff (t : ℝ) (htI : t ∈ I) (i : Axis) :
      ⇑(g i t - g i t₀) =ᵐ[volume] fun k =>
        (((bracket k)^0)⁻¹ : ℝ) * derivWeight i (fun k => d t k - d t₀ k) k := by
    filter_upwards [Lp.coeFn_sub (g i t) (g i t₀), hg t htI i, hg t₀ h₀ i] with k hs hd₁ hd₀
    rw [hs, Pi.sub_apply, ← hd₁, ← hd₀]
    simp only [pow_zero, inv_one, Complex.ofReal_one, one_mul, derivWeight, mul_sub]
  have hErrBound (t : ℝ) (htI : t ∈ I) :
      ‖Y t - Z t‖ ≤ C * (1+‖ξ‖)^p * (∑ i : Axis, ‖g i t - g i t₀‖) := by
    rw [hError t htI]
    have hMul (k : Space3) : ‖f t k * (d t k - d t₀ k)‖ ≤ (1+‖k‖) * ‖d t k - d t₀ k‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb t htI k) (norm_nonneg _)
    exact hPrice (fun k => d t k - d t₀ k) (fun i => g i t - g i t₀) (hDiff t htI) ξ
      (fun k => f t k * (d t k - d t₀ k)) hMul
  have hTerm (i : Axis) : Tendsto (fun t => ‖g i t - g i t₀‖) (𝓝[I] t₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hc i t₀ h₀)
  have hSum : Tendsto (fun t => ∑ i : Axis, ‖g i t - g i t₀‖) (𝓝[I] t₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hTerm i)
  have hSmall : Tendsto (fun t => Y t - Z t) (𝓝[I] t₀) (𝓝 0) := by
    have hNear : ∀ᶠ t in 𝓝[I] t₀, t ∈ I := self_mem_nhdsWithin
    refine squeeze_zero_norm' (hNear.mono fun t h => hErrBound t h) ?_
    simpa only [mul_zero] using hSum.const_mul (C * (1+‖ξ‖)^p)
  have hFrozenAt : Tendsto Z (𝓝[I] t₀) (𝓝 (Z t₀)) := hFrozen t₀ h₀
  change Tendsto Y (𝓝[I] t₀) (𝓝 (Z t₀))
  simpa only [sub_add_cancel, zero_add] using hSmall.add hFrozenAt

end QG.Scalar.Fields

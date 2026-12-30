import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacket

/-! Time integration of the variable-width Fourier resolution. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Set MeasureTheory

set_option autoImplicit false

private theorem timeSum_mass_continuous :
    Continuous (fun z : Space3 × Space3 => (flightFrameTimeMass z.2 1 z.1 : ℂ)) := by
  have hw : Continuous flightFrameTimeWidth := by
    unfold flightFrameTimeWidth
    fun_prop
  have hw0 (ξ : Space3) : flightFrameTimeWidth ξ ≠ 0 :=
    (zero_lt_one.trans_le (flightFrameTimeWidth.one ξ)).ne'
  have hs : Continuous (flightFrameTimeScale 1) := by
    unfold flightFrameTimeScale
    exact continuous_const.add (continuous_const.mul (hw.sub continuous_const))
  have hs0 (ξ : Space3) : flightFrameTimeScale 1 ξ ≠ 0 :=
    (zero_lt_one.trans_le (flightFrameTimeScale.one zero_le_one ξ)).ne'
  have hz : Continuous (fun z : Space3 × Space3 => z.2 - z.1) :=
    continuous_snd.sub continuous_fst
  have hGrad (i : Axis) : Continuous (fun z : Space3 × Space3 => flightFrameTimeGrad z.1 i) := by
    unfold flightFrameTimeGrad
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).div
      (continuous_const.mul ((hw.comp continuous_fst).pow 3)) (fun z =>
        mul_ne_zero (by norm_num) (pow_ne_zero _ (hw0 z.1)))
  have hExponent : Continuous (fun z : Space3 × Space3 =>
      -‖z.2 - z.1‖^2 / (2 * (flightFrameTimeScale 1 z.1)^2)) :=
    (hz.norm.pow 2).neg.div (continuous_const.mul ((hs.comp continuous_fst).pow 2))
      (fun z => mul_ne_zero (by norm_num) (pow_ne_zero _ (hs0 z.1)))
  have hBell : Continuous (fun z : Space3 × Space3 => flightFrameTimeBell z.2 1 z.1) := by
    unfold flightFrameTimeBell
    exact (Real.continuous_exp.comp hExponent).div
      ((hs.comp continuous_fst).pow 3) (fun z => pow_ne_zero _ (hs0 z.1))
  have hDot : Continuous (fun z : Space3 × Space3 =>
      ∑ i : Axis, flightFrameTimeGrad z.1 i * (z.2 - z.1) i) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (hGrad i).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hz)
  unfold flightFrameTimeMass
  exact Complex.continuous_ofReal.comp (hBell.mul (continuous_const.add
    ((continuous_const.mul hDot).div (hs.comp continuous_fst) (fun z => hs0 z.1))))

private theorem timeSum_packet_continuous {f : Space3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hi : Integrable (fun k => (1+‖k‖)^10 * ‖f k‖)) :
    Continuous (flightFrameTimePacket f) := by
  obtain ⟨A, hA, bound⟩ := flight_frame_time_dominated
  let F (ξ k : Space3) := (flightFrameTimeMass k 1 ξ : ℂ) * f k
  let P (k : Space3) := (1+‖k‖)^10 * ‖f k‖
  have hBound (ξ k : Space3) : ‖F ξ k‖ ≤ A * P k := by
    have hDen : 1 ≤ (1+‖ξ‖)^4 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ξ))
    have hMass := (bound k 1 (right_mem_Icc.mpr zero_le_one) ξ).1
    have hPos : 0 ≤ A * (1+‖k‖)^10 := mul_nonneg hA (by positivity)
    unfold F P
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hMass.trans (div_le_self hPos hDen))
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  exact continuous_of_dominated (F := F)
    (fun ξ => (timeSum_mass_continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hf)
    (fun ξ => .of_forall (hBound ξ)) (hi.const_mul A)
    (.of_forall fun k => (timeSum_mass_continuous.comp
      (continuous_id.prodMk continuous_const)).mul continuous_const)

theorem flight_frame_time_sum {l : ℝ} (hl : 0 < l) {f : ℝ → Space3 → ℂ}
    (hf : ∀ s ∈ Icc 0 l, AEStronglyMeasurable (f s) volume)
    (hi : ∀ s ∈ Icc 0 l, Integrable (fun k => (1+‖k‖)^10 * ‖f s k‖))
    {C : ℝ} (hC : ∀ s ∈ Icc 0 l, (∫ k, (1+‖k‖)^10 * ‖f s k‖) ≤ C)
    (hc : ∀ ξ, ContinuousOn (fun s => flightFrameTimePacket (f s) ξ) (Icc 0 l)) :
    let J := fun ξ => ∫ s in (0:ℝ)..l, flightFrameTimePacket (f s) ξ
    Integrable J ∧
    (∫ ξ, J ξ) = (flightFrameTimeVolume : ℂ) * ∫ s in (0:ℝ)..l, ∫ k, f s k := by
  obtain ⟨A, hA, hPacket⟩ := flight_frame_time_packet
  let clip (s : ℝ) := max 0 (min l s)
  have hClip (s : ℝ) : clip s ∈ Icc 0 l :=
    ⟨le_max_left _ _, max_le hl.le (min_le_left _ _)⟩
  have hClipId (s : ℝ) (hs : s ∈ Icc 0 l) : clip s = s := by
    simp only [clip, min_eq_right hs.2, max_eq_right hs.1]
  have hClipCont : Continuous clip :=
    continuous_const.max (continuous_const.min continuous_id)
  let F (s : ℝ) (ξ : Space3) := flightFrameTimePacket (f (clip s)) ξ
  have hMeas : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ξ => (hc ξ).comp_continuous hClipCont hClip)
      (fun s => (timeSum_packet_continuous (hf _ (hClip s)) (hi _ (hClip s))).measurable)
  let ν : Measure ℝ := volume.restrict (Ioc 0 l)
  have hIcc : ∀ᵐ s ∂ν, s ∈ Icc 0 l :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  have hProd : Integrable (Function.uncurry F) (ν.prod volume) := by
    refine ((flight_frame_time_weight.const_mul (A*C)).comp_snd ν).mono'
      hMeas.aestronglyMeasurable (.of_forall fun z => ?_)
    have hPoint := (hPacket (hf _ (hClip z.1)) (hi _ (hClip z.1))).2.2 z.2
    refine hPoint.trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _ (hClip z.1)) hA)
      (by positivity)).trans_eq (div_eq_mul_inv _ _)
  have hTime (ξ : Space3) :
      (∫ s in (0:ℝ)..l, flightFrameTimePacket (f s) ξ) = ∫ s, F s ξ ∂ν := by
    rw [intervalIntegral.integral_of_le hl.le]
    exact integral_congr_ae (hIcc.mono fun s hs => by simp only [F, hClipId s hs])
  refine ⟨hProd.swap.integral_prod_left.congr (.of_forall fun ξ => (hTime ξ).symm), ?_⟩
  simp_rw [hTime]
  rw [← integral_integral_swap hProd, intervalIntegral.integral_of_le hl.le, ← integral_const_mul]
  apply integral_congr_ae
  exact hIcc.mono fun s hs => by
    simpa only [F, hClipId s hs] using (hPacket (hf s hs) (hi s hs)).2.1

end QG.Scalar.Fields

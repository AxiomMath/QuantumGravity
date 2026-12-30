import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal
import QG.Scalar.BlackHoles.Records.Histories.DialWidth

/-! Uniform decay for time Fourier integrals of smooth compactly supported slices. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem timeFourier_derivative_norm {T : ℝ} (hT : 0 < T) (k : ℤ) {u u' : ℝ → ℂ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t)
    (hu' : ContinuousOn u' (Icc 0 T)) (hZero : u 0 = 0) (hEnd : u T = 0) :
    ‖∫ t in (0:ℝ)..T, u' t * fourier k (t : AddCircle T)‖ =
      (2 * Real.pi / T) * |(k : ℝ)| * ‖∫ t in (0:ℝ)..T, u t * fourier k (t : AddCircle T)‖ := by
  let ψ (t : ℝ) := fourier k (t : AddCircle T)
  let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / T
  have hψ (t : ℝ) : HasDerivAt ψ (c * ψ t) t := hasDerivAt_fourier T k t
  have hψCont : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hInterval : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le hT.le
  have huCont : ContinuousOn u (uIcc 0 T) :=
    fun t ht => (hu t (hInterval ▸ ht)).continuousAt.continuousWithinAt
  have hu'Cont : ContinuousOn u' (uIcc 0 T) := hInterval ▸ hu'
  have hcψCont : Continuous (fun t => c * ψ t) := continuous_const.mul hψCont
  have hDerivative := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    huCont hψCont.continuousOn
    (fun t ht => hu t (Ioo_subset_Icc_self (by simpa only [min_eq_left hT.le, max_eq_right hT.le] using ht)))
    (fun t _ => hψ t) hu'Cont.intervalIntegrable (hcψCont.intervalIntegrable 0 T)
  have hInt₁ : IntervalIntegrable (fun t => u' t * ψ t) volume 0 T :=
    (hu'Cont.mul hψCont.continuousOn).intervalIntegrable
  have hInt₂ : IntervalIntegrable (fun t => u t * (c * ψ t)) volume 0 T :=
    (huCont.mul hcψCont.continuousOn).intervalIntegrable
  have hFactor : (∫ t in (0:ℝ)..T, u t * (c * ψ t)) = c * ∫ t in (0:ℝ)..T, u t * ψ t := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [mul_left_comm (u _) c]
  rw [intervalIntegral.integral_add hInt₁ hInt₂,
    hZero, hEnd, zero_mul, zero_mul, sub_self, hFactor] at hDerivative
  change ‖∫ t in (0:ℝ)..T, u' t * ψ t‖ = _
  rw [eq_neg_of_add_eq_zero_left hDerivative, norm_neg, norm_mul]
  have hcNorm : ‖c‖ = (2 * Real.pi / T) * |(k : ℝ)| := by
    rw [show c = ((2 * Real.pi / T : ℝ) : ℂ) * (k : ℂ) * Complex.I by
      push_cast [c]
      ring]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_intCast,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / T)]
  rw [hcNorm]

theorem flight_frame_time_rapid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {T : ℝ} (hT : 0 < T)
    (f : E × ℝ → ℂ) (hf : ∀ u ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ f u)
    (hs : ∀ q ∈ K, tsupport (fun t => f (q,t)) ⊆ Ioo 0 T) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ k : ℤ,
      (1+|(k:ℝ)|)^m * ‖∫ t in (0:ℝ)..T, f (q,t) * fourier k (t : AddCircle T)‖ ≤ C := by
  induction m generalizing f with
  | zero =>
    have hCont : ContinuousOn f (K ×ˢ Icc 0 T) :=
      fun u hu => (hf u hu).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hCont
    refine ⟨max M 0 * T, mul_nonneg (le_max_right _ _) hT.le, ?_⟩
    intro q hq k
    rw [pow_zero, one_mul]
    have hBound (t : ℝ) (ht : t ∈ uIoc 0 T) : ‖f (q,t) * fourier k (t : AddCircle T)‖ ≤ max M 0 := by
      have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hT.le] using ht)
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      exact (hM (q,t) ⟨hq, ht'⟩).trans (le_max_left _ _)
    simpa only [sub_zero, abs_of_pos hT] using intervalIntegral.norm_integral_le_of_norm_le_const hBound
  | succ m ih =>
    let D (u : E × ℝ) := fderiv ℝ f u (0, 1)
    have hD (u : E × ℝ) (hu : u ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ D u :=
      ((hf u hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hSlice (q : E) (t : ℝ) (hd : DifferentiableAt ℝ f (q,t)) :
        HasDerivAt (fun s => f (q,s)) (D (q,t)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t q).prodMk (hasDerivAt_id' t))
    have hSupportD (q : E) (hq : q ∈ K) : tsupport (fun t => D (q,t)) ⊆ Ioo 0 T := by
      refine (closure_minimal ?_ (isClosed_tsupport _)).trans (hs q hq)
      intro t ht
      by_contra hn
      apply ht
      change D (q,t) = 0
      by_cases hd : DifferentiableAt ℝ f (q,t)
      · rw [← (hSlice q t hd).deriv, deriv_of_notMem_tsupport hn]
      · simp only [D, fderiv_zero_of_not_differentiableAt hd, zero_apply]
    let A := 2 * Real.pi / T
    have hA : 0 < A := by dsimp only [A]; positivity
    obtain ⟨C, hC, hBasic⟩ := ih f hf hs
    obtain ⟨C', hC', hHigher⟩ := ih D hD hSupportD
    refine ⟨C + A⁻¹ * C', add_nonneg hC (mul_nonneg (inv_nonneg.mpr hA.le) hC'), ?_⟩
    intro q hq k
    have hu (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun s => f (q,s)) (D (q,t)) t :=
      hSlice q t ((hf (q,t) ⟨hq, ht⟩).differentiableAt (by simp))
    have hu' : ContinuousOn (fun t => D (q,t)) (Icc 0 T) := by
      intro t ht
      exact ((hD (q,t) ⟨hq, ht⟩).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have hZero : f (q,0) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun t : ℝ => f (q,t)) (fun h => lt_irrefl _ (hs q hq h).1)
    have hEnd : f (q,T) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun t : ℝ => f (q,t)) (fun h => lt_irrefl _ (hs q hq h).2)
    have hFourier := timeFourier_derivative_norm hT k hu hu' hZero hEnd
    let J := ‖∫ t in (0:ℝ)..T, f (q,t) * fourier k (t : AddCircle T)‖
    let W := (1+|(k:ℝ)|)^m
    change W * (1+|(k:ℝ)|) * J ≤ _
    calc
      _ = W * J + A⁻¹ * (W * (A * |(k:ℝ)| * J)) := by
        field_simp [hA.ne']
      _ ≤ C + A⁻¹ * C' := by
        rw [← hFourier]
        exact add_le_add (hBasic q hq k)
          (mul_le_mul_of_nonneg_left (hHigher q hq k) (inv_nonneg.mpr hA.le))

end QG.Scalar.Fields

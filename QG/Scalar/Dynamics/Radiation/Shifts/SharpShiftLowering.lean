import QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

/-! Exact square transfer by comparing the tails of the two weight distributions. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped BigOperators Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

private theorem lowering_norm_sum_sq {H : Hilbert} {ι : Type*} (s : Finset ι)
    (v : ι → H.E) (h : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    Finset.sum_eq_single_of_mem j hj fun i _ hij => by rw [h i j hij, map_zero]

private theorem lowering_projection_orthogonal {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hSelf : ∀ i, IsSelfAdjoint (P i)) (hApart : ∀ i j, i ≠ j → P i * P j = 0)
    (v : H.E) (i j : ι) (hij : i ≠ j) : ⟪P i v, P j v⟫_ℂ = 0 := by
  calc
    _ = ⟪(P i).adjoint v, P j v⟫_ℂ := by rw [(hSelf i).adjoint_eq]
    _ = ⟪v, (P i * P j) v⟫_ℂ := (P i).adjoint_inner_left _ _
    _ = 0 := by rw [hApart i j hij, zero_apply, inner_zero_right]

private theorem lowering_projection_bessel {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hSelf : ∀ i, IsSelfAdjoint (P i)) (hIdem : ∀ i, P i * P i = P i)
    (hApart : ∀ i j, i ≠ j → P i * P j = 0) (s : Finset ι) (v : H.E) :
    ∑ i ∈ s, ‖P i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let z := ∑ i ∈ s, P i v
  have hz : ‖z‖ ^ 2 = ∑ i ∈ s, ‖P i v‖ ^ 2 :=
    lowering_norm_sum_sq s (fun i => P i v) (lowering_projection_orthogonal P hSelf hApart v)
  have hInner (i : ι) : ⟪P i v, v⟫_ℂ = ⟪P i v, P i v⟫_ℂ := by
    calc
      _ = ⟪v, P i v⟫_ℂ := by simpa only [(hSelf i).adjoint_eq] using
        (P i).adjoint_inner_left v v
      _ = ⟪v, (P i * P i) v⟫_ℂ := by rw [hIdem i]
      _ = _ := by
        change ⟪v, P i (P i v)⟫_ℂ = _
        simpa only [(hSelf i).adjoint_eq] using ((P i).adjoint_inner_left (P i v) v).symm
  have hRe : (⟪z, v⟫_ℂ).re = ‖z‖ ^ 2 := by
    rw [hz]
    simp only [z, sum_inner, hInner]
    change Complex.reCLM (∑ i ∈ s, ⟪P i v, P i v⟫_ℂ) = _
    simp only [map_sum, Complex.reCLM_apply]
    exact Finset.sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (P i v)).symm
  rw [← hz]
  have h := norm_sub_sq (𝕜 := ℂ) z v
  change RCLike.re (⟪z, v⟫_ℂ) = ‖z‖ ^ 2 at hRe
  linarith only [sq_nonneg ‖z-v‖, h, hRe]

private theorem lowering_lintegral_tail {ι : Type*} (s : Finset ι) (a g : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i) :
    ∫⁻ t : ℝ, ENNReal.ofReal (∑ i ∈ s.filter (fun i => t ∈ Ioo 0 (a i)), g i) =
      ENNReal.ofReal (∑ i ∈ s, a i * g i) := by
  let F (i : ι) : ℝ → ℝ≥0∞ := (Ioo 0 (a i)).indicator (fun _ => ENNReal.ofReal (g i))
  have hF (i : ι) : Measurable (F i) := measurable_const.indicator measurableSet_Ioo
  have hRead (t : ℝ) :
      ENNReal.ofReal (∑ i ∈ s.filter (fun i => t ∈ Ioo 0 (a i)), g i) =
        ∑ i ∈ s, F i t := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i), Finset.sum_filter]
    simp only [F, indicator_apply]
  simp_rw [hRead]
  rw [lintegral_finsetSum' s (fun i _ => (hF i).aemeasurable),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) (hg i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∫⁻ t : ℝ, F i t) = ∫⁻ _ in Ioo 0 (a i), ENNReal.ofReal (g i) by
    exact lintegral_indicator measurableSet_Ioo _, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_mul (ha i)]
  ac_rfl

variable {H K : Hilbert} {ι κ : Type*}

private theorem lowering_weighted_square_finset (Q : κ → Op K)
    (U : H.E →L[ℂ] K.E) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hQ : ∀ (s : Finset κ) (y : K.E), ∑ k ∈ s, ‖Q k y‖ ^ 2 ≤ ‖y‖ ^ 2)
    (x : ι → H.E) (hx : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0)
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hTransfer : ∀ i k, a i < b k → Q k (U (x i)) = 0)
    (I : Finset ι) (J : Finset κ) :
    ∑ k ∈ J, b k * ‖Q k (U (∑ i ∈ I, x i))‖ ^ 2 ≤ ∑ i ∈ I, a i * ‖x i‖ ^ 2 := by
  let z := ∑ i ∈ I, x i
  have hTail (t : ℝ) :
      ∑ k ∈ J.filter (fun k => t ∈ Ioo 0 (b k)), ‖Q k (U z)‖ ^ 2 ≤
      ∑ i ∈ I.filter (fun i => t ∈ Ioo 0 (a i)), ‖x i‖ ^ 2 := by
    let Iₜ := I.filter (fun i => t ∈ Ioo 0 (a i))
    let Jₜ := J.filter (fun k => t ∈ Ioo 0 (b k))
    let y := ∑ i ∈ Iₜ, x i
    have hRead (k : κ) (hk : k ∈ Jₜ) : Q k (U z) = Q k (U y) := by
      obtain ⟨ht, htb⟩ := (Finset.mem_filter.mp hk).2
      simp only [z, y, Iₜ, map_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : t ∈ Ioo 0 (a i)
      · simp [hi]
      · have hta : a i ≤ t := le_of_not_gt (fun h => hi ⟨ht, h⟩)
        simp only [hi, ite_false, hTransfer i k (hta.trans_lt htb)]
    calc
      _ = ∑ k ∈ Jₜ, ‖Q k (U y)‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [hRead k hk]
      _ ≤ ‖U y‖ ^ 2 := hQ Jₜ _
      _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hU y) 2
      _ = _ := lowering_norm_sum_sq Iₜ x hx
  have hInt := lintegral_mono (μ := volume)
    (fun t => ENNReal.ofReal_le_ofReal (hTail t))
  rw [lowering_lintegral_tail J b (fun k => ‖Q k (U z)‖ ^ 2) hb (fun _ => sq_nonneg _),
    lowering_lintegral_tail I a (fun i => ‖x i‖ ^ 2) ha (fun _ => sq_nonneg _)] at hInt
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i)
    (sq_nonneg _)))).mp hInt

/-- Orthogonal input and output projections give the exact finite weighted
square estimate for a contraction with an upper weight-transfer bound. -/
theorem sharp_shift_lowering_finset (P : ι → Op H) (Q : κ → Op K)
    (U : H.E →L[ℂ] K.E) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hPSelf : ∀ i, IsSelfAdjoint (P i)) (hPApart : ∀ i j, i ≠ j → P i * P j = 0)
    (hQSelf : ∀ k, IsSelfAdjoint (Q k)) (hQIdem : ∀ k, Q k * Q k = Q k)
    (hQApart : ∀ k l, k ≠ l → Q k * Q l = 0)
    (w : ι → ℝ) (w' : κ → ℝ) (A : ℝ) (hw' : ∀ k, 0 ≤ w' k)
    (hTransfer : ∀ i k, A * w i < w' k → ∀ v, Q k (U (P i v)) = 0)
    (I : Finset ι) (J : Finset κ) (v : H.E) :
    ∑ k ∈ J, (w' k)^2 * ‖Q k (U (∑ i ∈ I, P i v))‖ ^ 2 ≤
      A^2 * ∑ i ∈ I, (w i)^2 * ‖P i v‖ ^ 2 := by
  refine (lowering_weighted_square_finset Q U hU
    (lowering_projection_bessel Q hQSelf hQIdem hQApart) (fun i => P i v)
    (lowering_projection_orthogonal P hPSelf hPApart v) (fun i => (A * w i)^2)
    (fun k => (w' k)^2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun i k h => hTransfer i k
      (lt_of_not_ge fun h' => (not_lt_of_ge (pow_le_pow_left₀ (hw' k) h' 2)) h) v)
    I J).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, mul_assoc]

/-- Pass the finite comparison to convergent incident columns. Summability
of the output square price is a conclusion. -/
theorem sharp_shift_lowering_hasSum (P : ι → Op H) (Q : κ → Op K)
    (U : H.E →L[ℂ] K.E) (hU : ∀ x, ‖U x‖ ≤ ‖x‖)
    (hPSelf : ∀ i, IsSelfAdjoint (P i)) (hPApart : ∀ i j, i ≠ j → P i * P j = 0)
    (hQSelf : ∀ k, IsSelfAdjoint (Q k)) (hQIdem : ∀ k, Q k * Q k = Q k)
    (hQApart : ∀ k l, k ≠ l → Q k * Q l = 0)
    (w : ι → ℝ) (w' : κ → ℝ) (A : ℝ) (hw' : ∀ k, 0 ≤ w' k)
    (hTransfer : ∀ i k, A * w i < w' k → ∀ v, Q k (U (P i v)) = 0)
    {v z : H.E} (hz : HasSum (fun i => P i v) z)
    (hPrice : Summable (fun i => (w i)^2 * ‖P i v‖ ^ 2)) :
    Summable (fun k => (w' k)^2 * ‖Q k (U z)‖ ^ 2) ∧
      (∑' k, (w' k)^2 * ‖Q k (U z)‖ ^ 2) ≤
        A^2 * ∑' i, (w i)^2 * ‖P i v‖ ^ 2 := by
  let F (y : H.E) (J : Finset κ) := ∑ k ∈ J, (w' k)^2 * ‖Q k (U y)‖ ^ 2
  have hFin (J : Finset κ) : F z J ≤ A^2 * ∑' i, (w i)^2 * ‖P i v‖ ^ 2 := by
    have hCont : Continuous (fun y => F y J) := by
      unfold F
      fun_prop
    refine le_of_tendsto (hCont.continuousAt.tendsto.comp hz) (Eventually.of_forall fun I => ?_)
    exact (sharp_shift_lowering_finset P Q U hU hPSelf hPApart hQSelf hQIdem hQApart
      w w' A hw' hTransfer I J v).trans (mul_le_mul_of_nonneg_left
        (hPrice.sum_le_tsum I (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg A))
  have hNonneg (k : κ) : 0 ≤ (w' k)^2 * ‖Q k (U z)‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSum := summable_of_sum_le hNonneg hFin
  exact ⟨hSum, hSum.tsum_le_of_sum_le hFin⟩

end QG.Scalar.Dynamics.Radiation

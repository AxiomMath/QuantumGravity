import QG.Scalar.Geometry.Normalization.VacuumRootStressLimit

/-! Finite fourth-root energy follows from the vacuum polynomial.
The compact part is controlled by the nonnegative Laplacian of the
square of the regularized root. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

open private grad2_continuous from QG.Geometry.Hamiltonian.BulkContinuity

/-- The coordinate Laplacian of the square. -/
theorem grad2_square {u : Function3} (hu : ContDiff ℝ 2 u) (x : Space3) :
    grad2 (fun y => (u y)^2) x =
      2 * (∑ j, (partialD u j x)^2) + 2 * u x * grad2 u x := by
  have hd (y : Space3) := hu.differentiable (by decide) y
  have hdd (j : Axis) := (partialD_smooth (m := 1) hu j).differentiable one_ne_zero x
  have hSq (j : Axis) : partialD (fun y => (u y)^2) j =
      fun y => 2 * (u y * partialD u j y) := by
    funext y
    simp only [pow_two, partialD_mul (hd y) (hd y)]
    ring
  unfold grad2
  simp only [hSq, partialD_scale, partialD_mul (hd x) (hdd _),
    ← Finset.mul_sum, Finset.sum_add_distrib, ← pow_two]
  ring

private def vacuumRegularizer (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem vacuumRegularizer_pos (n : ℕ) : 0 < vacuumRegularizer n := by
  unfold vacuumRegularizer
  positivity

private theorem vacuumRegularizer_le_one (n : ℕ) : vacuumRegularizer n ≤ 1 := by
  unfold vacuumRegularizer
  rw [div_le_iff₀ (by positivity)]
  simp

private theorem vacuumRegularizer_tendsto : Tendsto vacuumRegularizer atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem regularized_root_energy_le {h χ : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {M : ℝ} (hB : ∀ x, h x ≤ M) {K : Set Space3} (hK : IsCompact K)
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hPlateau : ∀ x ∈ K, χ x = 1) (hχn : ∀ x, 0 ≤ χ x)
    (n : ℕ) (i : Axis) :
    (∫ x in K, (partialD (fun y => (h y + vacuumRegularizer n) ^ ((4 : ℝ)⁻¹)) i x)^2) ≤
      (((M + 1) ^ ((4 : ℝ)⁻¹))^2 * ∫ x, ‖grad2 χ x‖) / 2 := by
  let u : Function3 := fun x => (h x + vacuumRegularizer n) ^ ((4 : ℝ)⁻¹)
  let v : Function3 := fun x => (u x)^2
  have hε := vacuumRegularizer_pos n
  have hu : ContDiff ℝ 2 u := (fourth_root_regularized_laplacian hs hn he hε).1
  have hv : ContDiff ℝ 2 v := hu.pow 2
  have hu₀ (x : Space3) : 0 ≤ u x := Real.rpow_nonneg (add_nonneg (hn x) hε.le) _
  have hΔu (x : Space3) : 0 ≤ grad2 u x :=
    ((fourth_root_regularized_laplacian hs hn he hε).2 x).2
  have hpt (x : Space3) : 2 * (partialD u i x)^2 ≤ grad2 v x := by
    rw [grad2_square hu]
    have hsum := Finset.single_le_sum (f := fun j => (partialD u j x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (hu₀ x)) (hΔu x)))
  have hΔv (x : Space3) : 0 ≤ grad2 v x :=
    (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hpt x)
  have hBv (x : Space3) : ‖v x‖ ≤ ((M + 1) ^ ((4 : ℝ)⁻¹))^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg (u x))]
    exact pow_le_pow_left₀ (hu₀ x)
      (Real.rpow_le_rpow (add_nonneg (hn x) hε.le) (add_le_add (hB x) (vacuumRegularizer_le_one n))
        (by norm_num)) 2
  have hMass := grad2_local_mass_le hv hχ hχc hK hPlateau hχn hΔv hBv
  have hIntu : IntegrableOn (fun x => 2 * (partialD u i x)^2) K := by
    have hcont : Continuous (fun x => 2 * (partialD u i x)^2) :=
      continuous_const.mul ((partialD_continuous (hu.of_le (by decide)) i).pow 2)
    exact hcont.continuousOn.integrableOn_compact hK
  have hIntv : IntegrableOn (grad2 v) K := (grad2_continuous hv).continuousOn.integrableOn_compact hK
  have hh := integral_mono_ae hIntu hIntv (.of_forall hpt)
  rw [integral_const_mul] at hh
  change (∫ x in K, (partialD u i x)^2) ≤ _
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa only [mul_comm] using hh.trans hMass)

/-- A compact subset has finite Lebesgue energy for the extended root
gradient, without any pointwise bound on that gradient at the zeros. -/
theorem vacuumRootGradient_memLp_restrict {h χ : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {M : ℝ} (hB : ∀ x, h x ≤ M) {K : Set Space3} (hK : IsCompact K)
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hPlateau : ∀ x ∈ K, χ x = 1) (hχn : ∀ x, 0 ≤ χ x) (i : Axis) :
    MemLp (vacuumRootGradient h i) 2 ((volume : Measure Space3).restrict K) := by
  let μ := (volume : Measure Space3).restrict K
  let f (n : ℕ) : Function3 := fun x =>
    (partialD (fun y => (h y + vacuumRegularizer n) ^ ((4 : ℝ)⁻¹)) i x)^2
  let g := vacuumRootGradient h i
  let C := (((M + 1) ^ ((4 : ℝ)⁻¹))^2 * ∫ x, ‖grad2 χ x‖) / 2
  have hs₁ : ContDiff ℝ 1 h := hs.of_le (by decide)
  have hf (n : ℕ) : Continuous (f n) :=
    (partialD_continuous
      (((fourth_root_regularized_laplacian hs hn he (vacuumRegularizer_pos n)).1).of_le
        (by decide)) i).pow 2
  have hg : Measurable g := measurable_vacuumRootGradient hs₁ i
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
  have hf_le (n : ℕ) : (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf n).continuousOn.integrableOn_compact hK)
      (.of_forall fun x => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact regularized_root_energy_le hs hn he hB hK hχ hχc hPlateau hχn n i
  have hg_lim (x : Space3) :
      Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 (ENNReal.ofReal ((g x)^2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_regularized_root_partialD hs₁ hn vacuumRegularizer_pos
        vacuumRegularizer_tendsto i x).pow 2)
  have hInt : (∫⁻ x, ENNReal.ofReal ((g x)^2) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [← fun x => (hg_lim x).liminf_eq]
    exact (lintegral_liminf_le fun n => (hf n).measurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (.of_forall hf_le))
  refine ⟨(hg.pow_const (2 : ℕ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hInt.trans_lt ENNReal.ofReal_lt_top

/-- The extended fourth-root gradient is square-integrable over the
whole spatial Lebesgue space. -/
theorem vacuumRootGradient_memLp {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1))
    (hD : ∀ i, MemLp (partialD h i) 2 volume) (i : Axis) :
    MemLp (vacuumRootGradient h i) 2 volume := by
  let g := vacuumRootGradient h i
  have hs₁ : ContDiff ℝ 1 h := hs.of_le (by decide)
  have hg : Measurable g := measurable_vacuumRootGradient hs₁ i
  have hEnds : {x | h x ∈ Ioo (1 / 2 : ℝ) 2} ∈ Bornology.cobounded Space3 :=
    hEnd (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨R₀, hR₀⟩ := Bornology.IsCobounded.closedBall_compl_subset hEnds 0
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let K := closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hOutside (x : Space3) (hx : x ∉ K) : h x ∈ Ioo (1 / 2 : ℝ) 2 :=
    hR₀ (fun hmem => hx (closedBall_subset_closedBall (le_max_right _ _) hmem))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hs.continuous.continuousOn
  have hB (x : Space3) : h x ≤ max M 2 := by
    by_cases hx : x ∈ K
    · exact (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
    · exact (mem_Ioo.mp (hOutside x hx)).2.le.trans (le_max_right _ _)
  let χ : ContDiffBump (0 : Space3) := ⟨R, 2 * R, hR, by linarith⟩
  have hInside : MemLp (K.indicator g) 2 volume := by
    rw [memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
    exact vacuumRootGradient_memLp_restrict hs hn he hB hK χ.contDiff χ.hasCompactSupport
      (fun _ hx => χ.one_of_mem_closedBall hx) (fun x => χ.nonneg' x) i
  let c := (4 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ ((4 : ℝ)⁻¹ - 1)
  have hc : 0 ≤ c := by positivity
  have hOutsideLp : MemLp (Kᶜ.indicator g) 2 volume := by
    apply (((hD i).norm).const_mul c).mono'
      (hg.indicator hK.measurableSet.compl).aestronglyMeasurable
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (show x ∉ Kᶜ from fun hbad => hbad hx), norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
      have hx' := (mem_Ioo.mp (hOutside x hx)).1
      have hxpos : 0 < h x := (by norm_num : (0 : ℝ) < 1 / 2).trans hx'
      change ‖vacuumRootGradient h i x‖ ≤ c * ‖partialD h i x‖
      simp only [vacuumRootGradient, ite_eq_left hxpos, norm_mul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹),
        Real.norm_of_nonneg (Real.rpow_nonneg (hn x) _), c]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hx'.le (by norm_num)
  change MemLp g 2 volume
  rw [← indicator_self_add_compl K g]
  exact hInside.add hOutsideLp

end QG.Scalar.Geometry

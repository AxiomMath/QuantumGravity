import QG.Scalar.Geometry.Normalization.VacuumRegularZero
import QG.Scalar.Geometry.Normalization.VacuumQuarticDirection
import QG.Scalar.Geometry.Normalization.VacuumCompactLocalization

/-! Compact signed source cancellation, including flat zeros, and the
unit conformal rigidity consequence. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

open private grad2_continuous from QG.Geometry.Hamiltonian.BulkContinuity

private theorem tendsto_vacuum_source_positive_support {h φ : Function3}
    (hh : ContDiff ℝ 2 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) (i : Axis)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hpos : ∀ x ∈ tsupport φ, 0 < h x) :
    let u (n : ℕ) : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun n => ∫ x, (partialD (u n) i x * grad2 (u n) x) * φ x) atTop (𝓝 0) := by
  have ht₀ := tendsto_quartic_source_of_positive_test_support (μ := volume) hh.continuous
    (partialD_continuous (hh.of_le (by decide)) i) (grad2_continuous hh) hφ hφc hpos hr hrp
  have ht := ht₀.const_mul ((16 : ℝ)⁻¹)
  rw [mul_zero] at ht
  dsimp only
  refine ht.congr fun n => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [regularized_vacuum_source_eq_sqrt hh hn he (hrp n) i]
  ring

/-- For any positive sequence of fourth-root regularization scales tending
to zero, the compact signed vacuum source tends to zero in spatial
Lebesgue measure. -/
theorem tendsto_regularized_vacuum_source_compact {h φ : Function3}
    (hh : ContDiff ℝ 4 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n)
    (i : Axis) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    let u (n : ℕ) : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun n => ∫ x, (partialD (u n) i x * grad2 (u n) x) * φ x) atTop (𝓝 0) := by
  let u (n : ℕ) : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
  let S (n : ℕ) : Function3 := fun x => partialD (u n) i x * grad2 (u n) x
  let J (n : ℕ) (ψ : Function3) := ∫ x, S n x * ψ x
  have hu (n : ℕ) : ContDiff ℝ 2 (u n) :=
    (fourth_root_regularized_laplacian (hh.of_le (by decide)) hn he (pow_pos (hrp n) 4)).1
  have hS (n : ℕ) : Continuous (S n) :=
    (partialD_continuous ((hu n).of_le (by decide)) i).mul (grad2_continuous (hu n))
  have hEnds : {x | h x ∈ Iio (2 : ℝ)} ∈ Bornology.cobounded Space3 :=
    hEnd (Iio_mem_nhds (by norm_num))
  obtain ⟨R₀, hR₀⟩ := Bornology.IsCobounded.closedBall_compl_subset hEnds 0
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Space3) R₀).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  let C := max C₀ 2
  have hC (x : Space3) : h x ≤ C := by
    by_cases hx : x ∈ closedBall (0 : Space3) R₀
    · exact (le_abs_self _).trans ((hC₀ x hx).trans (le_max_left ..))
    · exact (show h x < 2 from hR₀ hx).le.trans (le_max_right ..)
  let M := (C + 1) ^ ((4 : ℝ)⁻¹)
  have hMn : 0 ≤ M := Real.rpow_nonneg (by dsimp only [C]; linarith only [le_max_right C₀ (2 : ℝ)]) _
  have hr₁ : ∀ᶠ n in atTop, r n ≤ 1 :=
    (hr.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hlt => hlt.le
  have hM (n : ℕ) (hRn : r n ≤ 1) (x : Space3) : ‖u n x‖ ≤ M := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hn x) (pow_nonneg (hrp n).le 4)) _)]
    exact Real.rpow_le_rpow (add_nonneg (hn x) (pow_nonneg (hrp n).le 4))
      (add_le_add (hC x) (by simpa only [one_pow] using pow_le_pow_left₀ (hrp n).le hRn 4))
      (by norm_num)
  obtain ⟨R, hR, hKR⟩ := hφc.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : Space3) := ⟨R, 2 * R, hR, by linarith⟩
  obtain ⟨B₀, hB₀⟩ := hφc.exists_bound_of_continuous hφ
  let B := max 0 B₀
  have hBn : 0 ≤ B := le_max_left ..
  have hB (x : Space3) : ‖φ x‖ ≤ B := (hB₀ x).trans (le_max_right ..)
  let D := B * (M * ∫ x, ‖grad2 χ x‖)
  have hDn : 0 ≤ D := by
    exact mul_nonneg hBn (mul_nonneg hMn (integral_nonneg fun _ => norm_nonneg _))
  let Z := {x | h x = 0} ∩ {x | iteratedFDeriv ℝ 4 h x = 0}
  let K := tsupport φ
  have hZ : IsClosed Z := (isClosed_eq hh.continuous continuous_const).inter
    (isClosed_eq (hh.continuous_iteratedFDeriv (m := 4) (by decide)) continuous_const)
  have hF : IsCompact (K ∩ Z) := hφc.inter_right hZ
  change Tendsto (fun n => J n φ) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (D + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let V := interior {x | ‖vacuumRootGradient h i x‖ ≤ δ}
  have hFV : K ∩ Z ⊆ V := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have hlim := vacuum_root_gradient_tendsto_at_flat_zero hh hn he hx.2.1 hx.2.2 i
    have hnorm := hlim.norm
    rw [norm_zero] at hnorm
    filter_upwards [hnorm (ball_mem_nhds (0 : ℝ) hδ)] with y hy
    change ‖vacuumRootGradient h i y‖ ∈ ball (0 : ℝ) δ at hy
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hy
    exact hy.le
  obtain ⟨W, hWo, hFW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hF isOpen_interior hFV
  obtain ⟨η, hη1, _, hηV, hη01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hWc isOpen_interior hWV
  let φ₀ : Function3 := fun x => η x * φ x
  let φ₁ : Function3 := fun x => (1 - η x) * φ x
  have hφ₀ : Continuous φ₀ := η.continuous.mul hφ
  have hφ₁ : Continuous φ₁ := (continuous_const.sub η.continuous).mul hφ
  have hφ₀K : tsupport φ₀ ⊆ K := tsupport_mul_subset_right (f := (η : Function3)) (g := φ)
  have hφ₁K : tsupport φ₁ ⊆ K := tsupport_mul_subset_right (f := fun x => 1 - η x) (g := φ)
  have hφ₀c : HasCompactSupport φ₀ := hφc.mul_left
  have hφ₁c : HasCompactSupport φ₁ := hφc.mul_left
  have hφ₀g (x : Space3) (hx : x ∈ tsupport φ₀) : ‖vacuumRootGradient h i x‖ ≤ δ := by
    change x ∈ {y : Space3 | ‖vacuumRootGradient h i y‖ ≤ δ}
    exact interior_subset (hηV (tsupport_mul_subset_left (f := (η : Function3)) (g := φ) hx))
  have hφ₀B (x : Space3) : ‖φ₀ x‖ ≤ B := by
    change ‖η x * φ x‖ ≤ B
    rw [norm_mul, Real.norm_of_nonneg (hη01 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2).trans (hB x)
  have hφ₁W : tsupport φ₁ ⊆ Wᶜ := by
    apply closure_minimal _ hWo.isClosed_compl
    intro x hx hxW
    exact hx (by simp only [φ₁, hη1 (subset_closure hxW), Pi.one_apply, sub_self, zero_mul])
  have hFirst (n : ℕ) (hRn : r n ≤ 1) : ‖J n φ₀‖ ≤ δ * D := by
    have hbound := regularized_vacuum_source_pairing_bound (hh.of_le (by decide)) hn he
      hφ₀c hφ₀ Subset.rfl χ.contDiff χ.hasCompactSupport (fun x => χ.nonneg' x)
      (fun x hx => χ.one_of_mem_closedBall (hKR (hφ₀K hx))) (pow_pos (hrp n) 4) hBn hδ.le
      (hM n hRn) (fun x _ => hφ₀B x) i hφ₀g
    simpa only [J, S, u, D, mul_assoc] using hbound
  have hSecond : Tendsto (fun n => J n φ₁) atTop (𝓝 0) := by
    apply tendsto_integral_mul_of_local_compact_cancellation hS hφ₁ hφ₁c
    intro x hx
    by_cases hxp : 0 < h x
    · refine ⟨{x | 0 < h x}, isOpen_lt continuous_const hh.continuous, hxp, ?_⟩
      intro ψ hψ hψc hψsub
      exact tendsto_vacuum_source_positive_support (hh.of_le (by decide)) hn he hr hrp i
        hψ hψc (fun y hy => hψsub hy)
    · have hx₀ : h x = 0 := le_antisymm (not_lt.mp hxp) (hn x)
      have hxf : iteratedFDeriv ℝ 4 h x ≠ 0 := fun hf =>
        hφ₁W hx (hFW ⟨hφ₁K hx, hx₀, hf⟩)
      obtain ⟨v, hv⟩ := exists_positive_fourth_direction_of_nonflat hh hn he hx₀ hxf
      obtain ⟨U, hUo, hU, hUcan⟩ := exists_open_vacuum_source_cancellation_of_positive_fourth
        hh hn he hv hr hrp i
      exact ⟨U, hUo, hU, fun hψ _ hψsub => hUcan hψ hψsub⟩
  have hSplit (n : ℕ) : J n φ = J n φ₀ + J n φ₁ := by
    have hJ (ψ : Function3) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
        Integrable (fun x => S n x * ψ x) :=
      ((hS n).mul hψ).integrable_of_hasCompactSupport hψc.mul_left
    dsimp only [J]
    rw [← integral_add (hJ φ₀ hφ₀ hφ₀c) (hJ φ₁ hφ₁ hφ₁c)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [J, φ₀, φ₁]
    ring
  have hδD : δ * D ≤ ε / 2 := by
    have heq : δ * (D + 1) = ε / 2 := by
      dsimp only [δ]
      field_simp [show D + 1 ≠ 0 by positivity]
    nlinarith only [heq, hδ]
  filter_upwards [hr₁, Metric.tendsto_nhds.1 hSecond (ε / 2) (by positivity)] with n hRn hn'
  rw [dist_zero_right, hSplit]
  rw [dist_zero_right] at hn'
  exact (norm_add_le _ _).trans_lt (by linarith only [hFirst n hRn, hδD, hn'])

/-- A (C^4) nonnegative conformal vacuum factor with its original
Cartesian gradient in spatial Lebesgue (L^2) and unit end is identically one. -/
theorem conformal_eq_one_of_nonnegative_vacuum_polynomial {h : Function3}
    (hh : ContDiff ℝ 4 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1))
    (hD : ∀ i, MemLp (partialD h i) 2 volume) : h = 1 := by
  let r (n : ℕ) : ℝ := (↑n + 1)⁻¹
  have hrp (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hε : Tendsto (fun n => (r n)^4) atTop (𝓝 0) := by simpa using hr.pow 4
  exact conformal_eq_one_of_compact_source_cancellation (hh.of_le (by decide)) hn he hEnd hD
    (fun n => pow_pos (hrp n) 4) hε (fun i φ hφ hφc =>
      tendsto_regularized_vacuum_source_compact hh hn he hEnd hr hrp i hφ.continuous hφc)

end QG.Scalar.Geometry

import QG.Scalar.Geometry.Normalization.VacuumStressConvergence

/-! Convergence of the regularized vacuum stresses against compact
Lebesgue tests once the root gradient is square-integrable. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- The gradient of the fourth root on the positive set, extended by
zero on the zero set. -/
def vacuumRootGradient (h : Function3) : Vector3 := fun i x =>
  if 0 < h x then ((4 : ℝ)⁻¹ * h x ^ ((4 : ℝ)⁻¹ - 1)) * partialD h i x else 0

theorem vacuumRootGradient_pos {h : Function3} (hs : ContDiff ℝ 1 h)
    (i : Axis) {x : Space3} (hx : 0 < h x) :
    vacuumRootGradient h i x = partialD (fun y => h y ^ ((4 : ℝ)⁻¹)) i x := by
  have hd := (hs.differentiable one_ne_zero x).hasFDerivAt.rpow_const
    (p := (4 : ℝ)⁻¹) (Or.inl hx.ne')
  rw [vacuumRootGradient, ite_eq_left hx]
  simp only [partialD, hd.fderiv, smul_apply, smul_eq_mul]

theorem measurable_vacuumRootGradient {h : Function3} (hs : ContDiff ℝ 1 h) (i : Axis) :
    Measurable (vacuumRootGradient h i) := by
  unfold vacuumRootGradient
  refine Measurable.ite (measurableSet_lt measurable_const hs.continuous.measurable) ?_
    measurable_const
  exact (measurable_const.mul (hs.continuous.measurable.pow_const _)).mul
    (partialD_continuous hs i).measurable

theorem regularized_root_partialD {h : Function3} (hs : ContDiff ℝ 1 h)
    (hn : ∀ x, 0 ≤ h x) {ε : ℝ} (hε : 0 < ε) (i : Axis) (x : Space3) :
    partialD (fun y => (h y + ε) ^ ((4 : ℝ)⁻¹)) i x =
      ((4 : ℝ)⁻¹ * (h x + ε) ^ ((4 : ℝ)⁻¹ - 1)) * partialD h i x := by
  have hd := ((hs.differentiable one_ne_zero x).hasFDerivAt.add_const ε).rpow_const
    (p := (4 : ℝ)⁻¹) (Or.inl (add_pos_of_nonneg_of_pos (hn x) hε).ne')
  rw [partialD, hd.fderiv, smul_apply, smul_eq_mul, partialD]

/-- Regularization decreases each absolute gradient component,
including at zeros of the conformal field. -/
theorem norm_regularized_root_partialD_le {h : Function3} (hs : ContDiff ℝ 1 h)
    (hn : ∀ x, 0 ≤ h x) {ε : ℝ} (hε : 0 < ε) (i : Axis) (x : Space3) :
    ‖partialD (fun y => (h y + ε) ^ ((4 : ℝ)⁻¹)) i x‖ ≤
      ‖vacuumRootGradient h i x‖ := by
  rw [regularized_root_partialD hs hn hε, vacuumRootGradient]
  by_cases hx : 0 < h x
  · rw [ite_eq_left hx]
    simp only [norm_mul, inv_nonneg, Nat.ofNat_nonneg, Real.norm_of_nonneg,
      Real.rpow_nonneg (hn x), Real.rpow_nonneg (add_nonneg (hn x) hε.le)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right hε.le) (by norm_num)
  · have hz : h x = 0 := le_antisymm (le_of_not_gt hx) (hn x)
    simp [hx, partialD_zero_of_nonnegative_zero hn hz]

/-- The regularized derivatives tend to the piecewise root gradients
at every spatial point. -/
theorem tendsto_regularized_root_partialD {h : Function3} (hs : ContDiff ℝ 1 h)
    (hn : ∀ x, 0 ≤ h x) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hLim : Tendsto ε atTop (𝓝 0)) (i : Axis) (x : Space3) :
    Tendsto (fun n => partialD (fun y => (h y + ε n) ^ ((4 : ℝ)⁻¹)) i x)
      atTop (𝓝 (vacuumRootGradient h i x)) := by
  simp only [regularized_root_partialD hs hn (hε _), vacuumRootGradient]
  by_cases hx : 0 < h x
  · rw [ite_eq_left hx]
    have ht : Tendsto (fun n => h x + ε n) atTop (𝓝 (h x)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hLim
    have hp := (Real.continuousAt_rpow_const (h x) ((4 : ℝ)⁻¹ - 1) (Or.inl hx.ne')).tendsto
    exact (tendsto_const_nhds.mul (hp.comp ht)).mul tendsto_const_nhds
  · have hz : h x = 0 := le_antisymm (le_of_not_gt hx) (hn x)
    simp [hx, partialD_zero_of_nonnegative_zero hn hz]

/-- For each compact test, the limiting stress pairing is the limit of
the signed pairings with the regularized stresses. -/
theorem tendsto_regularized_root_stress_pairing {h φ : Function3} (hs : ContDiff ℝ 1 h)
    (hn : ∀ x, 0 ≤ h x) (hG : ∀ i, MemLp (vacuumRootGradient h i) 2 volume)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) (i : Axis) :
    let u (n : ℕ) : Function3 := fun x => (h x + ε n) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun n => ∑ j, ∫ x, scalarStress (partialD (u n)) x i j * partialD φ j x)
      atTop (𝓝 (∑ j, ∫ x, scalarStress (vacuumRootGradient h) x i j * partialD φ j x)) := by
  let u (n : ℕ) : Function3 := fun x => (h x + ε n) ^ ((4 : ℝ)⁻¹)
  let g := vacuumRootGradient h
  have hu (n : ℕ) : ContDiff ℝ 1 (u n) :=
    (hs.add contDiff_const).rpow_const_of_ne fun x =>
      (add_pos_of_nonneg_of_pos (hn x) (hε n)).ne'
  have hφB (j : Axis) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖partialD φ j x‖ ≤ C := by
    have hcompact : HasCompactSupport (partialD φ j) := hφc.fderiv_apply ℝ (axis j)
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous (partialD_continuous hφ j)
    exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  obtain ⟨C, hC₀, hC⟩ := hφB j
  let B : Function3 := fun x =>
    ‖g i x * g j x‖ + (∑ k, ‖g k x‖ ^ 2) * ‖kr i j‖ / 2
  have hB : Integrable B := by
    have hGi (k : Axis) : Integrable (fun x => ‖g k x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq ((hG k).norm.aestronglyMeasurable)).mp (hG k).norm
    exact (((hG i).integrable_mul (hG j)).norm).add
      (((integrable_finsetSum Finset.univ fun k _ => hGi k).mul_const ‖kr i j‖).div_const 2)
  have hNorm (n : ℕ) (k : Axis) (x : Space3) :
      ‖partialD (u n) k x‖ ≤ ‖g k x‖ := norm_regularized_root_partialD_le hs hn (hε n) k x
  have hT (n : ℕ) (x : Space3) :
      ‖scalarStress (partialD (u n)) x i j‖ ≤ B x := by
    change ‖partialD (u n) i x * partialD (u n) j x -
      (∑ k, (partialD (u n) k x)^2) * kr i j / 2‖ ≤ B x
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), B]
    apply add_le_add
    · exact mul_le_mul (hNorm n i x) (hNorm n j x) (norm_nonneg _) (norm_nonneg _)
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun k _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hNorm n k x) 2
  apply tendsto_integral_of_dominated_convergence (fun x => B x * C)
  · intro n
    have hDn (k : Axis) : Continuous (partialD (u n) k) := partialD_continuous (hu n) k
    have hTn : Continuous (fun x => scalarStress (partialD (u n)) x i j) :=
      ((hDn i).mul (hDn j)).sub
        (((continuous_finsetSum Finset.univ fun k _ => (hDn k).pow 2).mul continuous_const).div_const 2)
    exact (hTn.mul (partialD_continuous hφ j)).aestronglyMeasurable
  · exact hB.mul_const C
  · exact fun n => .of_forall fun x => by
      rw [norm_mul]
      have hBn : 0 ≤ B x := (norm_nonneg _).trans (hT n x)
      exact mul_le_mul (hT n x) (hC x) (norm_nonneg _) hBn
  · refine .of_forall fun x => ?_
    have ht (k : Axis) : Tendsto (fun n => partialD (u n) k x) atTop (𝓝 (g k x)) :=
      tendsto_regularized_root_partialD hs hn hε hLim k x
    have hsum := tendsto_finsetSum Finset.univ fun k _ => (ht k).pow 2
    exact (((ht i).mul (ht j)).sub ((hsum.mul_const (kr i j)).div_const 2)).mul_const _

/-- The sole distributional condition needed beyond finite root energy
is vanishing of the regularized sources on the compact tests. -/
theorem conformal_eq_one_of_regularized_root_sources {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1))
    (hG : ∀ i, MemLp (vacuumRootGradient h i) 2 volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hSrc : ∀ (i : Axis) (φ : Function3), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let u (n : ℕ) : Function3 := fun x => (h x + ε n) ^ ((4 : ℝ)⁻¹)
      Tendsto (fun n => ∫ x, (partialD (u n) i x * grad2 (u n) x) * φ x) atTop (𝓝 0)) :
    h = 1 := by
  let u (n : ℕ) : Function3 := fun x => (h x + ε n) ^ ((4 : ℝ)⁻¹)
  have hs₁ : ContDiff ℝ 1 h := hs.of_le (by decide)
  refine conformal_eq_one_of_root_weak_stress hs₁ hn hEnd (vacuumRootGradient h) hG
    (fun i _ hx => vacuumRootGradient_pos hs₁ i hx) ?_
  intro i φ hφ hφc
  have hu (n : ℕ) : ContDiff ℝ 2 (u n) :=
    (fourth_root_regularized_laplacian hs hn he (hε n)).1
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have ht := tendsto_regularized_root_stress_pairing hs₁ hn hG hφ₁ hφc hε hLim i
  have hz := (hSrc i φ hφ hφc).neg
  rw [neg_zero] at hz
  exact tendsto_nhds_unique ht
    (hz.congr fun n => (scalarStress_compact_pairing (hu n) hφ₁ hφc i).symm)


end QG.Scalar.Geometry

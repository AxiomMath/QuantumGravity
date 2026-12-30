import QG.Scalar.Scattering.Shifts.HardShiftReverseSpectator

/-! Uniform dual convergence on a slab after integrating over ordered spectators. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

private def reverseColumnSize {r : ℕ} (c : Constants) (U : X → Sector r) (k : X) :=
  Real.sqrt (∑ i : Spins r, ∫ p, ‖cartesian c (U k) p i‖^2)

private theorem reverseColumnSize_measurable {r : ℕ} {c : Constants} {U : X → Sector r}
    (hU : ∀ i, Measurable (fun z : X × Shell r => U z.1 z.2 i)) :
    Measurable (reverseColumnSize c U) := by
  unfold reverseColumnSize
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
    ((measurable_cartesian_joint i (hU i)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)

private theorem reverseColumnSize_fibres {r : ℕ} {c : Constants} {U : X → Sector r}
    (hU : ∀ i, Measurable (fun z : X × Shell r => U z.1 z.2 i))
    (hL : ∀ i, MemLp (fun z : X × Shell r => cartesian c (U z.1) z.2 i) 2 (μ.prod volume)) :
    ∀ᵐ k ∂μ, ∀ i, MemLp (fun p => cartesian c (U k) p i) 2 volume := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [((hL i).integrable_norm_pow (by decide)).prod_right_ae] with k hk
  exact (memLp_two_iff_integrable_sq_norm
    (((measurable_cartesian_joint i (hU i)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr hk

omit [MeasurableSpace X] in
private theorem reverseColumnSize_eq {r : ℕ} {c : Constants} {U : X → Sector r} {k : X}
    (hL : ∀ i, MemLp (fun p => cartesian c (U k) p i) 2 (volume : Measure (Shell r))) :
    reverseColumnSize c U k = normSector (cartesian c (U k)) := by
  unfold reverseColumnSize normSector
  rw [sectorInner_diag_re, integral_finsetSum _ (fun i _ => (hL i).integrable_norm_pow (by decide))]

private theorem reverseColumnSize_sq {r : ℕ} {c : Constants} {U : X → Sector r}
    (hL : ∀ i, MemLp (fun z : X × Shell r => cartesian c (U z.1) z.2 i) 2 (μ.prod volume)) :
    Integrable (fun k => (reverseColumnSize c U k)^2) μ ∧
      (∫ k, (reverseColumnSize c U k)^2 ∂μ) =
        ∑ i : Spins r, ∫ z : X × Shell r, ‖cartesian c (U z.1) z.2 i‖^2 ∂μ.prod volume := by
  have hI (i : Spins r) := (hL i).integrable_norm_pow (by decide)
  simp only [reverseColumnSize, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    integral_nonneg (fun _ => sq_nonneg _))]
  refine ⟨integrable_finsetSum _ (fun i _ => (hI i).integral_prod_left), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hI i).integral_prod_left)]
  exact Finset.sum_congr rfl (fun i _ => (integral_prod _ (hI i)).symm)

private theorem reverse_spectator_slab_dual {c : Constants} {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D) (hDc : D ≤ c.mass)
    {W : X → Sector 3}
    (hW : ∀ i, Measurable (fun z : X × Shell 3 => W z.1 z.2 i))
    (hWL : ∀ i, MemLp (fun z : X × Shell 3 => cartesian c (W z.1) z.2 i) 2 (μ.prod volume))
    (hWlo : ∀ k p, energy p < ε → W k p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hWbd : ∀ k p i, ‖W k p i‖ ≤ M) :
    ∃ m : ℝ → ℝ, (∀ t, 0 ≤ m t) ∧ Tendsto m (cocompact ℝ) (𝓝 0) ∧
      ∀ (t : ℝ) (U : X → Sector 2),
        (∀ j, Measurable (fun z : X × Shell 2 => U z.1 z.2 j)) →
        (∀ j, MemLp (fun z : X × Shell 2 => cartesian c (U z.1) z.2 j) 2 (μ.prod volume)) →
        (∀ k p, SpinScreened p (U k p)) →
        ‖∫ k, sectorInner (cartesian c (W k))
          (cartesian c (hardShiftFreeMarked c B D t (U k))) ∂μ‖ ≤
          m t * Real.sqrt (∫ k, (reverseColumnSize c U k)^2 ∂μ) := by
  let K := (Fintype.card (Spins 3) : ℝ) * Real.sqrt (hardShiftCartesianPrice c D)
  let R (t : ℝ) (k : X) := hardShiftReverseSlabDualPrice c B D t (W k)
  let P (t : ℝ) (k : X) := min (R t k) (K * reverseColumnSize c W k)
  have hP (t : ℝ) (k : X) : 0 ≤ P t k := by
    unfold P R K reverseColumnSize hardShiftReverseSlabDualPrice hardShiftReverseChartNorm
    positivity
  have hPm (t : ℝ) : Measurable (P t) :=
    (measurable_hardShiftReverseSlabDualPrice_param c B D t hW).min
      (measurable_const.mul (reverseColumnSize_measurable hW))
  have hPI (t : ℝ) :
      ∀ᵐ k ∂μ, (P t k)^2 ≤ K^2 * (reverseColumnSize c W k)^2 := by
    refine ae_of_all _ fun k => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hP t k) (min_le_right _ _) 2
  have hdom := (reverseColumnSize_sq hWL).1.const_mul (K^2)
  have hPL (t : ℝ) : MemLp (P t) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (hPm t).aestronglyMeasurable).mpr
      (hdom.mono ((hPm t).norm.pow_const 2).aestronglyMeasurable ((hPI t).mono fun k hk => ?_))
    change ‖‖P t k‖ ^ 2‖ ≤ ‖K^2 * (reverseColumnSize c W k)^2‖
    rw [Real.norm_of_nonneg (sq_nonneg ‖P t k‖), Real.norm_of_nonneg (hP t k),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hk
  have hRm (k : X) : Tendsto (fun t => P t k) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero (fun t => hP t k) (fun _ => min_le_left _ _)
      (hardShiftReverseSlabDualPrice_tendsto c hB hsmall hε hD
        (fun i => (hW i).comp (measurable_const.prodMk measurable_id)) (hWlo k) hM (hWbd k))
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hlim : Tendsto (fun t => ∫ k, (P t k)^2 ∂μ) (cocompact ℝ) (𝓝 0) := by
    conv_rhs => rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t => ((hPm t).pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun t => (hPI t).mono fun k hk => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hk
    · exact ae_of_all _ fun k => by simpa only [zero_pow (by decide : 2 ≠ 0)] using (hRm k).pow 2
  refine ⟨fun t => Real.sqrt (∫ k, (P t k)^2 ∂μ), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  intro t U hU hUL hS
  let A (k : X) := sectorInner (cartesian c (W k))
    (cartesian c (hardShiftFreeMarked c B D t (U k)))
  have hA : Measurable A := by
    unfold A sectorInner
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Shell 3)))
      (f := fun z : X × Shell 3 => ∑ i : Spins 3, conj (cartesian c (W z.1) z.2 i) *
        cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i)
    apply Measurable.stronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ =>
      (Complex.continuous_conj.measurable.comp (measurable_cartesian_joint i (hW i))).mul
        (measurable_cartesian_joint (U := fun k => hardShiftFreeMarked c B D t (U k)) i
          (measurable_hardShiftFreeMarked_joint c B D t hU i)))
  have hU' : MemLp (reverseColumnSize c U) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (reverseColumnSize_measurable hU).aestronglyMeasurable).mpr
      (by simpa only [reverseColumnSize, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using
        (reverseColumnSize_sq hUL).1)
  have hbd : ∀ᵐ k ∂μ, ‖A k‖ ≤ P t k * reverseColumnSize c U k := by
    filter_upwards [reverseColumnSize_fibres hU hUL, reverseColumnSize_fibres hW hWL] with k hUk hWk
    have hUm (j : Spins 2) := (hU j).comp ((measurable_const (a := k)).prodMk measurable_id)
    have hWm (i : Spins 3) := (hW i).comp ((measurable_const (a := k)).prodMk measurable_id)
    change ‖A k‖ ≤ min (R t k) (K * reverseColumnSize c W k) * reverseColumnSize c U k
    rw [min_mul_of_nonneg _ _ (show 0 ≤ reverseColumnSize c U k from Real.sqrt_nonneg _), le_min_iff,
      reverseColumnSize_eq hUk, reverseColumnSize_eq hWk]
    exact ⟨hardShiftReverseSlab_cartesian_dual_le c hB hsmall hε hD hDc t
        hUm hWm hUk hWk (hS k) (hWlo k) hM (hWbd k),
      hardShiftCartesian_pairing_uniform_le c hB hsmall (hε.trans_le hD) hDc t hUm hUk hWk (hS k)⟩
  have hI := (hPL t).integrable_mul hU'
  exact (norm_integral_le_integral_norm A).trans
    ((integral_mono_ae (hI.mono hA.norm.aestronglyMeasurable (hbd.mono fun k hk => by
      change ‖‖A k‖‖ ≤ ‖P t k * reverseColumnSize c U k‖
      simpa only [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (hP t k) (show 0 ≤ reverseColumnSize c U k from Real.sqrt_nonneg _))] using hk))
      hI hbd).trans (integral_mul_le_sqrt_integral_sq_mul (hPL t) hU' (hP t) (fun _ => Real.sqrt_nonneg _)))

end QG.Scalar.Scattering

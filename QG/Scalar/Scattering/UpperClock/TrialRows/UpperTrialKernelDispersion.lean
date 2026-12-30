import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! Both free limits for the square norm of an integral trial kernel
at fixed total spatial momentum. The input and output measures include
all remaining active variables in the chosen fibre. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private fibrePhase_measurable fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A trial kernel integrates the incoming active pair and the other
active legs. The latter have energy ω and leave pair total P. -/
def spatialTrialKernelColumn (μ : Measure X) (P : X → Space3) (ω : X → ℝ)
    (K : Y × (X × Space3) → ℂ) (g : X × Space3 → ℂ) (t : ℝ) (y : Y) : ℂ :=
  ∫ z, cis (-(t * (ω z.1 + (‖z.2‖ + ‖P z.1 - z.2‖)))) * (K (y,z) * g z)
    ∂μ.prod volume

theorem spatialTrialKernelColumn_pointwise_bound (μ : Measure X) (P : X → Space3)
    (ω : X → ℝ) {K : Y × (X × Space3) → ℂ} (hmK : Measurable K)
    {g : X × Space3 → ℂ} (hg : MemLp g 2 (μ.prod volume)) (t : ℝ) (y : Y)
    (hy : Integrable (fun z => ‖K (y,z)‖^2) (μ.prod volume)) :
    ‖spatialTrialKernelColumn μ P ω K g t y‖^2 ≤
      (∫ z, ‖K (y,z)‖^2 ∂μ.prod volume) * (∫ z, ‖g z‖^2 ∂μ.prod volume) := by
  let μin := μ.prod (volume : Measure Space3)
  let M := ∫ z, ‖K (y,z)‖^2 ∂μin
  let G := ∫ z, ‖g z‖^2 ∂μin
  have hrow : MemLp (fun z => K (y,z)) 2 μin := (memLp_two_iff_integrable_sq_norm
    (hmK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy
  have h : ‖spatialTrialKernelColumn μ P ω K g t y‖ ≤ Real.sqrt M * Real.sqrt G := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, fibrePhase_norm, one_mul]
    exact integral_mul_le_sqrt_integral_sq_mul hrow.norm hg.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ M),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ G)])

/-- The square norm estimate is uniform in the free time and uses the
actual square integral of the kernel. -/
theorem spatialTrialKernelColumn_normSq_le (μ : Measure X) [SFinite μ]
    (ν : Measure Y) [SFinite ν] (P : X → Space3) (ω : X → ℝ)
    {K : Y × (X × Space3) → ℂ} (hmK : Measurable K)
    (hK : MemLp K 2 (ν.prod (μ.prod volume))) {g : X × Space3 → ℂ}
    (hg : MemLp g 2 (μ.prod volume)) (t : ℝ) :
    (∫ y, ‖spatialTrialKernelColumn μ P ω K g t y‖^2 ∂ν) ≤
      (∫ z, ‖K z‖^2 ∂ν.prod (μ.prod volume)) * (∫ z, ‖g z‖^2 ∂μ.prod volume) := by
  have hK₂ := hK.integrable_norm_pow (by norm_num)
  rw [integral_prod _ hK₂, ← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hK₂.integral_prod_left.mul_const _)
  filter_upwards [hK₂.prod_right_ae] with y hy
  exact spatialTrialKernelColumn_pointwise_bound μ P ω hmK hg t y hy

/-- A Hilbert–Schmidt kernel disperses strongly in its outgoing square
norm. There are no differentiability or bounded support requirements
on the input vector. -/
theorem spatialTrialKernelColumn_normSq_tendsto (ϑ : Cutoff)
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {P : X → Space3} (hP : Measurable P) {ω : X → ℝ} (hω : Measurable ω)
    {K : Y × (X × Space3) → ℂ} (hmK : Measurable K)
    (hK : MemLp K 2 (ν.prod (μ.prod volume))) {g : X × Space3 → ℂ}
    (hmg : Measurable g) (hg : MemLp g 2 (μ.prod volume)) :
    Tendsto (fun t : ℝ => ∫ y, ‖spatialTrialKernelColumn μ P ω K g t y‖^2 ∂ν)
      (cocompact ℝ) (𝓝 0) := by
  let μin := μ.prod (volume : Measure Space3)
  let M (y : Y) := ∫ z, ‖K (y,z)‖^2 ∂μin
  let G := ∫ z, ‖g z‖^2 ∂μin
  let B := spatialTrialKernelColumn μ P ω K g
  have hMgr : Integrable M ν :=
    (hK.integrable_norm_pow (by norm_num)).integral_prod_left
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hM (y : Y) : 0 ≤ M y := integral_nonneg fun _ => sq_nonneg _
  have hKrows : ∀ᵐ y ∂ν, MemLp (fun z => K (y,z)) 2 μin := by
    filter_upwards [(hK.integrable_norm_pow (by norm_num)).prod_right_ae] with y hy
    exact (memLp_two_iff_integrable_sq_norm
      (hmK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy
  have hBm (t : ℝ) : AEStronglyMeasurable (B t) ν := by
    have hp : Measurable (fun z : X × Space3 => ω z.1 + (‖z.2‖ + ‖P z.1 - z.2‖)) :=
      (hω.comp measurable_fst).add
        (measurable_snd.norm.add (((hP.comp measurable_fst).sub measurable_snd).norm))
    have he := (fibrePhase_measurable (hp.const_mul t).neg).comp
      (measurable_snd : Measurable (Prod.snd : Y × (X × Space3) → X × Space3))
    exact (he.mul (hmK.mul (hmg.comp measurable_snd))).aestronglyMeasurable.integral_prod_right'
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  rw [← show (∫ _ : Y, (0 : ℝ) ∂ν) = 0 from integral_zero _ _]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => M y * G)
    (Eventually.of_forall fun t => (hBm t).norm.pow 2) ?_ (hMgr.mul_const G) ?_
  · apply Eventually.of_forall
    intro t
    filter_upwards [hKrows] with y hy
    have h : ‖B t y‖ ≤ Real.sqrt (M y) * Real.sqrt G := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul, fibrePhase_norm, one_mul]
      exact integral_mul_le_sqrt_integral_sq_mul hy.norm hg.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (hM y), Real.sq_sqrt hG])
  · filter_upwards [hKrows] with y hy
    have hmeas : Measurable (fun z => K (y,z) * g z) :=
      (hmK.comp (measurable_const.prodMk measurable_id)).mul hmg
    have h := tendsto_spatialFibre_oscillation ϑ μ hP hω hmeas (hy.integrable_mul hg)
    simpa only [B, spatialTrialKernelColumn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.norm.pow 2

end QG.Scalar.Scattering

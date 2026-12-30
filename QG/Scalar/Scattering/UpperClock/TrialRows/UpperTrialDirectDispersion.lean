import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialKernelDispersion
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianPhase

/-! Spatial trial kernels with arbitrary conserved base variables,
including all untouched spectators. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private fibrePhase_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {B X Y : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint outgoing section of the trial kernel. The base is conserved
and may contain both the active spatial total and untouched spectators. -/
def spatialTrialDirectColumn (μ : Measure X) (P : B × X → Space3) (ω : B × X → ℝ)
    (K : B × (Y × (X × Space3)) → ℂ) (g : B × (X × Space3) → ℂ) (t : ℝ)
    (y : B × Y) : ℂ :=
  spatialTrialKernelColumn μ (fun x => P (y.1,x)) (fun x => ω (y.1,x))
    (fun z => K (y.1,z)) (fun z => g (y.1,z)) t y.2

private theorem spatialTrialDirectColumn_measurable (μ : Measure X) [SFinite μ]
    {P : B × X → Space3} (hmP : Measurable P) {ω : B × X → ℝ} (hmω : Measurable ω)
    {K : B × (Y × (X × Space3)) → ℂ} (hmK : Measurable K)
    {g : B × (X × Space3) → ℂ} (hmg : Measurable g) (t : ℝ) :
    Measurable (spatialTrialDirectColumn μ P ω K g t) := by
  let j (z : (B × Y) × (X × Space3)) := (z.1.1,z.2.1)
  have hj : Measurable j := measurable_fst.fst.prodMk measurable_snd.fst
  have hE : Measurable (fun z : (B × Y) × (X × Space3) =>
      ω (j z) + (‖z.2.2‖ + ‖P (j z) - z.2.2‖)) :=
    (hmω.comp hj).add
      (measurable_snd.snd.norm.add (((hmP.comp hj).sub measurable_snd.snd).norm))
  have hK' := hmK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hg' : Measurable (fun z : (B × Y) × (X × Space3) => g (z.1.1,z.2)) :=
    hmg.comp (measurable_fst.fst.prodMk measurable_snd)
  have hjoint := (fibrePhase_measurable (hE.const_mul t).neg).mul (hK'.mul hg')
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
/-- The direct integral has the same square-norm bound as its fibres,
uniformly in the entering phase. -/
theorem spatialTrialDirectColumn_bound (σ : Measure B) [SFinite σ]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {P : B × X → Space3} (hmP : Measurable P) {ω : B × X → ℝ} (hmω : Measurable ω)
    {K : B × (Y × (X × Space3)) → ℂ} (hmK : Measurable K)
    {g : B × (X × Space3) → ℂ} (hmg : Measurable g)
    (hg : MemLp g 2 (σ.prod (μ.prod volume))) {M : ℝ}
    (hK : ∀ᵐ b ∂σ, MemLp (fun z => K (b,z)) 2 (ν.prod (μ.prod volume)) ∧
      (∫ z, ‖K (b,z)‖^2 ∂ν.prod (μ.prod volume)) ≤ M) :
    ∀ t : ℝ,
      MemLp (spatialTrialDirectColumn μ P ω K g t) 2 (σ.prod ν) ∧
        (∫ y, ‖spatialTrialDirectColumn μ P ω K g t y‖^2 ∂σ.prod ν) ≤
          M * ∫ z, ‖g z‖^2 ∂σ.prod (μ.prod volume) := by
  let μin := μ.prod (volume : Measure Space3)
  let B' := spatialTrialDirectColumn μ P ω K g
  let G (b : B) := ∫ z, ‖g (b,z)‖^2 ∂μin
  let F (t : ℝ) (b : B) := ∫ y : Y, ‖B' t (b,y)‖ ^ 2 ∂ν
  have hg₂ : Integrable (fun z => ‖g z‖^2) (σ.prod μin) :=
    hg.integrable_norm_pow (by norm_num)
  have hG : Integrable G σ := hg₂.integral_prod_left
  have hgi : ∀ᵐ b ∂σ, MemLp (fun z => g (b,z)) 2 μin := by
    filter_upwards [hg₂.prod_right_ae] with b hb
    exact (memLp_two_iff_integrable_sq_norm
      (hmg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hb
  have hm (t : ℝ) : Measurable (B' t) :=
    spatialTrialDirectColumn_measurable μ hmP hmω hmK hmg t
  have hbound (t : ℝ) : ∀ᵐ b ∂σ, F t b ≤ M * G b := by
    filter_upwards [hK,hgi] with b hb hbg
    exact (spatialTrialKernelColumn_normSq_le μ ν (fun q => P (b,q)) (fun q => ω (b,q))
      (K := fun z => K (b,z)) (hmK.comp (measurable_const.prodMk measurable_id)) hb.1
      (g := fun z => g (b,z)) hbg t).trans
      (mul_le_mul_of_nonneg_right hb.2 (integral_nonneg fun _ => sq_nonneg _))
  have hi (t : ℝ) : Integrable (fun y => ‖B' t y‖^2) (σ.prod ν) := by
    refine (integrable_prod_iff ((hm t).aestronglyMeasurable.norm.pow 2)).mpr ⟨?_, ?_⟩
    · filter_upwards [hK,hgi] with b hb hbg
      apply Integrable.mono
        ((hb.1.integrable_norm_pow (by norm_num)).integral_prod_left.mul_const (G b))
        (((hm t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.norm.pow 2)
      filter_upwards [(hb.1.integrable_norm_pow (by norm_num)).prod_right_ae] with y hy
      have hh := spatialTrialKernelColumn_pointwise_bound μ
        (fun q => P (b,q)) (fun q => ω (b,q))
        (hmK.comp (measurable_const.prodMk measurable_id)) hbg t y hy
      change ‖‖B' t (b,y)‖^2‖ ≤ ‖(∫ z, ‖K (b,y,z)‖^2 ∂μin) * G b‖
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _))]
      exact hh
    · apply (hG.const_mul M).mono
        (((hm t).aestronglyMeasurable.norm.pow 2).norm.integral_prod_right')
      filter_upwards [hbound t] with b hb
      change ‖∫ y : Y, ‖‖B' t (b,y)‖^2‖ ∂ν‖ ≤ ‖M * G b‖
      have hp : 0 ≤ F t b := integral_nonneg fun _ => sq_nonneg _
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖F t b‖ ≤ ‖M * G b‖
      rwa [Real.norm_of_nonneg hp, Real.norm_of_nonneg (hp.trans hb)]
  intro t
  refine ⟨(memLp_two_iff_integrable_sq_norm (hm t).aestronglyMeasurable).mpr (hi t), ?_⟩
  rw [integral_prod _ (hi t), integral_prod _ hg₂, ← integral_const_mul]
  exact integral_mono_ae (hi t).integral_prod_left (hG.const_mul M) (hbound t)

set_option maxHeartbeats 800000 in
/-- Uniform fibre kernel bounds allow all untouched spectator and
momentum fibres to be integrated. The conclusion is decay in the true
product square norm, with the exact signed free phase in every fibre. -/
theorem spatialTrialDirectColumn_normSq_tendsto (ϑ : Cutoff) (σ : Measure B) [SFinite σ]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {P : B × X → Space3} (hmP : Measurable P) {ω : B × X → ℝ} (hmω : Measurable ω)
    {K : B × (Y × (X × Space3)) → ℂ} (hmK : Measurable K)
    {g : B × (X × Space3) → ℂ} (hmg : Measurable g)
    (hg : MemLp g 2 (σ.prod (μ.prod volume))) {M : ℝ}
    (hK : ∀ᵐ b ∂σ, MemLp (fun z => K (b,z)) 2 (ν.prod (μ.prod volume)) ∧
      (∫ z, ‖K (b,z)‖^2 ∂ν.prod (μ.prod volume)) ≤ M) :
    Tendsto (fun t : ℝ => ∫ y, ‖spatialTrialDirectColumn μ P ω K g t y‖^2 ∂σ.prod ν)
      (cocompact ℝ) (𝓝 0) := by
  let μin := μ.prod (volume : Measure Space3)
  let B' := spatialTrialDirectColumn μ P ω K g
  let G (b : B) := ∫ z, ‖g (b,z)‖^2 ∂μin
  let F (t : ℝ) (b : B) := ∫ y : Y, ‖B' t (b,y)‖ ^ 2 ∂ν
  have hg₂ : Integrable (fun z => ‖g z‖^2) (σ.prod μin) :=
    hg.integrable_norm_pow (by norm_num)
  have hG : Integrable G σ := hg₂.integral_prod_left
  have hgi : ∀ᵐ b ∂σ, MemLp (fun z => g (b,z)) 2 μin := by
    filter_upwards [hg₂.prod_right_ae] with b hb
    exact (memLp_two_iff_integrable_sq_norm
      (hmg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hb
  have hm (t : ℝ) : Measurable (B' t) :=
    spatialTrialDirectColumn_measurable μ hmP hmω hmK hmg t
  have hbound (t : ℝ) : ∀ᵐ b ∂σ, F t b ≤ M * G b := by
    filter_upwards [hK,hgi] with b hb hbg
    exact (spatialTrialKernelColumn_normSq_le μ ν (fun q => P (b,q)) (fun q => ω (b,q))
      (K := fun z => K (b,z)) (hmK.comp (measurable_const.prodMk measurable_id)) hb.1
      (g := fun z => g (b,z)) hbg t).trans
      (mul_le_mul_of_nonneg_right hb.2 (integral_nonneg fun _ => sq_nonneg _))
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hlim : Tendsto (fun t : ℝ => ∫ b, F t b ∂σ) (cocompact ℝ) (𝓝 (∫ _ : B, 0 ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t =>
      ((hm t).aestronglyMeasurable.norm.pow 2).integral_prod_right') ?_ (hG.const_mul M) ?_
    · exact Eventually.of_forall fun t => (hbound t).mono fun b hb => by
        rwa [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    · filter_upwards [hK,hgi] with b hb hbg
      have h := spatialTrialKernelColumn_normSq_tendsto ϑ μ ν
        (P := fun q => P (b,q)) (hmP.comp (measurable_const.prodMk measurable_id))
        (ω := fun q => ω (b,q)) (hmω.comp (measurable_const.prodMk measurable_id))
        (K := fun z => K (b,z)) (hmK.comp (measurable_const.prodMk measurable_id)) hb.1
        (g := fun z => g (b,z)) (hmg.comp (measurable_const.prodMk measurable_id)) hbg
      change Tendsto (fun t : ℝ => F t b) (cocompact ℝ) (𝓝 0)
      exact h
  rw [integral_zero] at hlim
  exact hlim.congr fun t => (integral_prod _
    ((spatialTrialDirectColumn_bound σ μ ν hmP hmω hmK hmg hg hK t).1.integrable_norm_pow
      (by norm_num))).symm

end QG.Scalar.Scattering

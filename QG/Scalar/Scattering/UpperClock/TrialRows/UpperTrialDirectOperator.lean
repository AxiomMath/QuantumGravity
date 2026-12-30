import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectDispersion

/-! Bounded trial rows on the direct-integral Hilbert spaces. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private fibrePhase_measurable fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {B X Y : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
variable (σ : Measure B) [SFinite σ] (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]

local notation "μin" => μ.prod (volume : Measure Space3)

/-- The squared Hilbert norm on the actual product measure. -/
private theorem lp_norm_sq {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} (u : Lp ℂ 2 ρ) :
    ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂ρ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h' : (∫ z, ((‖u z‖ ^ 2 : ℝ) : ℂ) ∂ρ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h
  rw [integral_complex_ofReal] at h'
  exact (Complex.ofReal_injective h').symm

variable {P : B × X → Space3} {ω : B × X → ℝ} {K : B × (Y × (X × Space3)) → ℂ}

omit [SFinite σ] in
private theorem spatialTrialDirectColumn_congr {f g : B × (X × Space3) → ℂ}
    (h : f =ᵐ[σ.prod μin] g) (t : ℝ) :
    spatialTrialDirectColumn μ P ω K f t =ᵐ[σ.prod ν] spatialTrialDirectColumn μ P ω K g t := by
  filter_upwards [quasiMeasurePreserving_fst (ν := ν) |>.ae (ae_ae_of_ae_prod h)] with y hy
  exact integral_congr_ae <| hy.mono fun z hz => by simp only [hz]

variable (hmP : Measurable P) (hmω : Measurable ω) (hmK : Measurable K)
variable {M : ℝ}
variable (hK : ∀ᵐ b ∂σ, MemLp (fun z => K (b,z)) 2 (ν.prod (μ.prod (volume : Measure Space3))) ∧
    (∫ z, ‖K (b,z)‖^2 ∂ν.prod (μ.prod (volume : Measure Space3))) ≤ M)

include hmP hmω hmK hK in
private theorem directColumn_memLp (t : ℝ) (u : Lp ℂ 2 (σ.prod μin)) :
    MemLp (spatialTrialDirectColumn μ P ω K u t) 2 (σ.prod ν) := by
  let h := Lp.aestronglyMeasurable u
  have hu : MemLp u 2 (σ.prod μin) := Lp.memLp u
  have hg : MemLp (h.mk u) 2 (σ.prod μin) := (memLp_congr_ae h.ae_eq_mk).mp hu
  apply (memLp_congr_ae (spatialTrialDirectColumn_congr σ μ ν h.ae_eq_mk t)).mpr
  exact (spatialTrialDirectColumn_bound σ μ ν hmP hmω hmK
    h.stronglyMeasurable_mk.measurable hg hK t).1

private def directIntegrand (g : B × (X × Space3) → ℂ) (t : ℝ) (y : B × Y)
    (z : X × Space3) : ℂ :=
  cis (-(t * (ω (y.1,z.1) + (‖z.2‖ + ‖P (y.1,z.1) - z.2‖)))) *
    (K (y.1,y.2,z) * g (y.1,z))

include hmP hmω hmK hK in
private theorem directColumn_integrable_rows (t : ℝ) (u : Lp ℂ 2 (σ.prod μin)) :
    ∀ᵐ y ∂σ.prod ν, Integrable (directIntegrand (P := P) (ω := ω) (K := K) u t y) μin := by
  let h := Lp.aestronglyMeasurable u
  let g := h.mk u
  let F := directIntegrand (P := P) (ω := ω) (K := K) g t
  have hg : Measurable g := h.stronglyMeasurable_mk.measurable
  let base (z : (B × Y) × (X × Space3)) := (z.1.1,z.2.1)
  have hbase : Measurable base := measurable_fst.fst.prodMk measurable_snd.fst
  have hω' := hmω.comp hbase
  have hp' := hmP.comp hbase
  have hmF : Measurable (Function.uncurry F) :=
    (fibrePhase_measurable ((hω'.add (measurable_snd.snd.norm.add
      (hp'.sub measurable_snd.snd).norm)).const_mul t).neg).mul
      ((hmK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
        (hg.comp (measurable_fst.fst.prodMk measurable_snd)))
  have hu : MemLp u 2 (σ.prod μin) := Lp.memLp u
  have hgi : MemLp g 2 (σ.prod μin) := (memLp_congr_ae h.ae_eq_mk).mp hu
  have hrows : ∀ᵐ y ∂σ.prod ν, Integrable (F y) μin := by
    apply (ae_prod_iff_ae_ae (measurableSet_integrable hmF.stronglyMeasurable)).mpr
    filter_upwards [hK, (hgi.integrable_norm_pow (by norm_num)).prod_right_ae] with b hb hbu
    have hbu' : MemLp (fun z => g (b,z)) 2 μin := (memLp_two_iff_integrable_sq_norm
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hbu
    filter_upwards [(hb.1.integrable_norm_pow (by norm_num)).prod_right_ae] with y hy
    have hrow : MemLp (fun z => K (b,y,z)) 2 μin := (memLp_two_iff_integrable_sq_norm
      (hmK.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr hy
    have hint := hrow.integrable_mul hbu'
    refine hint.mono (hmF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      simp only [F, directIntegrand, Pi.mul_apply, norm_mul, fibrePhase_norm, one_mul, le_refl]
  filter_upwards [hrows,
    quasiMeasurePreserving_fst (ν := ν) |>.ae (ae_ae_of_ae_prod h.ae_eq_mk)] with y hy hey
  apply hy.congr
  exact hey.mono fun z hz => by simp only [F, g, directIntegrand, hz]

private def spatialTrialDirectLinear (t : ℝ) :
    Lp ℂ 2 (σ.prod μin) →ₗ[ℂ] Lp ℂ 2 (σ.prod ν) where
  toFun u := (directColumn_memLp σ μ ν hmP hmω hmK hK t u).toLp _
  map_add' u v := by
    let hl := directColumn_memLp σ μ ν hmP hmω hmK hK t
    apply Lp.ext
    filter_upwards [(hl (u+v)).coeFn_toLp, (hl u).coeFn_toLp, (hl v).coeFn_toLp,
      Lp.coeFn_add ((hl u).toLp _) ((hl v).toLp _),
      spatialTrialDirectColumn_congr σ μ ν (P := P) (ω := ω) (K := K) (Lp.coeFn_add u v) t,
      directColumn_integrable_rows σ μ ν hmP hmω hmK hK t u,
      directColumn_integrable_rows σ μ ν hmP hmω hmK hK t v] with y h₀ h₁ h₂ h₃ h₄ hu hv
    rw [h₀, h₃, Pi.add_apply, h₁, h₂, h₄]
    change (∫ z, directIntegrand (P := P) (ω := ω) (K := K)
      (fun p => u p + v p) t y z ∂μin) = _
    rw [show spatialTrialDirectColumn μ P ω K u t y = ∫ z, directIntegrand
      (P := P) (ω := ω) (K := K) u t y z ∂μin from rfl,
      show spatialTrialDirectColumn μ P ω K v t y = ∫ z, directIntegrand
        (P := P) (ω := ω) (K := K) v t y z ∂μin from rfl, ← integral_add hu hv]
    exact congrArg (fun f : X × Space3 → ℂ => ∫ z, f z ∂μin)
      (funext fun _ => by unfold directIntegrand; ring)
  map_smul' a u := by
    let hl := directColumn_memLp σ μ ν hmP hmω hmK hK t
    apply Lp.ext
    filter_upwards [(hl (a • u)).coeFn_toLp, (hl u).coeFn_toLp, Lp.coeFn_smul a ((hl u).toLp _),
      spatialTrialDirectColumn_congr σ μ ν (P := P) (ω := ω) (K := K) (Lp.coeFn_smul a u) t]
      with y h₀ h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₀, h₂, Pi.smul_apply, h₁, h₃]
    simp only [spatialTrialDirectColumn, spatialTrialKernelColumn, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact congrArg (fun f : X × Space3 → ℂ => ∫ z, f z ∂μin) (funext fun _ => by ring)

private theorem spatialTrialDirectLinear_bound (hM : 0 ≤ M) (t : ℝ) (u : Lp ℂ 2 (σ.prod μin)) :
    ‖spatialTrialDirectLinear σ μ ν hmP hmω hmK hK t u‖ ≤ Real.sqrt M * ‖u‖ := by
  let h := Lp.aestronglyMeasurable u
  have hu : MemLp u 2 (σ.prod μin) := Lp.memLp u
  have hg : MemLp (h.mk u) 2 (σ.prod μin) := (memLp_congr_ae h.ae_eq_mk).mp hu
  have h' := spatialTrialDirectColumn_bound σ μ ν hmP hmω hmK h.stronglyMeasurable_mk.measurable
    hg hK t
  have he := spatialTrialDirectColumn_congr σ μ ν (P := P) (ω := ω) (K := K) h.ae_eq_mk t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hM, lp_norm_sq, lp_norm_sq u]
  have ha : spatialTrialDirectLinear σ μ ν hmP hmω hmK hK t u =ᵐ[σ.prod ν]
      spatialTrialDirectColumn μ P ω K u t :=
    (directColumn_memLp σ μ ν hmP hmω hmK hK t u).coeFn_toLp
  rw [integral_congr_ae ((ha.trans he).mono fun _ hx => by rw [hx]),
    integral_congr_ae (h.ae_eq_mk.mono fun _ hx => by rw [hx])]
  exact h'.2

/-- The bounded Cartesian row with the given signed entering phase.
The bound is the square root of the uniform fibre square norm. -/
def spatialTrialDirectOperator (hM : 0 ≤ M) (t : ℝ) :
    Lp ℂ 2 (σ.prod μin) →L[ℂ] Lp ℂ 2 (σ.prod ν) :=
  (spatialTrialDirectLinear σ μ ν hmP hmω hmK hK t).mkContinuous (Real.sqrt M)
    (spatialTrialDirectLinear_bound σ μ ν hmP hmω hmK hK hM t)

theorem spatialTrialDirectOperator_ae_eq (hM : 0 ≤ M) (t : ℝ) (u : Lp ℂ 2 (σ.prod μin)) :
    spatialTrialDirectOperator σ μ ν hmP hmω hmK hK hM t u =ᵐ[σ.prod ν]
      spatialTrialDirectColumn μ P ω K u t :=
  (directColumn_memLp σ μ ν hmP hmω hmK hK t u).coeFn_toLp

theorem spatialTrialDirectOperator_norm_le (hM : 0 ≤ M) (t : ℝ) :
    ‖spatialTrialDirectOperator σ μ ν hmP hmω hmK hK hM t‖ ≤ Real.sqrt M :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (spatialTrialDirectLinear_bound σ μ ν hmP hmω hmK hK hM t)

/-- The operator on the true Hilbert carrier tends strongly to zero
at both signed free ends. -/
theorem spatialTrialDirectOperator_tendsto (ϑ : Cutoff) (hM : 0 ≤ M) (u : Lp ℂ 2 (σ.prod μin)) :
    Tendsto (fun t => spatialTrialDirectOperator σ μ ν hmP hmω hmK hK hM t u)
      (cocompact ℝ) (𝓝 0) := by
  let h := Lp.aestronglyMeasurable u
  have hu : MemLp u 2 (σ.prod μin) := Lp.memLp u
  have hg : MemLp (h.mk u) 2 (σ.prod μin) := (memLp_congr_ae h.ae_eq_mk).mp hu
  have hv := spatialTrialDirectColumn_normSq_tendsto ϑ σ μ ν hmP hmω hmK
    h.stronglyMeasurable_mk.measurable hg hK
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (t : ℝ) : ‖spatialTrialDirectOperator σ μ ν hmP hmω hmK hK hM t u‖ ^ 2 =
      ∫ y, ‖spatialTrialDirectColumn μ P ω K (h.mk u) t y‖^2 ∂σ.prod ν := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [spatialTrialDirectOperator_ae_eq σ μ ν hmP hmω hmK hK hM t u,
      spatialTrialDirectColumn_congr σ μ ν (P := P) (ω := ω) (K := K) h.ae_eq_mk t] with y h₁ h₂
    rw [h₁, h₂]
  simp only [sub_zero]
  have hn := hv.congr fun t => (he t).symm
  have hs := (Real.continuous_sqrt.tendsto 0).comp hn
  rw [Real.sqrt_zero] at hs
  exact hs.congr fun t => Real.sqrt_sq (norm_nonneg
    (spatialTrialDirectOperator σ μ ν hmP hmω hmK hK hM t u))

end QG.Scalar.Scattering

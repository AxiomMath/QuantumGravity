import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase
import QG.Scalar.Scattering.Transport.FieldOrbit

/-! Bounded integral operators on a common measured base and strong decay
for entering phases with absolutely continuous laws on the kernel support. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

open private lp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {B X Y : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]

/-- A jointly measurable kernel with an essentially uniform fibre
Hilbert–Schmidt bound. -/
structure FieldFibreBound (σ : Measure B) (μ : Measure X) (ν : Measure Y)
    (K : B × Y × X → ℂ) : Prop where
  measurable : Measurable K
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ b ∂σ, MemLp (fun z => K (b, z)) 2 (ν.prod μ) ∧
    (∫ z, ‖K (b, z)‖ ^ 2 ∂ν.prod μ) ≤ M

namespace FieldFibreBound

variable {σ : Measure B} {μ : Measure X} {ν : Measure Y}
variable [SFinite σ] [SFinite μ] [SFinite ν] {K : B × Y × X → ℂ}

omit [SFinite σ] in
/-- The conjugate transpose has the same uniform bound. -/
theorem transpose (h : FieldFibreBound σ μ ν K) :
    FieldFibreBound σ ν μ (fun p => conj (K (p.1, p.2.2, p.2.1))) := by
  have hm := Complex.continuous_conj.measurable.comp (h.measurable.comp
    (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)))
  obtain ⟨M, hM, hK⟩ := h.bound
  refine ⟨hm, M, hM, ?_⟩
  filter_upwards [hK] with b hb
  refine ⟨?_, ?_⟩
  · have hs := hb.1.comp_measurePreserving (measurePreserving_swap (μ := μ) (ν := ν))
    exact (memLp_congr_norm (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hs.aestronglyMeasurable
      (Eventually.of_forall fun z : X × Y => Complex.norm_conj (K (b, z.swap)))).mpr hs
  · simp only [Complex.norm_conj]
    change (∫ z : X × Y, (fun q : Y × X => ‖K (b, q)‖ ^ 2) z.swap ∂μ.prod ν) ≤ M
    exact (integral_prod_swap (μ := ν) (ν := μ) (fun q => ‖K (b, q)‖ ^ 2)).le.trans hb.2

private def column (μ : Measure X) (K : B × Y × X → ℂ) (g : B × X → ℂ) (z : B × Y) : ℂ :=
  ∫ x, K (z.1, z.2, x) * g (z.1, x) ∂μ

omit [SFinite σ] [SFinite ν] in
private theorem column_measurable (hK : Measurable K) {g : B × X → ℂ} (hg : Measurable g) :
    Measurable (column μ K g) := by
  have hk : Measurable (fun p : (B × Y) × X => K (p.1.1, p.1.2, p.2)) :=
    hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hg' : Measurable (fun p : (B × Y) × X => g (p.1.1, p.2)) :=
    hg.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (hk.mul hg').stronglyMeasurable.integral_prod_right'.measurable

omit [SFinite σ] in
private theorem column_congr {g g' : B × X → ℂ} (hg : g =ᵐ[σ.prod μ] g') :
    column μ K g =ᵐ[σ.prod ν] column μ K g' := by
  filter_upwards [quasiMeasurePreserving_fst (ν := ν) |>.ae (ae_ae_of_ae_prod hg)] with z hz
  exact integral_congr_ae (hz.mono fun _ hx => congrArg (_ * ·) hx)

omit [SFinite σ] in
private theorem rows_memLp (h : FieldFibreBound σ μ ν K) :
    ∀ᵐ z ∂σ.prod ν, MemLp (fun x => K (z.1, z.2, x)) 2 μ := by
  have hk : Measurable (fun p : (B × Y) × X => ‖K (p.1.1, p.1.2, p.2)‖ ^ 2) :=
    (h.measurable.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).norm.pow_const 2
  have hi : ∀ᵐ z ∂σ.prod ν, Integrable (fun x => ‖K (z.1, z.2, x)‖ ^ 2) μ := by
    apply (ae_prod_iff_ae_ae (measurableSet_integrable hk.stronglyMeasurable)).mpr
    obtain ⟨_, _, hK⟩ := h.bound
    filter_upwards [hK] with b hb
    exact (hb.1.integrable_norm_pow (by norm_num)).prod_right_ae
  filter_upwards [hi] with z hz
  exact (memLp_two_iff_integrable_sq_norm (h.measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr hz

private theorem rows_integrable (h : FieldFibreBound σ μ ν K) {g : B × X → ℂ}
    (hg : MemLp g 2 (σ.prod μ)) :
    ∀ᵐ z ∂σ.prod ν, Integrable (fun x => K (z.1, z.2, x) * g (z.1, x)) μ := by
  filter_upwards [h.rows_memLp, quasiMeasurePreserving_fst (ν := ν) |>.ae (trialMemLp_section hg)]
    with z hKz hgz
  exact hKz.integrable_mul hgz

private def majorant (μ : Measure X) (K : B × Y × X → ℂ) (g : B × X → ℂ)
    (z : B × Y) : ℝ :=
  (∫ x, ‖K (z.1, z.2, x)‖ ^ 2 ∂μ) * (∫ x, ‖g (z.1, x)‖ ^ 2 ∂μ)

private theorem majorant_bound (h : FieldFibreBound σ μ ν K) {M : ℝ}
    (hK : ∀ᵐ b ∂σ, MemLp (fun z => K (b, z)) 2 (ν.prod μ) ∧
      (∫ z, ‖K (b, z)‖ ^ 2 ∂ν.prod μ) ≤ M)
    {g : B × X → ℂ} (hmg : Measurable g) (hg : MemLp g 2 (σ.prod μ)) :
    Integrable (majorant μ K g) (σ.prod ν) ∧
      (∫ z, majorant μ K g z ∂σ.prod ν) ≤ M * ∫ p, ‖g p‖ ^ 2 ∂σ.prod μ := by
  let A (z : B × Y) := ∫ x, ‖K (z.1, z.2, x)‖ ^ 2 ∂μ
  let G (b : B) := ∫ x, ‖g (b, x)‖ ^ 2 ∂μ
  have hA : Measurable A := by
    have hk := h.measurable.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))
    exact (hk.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := (hmg.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hg₂ : Integrable (fun p => ‖g p‖ ^ 2) (σ.prod μ) := hg.integrable_norm_pow (by norm_num)
  have hGi : Integrable G σ := hg₂.integral_prod_left
  have hbound : ∀ᵐ b ∂σ, Integrable (fun y => majorant μ K g (b, y)) ν ∧
      (∫ y, majorant μ K g (b, y) ∂ν) ≤ M * G b := by
    filter_upwards [hK] with b hb
    have hk₂ : Integrable (fun z : Y × X => ‖K (b, z)‖ ^ 2) (ν.prod μ) :=
      hb.1.integrable_norm_pow (by norm_num)
    refine ⟨hk₂.integral_prod_left.mul_const (G b), ?_⟩
    change (∫ y, A (b, y) * G b ∂ν) ≤ M * G b
    rw [integral_mul_const, ← integral_prod _ hk₂]
    exact mul_le_mul_of_nonneg_right hb.2 (integral_nonneg fun _ => sq_nonneg _)
  have hDm : Measurable (majorant μ K g) := hA.mul (hG.comp measurable_fst)
  have hD₀ (z : B × Y) : 0 ≤ majorant μ K g z :=
    mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hDi : Integrable (majorant μ K g) (σ.prod ν) := by
    refine (integrable_prod_iff hDm.aestronglyMeasurable).mpr ⟨hbound.mono fun _ hb => hb.1, ?_⟩
    apply (hGi.const_mul M).mono (hDm.aestronglyMeasurable.norm.integral_prod_right')
    filter_upwards [hbound] with b hb
    simp only [Real.norm_of_nonneg (hD₀ _)]
    have hn : 0 ≤ ∫ y : Y, majorant μ K g (b, y) ∂ν := integral_nonneg fun y => hD₀ (b, y)
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (hn.trans hb.2)]
    exact hb.2
  refine ⟨hDi, ?_⟩
  rw [integral_prod _ hDi, integral_prod _ hg₂, ← integral_const_mul]
  exact integral_mono_ae hDi.integral_prod_left (hGi.const_mul M) (hbound.mono fun _ hb => hb.2)

omit [MeasurableSpace B] [MeasurableSpace Y] [SFinite σ] [SFinite μ] [SFinite ν] in
private theorem column_pointwise {g : B × X → ℂ} {z : B × Y}
    (hKz : MemLp (fun x => K (z.1, z.2, x)) 2 μ) (hgz : MemLp (fun x => g (z.1, x)) 2 μ) :
    ‖column μ K g z‖ ^ 2 ≤ majorant μ K g z := by
  have h : ‖column μ K g z‖ ≤
      Real.sqrt (∫ x, ‖K (z.1, z.2, x)‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g (z.1, x)‖ ^ 2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul]
    exact integral_mul_le_sqrt_integral_sq_mul hKz.norm hgz.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rfl)

private theorem column_bound (h : FieldFibreBound σ μ ν K) {M : ℝ}
    (hK : ∀ᵐ b ∂σ, MemLp (fun z => K (b, z)) 2 (ν.prod μ) ∧
      (∫ z, ‖K (b, z)‖ ^ 2 ∂ν.prod μ) ≤ M)
    {g : B × X → ℂ} (hmg : Measurable g) (hg : MemLp g 2 (σ.prod μ)) :
    MemLp (column μ K g) 2 (σ.prod ν) ∧
      (∫ z, ‖column μ K g z‖ ^ 2 ∂σ.prod ν) ≤ M * ∫ p, ‖g p‖ ^ 2 ∂σ.prod μ := by
  have hD := h.majorant_bound hK hmg hg
  have hle : ∀ᵐ z ∂σ.prod ν, ‖column μ K g z‖ ^ 2 ≤ majorant μ K g z := by
    filter_upwards [h.rows_memLp, quasiMeasurePreserving_fst (ν := ν) |>.ae (trialMemLp_section hg)]
      with z hKz hgz
    exact column_pointwise hKz hgz
  have hm := (column_measurable (μ := μ) h.measurable hmg).aestronglyMeasurable
    (μ := σ.prod ν)
  have hi : Integrable (fun z => ‖column μ K g z‖ ^ 2) (σ.prod ν) :=
    hD.1.mono' (hm.norm.pow 2) (hle.mono fun _ hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hi, (integral_mono_ae hi hD.1 hle).trans hD.2⟩

private theorem column_memLp (h : FieldFibreBound σ μ ν K) (u : Lp ℂ 2 (σ.prod μ)) :
    MemLp (column μ K u) 2 (σ.prod ν) := by
  let hu := Lp.aestronglyMeasurable u
  obtain ⟨_, _, hK⟩ := h.bound
  exact (memLp_congr_ae (column_congr hu.ae_eq_mk)).mpr
    (h.column_bound hK hu.stronglyMeasurable_mk.measurable
      ((memLp_congr_ae hu.ae_eq_mk).mp (Lp.memLp u))).1

private def linear (h : FieldFibreBound σ μ ν K) :
    Lp ℂ 2 (σ.prod μ) →ₗ[ℂ] Lp ℂ 2 (σ.prod ν) where
  toFun u := (h.column_memLp u).toLp _
  map_add' u v := by
    let hl := h.column_memLp
    apply Lp.ext
    filter_upwards [(hl (u + v)).coeFn_toLp, (hl u).coeFn_toLp, (hl v).coeFn_toLp,
      Lp.coeFn_add ((hl u).toLp _) ((hl v).toLp _),
      column_congr (K := K) (Lp.coeFn_add u v),
      h.rows_integrable (Lp.memLp u), h.rows_integrable (Lp.memLp v)]
      with z hlhs hu hv hrhs hsum hui hvi
    rw [hlhs, hrhs, Pi.add_apply, hu, hv, hsum]
    simp only [column, Pi.add_apply, mul_add, integral_add hui hvi]
  map_smul' a u := by
    let hl := h.column_memLp
    apply Lp.ext
    filter_upwards [(hl (a • u)).coeFn_toLp, (hl u).coeFn_toLp,
      Lp.coeFn_smul a ((hl u).toLp _), column_congr (K := K) (Lp.coeFn_smul a u)]
      with z hlhs hu hrhs hsmul
    simp only [RingHom.id_apply] at hrhs ⊢
    rw [hlhs, hrhs, Pi.smul_apply, hu, hsmul]
    simp only [column, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm]

private theorem linear_bound (h : FieldFibreBound σ μ ν K) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ᵐ b ∂σ, MemLp (fun z => K (b, z)) 2 (ν.prod μ) ∧
      (∫ z, ‖K (b, z)‖ ^ 2 ∂ν.prod μ) ≤ M)
    (u : Lp ℂ 2 (σ.prod μ)) : ‖h.linear u‖ ≤ Real.sqrt M * ‖u‖ := by
  let hu := Lp.aestronglyMeasurable u
  have hb := h.column_bound hK hu.stronglyMeasurable_mk.measurable
    ((memLp_congr_ae hu.ae_eq_mk).mp (Lp.memLp u))
  have ha : h.linear u =ᵐ[σ.prod ν] column μ K u := (h.column_memLp u).coeFn_toLp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hM, lp_norm_sq, lp_norm_sq u]
  rw [integral_congr_ae ((ha.trans (column_congr hu.ae_eq_mk)).mono fun _ hz => by rw [hz]),
    integral_congr_ae (hu.ae_eq_mk.mono fun _ hz => by rw [hz])]
  exact hb.2

/-- The integral operator on the true product L² spaces. -/
def operator (h : FieldFibreBound σ μ ν K) :
    Lp ℂ 2 (σ.prod μ) →L[ℂ] Lp ℂ 2 (σ.prod ν) :=
  h.linear.mkContinuous (Real.sqrt h.bound.choose)
    (h.linear_bound h.bound.choose_spec.1 h.bound.choose_spec.2)

theorem operator_ae (h : FieldFibreBound σ μ ν K) (u : Lp ℂ 2 (σ.prod μ)) :
    ⇑(h.operator u) =ᵐ[σ.prod ν] fun z => ∫ x, K (z.1, z.2, x) * u (z.1, x) ∂μ :=
  (h.column_memLp u).coeFn_toLp

/-- The Hilbert adjoint is given by the conjugate-transposed kernel. -/
theorem adjoint (h : FieldFibreBound σ μ ν K) : h.operator.adjoint = h.transpose.operator := by
  ext v : 1
  apply (ext_iff_inner_right ℂ).mpr
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨_, _, hK⟩ := h.bound
  exact (trialFibre_inner (K := fun b z => K (b, z)) (hK.mono fun _ hb => hb.1)
    (h.operator_ae u) (h.transpose.operator_ae v)).symm

/-- On a measurable support with absolutely continuous conditional energy
laws, the entering phase tends strongly to zero after applying the kernel. -/
theorem decay (h : FieldFibreBound σ μ ν K) (c : Constants) {Ω : Set (B × X)}
    (hΩ : MeasurableSet Ω) {E : B × X → ℝ} (hE : Measurable E)
    (hac : ∀ᵐ b ∂σ, (μ.restrict {x | (b, x) ∈ Ω}).map (fun x => E (b, x)) ≪
      (volume : Measure ℝ))
    (hs : ∀ b y x, K (b, y, x) ≠ 0 → (b, x) ∈ Ω) (u : Lp ℂ 2 (σ.prod μ)) :
    Tendsto (fun t : ℝ =>
      h.operator (trialPhaseIsometry (σ.prod μ) (hE.const_mul (-(t / c.hbar))) u))
      (cocompact ℝ) (𝓝 0) := by
  let hu := Lp.aestronglyMeasurable u
  let g := hu.mk u
  have hg : Measurable g := hu.stronglyMeasurable_mk.measurable
  have hgi : MemLp g 2 (σ.prod μ) := (memLp_congr_ae hu.ae_eq_mk).mp (Lp.memLp u)
  let U (s : ℝ) (p : B × X) := cis (-(s * E p)) * g p
  have hU (s : ℝ) : Measurable (U s) := (fibrePhase_measurable (hE.const_mul s).neg).mul hg
  have hUnorm (s : ℝ) (p : B × X) : ‖U s p‖ = ‖g p‖ := by
    simp only [U, norm_mul, fibrePhase_norm, one_mul]
  have hUi (s : ℝ) : MemLp (U s) 2 (σ.prod μ) :=
    (memLp_congr_norm (hU s).aestronglyMeasurable hgi.aestronglyMeasurable
      (Eventually.of_forall (hUnorm s))).mpr hgi
  obtain ⟨_, _, hK⟩ := h.bound
  have hDi := (h.majorant_bound hK hg hgi).1
  have hle (s : ℝ) : ∀ᵐ z ∂σ.prod ν, ‖column μ K (U s) z‖ ^ 2 ≤ majorant μ K g z := by
    filter_upwards [h.rows_memLp,
      quasiMeasurePreserving_fst (ν := ν) |>.ae (trialMemLp_section (hUi s))]
      with z hKz hUz
    simpa only [majorant, hUnorm s] using column_pointwise hKz hUz
  have hpoint : ∀ᵐ z ∂σ.prod ν,
      Tendsto (fun s : ℝ => column μ K (U s) z) (cocompact ℝ) (𝓝 0) := by
    filter_upwards [h.rows_memLp, quasiMeasurePreserving_fst (ν := ν) |>.ae (trialMemLp_section hgi),
      quasiMeasurePreserving_fst (ν := ν) |>.ae hac] with z hKz hgz hz
    have hm : Measurable (fun x : X => (z.1, x)) := measurable_const.prodMk measurable_id
    have hmΩ : MeasurableSet {x | (z.1, x) ∈ Ω} := hΩ.preimage hm
    have hi := (hKz.integrable_mul hgz).restrict (s := {x | (z.1, x) ∈ Ω})
    refine (fieldOrbit_tendsto_of_ac (hE.comp hm) hz _ hi).congr fun s => ?_
    rw [← integral_indicator hmΩ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : (z.1, x) ∈ Ω
      · rw [indicator_of_mem (show x ∈ {x | (z.1, x) ∈ Ω} from hx)]
        simp only [U, Pi.mul_apply, Function.comp_apply]
        ring
      · rw [indicator_of_notMem (show x ∉ {x | (z.1, x) ∈ Ω} from hx)]
        have hk : K (z.1, z.2, x) = 0 := not_ne_iff.mp fun hne => hx (hs z.1 z.2 x hne)
        simp only [hk, zero_mul]
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hlim : Tendsto (fun s : ℝ => ∫ z, ‖column μ K (U s) z‖ ^ 2 ∂σ.prod ν)
      (cocompact ℝ) (𝓝 0) := by
    rw [← show (∫ _ : B × Y, (0 : ℝ) ∂σ.prod ν) = 0 from integral_zero _ _]
    refine tendsto_integral_filter_of_dominated_convergence (majorant μ K g)
      (Eventually.of_forall fun s => ((column_measurable h.measurable (hU s)).aestronglyMeasurable
        (μ := σ.prod ν)).norm.pow 2) (Eventually.of_forall fun s =>
          (hle s).mono fun _ hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)]) hDi ?_
    exact hpoint.mono fun _ hz => by
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hz.norm.pow 2
  have htime : Tendsto (fun t : ℝ => t / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun t : ℝ => ‖t / c.hbar‖) (cocompact ℝ) atTop
    simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
    exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum
  let V (t : ℝ) := trialPhaseIsometry (σ.prod μ) (hE.const_mul (-(t / c.hbar))) u
  have hV (t : ℝ) : ⇑(V t) =ᵐ[σ.prod μ] U (t / c.hbar) := by
    filter_upwards [trialPhaseIsometry_ae (σ.prod μ) (hE.const_mul (-(t / c.hbar))) u,
      hu.ae_eq_mk] with p hp hgp
    change V t p = cis (-(t / c.hbar) * E p) * u p at hp
    rw [hp, hgp]
    simp only [U, g, neg_mul]
  have hsq (t : ℝ) : ‖h.operator (V t)‖ ^ 2 =
      ∫ z, ‖column μ K (U (t / c.hbar)) z‖ ^ 2 ∂σ.prod ν := by
    rw [lp_norm_sq]
    exact integral_congr_ae (((h.operator_ae (V t)).trans (column_congr (hV t))).mono
      fun _ hz => congrArg (fun a : ℂ => ‖a‖ ^ 2) hz)
  have hn := (hlim.comp htime).congr fun t => (hsq t).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hn
  rw [Real.sqrt_zero] at hsqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact hsqrt.congr fun t => Real.sqrt_sq (norm_nonneg (h.operator (V t)))

end FieldFibreBound
end QG.Scalar.Scattering

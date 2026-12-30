import QG.Scalar.Scattering.Radial.OccupationLogMassInverse
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.Radial.RadialProduct
import QG.Scalar.Scattering.Delay.StarCarrier
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Identification of the bounded product operator with sharp principal values. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def radialWidthOperator (ϑ : Cutoff) (width : Option ℝ) : RadialScalarL2 →L[ℂ] RadialScalarL2 :=
  match width with
  | some w => radialFourierOperator ϑ w
  | none => starRadialOperator ϑ

private theorem radialWidthOperator_principal (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (f : RadialScalarL2) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => ∫ y in excision x ε, (kernel ϑ width x y : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (radialWidthOperator ϑ width f x)) := by
  cases width with
  | none => exact starRadialOperator_principal_L2 ϑ f
  | some w => exact radialFourierOperator_principal ϑ hw f

private theorem measurable_excision (x ε : ℝ) : MeasurableSet (excision x ε) := by
  unfold excision
  exact measurableSet_lt measurable_const (measurable_const.sub measurable_id).abs

private theorem integrableOn_kernel_mul {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => (kernel ϑ width x y : ℂ) * f y) (excision x ε) :=
  (radialSlice_integrable_L2 ϑ hw (hf.toLp f) x hε).congr <|
    ae_restrict_of_ae (hf.coeFn_toLp.mono fun y hy => congrArg ((kernel ϑ width x y : ℂ) * ·) hy)

private theorem tendsto_excision_of_rat {g : ℝ → ℂ} {x : ℝ} {a : ℂ}
    (hi : ∀ ε > (0 : ℝ), IntegrableOn g (excision x ε))
    (h : Tendsto (fun ε : ℚ => ∫ y in excision x (ε : ℝ), g y) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun ε : ℝ => ∫ y in excision x ε, g y) (𝓝[>] 0) (𝓝 a) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro δ hδ
  obtain ⟨η, hη, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp h (δ / 2) (half_pos hδ)
  refine ⟨η, hη, ?_⟩
  intro ε hε hlt
  have hε' : 0 < ε := hε
  have hlt' : ε < η := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hε'] using hlt
  obtain ⟨r, hr, hre, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto ε
  have hset : (⋃ j, excision x (r j : ℝ)) = excision x ε := by
    ext y
    simp only [mem_iUnion, excision, mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact (hre j).trans hj
    · intro hy
      exact ((hlim.eventually (gt_mem_nhds hy)).exists)
  have hmono : Monotone (fun j => excision x (r j : ℝ)) := by
    intro i j hij y hy
    change (r i : ℝ) < |x - y| at hy
    change (r j : ℝ) < |x - y|
    exact (Rat.cast_le.mpr (hr.antitone hij)).trans_lt hy
  have hconv := tendsto_setIntegral_of_monotone (fun j => measurable_excision x (r j))
    hmono (hset ▸ hi ε hε')
  rw [hset] at hconv
  have hball : ∀ᶠ j in atTop, (∫ y in excision x (r j : ℝ), g y) ∈ Metric.closedBall a (δ / 2) := by
    filter_upwards [hlim.eventually (gt_mem_nhds hlt')] with j hj
    have hjpos : 0 < r j := by exact_mod_cast hε'.trans (hre j)
    have hjdist : dist (r j) 0 < η := by
      simpa only [← Rat.dist_cast, Real.dist_eq, Rat.cast_zero, sub_zero,
        abs_of_pos (hε'.trans (hre j))] using hj
    exact (hbound hjpos hjdist).le
  exact (Metric.isClosed_closedBall.mem_of_tendsto hconv hball).trans_lt (half_lt_self hδ)

section Product

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def productExcision (ϑ : Cutoff) (width : Option ℝ) (f : X × ℝ → ℂ)
    (ε : ℝ) (z : X × ℝ) : ℂ :=
  ∫ y in excision z.2 ε, (kernel ϑ width z.2 y : ℂ) * f (z.1, y)

private theorem measurable_productExcision (ϑ : Cutoff) (width : Option ℝ)
    {f : X × ℝ → ℂ} (hf : Measurable f) (ε : ℝ) :
    Measurable (productExcision ϑ width f ε) := by
  let s : Set ((X × ℝ) × ℝ) := {t | ε < |t.1.2 - t.2|}
  let k (t : (X × ℝ) × ℝ) := (kernel ϑ width t.1.2 t.2 : ℂ) * f (t.1.1, t.2)
  have hs : MeasurableSet s := by unfold s; measurability
  have hk : Measurable k := by
    unfold k
    apply Measurable.mul ?_ (hf.comp (measurable_fst.fst.prodMk measurable_snd))
    apply Complex.continuous_ofReal.measurable.comp
    unfold kernel effectiveWidth
    cases width <;> exact Measurable.div
      ((ϑ.smooth 0).continuous.measurable.comp (by fun_prop)) (by fun_prop)
  have H := ((hk.indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable
  convert H using 1
  funext z
  simp only [productExcision, ← integral_indicator (measurable_excision z.2 ε)]
  congr 1

theorem ae_productExcision (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {g : X × ℝ → ℂ} (hg : MemLp g 2 (μ.prod (volume : Measure ℝ))) :
    ∀ᵐ z ∂μ.prod (volume : Measure ℝ),
      (∀ ε > (0 : ℝ), IntegrableOn (fun y => (kernel ϑ width z.2 y : ℂ) * g (z.1, y))
        (excision z.2 ε)) ∧
      Tendsto (fun ε => productExcision ϑ width g ε z) (𝓝[>] 0)
        (𝓝 (radialProductOperator μ (radialWidthOperator ϑ width) (hg.toLp g) z)) := by
  let f := hg.toLp g
  let T := radialWidthOperator ϑ width
  let o := radialProductOperator μ T f
  have hr : ∀ᵐ z ∂μ.prod (volume : Measure ℝ),
      Tendsto (fun ε : ℚ => productExcision ϑ width f ε z) (𝓝[>] 0) (𝓝 (o z)) := by
    apply (ae_prod_iff_ae_ae (measurableSet_tendsto_fun
      (fun ε : ℚ => measurable_productExcision ϑ width (Lp.stronglyMeasurable f).measurable (ε : ℝ))
      (Lp.stronglyMeasurable o).measurable)).mpr
    filter_upwards [ae_radialProductOperator_toLp (μ := μ) T f] with s hs
    obtain ⟨ho, hf, he⟩ := hs
    have hout : (fun y => T (hf.toLp _) y) =ᵐ[volume] fun y => o (s, y) := by
      rw [← he]
      exact ho.coeFn_toLp
    filter_upwards [hout, radialWidthOperator_principal ϑ hw (hf.toLp _)] with x hx hlim
    rw [← hx]
    have hreal : Tendsto (fun ε : ℝ => productExcision ϑ width f ε (s, x))
        (𝓝[>] 0) (𝓝 (T (hf.toLp _) x)) := by
      apply hlim.congr' (Eventually.of_forall fun ε => integral_congr_ae ?_)
      exact ae_restrict_of_ae (hf.coeFn_toLp.mono
        fun y hy => congrArg ((kernel ϑ width x y : ℂ) * ·) hy)
    have hcast : Tendsto (fun ε : ℚ => (ε : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : ContinuousAt (fun ε : ℚ => (ε : ℝ)) 0 := Rat.continuous_coe_real.continuousAt
        simpa only [Rat.cast_zero] using hc.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℚ)))
      · have he : ∀ᶠ ε : ℚ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
        exact he.mono fun ε hε => by
          change 0 < (ε : ℝ)
          exact_mod_cast hε
    exact hreal.comp hcast
  filter_upwards [hr, quasiMeasurePreserving_fst.ae (ae_memLp_radialSection hg),
      quasiMeasurePreserving_fst.ae (ae_ae_eq_curry_of_prod hg.coeFn_toLp)] with z hz hmem heq
  have hi {ε : ℝ} (hε : 0 < ε) := integrableOn_kernel_mul hmem ϑ hw z.2 hε
  refine ⟨fun ε => hi, tendsto_excision_of_rat (fun ε => hi) ?_⟩
  exact hz.congr' (Eventually.of_forall fun ε => integral_congr_ae
    (ae_restrict_of_ae (heq.mono fun y hy => congrArg ((kernel ϑ width z.2 y : ℂ) * ·) hy)))

end Product

/-- The scalar product outputs at the same chart coordinates, for all spins. -/
def occupationRadialProductOutput {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    (u : Sector (2+n))
    (hu : ∀ i, MemLp (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 u z.2 i)
      2 (occupationLogMassProduct n)) (z : OccupationLogMassSpace n) (i : Spins (2+n)) : ℂ :=
  let f : Lp ℂ 2 (occupationLogMassProduct n) :=
    (hu i).toLp (fun w : OccupationLogMassSpace n => restWave ϑ w.1.1 w.1.2 u w.2 i)
  radialProductOperator ((volume : Measure Space3).prod (occupationRestMeasure n))
    (radialWidthOperator ϑ width) f z

private theorem volume_absolutelyContinuous_occupationPacketMeasure (n : ℕ) :
    (volume : Measure (Shell (2+n))) ≪ occupationPacketMeasure n := by
  unfold occupationPacketMeasure
  apply withDensity_absolutelyContinuous'
  · apply Measurable.aemeasurable
    unfold onShell legMeasure
    fun_prop
  · filter_upwards [ae_shell_leg_ne_zero (2+n)] with p hp
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    exact Finset.prod_pos fun j _ => by
      unfold legMeasure
      exact inv_pos.mpr (by positivity [norm_pos_iff.mpr (hp j)])

/-- At each occupation of two or more, the raw canonical rest-wave columns
in product L² supply the physical principal value and identify it with the
pointwise reconstruction of the bounded scalar product outputs. -/
theorem occupationRadialProduct_principal (c : Constants) (ϑ : Cutoff)
    {width : Option ℝ} (hw : WidthValid width) {n : ℕ} (u : Sector (2+n))
    (hu : ∀ i, MemLp (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 u z.2 i)
      2 (occupationLogMassProduct n)) :
    HasPrincipalValue c ϑ width u ∧
      ∀ᵐ k ∂(volume : Measure (Shell (2+n))),
        let p : Shell (2+n) := c.hbar • k
        Canonical.LogMass.transform ϑ width u p =
          radialReconstruct p (occupationRadialProductOutput ϑ width u hu (occupationLogMassCoordinates ϑ p)) := by
  let o := occupationRadialProductOutput ϑ width u hu
  have hproduct : ∀ᵐ z ∂occupationLogMassProduct n, ∀ i,
      (∀ ε > (0 : ℝ), IntegrableOn
        (fun y => (kernel ϑ width z.2 y : ℂ) * restWave ϑ z.1.1 z.1.2 u y i) (excision z.2 ε)) ∧
      Tendsto (fun ε => productExcision ϑ width (fun z => restWave ϑ z.1.1 z.1.2 u z.2 i) ε z) (𝓝[>] 0)
        (𝓝 (o z i)) := by
    rw [ae_all_iff]
    intro i
    exact ae_productExcision ϑ hw (hu i)
  have hweighted := hproduct.filter_mono
    (withDensity_absolutelyContinuous (occupationLogMassProduct n) (occupationLogMassWeight ϑ)).ae_le
  have hinvariant := (measurePreserving_occupationLogMassCoordinates ϑ n).quasiMeasurePreserving.ae hweighted
  have hcart := (quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne').ae
    (hinvariant.filter_mono (volume_absolutelyContinuous_occupationPacketMeasure n).ae_le)
  have hs := (quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne').ae
    (ae_shell_massShell c (n := 2+n) (by omega))
  have hraw : ∀ᵐ k ∂(volume : Measure (Shell (2+n))),
      let p : Shell (2+n) := c.hbar • k
      (2 ≤ 2+n ∧ massShell p) ∧
      (∀ ε > (0 : ℝ), ∀ i, IntegrableOn (radialIntegrand ϑ width u p i)
        (excision (logCoordinate ϑ (total p)) ε)) ∧
      ∀ i, Tendsto (fun ε => radialSliceIntegral ϑ width u p ε i) (𝓝[>] 0)
        (𝓝 (o (occupationLogMassCoordinates ϑ p) i)) := by
    filter_upwards [hcart, hs] with k hk hks
    exact ⟨⟨by omega, hks⟩, fun ε hε i => (hk i).1 ε hε, fun i => (hk i).2⟩
  refine ⟨hasPrincipalValue_of_radialSlices c ϑ width u ?_, ?_⟩
  · exact hraw.mono fun _ hk _ => ⟨hk.2.1, _, hk.2.2⟩
  · exact hraw.mono fun _ hk => (transform_eq_radialReconstruct ϑ width hk.1 u _ hk.2.2).1

end QG.Scalar.Scattering

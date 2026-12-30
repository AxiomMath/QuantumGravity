import QG.Scalar.Fields.Reconstruction.SourcedInversePhysical
import QG.Scalar.Geometry.Dirichlet.PerturbNearby
import QG.Scalar.Geometry.Dirichlet.FirstVariationFinite
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The zero-source Dirichlet comparison at a sourced stationary lift.
The zero-source critical equation is unnecessary for this comparison. -/

noncomputable section
open Filter Matrix Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace QG.Scalar.Fields
open QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

private def tDirection : ParamPlane := ((1,0),0)
private def sDirection : ParamPlane := ((0,1),0)

private theorem plane_hasDerivAt_s (t s : ℝ) (X : PlaneInputs) :
    HasDerivAt (fun u : ℝ => (((t,u),X) : ParamPlane)) sDirection s :=
  ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s X)

private theorem plane_hasDerivAt_t (t s : ℝ) (X : PlaneInputs) :
    HasDerivAt (fun u : ℝ => (((u,s),X) : ParamPlane)) tDirection t :=
  ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s)).prodMk (hasDerivAt_const t X)

private def paramS (c : Constants) (p : ParamPlane) : ℝ :=
  fderiv ℝ (paramPlaneDensity c) p sDirection

private def paramTS (c : Constants) (p : ParamPlane) : ℝ :=
  fderiv ℝ (fderiv ℝ (paramPlaneDensity c)) p tDirection sDirection

private theorem paramS_hasDerivAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    HasDerivAt (fun s => paramPlaneDensity c ((p.1.1,s),p.2)) (paramS c p) p.1.2 := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 1)).differentiableAt_one.hasFDerivAt
  exact hf.comp_hasDerivAt_of_eq _ (plane_hasDerivAt_s _ _ _) rfl

private theorem paramTS_hasDerivAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    HasDerivAt (fun t => paramS c ((t,p.1.2),p.2)) (paramTS c p) p.1.1 := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  simpa only [paramS, paramTS, Function.comp_apply, map_zero, add_zero] using
    (hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _
      (plane_hasDerivAt_t _ _ _) rfl).clm_apply (hasDerivAt_const _ sDirection)

private theorem paramS_continuousAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContinuousAt (paramS c) p := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  exact hf.continuousAt.clm_apply continuousAt_const

private theorem paramTS_continuousAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContinuousAt (paramTS c) p := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  have hf' := hf.fderiv_right (m := 0) (by norm_num)
  exact (hf'.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const

private theorem mixed_line_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u d : E) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (t • u + s • d)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) 0 u d := by
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hlim : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hu.continuousAt.tendsto
  have hInner : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (t • u + s • d))
      (fderiv ℝ f (t • u) d) 0 := by
    filter_upwards [hlim.eventually (hf.eventually (by simp))] with t ht
    have hs : HasDerivAt (fun s : ℝ => t • u + s • d) d 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (t • u)
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
  have hF : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hOuter : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • u) d)
      (fderiv ℝ (fderiv ℝ f) 0 u d) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).clm_apply (hasDerivAt_const 0 d)
  exact (hOuter.congr_of_eventuallyEq (hInner.mono fun _ ht => ht.deriv)).deriv

private theorem paramTS_eq_coefficients (c : Constants) (X : PlaneInputs)
    (hX : ∀ᶠ t : ℝ in 𝓝 0, 0 < paramPlaneDet ((t,0),X))
    (h0 : 0 < paramPlaneDet ((0,0),X)) :
    paramTS c ((0,0),X) = ∑ i, ∑ j,
      densityJetCoefficient c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1) i j *
        X.2.2.1 i * X.2.2.2 j := by
  have hinner :
      (fun t : ℝ => deriv (fun s : ℝ => paramPlaneDensity c ((t,s),X)) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => paramS c ((t,0),X)) :=
    hX.mono fun t ht => (paramS_hasDerivAt c ht).deriv
  rw [← (paramTS_hasDerivAt c h0).deriv, ← hinner.deriv_eq]
  have h := densityAtJet_smooth c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1)
    0 (n := 2) (by simpa only [paramPlaneDet, paramPlaneJet, zero_smul, add_zero] using h0)
  exact (mixed_line_derivatives h X.2.2.1 X.2.2.2).trans
    (densityJet_hessian_expand c _ _ _ _)

private theorem auxJet_eq_zero_off_support {v : Aux} {x : Space3}
    (hx : x ∉ auxiliarySupport v) (i : AuxiliaryJet) : auxiliaryJet v i x = 0 := by
  have hSlot (i : AuxiliarySlot) : auxiliarySlot v i =ᶠ[𝓝 x] 0 := by
    have h : x ∉ tsupport (auxiliarySlot v i) := fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rcases i with i | ⟨i,k⟩
  · exact (hSlot i).eq_of_nhds
  · change partialD (auxiliarySlot v i) k x = 0
    rw [partialD, ((hSlot i).fderiv (𝕜 := ℝ)).eq_of_nhds]
    exact congrFun (partialD_zero k) x


/-- The actual mixed directional Hessian at a stationary canonical chart point,
with compact directions and spatial Lebesgue measure. -/
private theorem canonical_mixed_hessian_eq_at_source {c : Constants} {y : Amp} {a v w : Aux}
    {src : Space3 → Tensor}
    (h : Energy.Stationary c y src a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    auxiliaryHessian (Energy.action c y 0) a v w =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
  let K := auxiliarySupport v ∪ auxiliarySupport w
  have hK : IsCompact K := (auxiliarySupport_compact hv).union (auxiliarySupport_compact hw)
  let B := planeInputs c y a v w
  have hr := Energy.regularPoint_of_stationary h hy
  have hB : Continuous B := planeInputs_continuous hr hy (fun f hf => (h.regular f hf).1 2) hv hw
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ x, 0 < paramPlaneDet (p,B x) := by
    filter_upwards [Energy.plane_margins hr hv hw] with p hp x
    change 0 < (((baseDensityValues c y a x).shiftBy (valuesOfJet (planeJet v w (p,x))) 1).metric).det
    rw [densityPlane_metric (c := c) (y := y) (a := a) (v := v) (w := w) (p,x)]
    exact (hp x).1.det_pos
  have h0 (x : Space3) : 0 < paramPlaneDet ((0,0), B x) := hpos.self_of_nhds x
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hpos
  let r := r₀ / 2
  have hr' : 0 < r := half_pos hr₀
  have hrect {t s : ℝ} (ht : t ∈ Icc (-r) r) (hs : s ∈ Icc (-r) r) (x : Space3) :
      0 < paramPlaneDet ((t,s), B x) := by
    apply hball _ x
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, max_lt_iff]
    exact ⟨(abs_le.mpr ht).trans_lt (half_lt_self hr₀), (abs_le.mpr hs).trans_lt (half_lt_self hr₀)⟩
  let F (t s : ℝ) (x : Space3) := paramPlaneDensity c ((t,s),B x) - paramPlaneDensity c ((0,0),B x)
  let D (t s : ℝ) (x : Space3) := paramS c ((t,s),B x)
  let M (t : ℝ) (x : Space3) := paramTS c ((t,0),B x)
  let S := Icc (-r) r
  have hz : (0 : ℝ) ∈ Ioo (-r) r := by simp [hr']
  have hz' : (0 : ℝ) ∈ S := Ioo_subset_Icc_self hz
  have hproj : Continuous (fun p : TestPlane => ((p.1, B p.2) : ParamPlane)) :=
    continuous_fst.prodMk (hB.comp continuous_snd)
  have hproj₀ : Continuous (fun p : TestPlane => (((0,0), B p.2) : ParamPlane)) :=
    continuous_const.prodMk (hB.comp continuous_snd)
  have hprojT : Continuous (fun p : ℝ × Space3 => (((p.1,0), B p.2) : ParamPlane)) :=
    (continuous_fst.prodMk continuous_const).prodMk (hB.comp continuous_snd)
  have hF : ContinuousOn (fun p : TestPlane => F p.1.1 p.1.2 p.2) ((S ×ˢ S) ×ˢ K) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : TestPlane =>
      paramPlaneDensity c (q.1,B q.2) - paramPlaneDensity c ((0,0),B q.2)) p
    have hf := (paramPlaneDensity_smooth c (p.1,B p.2) (hrect hp.1.1 hp.1.2 p.2) (n := 0)).continuousAt
    have hf₀ := (paramPlaneDensity_smooth c ((0,0),B p.2) (h0 p.2) (n := 0)).continuousAt
    exact (hf.comp_of_eq (hproj.continuousAt (x := p)) rfl).sub (hf₀.comp_of_eq (hproj₀.continuousAt (x := p)) rfl)
  have hD : ContinuousOn (fun p : TestPlane => D p.1.1 p.1.2 p.2) ((S ×ˢ S) ×ˢ K) :=
    fun p hp => ((paramS_continuousAt c (p := (p.1,B p.2)) (hrect hp.1.1 hp.1.2 p.2)).comp_of_eq
      (hproj.continuousAt (x := p)) rfl).continuousWithinAt
  have hM : ContinuousOn (fun p : ℝ × Space3 => M p.1 p.2) (S ×ˢ K) :=
    fun p hp => ((paramTS_continuousAt c (p := ((p.1,0),B p.2)) (hrect hp.1 hz' p.2)).comp_of_eq
      (hprojT.continuousAt (x := p)) rfl).continuousWithinAt
  have hFs (x : Space3) (_ : x ∈ K) (t : ℝ) (ht : t ∈ S) (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun u => F t u x) (D t s x) s :=
    (paramS_hasDerivAt c (hrect ht hs x)).sub_const _
  have hDt (x : Space3) (_ : x ∈ K) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun u => D u 0 x) (M t x) t :=
    paramTS_hasDerivAt c (hrect ht hz' x)
  have hfinite : Energy.finite c y 0 a := by
    refine ⟨h.defined.1,h.defined.2.1,h.defined.2.2.1,?_⟩
    rw [show Energy.source c y 0 a = 0 from funext fun x => Energy.source_off c y 0 a x rfl]
    exact integrable_zero _ _ _
  have hre (p : TestPlane) :
      firstAuxDensity c y (a + p.1.1 • v + p.1.2 • w) p.2 = paramPlaneDensity c (p.1,B p.2) :=
    firstAuxDensity_eq_densityAtJet c (Energy.data y) a v w p.2 p.1.1 p.1.2
      (fun f hf => ((h.regular f hf).1 1).differentiable one_ne_zero p.2)
      (fun f hf => ((hv f hf).2 1).differentiable one_ne_zero p.2)
      (fun f hf => ((hw f hf).2 1).differentiable one_ne_zero p.2)
      (fun i j => (hr.metric i j).differentiable (by norm_num) p.2)
  have hA : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      Energy.action c y 0 (a + p.1 • v + p.2 • w) - Energy.action c y 0 a =
        ∫ x in K, F p.1 p.2 x := by
    filter_upwards [compact_zeroSource_plane_difference hr hy (fun f hf => (h.regular f hf).1) hfinite hv hw] with p hp
    rw [hp]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [hre (p,x)]
    have hb := hre (((0,0) : ℝ × ℝ),x)
    simp only [zero_smul, add_zero] at hb
    rw [hb]
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hA
  have he : (fun t : ℝ => deriv (fun s : ℝ => Energy.action c y 0 (a + t • v + s • w)) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) := by
    filter_upwards [hU] with t ht
    rw [← deriv_sub_const (Energy.action c y 0 a)]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV] with s hs
    exact @hUV (t,s) ⟨ht,hs⟩
  have hcoeff (x : Space3) : M 0 x = auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
    have hx : ∀ᶠ t : ℝ in 𝓝 0, 0 < paramPlaneDet ((t,0),B x) :=
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r) r from isOpen_Ioo.mem_nhds hz).mono
        fun _ ht => hrect (Ioo_subset_Icc_self ht) hz' x
    exact paramTS_eq_coefficients c (B x) hx (h0 x)
  calc
    auxiliaryHessian (Energy.action c y 0) a v w =
        deriv (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) 0 := he.deriv_eq
    _ = ∫ x in K, M 0 x := compact_mixed_deriv_integral hK hr' hF hD hM hFs hDt
    _ = ∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
      simp only [hcoeff]
      rw [← integral_indicator hK.measurableSet]
      apply integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        have hvx : x ∉ auxiliarySupport v := fun e => hx (Or.inl e)
        simp only [auxiliaryKernelDensity, auxJet_eq_zero_off_support hvx, mul_zero, zero_mul,
          Finset.sum_const_zero]

private def flatValueCoordinates : ValueCoordinates := ((fun i j => kr i j),0,0)

private theorem flatMetric :
    (DensityValues.ofCoords flatValueCoordinates).metric = (1 : Mat3) := by
  ext i j
  simp [DensityValues.ofCoords, flatValueCoordinates, kr, Matrix.one_apply]

private theorem flatDet : 0 < (DensityValues.ofCoords flatValueCoordinates).metric.det := by
  rw [flatMetric, Matrix.det_one]
  exact zero_lt_one

private theorem zeroEnergyData (c : Constants) : energyData c 0 = 0 := by
  rw [energyData, QG.Boson.amplitude_zero_label, toEnergy]
  funext k
  simp [weightedAmp]

private theorem vacuumStationary (c : Constants) : Energy.Stationary c 0 0 0 := by
  obtain ⟨r,hr,_,h⟩ := weightedLift_stationary c
  simpa only [weightedLift_origin, zeroEnergyData] using h 0 ((smallData_nhds hr).self_of_nhds)

private theorem vacuumSmooth (c : Constants) : SmoothEnergy (0 : Amp) := by
  simpa only [zeroEnergyData] using CarrierLabels.smoothLabels c 0

private theorem vacuumValues (c : Constants) (x : Space3) :
    baseDensityValues c 0 0 x = DensityValues.ofCoords flatValueCoordinates := by
  unfold baseDensityValues densityValues
  rw [energyData_zero_fields]
  simp only [DensityValues.ofCoords, flatValueCoordinates, Fields.metric, Energy.potentials, Energy.multipliers,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, one_mul]
  rfl

private theorem vacuumMetricFunction (c : Constants) :
    (Energy.data (0 : Amp)).metric c (Energy.potentials (0 : Aux)) = fun _ => (1 : Mat3) := by
  funext x
  exact (congrArg DensityValues.metric (vacuumValues c x)).trans flatMetric

private theorem vacuumRates (c : Constants) (x : Space3) :
    baseDensityRates c 0 0 x = DensityRates.ofCoords 0 := by
  unfold baseDensityRates densityRates
  rw [vacuumMetricFunction, energyData_zero_fields]
  simp [DensityRates.ofCoords, Fields.momentum, Energy.potentials, Energy.multipliers,
    entryD, partialD, fderiv_const_apply, fderiv_zero]
  rfl

private theorem variation_zero : QG.ScalarModel.variation (0 : Aux) := by
  intro f hf
  have he : f = 0 := by
    simpa [auxFields, List.mem_ofFn] using hf
  subst f
  exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩

private theorem baseCoords_continuous {c : Constants} {y : Amp} {a : Aux} {src : Space3 → Tensor}
    (h : Energy.Stationary c y src a) (hy : SmoothEnergy y) :
    Continuous (fun x => (baseDensityValues c y a x).coords) ∧
    Continuous (fun x => (baseDensityRates c y a x).coords) := by
  have hr := Energy.regularPoint_of_stationary h hy
  have hc := planeInputs_continuous hr hy (fun f hf => (h.regular f hf).1 2)
    variation_zero variation_zero
  exact ⟨hc.fst, hc.snd.fst⟩

private theorem jet_continuous {v : Aux} (hv : QG.ScalarModel.variation v) (i : AuxiliaryJet) :
    Continuous (auxiliaryJet v i) := by
  rcases i with i | ⟨i,k⟩
  · exact ((hv _ (auxiliarySlot_mem v i)).2 1).continuous
  · exact (partialD_smooth (m := 1) ((hv _ (auxiliarySlot_mem v i)).2 2) k).continuous

private theorem jet_zero_outside {v : Aux} {x : Space3} (hx : x ∉ auxiliarySupport v)
    (i : AuxiliaryJet) : auxiliaryJet v i x = 0 := by
  have h (j : AuxiliarySlot) : auxiliarySlot v j =ᶠ[𝓝 x] 0 := by
    have hj : x ∉ tsupport (auxiliarySlot v j) := fun ht => hx (mem_iUnion.mpr ⟨j,ht⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rcases i with i | ⟨i,k⟩
  · exact (h i).eq_of_nhds
  · change partialD (auxiliarySlot v i) k x = 0
    rw [partialD, ((h i).fderiv (𝕜 := ℝ)).eq_of_nhds]
    exact congrFun (partialD_zero k) x

private theorem canonicalHessianDensity_integrable {c : Constants} {y : Amp} {a v w : Aux} {src : Space3 → Tensor}
    (h : Energy.Stationary c y src a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    Integrable (auxiliaryKernelDensity (canonicalHessianKernel c y a) v w) := by
  obtain ⟨hV,hD⟩ := baseCoords_continuous h hy
  have hr := Energy.regularPoint_of_stationary h hy
  let Z := fun x => ((baseDensityValues c y a x).coords, (baseDensityRates c y a x).coords)
  have hZ : Continuous Z := hV.prodMk hD
  have hvalue (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hrate (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
  have hcoeff (i j : AuxiliaryJet) : Continuous (canonicalHessianKernel c y a i j) := by
    let F := fun z : ValueCoordinates × RateCoordinates =>
      densityJetCoefficient c (DensityValues.ofCoords z.1) (DensityRates.ofCoords z.2) i j
    have he : canonicalHessianKernel c y a i j = F ∘ Z := by
      funext x
      dsimp only [canonicalHessianKernel, F, Z, Function.comp_apply]
      rw [hvalue, hrate]
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : 0 < (DensityValues.ofCoords (Z x).1).metric.det := by
      rw [show DensityValues.ofCoords (Z x).1 = baseDensityValues c y a x from hvalue _]
      change 0 < ((Energy.data y).metric c (Energy.potentials a) x).det
      exact (hr.positive x).det_pos
    have hF : ContinuousAt F (Z x) := densityJetCoefficient_continuousAt_coords c (Z x) hp i j
    exact hF.comp (f := Z) (hZ.continuousAt (x := x))
  let F := auxiliaryKernelDensity (canonicalHessianKernel c y a) v w
  have hcont : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hcoeff i j).mul (jet_continuous hv i)).mul (jet_continuous hw j)
  have hk : HasCompactSupport F := by
    apply HasCompactSupport.intro (auxiliarySupport_compact hv)
    intro x hx
    simp only [F, auxiliaryKernelDensity, jet_zero_outside hx, mul_zero, zero_mul,
      Finset.sum_const_zero]
  exact hcont.integrable_of_hasCompactSupport hk

private theorem canonicalHessian_diff {c : Constants} {y : Amp} {a v w : Aux} {src : Space3 → Tensor}
    (h : Energy.Stationary c y src a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    auxiliaryHessian (Energy.action c y 0) a v w - auxiliaryHessian (Energy.action c 0 0) 0 v w =
      ∫ x, auxiliaryKernelDensity (fieldHessianDifference c flatValueCoordinates
        (fun x => (baseDensityValues c y a x).coords) (fun x => (baseDensityRates c y a x).coords)) v w x := by
  rw [canonical_mixed_hessian_eq_at_source h hy hv hw,
    canonical_mixed_hessian_eq_kernel (vacuumStationary c) (vacuumSmooth c) hv hw,
    ← integral_sub (canonicalHessianDensity_integrable h hy hv hw)
      (canonicalHessianDensity_integrable (vacuumStationary c) (vacuumSmooth c) hv hw)]
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [auxiliaryKernelDensity, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [fieldHessianDifference, fieldHessianCoefficient, canonicalHessianKernel, vacuumValues,
    vacuumRates]
  change _ = (densityJetCoefficient c (baseDensityValues c y a x) (baseDensityRates c y a x) i j -
    densityJetCoefficient c (DensityValues.ofCoords flatValueCoordinates) (DensityRates.ofCoords 0) i j) *
      auxiliaryJet v i x * auxiliaryJet w j x
  ring

/-- Any prescribed mixed Dirichlet tolerance holds on a sufficiently small
common ball of the strong physical and auxiliary sizes. -/
theorem canonicalDirichletFormClose_at_sourced_lift (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ (y : Amp) (a : Aux) (R : ℝ) (src : Space3 → Tensor), SmoothEnergy y → Energy.Stationary c y src a →
      SmallBranch.smallAux R a → xNorm 2 y + SmallBranch.auxNorm a ≤ r →
      DirichletFormClose (Energy.action c y 0) (Energy.action c 0 0) a 0 δ := by
  let J := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  have hJ : 0 < J := by
    have hcard : (0 : ℝ) < Fintype.card AuxiliaryJet := by exact_mod_cast Fintype.card_pos
    exact mul_pos (pow_pos hcard _) (pow_pos testSobolevConstant_pos _)
  let ε := δ / J
  have hε : 0 < ε := div_pos hδ hJ
  obtain ⟨rV,hrV,rD,hrD,hfield⟩ := fieldHessianDifference_small c flatValueCoordinates flatDet hε
  obtain ⟨CV,hCV,hvalues⟩ := baseDensityValues_pointwise_at_source c
  obtain ⟨CD,hCD,hrates⟩ := baseDensityRates_lpNorm_three_at_source c
  let r := min (rV / CV) (rD / CD)
  have hr : 0 < r := lt_min (div_pos hrV hCV) (div_pos hrD hCD)
  refine ⟨r,hr,fun y a R src hy h hs hsize => ?_⟩
  let V := fun x => (baseDensityValues c y a x).coords
  let D := fun x => (baseDensityRates c y a x).coords
  obtain ⟨hV,hD⟩ := baseCoords_continuous h hy
  obtain ⟨hDL,hDn⟩ := hrates y a R src hy h hs
  have hVV (x : Space3) : dist (V x) flatValueCoordinates ≤ rV := by
    rw [dist_eq_norm]
    exact (hvalues y a R src hy h hs x).trans (by
      simpa only [mul_comm CV] using (le_div_iff₀ hCV).mp (hsize.trans (min_le_left _ _)))
  have hDD : lpNorm D 3 volume ≤ rD :=
    hDn.trans (by
      simpa only [mul_comm CD] using (le_div_iff₀ hCD).mp (hsize.trans (min_le_right _ _)))
  have hkernel := hfield V D hV hD hVV hDL hDD
  have hclose := dirichletFormClose_of_kernel hkernel
    (fun _ hv _ hw => canonicalHessian_diff h hy hv hw)
  have hδeq : J * ε = δ := by dsimp [ε]; rw [mul_comm, div_mul_cancel₀ _ hJ.ne']
  simpa only [← hδeq] using hclose

end QG.Scalar.Fields

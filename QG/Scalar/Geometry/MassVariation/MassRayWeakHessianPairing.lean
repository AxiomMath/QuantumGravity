import QG.Scalar.Geometry.MassVariation.MassRayStrongLinearInverse
import QG.Scalar.Geometry.Dirichlet.PerturbNearby

/-! Physical weak Hessian pairings and their auxiliary variation on
compact tests. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction ENNReal

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

@[reducible] local instance weakStrongKernelNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance weakStrongKernelInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private testSlot_value compactAuxSubmodule dense_includeCompactWeak includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private compactAux_iff from QG.Scalar.Geometry.Dirichlet.InverseHilbert
open private jet_continuous jet_zero_outside from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private def strongJet (i : AuxiliaryJet) : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] BoundedField :=
  match i with
  | .inl q => dirichletValue 4 ∘L ContinuousLinearMap.proj q
  | .inr (q, k) => dirichletValue 3 ∘L dirichletDeriv 5 k ∘L ContinuousLinearMap.proj q

private theorem strongJet_rep {u : AuxiliarySlot → ScalarCompletion 6} {a : Aux}
    (h : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x) (i : AuxiliaryJet) :
    ⇑(strongJet i u) = auxiliaryJet a i := by
  rcases i with q | ⟨q,k⟩
  · exact funext (h q)
  · have he : ⇑(dirichletValue 4 (u q)) = auxiliarySlot a q := funext (h q)
    change ⇑(dirichletValue 3 (dirichletDeriv 5 k (u q))) = partialD (auxiliarySlot a q) k
    rw [← dirichletValue_partialD 3 k (u q), he]

private theorem dense_strongCompactSlots : DenseRange
    (fun v : compactAuxSubmodule => fun q => includeScalar 6 (testSlot q v.val)) := by
  have h := DenseRange.piMap (fun _ : AuxiliarySlot => (dense_scalar 6).comp dense_compactTest
    (includeScalar 6).continuous)
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨F, rfl⟩
  let a : TestAux := ((F (false, none), fun i => F (false, some i)),
    (F (true, none), fun i => F (true, some i)))
  have ha : compactAux a := (compactAux_iff a).2
    ⟨(F (false, none)).property, (F (true, none)).property,
      fun i => (F (false, some i)).property, fun i => (F (true, some i)).property⟩
  exact ⟨⟨a,ha⟩, funext fun ⟨b,q⟩ => by cases b <;> cases q <;> rfl⟩

private def weightedIntegral {g : Function3} (hg : Integrable g) : BoundedField →L[ℝ] ℝ := by
  have integ (f : BoundedField) : Integrable (fun x => f x * g x) :=
    hg.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  refine LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x * g x
      map_add' := fun f h => by
        simp only [BoundedContinuousFunction.add_apply, add_mul]
        exact integral_add (integ f) (integ h)
      map_smul' := fun c f => by
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _ } (∫ x, ‖g x‖) ?_
  intro f
  change ‖∫ x, f x * g x‖ ≤ _
  rw [mul_comm, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.norm.const_mul ‖f‖)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

private theorem weightedTest_integrable {L : AuxiliaryKernel} (hL : ∀ i j, Continuous (L i j))
    {v : TestAux} (hv : compactAux v) (i j : AuxiliaryJet) :
    Integrable (fun x => L i j x * auxiliaryJet (testAux v) j x) := by
  apply ((hL i j).mul (jet_continuous hv j)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (auxiliarySupport_compact hv)
  intro x hx
  change L i j x * auxiliaryJet (testAux v) j x = 0
  rw [jet_zero_outside hx, mul_zero]

/-- A continuous physical representative of the kernel pairs against
any strong variation in the original weak Hessian. Compact support is
required only of the second argument. -/
theorem weakHessianOperator_apply_strong_test (K : WeakHessianCoefficients)
    (L : AuxiliaryKernel) (hL : ∀ i j, Continuous (L i j))
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] L i j)
    (u : AuxiliarySlot → ScalarCompletion 6) (a : Aux)
    (ha : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x)
    (v : TestAux) (hv : compactAux v) :
    ⟪weakHessianOperator K (strongAuxiliaryForget u), includeWeakAux v⟫_ℝ =
      ∫ x, auxiliaryKernelDensity L a (testAux v) x := by
  let I (i j : AuxiliaryJet) := weightedIntegral (weightedTest_integrable hL hv i j)
  let F (w : AuxiliarySlot → ScalarCompletion 6) := ∑ i, ∑ j, I i j (strongJet i w)
  have hF : Continuous F := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (I i j).continuous.comp (strongJet i).continuous
  have hEval {w : AuxiliarySlot → ScalarCompletion 6} {b : Aux}
      (h : ∀ q x, dirichletValue 4 (w q) x = auxiliarySlot b q x) :
      F w = ∫ x, auxiliaryKernelDensity L b (testAux v) x := by
    have he (x : Space3) : auxiliaryKernelDensity L b (testAux v) x =
        ∑ i, ∑ j, strongJet i w x * (L i j x * auxiliaryJet (testAux v) j x) := by
      simp only [auxiliaryKernelDensity, strongJet_rep h]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hi (i j : AuxiliaryJet) :
        Integrable (fun x => strongJet i w x * (L i j x * auxiliaryJet (testAux v) j x)) :=
      (weightedTest_integrable hL hv i j).bdd_mul (strongJet i w).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => (strongJet i w).norm_coe_le_norm x)
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
    rfl
  rw [← hEval ha]
  refine dense_strongCompactSlots.induction_on u
    (isClosed_eq (((weakHessianOperator K).continuous.comp strongAuxiliaryForget.continuous).inner
      continuous_const) hF) ?_
  intro w
  have hforget : strongAuxiliaryForget (fun q => includeScalar 6 (testSlot q w.val)) =
      includeWeakAux w.val := by
    apply PiLp.ext
    intro q
    exact dirichletForget_test (by decide) _
  rw [hforget, weakHessianOperator_apply_compact K _ _ w.property hv,
    hEval (b := testAux w.val) (fun q x => by rw [← testSlot_value, dirichletValue_test])]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hK i)] with x hx
  simp only [auxiliaryKernelDensity, hx]

end QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private paramPlaneDet_continuous from QG.Scalar.Geometry.Dirichlet.PerturbContinuity
open private paramS paramTS paramS_hasDerivAt paramTS_hasDerivAt paramS_continuousAt
  paramTS_continuousAt paramTS_eq_coefficients from QG.Scalar.Geometry.Dirichlet.PerturbMixed
open private jet_continuous jet_zero_outside from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private theorem planeInputs_continuous_of_smooth_direction {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hv : ∀ f ∈ auxFields v, ContDiff ℝ 2 f)
    (hw : QG.ScalarModel.variation w) : Continuous (planeInputs c y a v w) := by
  have h := planeInputs_continuous hr hy ha variation_zero hw
  have hjet : Continuous (auxiliaryJetAt v ·) := by
    apply continuous_pi
    rintro (i | ⟨i,k⟩)
    · exact (hv _ (auxiliarySlot_mem v i)).continuous
    · exact (partialD_smooth (m := 1) (hv _ (auxiliarySlot_mem v i)) k).continuous
  exact h.fst.prodMk (h.snd.fst.prodMk (hjet.prodMk h.snd.snd.snd))

private theorem coordinates_values (H : DensityValues) : DensityValues.ofCoords H.coords = H := by
  cases H
  rfl

private theorem coordinates_rates (D : DensityRates) : DensityRates.ofCoords D.coords = D := by
  cases D
  rfl

private theorem values_shiftBy_zero (H J : DensityValues) : H.shiftBy J 0 = H := by
  cases H
  simp [DensityValues.shiftBy]

private theorem rates_shiftBy_zero (D J : DensityRates) : D.shiftBy J 0 = D := by
  cases D
  simp [DensityRates.shiftBy]

private theorem weakDensity_eq_paramS {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hv : ∀ f ∈ auxFields v, ContDiff ℝ 2 f) (t : ℝ) (x : Space3)
    (hp : 0 < paramPlaneDet ((t,0), planeInputs c y a v w x)) :
    fderiv ℝ (densityAtJet c (baseDensityValues c y (a + t • v) x)
      (baseDensityRates c y (a + t • v) x)) 0 (auxiliaryJetAt w x) =
      paramS c ((t,0), planeInputs c y a v w x) := by
  let H := baseDensityValues c y (a + t • v) x
  let D := baseDensityRates c y (a + t • v) x
  have hV : H = (baseDensityValues c y a x).shiftBy (valuesOfJet (auxiliaryJetAt v x)) t := by
    exact densityValues_affine c (Energy.data y) a v t x
  have hD : D = (baseDensityRates c y a x).shiftBy (ratesOfJet (auxiliaryJetAt v x)) t := by
    exact densityRates_affine c (Energy.data y) a v t x
      (fun f hf => (ha f hf).differentiable (by norm_num) x)
      (fun f hf => (hv f hf).differentiable (by norm_num) x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x)
  have he (s : ℝ) : paramPlaneDensity c ((t,s), planeInputs c y a v w x) =
      densityAtJet c H D (s • auxiliaryJetAt w x) := by
    simp only [paramPlaneDensity, planeInputs, coordinates_values, coordinates_rates, paramPlaneJet,
      densityAtJet, valuesOfJet_shiftBy, ratesOfJet_shiftBy, hV, hD]
    rw [← add_zero (s • auxiliaryJetAt w x)]
    rw [show (0 : AuxiliaryJetSpace) = (0 : ℝ) • auxiliaryJetAt v x from (zero_smul _ _).symm,
      valuesOfJet_shiftBy, ratesOfJet_shiftBy, values_shiftBy_zero, rates_shiftBy_zero]
  have hpos : 0 < (H.shiftBy (valuesOfJet 0) 1).metric.det := by
    unfold paramPlaneDet paramPlaneJet at hp
    simp only [planeInputs, coordinates_values, zero_smul, add_zero] at hp
    rw [← add_zero (t • auxiliaryJetAt v x),
      show (0 : AuxiliaryJetSpace) = (0 : ℝ) • auxiliaryJetAt w x from (zero_smul _ _).symm,
      valuesOfJet_shiftBy, values_shiftBy_zero, ← hV] at hp
    convert hp using 2
    have hzero : Matrix.of (fun _ _ : Axis => (0 : ℝ)) = 0 := by
      ext i j
      rfl
    cases H
    simp [valuesOfJet, DensityValues.shiftBy, hzero]
  have hline : HasDerivAt (fun s : ℝ => s • auxiliaryJetAt w x) (auxiliaryJetAt w x) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (auxiliaryJetAt w x)
  have hF := (densityAtJet_smooth c H D 0 hpos (n := 1)).differentiableAt_one.hasFDerivAt
  have h := hF.comp_hasDerivAt_of_eq 0 hline (zero_smul _ _).symm
  exact h.unique ((paramS_hasDerivAt c hp).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (he s).symm))

/-- Differentiate the real canonical first variation along a smooth,
possibly noncompact auxiliary direction. The compact test alone
localizes the Lebesgue integral. -/
theorem weakVariation_hasDerivAt_auxiliary {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hv : ∀ f ∈ auxFields v, ContDiff ℝ 2 f)
    (hw : QG.ScalarModel.variation w) :
    HasDerivAt (fun t : ℝ => weakVariation c y (a + t • v) w)
      (∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x) 0 := by
  let K := auxiliarySupport w
  have hK : IsCompact K := auxiliarySupport_compact hw
  let B := planeInputs c y a v w
  have hB : Continuous B := planeInputs_continuous_of_smooth_direction hr hy ha hv hw
  let Q (p : ℝ × Space3) : ParamPlane := ((p.1,0),B p.2)
  have hQ : Continuous Q := (continuous_fst.prodMk continuous_const).prodMk (hB.comp continuous_snd)
  have h0 (x : Space3) : 0 < paramPlaneDet (Q (0,x)) := by
    change 0 < paramPlaneDet ((0,0), planeInputs c y a v w x)
    rw [paramPlaneDet, planeInputs, coordinates_values]
    change 0 < (((baseDensityValues c y a x).shiftBy (valuesOfJet (planeJet v w ((0,0),x))) 1).metric).det
    rw [densityPlane_metric (c := c) (y := y) (a := a) (v := v) (w := w) ((0,0),x)]
    simpa only [zero_smul, add_zero, Energy.metric_data] using (hr.positive x).det_pos
  have hTube : {p : ℝ × Space3 | 0 < paramPlaneDet (Q p)} ∈ (𝓝 (0 : ℝ)) ×ˢ (𝓝ˢ K) := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x _
    rw [← nhds_prod_eq]
    exact (isOpen_lt continuous_const (paramPlaneDet_continuous.comp hQ)).mem_nhds (h0 x)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hTube
  have hpos (t : ℝ) (ht : t ∈ U) (x : Space3) (hx : x ∈ K) :
      0 < paramPlaneDet (Q (t,x)) := hUV ⟨ht, subset_of_mem_nhdsSet hV hx⟩
  obtain ⟨r,hr',hball⟩ := Metric.mem_nhds_iff.mp hU
  let J := Icc (-(r / 2)) (r / 2)
  have hJ (t : ℝ) (ht : t ∈ J) : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt (half_lt_self hr')
  let F (t : ℝ) (x : Space3) := paramS c (Q (t,x))
  let D (t : ℝ) (x : Space3) := paramTS c (Q (t,x))
  have hF : ContinuousOn (fun p : ℝ × Space3 => F p.1 p.2) (J ×ˢ K) := fun p hp =>
    ((paramS_continuousAt c (hpos _ (hJ _ hp.1) _ hp.2)).comp hQ.continuousAt).continuousWithinAt
  have hD : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (J ×ˢ K) := fun p hp =>
    ((paramTS_continuousAt c (hpos _ (hJ _ hp.1) _ hp.2)).comp hQ.continuousAt).continuousWithinAt
  have hInt := compact_integral_hasDerivAt hK (t := 0) (r := r/2) (by simp [hr']) hF hD
    (fun x hx t ht => paramTS_hasDerivAt c (hpos t (hJ t ht) x hx))
  have hEq : (fun t : ℝ => weakVariation c y (a + t • v) w) =ᶠ[𝓝 0]
      (fun t => ∫ x in K, F t x) := by
    filter_upwards [hU] with t ht
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact weakDensity_eq_paramS hr ha hv t x (hpos t ht x hx)
    · rw [indicator_of_notMem hx]
      have hz : auxiliaryJetAt w x = 0 := funext fun i => jet_zero_outside hx i
      rw [hz, map_zero]
  have hCoeff : (∫ x in K, D 0 x) =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have ht : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < paramPlaneDet ((t,0),B x) := (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U from hU).mono fun t ht => hpos t ht x hx
      rw [show D 0 x = paramTS c ((0,0),B x) from rfl, paramTS_eq_coefficients c (B x) ht (h0 x)]
      simp only [B, planeInputs, coordinates_values, coordinates_rates, auxiliaryKernelDensity,
        canonicalHessianKernel, auxiliaryJetAt]
    · rw [indicator_of_notMem hx]
      simp only [auxiliaryKernelDensity, jet_zero_outside hx, mul_zero, Finset.sum_const_zero]
  rw [← hCoeff]
  exact hInt.congr_of_eventuallyEq hEq

end QG.Scalar.Geometry.Dirichlet

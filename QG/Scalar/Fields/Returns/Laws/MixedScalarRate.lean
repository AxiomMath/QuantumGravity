import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
import QG.Geometry.Constraints.MatrixVariation
import QG.Scalar.Geometry.Dirichlet.ScalarEquation
import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Dirichlet.DensityCoefficients
import QG.Scalar.Geometry.Flow.ScaleGradient

/-! Vacuum rates of the scalar Hamiltonian on the actual stationary graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical
open QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def labelRay (c : Constants) (z : Label) (t : ℝ) : Amp :=
  t • energyData c z

private theorem ray_smooth (c : Constants) (z : Label) (t : ℝ) :
    SmoothEnergy (labelRay c z t) :=
  fun m => x_smul t (CarrierLabels.smoothLabels c z m)

private theorem ray_coordinates (c : Constants) (z : Label) (t : ℝ) :
    coordinates 2 (labelRay c z t) = t • coordinates 2 (energyData c z) :=
  coordinates_smul t (CarrierLabels.smoothLabels c z 2)

private theorem ray_data (c : Constants) (z : Label) (t : ℝ) :
    Energy.data (labelRay c z t) = fields (t • z) := by
  rw [labelRay, ← energyData_smul, Energy.data_energyData]

private def rayAux {c : Constants} (B : StationaryEnergy c) (z : Label) (t : ℝ) : Aux :=
  B.lift (labelRay c z t)

private def rayMetric {c : Constants} (B : StationaryEnergy c) (z : Label) (t : ℝ) : Metric3 :=
  (Energy.data (labelRay c z t)).metric c (Energy.potentials (rayAux B z t))

private def tensorAtPoint (c : Constants) (z : Label) (x : Space3) : Mat3 :=
  Matrix.of fun i j => c.kappa * z.1.1.val i j x

private theorem rayAux_zero {c : Constants} (B : StationaryEnergy c) (z : Label)
    (i : AuxiliarySlot) (x : Space3) : auxiliarySlot (rayAux B z 0) i x = 0 := by
  rw [rayAux, StationaryEnergy.lift, auxiliarySlot_realizeAux]
  change scalarValue x (slot i (B.w (coordinates 2 (labelRay c z 0)))) = 0
  rw [ray_coordinates, zero_smul, B.graph_zero, map_zero, map_zero]

private theorem rayAux_flat {c : Constants} (B : StationaryEnergy c) (z : Label)
    (i : AuxiliarySlot) (x : Space3) :
    HasDerivAt (fun t => auxiliarySlot (rayAux B z t) i x) 0 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • coordinates 2 (energyData c z))
      (coordinates 2 (energyData c z)) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 (energyData c z))
  have hw := B.graph_flat.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he := ((scalarValue x).comp (slot i)).hasFDerivAt.comp_hasDerivAt 0 hw
  convert he using 1
  · funext t
    rw [rayAux, StationaryEnergy.lift, auxiliarySlot_realizeAux]
    change scalarValue x (slot i (B.w (coordinates 2 (labelRay c z t)))) = _
    rw [ray_coordinates]
    rfl
  · rw [zero_apply, map_zero]

private theorem rayMetric_apply {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) (i j : Axis) :
    rayMetric B z t x i j = (1 + auxiliarySlot (rayAux B z t) (false, none) x) *
      (1 : Mat3) i j + t * tensorAtPoint c z x i j := by
  rw [rayMetric, ray_data]
  simp only [Fields.metric, Energy.potentials, fields, auxiliarySlot, Matrix.of_apply,
    tensorAtPoint, Prod.smul_fst, Submodule.coe_smul, Pi.smul_apply]
  rw [Matrix.one_apply]
  change (1 + (rayAux B z t).1.1 x) * kr i j + c.kappa * (t * z.1.1.val i j x) =
    (1 + (rayAux B z t).1.1 x) * kr i j + t * (c.kappa * z.1.1.val i j x)
  ring

private theorem rayMetric_zero {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) : rayMetric B z 0 x = 1 := by
  ext i j
  rw [rayMetric_apply, rayAux_zero, add_zero, one_mul, zero_mul, add_zero]

private theorem rayMetric_variation {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) : MatVariation (fun t => rayMetric B z t x) (tensorAtPoint c z x) := by
  intro i j
  simp_rw [rayMetric_apply]
  have h := (((rayAux_flat B z (false, none) x).const_add 1).mul_const ((1 : Mat3) i j)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (tensorAtPoint c z x i j))
  rw [zero_mul, one_mul, zero_add] at h
  exact h

private theorem tensorAtPoint_trace (c : Constants) (z : Label) (x : Space3) :
    (tensorAtPoint c z x).trace = 0 := by
  simp only [tensorAtPoint, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ← Finset.mul_sum,
    (tt_spec z.1.1).2.1, mul_zero]

/-- On every physical label ray the densitized inverse spatial metric has
first derivative minus the TT metric variation, and the volume has derivative zero. -/
theorem stationaryScalarCoefficients {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) :
    (∀ i j, HasDerivAt
      (fun t : ℝ => densInv ((Energy.data (t • energyData c z)).metric c
        (Energy.potentials (B.lift (t • energyData c z)))) x i j)
      (-c.kappa * z.1.1.val i j x) (0 : ℝ)) ∧
    HasDerivAt (fun t : ℝ => Real.sqrt (((Energy.data (t • energyData c z)).metric c
      (Energy.potentials (B.lift (t • energyData c z)))) x).det) 0 (0 : ℝ) := by
  have h := rayMetric_variation B z x
  have h₀ : rayMetric B z 0 x = 1 := rayMetric_zero B z x
  have hs : (rayMetric B z 0 x).IsSymm := by rw [h₀]; exact Matrix.isSymm_one
  have hp : 0 < (rayMetric B z 0 x).det := by rw [h₀, Matrix.det_one]; norm_num
  have htrace : dot3 ((1 : Mat3)⁻¹) (tensorAtPoint c z x) = 0 := by
    rw [inv_one, dot3_trace, Matrix.transpose_one, Matrix.one_mul, tensorAtPoint_trace]
  have hd := h.density hs hp
  have hv := h.volume hs hp
  rw [h₀, htrace] at hd hv
  refine ⟨fun i j => ?_, ?_⟩
  · change HasDerivAt (fun t : ℝ => densInv (rayMetric B z t) x i j) _ (0 : ℝ)
    simpa only [densInv, Matrix.det_one, Real.sqrt_one, inv_one, zero_div, zero_smul, zero_sub,
      Matrix.one_mul, Matrix.mul_one, one_smul, Matrix.neg_apply, tensorAtPoint,
      Matrix.of_apply, neg_mul] using hd i j
  · change HasDerivAt (fun t : ℝ => Real.sqrt (rayMetric B z t x).det) 0 (0 : ℝ)
    simpa only [zero_div, mul_zero] using hv

private def rayInput {c : Constants} (B : StationaryEnergy c) (z : Label) (t : ℝ) : FieldInput :=
  let p := t • coordinates 2 (energyData c z)
  (p, B.w p)

private theorem rayInput_analytic {c : Constants} (B : StationaryEnergy c) (z : Label) :
    AnalyticAt ℝ (rayInput B z) 0 := by
  let L : ℝ →L[ℝ] Phase := (1 : ℝ →L[ℝ] ℝ).smulRight (coordinates 2 (energyData c z))
  have h := B.graph_analytic 0 (Metric.mem_ball_self B.positive)
  exact (L.analyticAt 0).prod (h.comp_of_eq (L.analyticAt 0) (map_zero L))

private theorem rayInput_zero {c : Constants} (B : StationaryEnergy c) (z : Label) :
    rayInput B z 0 = 0 := by simp [rayInput, B.graph_zero]

private theorem rayValues_family {c : Constants} (B : StationaryEnergy c) (z : Label) :
    ValueFamily (fun t x => fieldValues c (rayInput B z t) x) := by
  have h (L : FieldInput →L[ℝ] ScalarCompletion 2) :
      Coefficient (fun t x => scalarValue x (L (rayInput B z t))) :=
    .potential ((L.analyticAt _).comp (rayInput_analytic B z)) (by rw [rayInput_zero, map_zero])
  exact ⟨fun i j => (Coefficient.const (kr i j)).add (h (metricInput c i j)),
    h lapseInput, fun i => h (shiftInput i)⟩

private theorem rayValues_eq {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) :
    fieldValues c (rayInput B z t) x =
      ⟨rayMetric B z t x, (rayAux B z t).2.1 x, fun i => (rayAux B z t).2.2 i x⟩ := by
  have h := fieldValues_eq_baseDensityValues c (ray_smooth c z t)
    (B.w (coordinates 2 (labelRay c z t))) x
  change fieldValues c (rayInput B z t) x = _
  rw [rayInput, ← ray_coordinates]
  exact h

private def rayLapse {c : Constants} (B : StationaryEnergy c) (z : Label) (t : ℝ) (x : Space3) :
    ℝ := 1 + (rayAux B z t).2.1 x

private def rayShift {c : Constants} (B : StationaryEnergy c) (z : Label) (i : Axis)
    (t : ℝ) (x : Space3) : ℝ := (rayAux B z t).2.2 i x

private def rayDensity {c : Constants} (B : StationaryEnergy c) (z : Label) (i j : Axis)
    (t : ℝ) (x : Space3) : ℝ := rayLapse B z t x * densInv (rayMetric B z t) x i j

private def rayInverseVolume {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) : ℝ := rayLapse B z t x / Real.sqrt (rayMetric B z t x).det

private def unitScalarGradient (i : Axis) : DensityRates :=
  { zeroRates with scalarGrad := Pi.single i 1 }

private def unitScalarMomentum : DensityRates :=
  { zeroRates with scalarMomentum := 1 }

private theorem densityRatePair_gradient (c : Constants) (H : DensityValues) (i j : Axis) :
    2 * densityRatePair c H (unitScalarGradient i) (unitScalarGradient j) =
      (1 + H.lapseCorrection) * (Real.sqrt H.metric.det * H.metric⁻¹ i j) := by
  simp [densityRatePair, unitScalarGradient, zeroRates, connectionOfRates, connFlux,
    connectionPair, metricLieOfRates, dot3, Matrix.mul_apply, Matrix.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite]
  ring

private theorem densityRatePair_momentum (c : Constants) (H : DensityValues) :
    2 * densityRatePair c H unitScalarMomentum unitScalarMomentum =
      (1 + H.lapseCorrection) / Real.sqrt H.metric.det := by
  simp [densityRatePair, unitScalarMomentum, zeroRates, connectionOfRates, connFlux,
    connectionPair, metricLieOfRates, dot3, Matrix.mul_apply]
  ring

private theorem rayDensity_coefficient {c : Constants} (B : StationaryEnergy c) (z : Label) (i j : Axis) :
    Coefficient (rayDensity B z i j) := by
  have hp : 0 < (fieldValues c (rayInput B z 0) 0).metric.det := by
    rw [rayValues_eq, rayMetric_zero, Matrix.det_one]
    norm_num
  apply ((Coefficient.const 2).mul ((rayValues_family B z).pair hp c
    (unitScalarGradient i) (unitScalarGradient j))).congr
  refine Eventually.of_forall fun t x => ?_
  rw [densityRatePair_gradient, rayValues_eq]
  rfl

private theorem rayInverseVolume_coefficient {c : Constants} (B : StationaryEnergy c) (z : Label) :
    Coefficient (rayInverseVolume B z) := by
  have hp : 0 < (fieldValues c (rayInput B z 0) 0).metric.det := by
    rw [rayValues_eq, rayMetric_zero, Matrix.det_one]
    norm_num
  apply ((Coefficient.const 2).mul ((rayValues_family B z).pair hp c
    unitScalarMomentum unitScalarMomentum)).congr
  exact Eventually.of_forall fun t x => by rw [densityRatePair_momentum, rayValues_eq]; rfl

private theorem rayShift_coefficient {c : Constants} (B : StationaryEnergy c) (z : Label) (i : Axis) :
    Coefficient (rayShift B z i) :=
  ((rayValues_family B z).shift i).congr (Eventually.of_forall fun t x =>
    congrArg (fun v : DensityValues => v.shift i) (rayValues_eq B z t x))

private theorem rayDensity_deriv {c : Constants} (B : StationaryEnergy c) (z : Label)
    (i j : Axis) (x : Space3) :
    HasDerivAt (fun t => rayDensity B z i j t x) (-c.kappa * z.1.1.val i j x) 0 := by
  have h := (rayAux_flat B z (true, none) x).const_add 1
  have h₀ : (rayAux B z 0).2.1 x = 0 := rayAux_zero B z (true, none) x
  have hd := (stationaryScalarCoefficients B z x).1 i j
  have hr := h.mul hd
  change HasDerivAt (fun t => rayDensity B z i j t x) _ _ at hr
  simp only [auxiliarySlot, h₀, add_zero, zero_mul, one_mul, zero_add] at hr
  exact hr

private theorem rayInverseVolume_deriv {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) : HasDerivAt (fun t => rayInverseVolume B z t x) 0 0 := by
  have h := (rayAux_flat B z (true, none) x).const_add 1
  have hv := (stationaryScalarCoefficients B z x).2
  change HasDerivAt (fun t : ℝ => Real.sqrt (rayMetric B z t x).det) 0 0 at hv
  have h₀ : Real.sqrt (rayMetric B z 0 x).det = 1 := by rw [rayMetric_zero, Matrix.det_one, Real.sqrt_one]
  have hr := h.div hv (by rw [h₀]; norm_num)
  change HasDerivAt (fun t => rayInverseVolume B z t x) _ _ at hr
  simp only [h₀, zero_mul, mul_zero, sub_zero, one_pow, zero_div] at hr
  exact hr

private theorem coefficient_test_product {f : ℝ → Function3} (hf : Coefficient f) (q : Test) :
    ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = f t x * q x := by
  obtain ⟨a, u, ha, hu, _, h⟩ := hf
  let q' := includeScalar 2 q
  refine ⟨fun t => a t • q' + scalarMul (u t) q', ?_, ?_⟩
  · exact (ha.smul analyticAt_const).add ((scalarMul.analyticAt_bilinear _).comp
      (hu.prod analyticAt_const))
  · filter_upwards [h] with t ht x
    have hm : scalarValue x (scalarMul (u t) q') = scalarValue x (u t) * scalarValue x q' :=
      scalarMul_apply _ _ _
    simp only [map_add, map_smul, smul_eq_mul, hm, q', scalarValue_test, ht, add_mul]

private theorem add_strong_family {f g : ℝ → Function3}
    (hf : ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = f t x)
    (hg : ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = g t x) :
    ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = f t x + g t x := by
  obtain ⟨U, hU, hf⟩ := hf
  obtain ⟨V, hV, hg⟩ := hg
  refine ⟨fun t => U t + V t, hU.add hV, ?_⟩
  filter_upwards [hf, hg] with t hf hg x
  rw [map_add, hf, hg]

private theorem sum_strong_family {ι : Type*} {f : ι → ℝ → Function3}
    (s : Finset ι)
    (h : ∀ i ∈ s, ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = f i t x) :
    ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = ∑ i ∈ s, f i t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun _ x => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_strong_family (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private def normalizedCurrent {c : Constants} (B : StationaryEnergy c) (z : Label)
    (i : Axis) (t : ℝ) (x : Space3) : ℝ :=
  (∑ j, rayDensity B z i j t x * partialD z.1.2 j x) + rayShift B z i t x * z.2.2 x

private def normalizedConfiguration {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) : ℝ :=
  rayInverseVolume B z t x * z.2.2 x + ∑ i, rayShift B z i t x * partialD z.1.2 i x

private theorem current_strong_family {c : Constants} (B : StationaryEnergy c) (z : Label)
    (i : Axis) :
    ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = normalizedCurrent B z i t x :=
  add_strong_family
    (sum_strong_family Finset.univ fun j _ =>
      coefficient_test_product (rayDensity_coefficient B z i j) (testD j z.1.2))
    (coefficient_test_product (rayShift_coefficient B z i) z.2.2)

private theorem configuration_strong_family {c : Constants} (B : StationaryEnergy c) (z : Label) :
    ∃ U : ℝ → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = normalizedConfiguration B z t x :=
  add_strong_family (coefficient_test_product (rayInverseVolume_coefficient B z) z.2.2)
    (sum_strong_family Finset.univ fun i _ =>
      coefficient_test_product (rayShift_coefficient B z i) (testD i z.1.2))

/-- The first variation of the normalized scalar current along a physical label ray. -/
def mixedScalarCurrent (c : Constants) (z : Label) (i : Axis) (x : Space3) : ℝ :=
  ∑ j, (-c.kappa * z.1.1.val i j x) * partialD z.1.2 j x

private theorem normalizedCurrent_deriv {c : Constants} (B : StationaryEnergy c) (z : Label)
    (i : Axis) (x : Space3) :
    HasDerivAt (fun t => normalizedCurrent B z i t x) (mixedScalarCurrent c z i x) 0 := by
  have h := (rayAux_flat B z (true, some i) x).mul_const (z.2.2 x)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (rayDensity_deriv B z i j x).mul_const (partialD z.1.2 j x)
  have he := hs.add h
  rw [zero_mul, add_zero] at he
  exact he

private theorem normalizedConfiguration_deriv {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) : HasDerivAt (fun t => normalizedConfiguration B z t x) 0 0 := by
  have h := (rayInverseVolume_deriv B z x).mul_const (z.2.2 x)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (rayAux_flat B z (true, some i) x).mul_const (partialD z.1.2 i x)
  have he := h.add hs
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at he
  exact he

private theorem analyticStrong_partialD {f : ℝ → Function3} {g : Function3}
    {U : ℝ → ScalarCompletion 2} (hU : AnalyticAt ℝ U 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, scalarValue x (U t) = f t x)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) 0) (i : Axis) (x : Space3) :
    AnalyticAt ℝ (fun t => partialD (f t) i x) 0 ∧
      HasDerivAt (fun t => partialD (f t) i x) (partialD g i x) 0 := by
  let L := (BoundedContinuousFunction.evalCLM ℝ x) ∘L scalarDerivativeBCF [i] (by simp)
  have hL (u : ScalarCompletion 2) : L u = partialD (fun y => scalarValue y u) i x :=
    (congrFun (scalarDerivativeBCF_partialD i u) x).symm
  have hx : (fun t => L (U t)) =ᶠ[𝓝 (0 : ℝ)] fun t => partialD (f t) i x := by
    filter_upwards [he] with t ht
    rw [hL, funext ht]
  have hg (x : Space3) : scalarValue x (deriv U 0) = g x := by
    have h := (scalarValue x).hasFDerivAt.comp_hasDerivAt 0 hU.differentiableAt.hasDerivAt
    exact (h.congr_of_eventuallyEq (he.mono fun _ he => (he x).symm)).unique (hd x)
  refine ⟨((L.analyticAt _).comp hU).congr hx, ?_⟩
  have h := (L.hasFDerivAt.comp_hasDerivAt 0 hU.differentiableAt.hasDerivAt).congr_of_eventuallyEq hx.symm
  rw [hL, funext hg] at h
  exact h

private theorem normalizedMomentum_deriv {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) :
    AnalyticAt ℝ (fun t => divergence (fun i => normalizedCurrent B z i t) x) 0 ∧
      HasDerivAt (fun t => divergence (fun i => normalizedCurrent B z i t) x)
        (divergence (mixedScalarCurrent c z) x) 0 := by
  have h (i : Axis) : AnalyticAt ℝ (fun t => partialD (normalizedCurrent B z i t) i x) 0 ∧
      HasDerivAt (fun t => partialD (normalizedCurrent B z i t) i x)
        (partialD (mixedScalarCurrent c z i) i x) 0 := by
    obtain ⟨U, hU, he⟩ := current_strong_family B z i
    exact analyticStrong_partialD hU he (normalizedCurrent_deriv B z i) i x
  exact ⟨Finset.univ.analyticAt_sum (fun i _ => (h i).1),
    HasDerivAt.fun_sum (fun i _ => (h i).2)⟩

private theorem normalizedConfiguration_analytic {c : Constants} (B : StationaryEnergy c) (z : Label)
    (x : Space3) : AnalyticAt ℝ (fun t => normalizedConfiguration B z t x) 0 := by
  obtain ⟨U, hU, he⟩ := configuration_strong_family B z
  exact (((scalarValue x).analyticAt _).comp hU).congr (he.mono fun t h => h x)

private theorem ray_pi {c : Constants} (z : Label) (t : ℝ) (x : Space3) :
    (Energy.data (labelRay c z t)).pi x = t * z.2.2 x := by
  rw [ray_data]
  rfl

private theorem ray_partialD {c : Constants} (z : Label) (t : ℝ) (i : Axis) (x : Space3) :
    partialD (Energy.data (labelRay c z t)).phi i x = t * partialD z.1.2 i x := by
  rw [ray_data]
  exact congrFun (partialD_scale t z.1.2 i) x

private def rayGenerator {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) : Direction :=
  Hamiltonian.generator c (Energy.data (labelRay c z t)) (Energy.potentials (rayAux B z t))
    (1 + (rayAux B z t).2.1) (rayAux B z t).2.2 x

private theorem rayGenerator_configuration {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) : (rayGenerator B z t x).phi = t * normalizedConfiguration B z t x := by
  simp only [rayGenerator, Hamiltonian.generator, ray_pi, ray_partialD, normalizedConfiguration,
    rayInverseVolume, rayLapse, rayMetric, rayShift, Pi.add_apply, Pi.one_apply]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rayGenerator_momentum {c : Constants} (B : StationaryEnergy c) (z : Label)
    (t : ℝ) (x : Space3) :
    (rayGenerator B z t x).pi = t * divergence (fun i => normalizedCurrent B z i t) x := by
  change divergence (scalarFlow (rayMetric B z t) (Energy.data (labelRay c z t))
    (1 + (rayAux B z t).2.1) (rayAux B z t).2.2) x = _
  rw [← div_scale]
  congr 1
  funext i y
  simp only [scalarFlow, ray_pi, ray_partialD, normalizedCurrent, rayDensity, rayLapse,
    rayShift, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.one_apply, Finset.mul_sum, mul_add]
  have h : (∑ j, (1 + (rayAux B z t).2.1 y) * (densInv (rayMetric B z t) y i j *
      (t * partialD z.1.2 j y))) =
      ∑ j, t * ((1 + (rayAux B z t).2.1 y) * densInv (rayMetric B z t) y i j *
        partialD z.1.2 j y) := Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

private theorem second_of_linear_factor {F H : ℝ → ℝ} {H' : ℝ}
    (hH : AnalyticAt ℝ H 0) (hD : HasDerivAt H H' 0)
    (he : F =ᶠ[𝓝 0] fun t => t * H t) :
    iteratedDeriv 2 F 0 = 2 * H' := by
  rw [he.iteratedDeriv_eq 2, show 2 = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  have hnear : deriv (fun t => t * H t) =ᶠ[𝓝 (0 : ℝ)] fun t => H t + t * deriv H t := by
    filter_upwards [hH.eventually_analyticAt] with t ht
    exact (show HasDerivAt (fun s => s * H s) (H t + t * deriv H t) t from by
      have h := (hasDerivAt_id' t).mul ht.differentiableAt.hasDerivAt
      rw [one_mul] at h
      exact h).deriv
  rw [hnear.deriv_eq]
  have h := hD.add ((hasDerivAt_id' (0 : ℝ)).mul hH.deriv.differentiableAt.hasDerivAt)
  rw [one_mul, zero_mul, add_zero, hD.deriv, ← two_mul] at h
  exact h.deriv

private theorem ray_inBall {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    (z : Label) : ∀ᶠ t in 𝓝 (0 : ℝ), inBall G.radius (labelRay c z t) := by
  have h0 : inBall G.radius (0 : Amp) := ⟨x_zero 2, by simpa only [xNorm_zero] using G.positive⟩
  simpa only [labelRay, zero_add] using energy_ray_ball h0 (CarrierLabels.smoothLabels c z 2)

/-- The actual scalar Hamilton equations have zero second configuration rate
and twice the divergence of the first variation of the normalized current
on a physical ray. -/
theorem stationaryScalarRay_second {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (z : Label) (x : Space3) :
    iteratedDeriv 2 (fun t : ℝ => velocity (G.grad (t • energyData c z)) sc x) 0 = 0 ∧
    iteratedDeriv 2 (fun t : ℝ => velocity (vectorField (G.grad (t • energyData c z))) sc x) 0 =
      2 * divergence (mixedScalarCurrent c z) x := by
  constructor
  · have h := second_of_linear_factor (normalizedConfiguration_analytic B z x)
      (normalizedConfiguration_deriv B z x)
      (F := fun t => velocity (G.grad (labelRay c z t)) sc x) (by
        filter_upwards [ray_inBall G z] with t ht
        exact (congrFun (G.scalar_configuration ht (ray_smooth c z t)) x).trans
          (rayGenerator_configuration B z t x))
    simpa only [labelRay, mul_zero] using h
  · exact second_of_linear_factor (normalizedMomentum_deriv B z x).1
      (normalizedMomentum_deriv B z x).2 (by
        filter_upwards [ray_inBall G z] with t ht
        exact (congrFun (G.scalar_momentum ht (ray_smooth c z t)) x).trans
          (rayGenerator_momentum B z t x))

private theorem label_coordinates_add (c : Constants) (m : ℕ) (z w : Label) :
    coordinates m (energyData c (z + w)) =
      coordinates m (energyData c z) + coordinates m (energyData c w) := by
  have h : energyData c (z + w) = energyData c z + energyData c w := by
    funext k
    simp only [energyData, toEnergy, weightedAmp, amplitude_add_label, Pi.add_apply, smul_add]
  rw [h, coordinates_add (CarrierLabels.smoothLabels c z m) (CarrierLabels.smoothLabels c w m)]

private theorem label_coordinates_sub (c : Constants) (m : ℕ) (z w : Label) :
    coordinates m (energyData c (z - w)) =
      coordinates m (energyData c z) - coordinates m (energyData c w) := by
  have h : energyData c (z - w) = energyData c z - energyData c w := by
    funext k
    simp only [energyData, toEnergy, weightedAmp, amplitude_sub_label, Pi.sub_apply, smul_sub]
  rw [h, coordinates_sub (CarrierLabels.smoothLabels c z m) (CarrierLabels.smoothLabels c w m)]

private theorem gradScale_analyticAt_zero {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (m : ℕ) : AnalyticAt ℝ (G.gradScale m) 0 := by
  apply G.gradScale_analyticAt
  rw [map_zero]
  exact Metric.mem_ball_self G.positive

private theorem ray_second_through {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) (m : ℕ)
    (z : Label) (L : Phase →L[ℝ] E) :
    L (vacuumGradientSecond (G.gradScale m) (coordinates (2 + m) (energyData c z))) =
      iteratedDeriv 2 (fun t : ℝ => L (coordinates (2 + m) (G.grad (labelRay c z t)))) 0 := by
  let p := coordinates (2 + m) (energyData c z)
  let line := fun t : ℝ => t • p
  let A := L ∘ G.gradScale m
  have hA := (L.analyticAt _).comp (gradScale_analyticAt_zero G m)
  have he : (fun t => L (coordinates (2 + m) (G.grad (labelRay c z t)))) =ᶠ[𝓝 (0 : ℝ)] A ∘ line := by
    filter_upwards [ray_inBall G z] with t ht
    have h := G.gradScale_coordinates m ht (ray_smooth c z t)
    rw [show coordinates (2 + m) (labelRay c z t) = line t from
      coordinates_smul t (CarrierLabels.smoothLabels c z (2 + m))] at h
    exact (congrArg L h).symm
  have hlin (t : ℝ) : HasDerivAt line p t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const p
  have h₂ : iteratedDeriv 2 line 0 = 0 := by
    rw [show 2 = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
      funext fun t => (hlin t).deriv, deriv_const]
  have hline : ContDiff ℝ 2 line := contDiff_id.smul contDiff_const
  have hA₀ : ContDiffAt ℝ 2 A (line 0) := by
    simpa only [line, zero_smul] using hA.contDiffAt
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_vcomp_two hA₀ hline.contDiffAt, h₂,
    map_zero, add_zero, (hlin 0).deriv]
  change L (iteratedFDeriv ℝ 2 (G.gradScale m) 0 (fun _ => p)) =
    iteratedFDeriv ℝ 2 A (line 0) (fun _ => p)
  rw [show line 0 = 0 from zero_smul ℝ p, L.iteratedFDeriv_comp_left
    (gradScale_analyticAt_zero G m).contDiffAt le_rfl]
  rfl

private theorem mixed_through {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) (m : ℕ)
    (z w : Label) (L : Phase →L[ℝ] E) :
    (4 : ℝ) • L (mixedVacuumGradient (G.gradScale m)
        (coordinates (2 + m) (energyData c z)) (coordinates (2 + m) (energyData c w))) =
      iteratedDeriv 2 (fun t : ℝ => L (coordinates (2 + m) (G.grad (labelRay c (z + w) t)))) 0 -
      iteratedDeriv 2 (fun t : ℝ => L (coordinates (2 + m) (G.grad (labelRay c (z - w) t)))) 0 := by
  rw [← ray_second_through, ← ray_second_through, ← map_sub,
    label_coordinates_add, label_coordinates_sub]
  have h := vacuumGradientSecond_signed (G.gradScale m) (gradScale_analyticAt_zero G m)
    (coordinates (2 + m) (energyData c z)) (coordinates (2 + m) (energyData c w))
  have h' := congrArg ((2 : ℝ) • ·) (congrArg L h)
  simp only [map_smul, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ] at h'
  norm_num at h'
  simpa only [map_sub] using h'.symm

/-- The order-three mixed gradient projects to the canonical order-two mixed
gradient, for every pair of smooth label directions. -/
theorem mixedVacuumGradient_scaleDrop {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (z w : Label) :
    scaleDrop 1 (mixedVacuumGradient (G.gradScale 1)
      (coordinates 3 (energyData c z)) (coordinates 3 (energyData c w))) =
    mixedVacuumGradient (G.gradScale 0)
      (coordinates 2 (energyData c z)) (coordinates 2 (energyData c w)) := by
  apply (smul_right_injective Phase (show (4 : ℝ) ≠ 0 by norm_num))
  change (4 : ℝ) • scaleDrop 1 (mixedVacuumGradient (G.gradScale 1)
      (coordinates (2 + 1) (energyData c z)) (coordinates (2 + 1) (energyData c w))) =
    (4 : ℝ) • mixedVacuumGradient (G.gradScale 0)
      (coordinates 2 (energyData c z)) (coordinates 2 (energyData c w))
  rw [mixed_through G 1 z w (scaleDrop 1)]
  have he (v : Label) :
      (fun t => scaleDrop 1 (coordinates 3 (G.grad (labelRay c v t)))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => coordinates 2 (G.grad (labelRay c v t)) := by
    filter_upwards [ray_inBall G v] with t ht
    exact scaleDrop_coordinates 1 (G.grad_smoothEnergy ht (ray_smooth c v t))
  rw [(he (z + w)).iteratedDeriv_eq 2, (he (z - w)).iteratedDeriv_eq 2]
  exact (mixed_through G 0 z w (ContinuousLinearMap.id ℝ Phase)).symm

private theorem current_polarization (c : Constants) (q p : TT) (f g : Test) :
    let z : Label := ((q, 0), (p, 0))
    let w : Label := ((0, f), (0, g))
    mixedScalarCurrent c (z + w) = mixedScalarCurrent c ((q, f), (p, g)) ∧
    mixedScalarCurrent c (z - w) = (-1 : ℝ) • mixedScalarCurrent c ((q, f), (p, g)) := by
  intro z w
  have plus : z + w = ((q, f), (p, g)) := by simp [z, w]
  have minus : z - w = ((q, -f), (p, -g)) := by simp [z, w]
  refine ⟨congrArg (mixedScalarCurrent c) plus, ?_⟩
  rw [minus]
  funext i x
  have h (j : Axis) : partialD (↑(-f) : Function3) j x = -partialD f j x := by
    change (testD j (-f)) x = - (testD j f) x
    rw [map_neg]
    rfl
  simp only [mixedScalarCurrent, h, mul_neg, Finset.sum_neg_distrib, Pi.smul_apply, neg_one_smul]

/-- The actual mixed TT–scalar gradient has zero scalar configuration rate.
Its scalar momentum rate is the divergence of the explicit bilinear current.
The order-three coordinates allow application of the Hamiltonian multiplier
before the physical point evaluation at order two. -/
theorem stationaryMixedScalarGradient {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) (q p : TT) (f g : Test) (x : Space3) :
    let z : Label := ((q, 0), (p, 0))
    let w : Label := ((0, f), (0, g))
    let M := mixedVacuumGradient (G.gradScale 1)
      (coordinates 3 (energyData c z)) (coordinates 3 (energyData c w))
    velocityEvaluation 2 sc x (scaleDrop 1 M) = 0 ∧
      velocityEvaluation 2 sc x (scaleHamiltonian M) =
        divergence (mixedScalarCurrent c ((q, f), (p, g))) x := by
  intro z w M
  let L := velocityEvaluation 2 sc x
  obtain ⟨hplus, hminus⟩ := current_polarization c q p f g
  have hconf (v : Label) : (fun t => (L ∘L scaleDrop 1)
      (coordinates 3 (G.grad (labelRay c v t)))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => velocity (G.grad (labelRay c v t)) sc x := by
    filter_upwards [ray_inBall G v] with t ht
    have hs := G.grad_smoothEnergy ht (ray_smooth c v t)
    change L (scaleDrop 1 (coordinates 3 (G.grad (labelRay c v t)))) = _
    rw [scaleDrop_coordinates 1 hs]
    exact velocityEvaluation_eq le_rfl (hs 2) sc x
  have hmom (v : Label) : (fun t => (L ∘L scaleHamiltonian)
      (coordinates 3 (G.grad (labelRay c v t)))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => velocity (vectorField (G.grad (labelRay c v t))) sc x := by
    filter_upwards [ray_inBall G v] with t ht
    have hs := G.grad_smoothEnergy ht (ray_smooth c v t)
    change L (scaleHamiltonian (coordinates 3 (G.grad (labelRay c v t)))) = _
    rw [← coordinates_vectorField (hs 3)]
    exact velocityEvaluation_eq le_rfl
      (vectorField_bound_of_spatial 2 (fun j => (spatialAxis_bound 2 j (hs 3)).1)).1 sc x
  have hC := mixed_through G 1 z w (L ∘L scaleDrop 1)
  have hM := mixed_through G 1 z w (L ∘L scaleHamiltonian)
  rw [(hconf (z + w)).iteratedDeriv_eq 2, (hconf (z - w)).iteratedDeriv_eq 2] at hC
  rw [(hmom (z + w)).iteratedDeriv_eq 2, (hmom (z - w)).iteratedDeriv_eq 2] at hM
  simp only [labelRay, (stationaryScalarRay_second G (z + w) x).1,
    (stationaryScalarRay_second G (z - w) x).1] at hC
  simp only [labelRay, (stationaryScalarRay_second G (z + w) x).2,
    (stationaryScalarRay_second G (z - w) x).2, z, w, hplus, hminus, div_scale] at hM
  change (4 : ℝ) * L (scaleDrop 1 M) = 0 - 0 at hC
  change (4 : ℝ) * L (scaleHamiltonian M) = _ at hM
  exact ⟨by linarith, by linarith⟩

end QG.Scalar.Fields

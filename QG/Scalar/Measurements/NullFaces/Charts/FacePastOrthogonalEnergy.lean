import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
import QG.Scalar.Fields.Returns.Laws.EnergyLabelSeparation
import QG.Geometry.Constraints.Covariance
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall

/-! Orthogonal covariance of the reduced Hamiltonian and its gradient,
first on Schwartz labels and then on the whole strong energy ball. -/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped ComplexConjugate ContDiff FourierTransform Topology
namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Geometry QG.Scalar.Geometry QG.Boson
open QG.Boson.Labels QG.Boson.TensorTests QG.Canonical.BH.RegularFlow
open QG.Scalar.Binding.PressureFillingGateCovariance
open private rotationEntry componentRotation_adjoint componentRotation_tt componentRotation_sc
  componentRotation_columns fibrePair fibrePair_mulVec
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private pureRotation rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private scaled_transform from QG.Canonical.EnergyLabels
open private actTest actTensor actTest_apply actTensor_apply testMetric actTT
  from QG.Geometry.Constraints.LabelRotation
open private rotate_pair rotate_amplitude rotate_weight rotate_sub rotate_smul
  rotate_x rotate_xNorm rotate_ball from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private projected_bump_energyLabel from QG.Scalar.Fields.Returns.Laws.EnergyLabelSeparation
open private screenSpace ampPoint point_valid point_inner
  amplitude_zero_of_projected_tests projected_pair from QG.Boson.LabelDensity
open private energy_ray_analytic from QG.Scalar.Geometry.Dirichlet.Agreement

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)

private theorem transform_actTest (U : Rotation) (f : Test) (k : Space3) :
    transformSchwartz (actTest (pureRotation U) f) k = transformSchwartz f (U.symm k) := by
  simp only [transformSchwartz_apply, scaled_transform]
  have he : (SchwartzMap.postcompCLM Complex.ofRealCLM (actTest (pureRotation U) f) : Space3 → ℂ) =
      (SchwartzMap.postcompCLM Complex.ofRealCLM f : Space3 → ℂ) ∘ U.symm := by
    funext x
    simp only [SchwartzMap.postcompCLM_apply, Function.comp_apply, actTest_apply, rotation_point]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, he, Real.fourier_comp_linearIsometry, map_smul]

private theorem actTensor_test (U : Rotation) (f : TensorTest) (i j : Axis) :
    actTensor (pureRotation U) f i j =
      ∑ r, ∑ s, (((pureRotation U).R i r) * ((pureRotation U).R j s)) •
        actTest (pureRotation U) (f r s) := by
  ext x
  simp only [actTensor_apply, SpatialSimilarity.metric, SpatialSimilarity.matrix_entries,
    testMetric, Matrix.of_apply, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, actTest_apply]

private theorem actSlice_fourier (U : Rotation) (s : Slice) (k : Space3) :
    fourierSlice ((actTT (pureRotation U) s.1), (actTest (pureRotation U) s.2)) k =
      (componentRotation U).mulVec (fourierSlice s (U.symm k)) := by
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change fourierSlice (actTT (pureRotation U) s.1, actTest (pureRotation U) s.2) k (tt i j) =
      (componentRotation U).mulVec (fourierSlice s (U.symm k)) (tt i j)
    rw [componentRotation_tt, fourierSlice_component]
    change transformSchwartz (actTensor (pureRotation U) s.1.val i j) k = _
    rw [actTensor_test]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      transform_actTest, fourierSlice_component, Complex.real_smul, Complex.ofReal_mul]
    rfl
  · change fourierSlice (actTT (pureRotation U) s.1, actTest (pureRotation U) s.2) k sc =
      (componentRotation U).mulVec (fourierSlice s (U.symm k)) sc
    rw [componentRotation_sc, fourierSlice_component, fourierSlice_component]
    exact transform_actTest U s.2 k

private theorem rotate_energyData (c : Constants) (U : Rotation) (z : Label) :
    energyData c ((pureRotation U).act z) = facePastRotateAmp U (energyData c z) := by
  have hp : ((pureRotation U).act z).1 =
      ((actTT (pureRotation U) z.1.1), (actTest (pureRotation U) z.1.2)) := rfl
  have hv : ((pureRotation U).act z).2 =
      ((actTT (pureRotation U) z.2.1), (actTest (pureRotation U) z.2.2)) := by
    change (1 : ℝ)⁻¹ • ((actTT (pureRotation U) z.2.1, actTest (pureRotation U) z.2.2) : Slice) = _
    simp
  funext k
  have ha (z' : Label) (q : Space3) : amplitude c.hbar z' q =
      ((Real.sqrt (2 * c.hbar * ‖q‖) : ℂ)⁻¹) •
        ((‖q‖ : ℂ) • fourierSlice z'.1 q + Complex.I • fourierSlice z'.2 q) := by
    funext a
    simp only [amplitude, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  simp only [facePastRotateAmp, energyData, toEnergy, weightedAmp, U.symm.norm_map, ha, hp, hv,
    actSlice_fourier, Matrix.mulVec_smul, Matrix.mulVec_add]

private theorem projected_bump_weighted_energy (c : Constants) (a : Component)
    (b : Space3 → ℂ) (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (h0 : 0 ∉ tsupport b) :
    ∃ z : Label, xWeight 2 (energyData c z) = fun k => b k • screenCoordinate a k := by
  let w (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹
  let g (k : Space3) : ℂ := (w k : ℂ) * b k
  have hws (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ w k :=
    (contDiffAt_const.add ((contDiffAt_norm ℝ hk).pow 2)).inv (by positivity)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with k hk
      simp [g, hk]
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k (hws k hk)).mul hs.contDiffAt
  obtain ⟨z, hz⟩ := projected_bump_energyLabel c a g hg hc.mul_left
    (fun h => h0 (tsupport_mul_subset_right h))
  refine ⟨z, ?_⟩
  funext k i
  have hpos : 0 < 1 + ‖k‖ ^ 2 := by positivity
  have hw : ScalarModel.bracket k ^ 2 * w k = 1 := by
    rw [ScalarModel.bracket, Real.sq_sqrt hpos.le]
    exact mul_inv_cancel₀ hpos.ne'
  simp only [xWeight, weightedAmp, hz, g, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, hw, Complex.ofReal_one, one_mul]

open scoped InnerProductSpace

open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

private def weightedLabelMap (c : Constants) : Label →ₗ[ℝ] screenSpace where
  toFun z := ampPoint (CarrierLabels.smoothLabels c z 2)
  map_add' z w := by
    apply Subtype.ext
    have he : xWeight 2 (energyData c (z + w)) =
        xWeight 2 (energyData c z) + xWeight 2 (energyData c w) := by
      rw [energyData_add]
      funext k
      exact smul_add _ _ _
    change ampLp (xWeight 2 (energyData c (z + w))) = _
    rw [he]
    exact ampLp_add (CarrierLabels.smoothLabels c z 2) (CarrierLabels.smoothLabels c w 2)
  map_smul' r z := by
    apply Subtype.ext
    have he : xWeight 2 (energyData c (r • z)) = (r : ℂ) • xWeight 2 (energyData c z) := by
      rw [energyData_smul, Complex.coe_smul]
      funext k
      exact smul_comm (ScalarModel.bracket k ^ 2) r (energyData c z k)
    change ampLp (xWeight 2 (energyData c (r • z))) = _
    rw [he]
    exact ampLp_smul _ (CarrierLabels.smoothLabels c z 2)

private theorem weightedLabelMap_dense (c : Constants) :
    Dense ((weightedLabelMap c).range : Set screenSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply (Submodule.topologicalClosure_eq_top_iff (K := (weightedLabelMap c).range)).2
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := point_valid v
  have hpair (z : Label) : (pairAmp (xWeight 2 (energyData c z)) f).re = 0 := by
    rw [← point_inner (CarrierLabels.smoothLabels c z 2) v]
    exact (Submodule.mem_orthogonal _ _).1 hv (weightedLabelMap c z) ⟨z, rfl⟩
  have hz : f =ᵐ[volume] 0 := by
    apply amplitude_zero_of_projected_tests hf
    intro a b hs hc h0
    let g : Amp := fun k => b k • screenCoordinate a k
    obtain ⟨z, hz⟩ := projected_bump_weighted_energy c a b hs hc h0
    have hr := hpair z
    change xWeight 2 (energyData c z) = g at hz
    rw [hz] at hr
    let ib (k : Space3) := Complex.I * b k
    have hib0 : 0 ∉ tsupport ib := fun h => h0 (tsupport_mul_subset_right h)
    obtain ⟨w, hw⟩ := projected_bump_weighted_energy c a ib (contDiff_const.mul hs)
      hc.mul_left hib0
    have he : xWeight 2 (energyData c w) = Complex.I • g := by
      rw [hw]
      funext k i
      simp [ib, g, smul_eq_mul, mul_assoc]
    have hi := hpair w
    rw [he, pair_smul_left, Complex.conj_I] at hi
    have hi' : (pairAmp g f).im = 0 := by
      simpa only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg] using hi
    rw [← projected_pair hf]
    exact Complex.ext (hr.trans Complex.zero_re.symm) (hi'.trans Complex.zero_im.symm)
  apply Subtype.ext
  exact frameRep_ext (hz.trans realFrame_rep_zero.symm)

private theorem weighted_energy_dense (c : Constants) {y : Amp} (hy : X 2 y)
    {ε : ℝ} (hε : 0 < ε) : ∃ z : Label, xNorm 2 (energyData c z - y) < ε := by
  obtain ⟨v, ⟨z, rfl⟩, hv⟩ :=
    Metric.mem_closure_iff.1 (weightedLabelMap_dense c (ampPoint hy)) ε hε
  rw [dist_comm, dist_eq_norm] at hv
  change ‖ampLp (xWeight 2 (energyData c z)) - ampLp (xWeight 2 y)‖ < ε at hv
  refine ⟨z, ?_⟩
  have hz := CarrierLabels.smoothLabels c z 2
  have he : xWeight 2 (energyData c z - y) =
      xWeight 2 (energyData c z) - xWeight 2 y := by
    funext k
    exact smul_sub _ _ _
  rw [xNorm, he, ← ampLp_norm (amplitude_sub hz hy), ampLp_sub hz hy]
  exact hv

private theorem common_series_germ {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (h : ∀ n, rayCoeff n f = rayCoeff n g) : f =ᶠ[𝓝 0] g := by
  have hsub : AnalyticAt ℝ (f - g) 0 := hf.sub hg
  have hcoeff : (fun n => rayCoeff n (f - g)) = 0 := by
    funext n
    exact (rayCoeff_sub n hf hg).trans (sub_eq_zero.mpr (h n))
  have hs := hsub.hasFPowerSeriesAt
  change HasFPowerSeriesAt (f - g)
    (FormalMultilinearSeries.ofScalars ℝ (fun n => rayCoeff n (f - g))) 0 at hs
  rw [hcoeff, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hs
  exact hs.eventually_eq_zero.mono fun t ht => sub_eq_zero.mp ht

private theorem energy_label_germ {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (z : Label) : (fun t : ℝ => e.E (t • energyData c z)) =ᶠ[𝓝 0] (fun t => C.energy (t • z)) := by
  have hzero : inBall e.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using e.positive.1⟩
  have hc : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
  filter_upwards [energy_ray_ball hzero (CarrierLabels.smoothLabels c z 2),
    (hc.tendsto' 0 0 (zero_smul ℝ z)).eventually (smallData_nhds C.radii.1)] with t ht hs
  rw [zero_add, ← energyData_smul] at ht
  exact (energyData_smul c t z ▸ e.agrees (t • z) hs ht)

private theorem energy_rotate_label {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (U : Rotation) (z : Label) (hz : inBall e.radius (energyData c z)) :
    e.E (facePastRotateAmp U (energyData c z)) = e.E (energyData c z) := by
  let z' := (pureRotation U).act z
  have hrot : energyData c z' = facePastRotateAmp U (energyData c z) := rotate_energyData c U z
  have hz' : inBall e.radius (energyData c z') := hrot ▸ rotate_ball U hz
  have hf := energy_ray_analytic e.strongAnalytic hz'
  have hg := energy_ray_analytic e.strongAnalytic hz
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h := common_series_germ (hf 0 h0) (hg 0 h0) (fun n => by
    rw [rayCoeff_congr n (energy_label_germ e z'), rayCoeff_congr n (energy_label_germ e z)]
    have hc := SpatialSimilarity.energy_coeff (pureRotation U) C z n
    change rayCoeff n (fun t => C.energy (t • z')) = 1 * rayCoeff n (fun t => C.energy (t • z)) at hc
    rwa [one_mul] at hc)
  have he := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Icc h0 h
  simpa only [one_smul, hrot] using he (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one,le_rfl⟩)

private theorem energy_local_continuous {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {y : Amp} (hy : inBall e.radius y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, X 2 z → xNorm 2 (z-y) < δ → inBall e.radius z ∧ dist (e.E z) (e.E y) < ε := by
  obtain ⟨F, hF, he⟩ := e.strongAnalytic.energy
  have hc := (hF _ ⟨y, hy, rfl⟩).continuousWithinAt
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  refine ⟨min δ (e.radius - xNorm 2 y), lt_min hδ (sub_pos.mpr hy.2), fun z hz hzy => ?_⟩
  have hX := Dirichlet.x_sub hz hy.1
  have hball : inBall e.radius z := by
    refine ⟨hz, ?_⟩
    have hn := xNorm_add_le hX hy.1
    rw [sub_add_cancel] at hn
    linarith [(lt_min_iff.mp hzy).2]
  refine ⟨hball, ?_⟩
  rw [← he _ hball, ← he _ hy]
  apply hb ⟨z, hball, rfl⟩
  rw [dist_eq_norm, ← Dirichlet.coordinates_sub hz hy.1]
  exact (coordinates_norm_le_xNorm hX).trans_lt (lt_min_iff.mp hzy).1

/-- The actual reduced energy is invariant under Cartesian orthogonal
transformations throughout its original weighted ball. -/
theorem facePast_energy_rotate {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (U : Rotation) {y : Amp} (hy : inBall e.radius y) :
    e.E (facePastRotateAmp U y) = e.E y := by
  apply eq_of_dist_eq_zero
  by_contra hn
  have hp : 0 < dist (e.E (facePastRotateAmp U y)) (e.E y) :=
    lt_of_le_of_ne dist_nonneg (Ne.symm hn)
  let ε := dist (e.E (facePastRotateAmp U y)) (e.E y) / 2
  have hε : 0 < ε := half_pos hp
  obtain ⟨δ, hδ, hlocal⟩ := energy_local_continuous e hy hε
  obtain ⟨δ', hδ', hlocal'⟩ := energy_local_continuous e (rotate_ball U hy) hε
  obtain ⟨z, hz⟩ := weighted_energy_dense c hy.1 (lt_min hδ hδ')
  let w := energyData c z
  have hw := CarrierLabels.smoothLabels c z 2
  obtain ⟨hb, h⟩ := hlocal w hw (lt_min_iff.mp hz).1
  obtain ⟨_, h'⟩ := hlocal' (facePastRotateAmp U w) (rotate_x U hw) (by
    rw [← rotate_sub, rotate_xNorm]
    exact (lt_min_iff.mp hz).2)
  have ht := dist_triangle (e.E (facePastRotateAmp U y)) (e.E w) (e.E y)
  rw [energy_rotate_label e U z hb, dist_comm _ (e.E (facePastRotateAmp U y))] at h'
  dsimp only [ε] at h h'
  linarith

private theorem rotate_add (U : Rotation) (f g : Amp) :
    facePastRotateAmp U (f + g) = facePastRotateAmp U f + facePastRotateAmp U g := by
  funext k
  exact Matrix.mulVec_add _ _ _

private theorem rotate_inverse (U : Rotation) (f : Amp) :
    facePastRotateAmp U.symm (facePastRotateAmp U f) = f := by
  have hA : (componentRotation U).conjTranspose * componentRotation U = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply]
      using componentRotation_columns U i j
  funext k
  simp only [facePastRotateAmp, LinearIsometryEquiv.symm_symm, U.symm_apply_apply]
  rw [Matrix.mulVec_mulVec, ← componentRotation_adjoint, hA, Matrix.one_mulVec]

/-- The canonical energy gradient intertwines every orthogonal map, with
the representative equality understood Lebesgue almost everywhere. -/
theorem facePast_gradient_rotate {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (U : Rotation) {y : Amp} (hy : inBall e.radius y) :
    e.grad (facePastRotateAmp U y) =ᵐ[volume] facePastRotateAmp U (e.grad y) := by
  have hb := rotate_ball U hy
  have hgr := (e.analytic _ hb).1
  have hgy := rotate_x U (e.analytic _ hy).1
  suffices he : e.grad (facePastRotateAmp U y) - facePastRotateAmp U (e.grad y) =ᵐ[volume] 0 by
    exact he.mono fun k hk => sub_eq_zero.mp hk
  apply energyData_separates c (Dirichlet.x_sub hgr hgy)
  intro z
  let w := energyData c z
  let v := facePastRotateAmp U.symm w
  have hw := CarrierLabels.smoothLabels c z 2
  have hv := rotate_x U.symm hw
  have hvw : facePastRotateAmp U v = w := rotate_inverse U.symm w
  have hnear : (fun t : ℝ => e.E (facePastRotateAmp U y + t • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => e.E (y + t • v)) := by
    filter_upwards [energy_ray_ball hy hv] with t ht
    have he := facePast_energy_rotate e U ht
    change e.E (facePastRotateAmp U (y + t • v)) = e.E (y + t • v) at he
    rwa [rotate_add, rotate_smul, hvw] at he
  have hd := ((e.slope _ hy _ hv).1.congr_of_eventuallyEq hnear).unique (e.slope _ hb _ hw).1
  have hp : pairAmp (facePastRotateAmp U (e.grad y)) w = pairAmp (e.grad y) v := by
    rw [← hvw]
    exact rotate_pair U _ _
  have hX {u : Amp} (hu : X 2 u) : Amplitude u := by
    have h := (lower_X (by decide : 0 ≤ 2) hu).1
    rwa [X, show xWeight 0 u = u by funext k; simp [xWeight, weightedAmp]] at h
  change (pairAmp (e.grad (facePastRotateAmp U y) - facePastRotateAmp U (e.grad y)) w).re = 0
  rw [sub_eq_add_neg, pair_add_left (hX hgr) (amplitude_neg (hX hgy)) (hX hw),
    ← neg_one_smul ℂ (facePastRotateAmp U (e.grad y)), pair_smul_left]
  simp only [map_neg, map_one, neg_mul, one_mul, Complex.add_re, Complex.neg_re]
  rw [hp]
  linarith

/-- Orthogonal symmetry of the actual signed singleton on its entire
canonical solved window. -/
theorem facePast_seed_flow_orthogonal {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (U : Rotation)
    {χ : Test} (hχ : Completion χ) {p : Param} {z : Label} (hz : Seed c χ p z)
    {d t : ℝ} (hd : d ∈ Ioc 0 e.small)
    (hsize : xNorm 6 (energyData c z) ≤ d) (ht : |t| ≤ e.time / d) :
    facePastRotateAmp U (e.flow (energyData c z) t) =ᵐ[volume] e.flow (energyData c z) t := by
  apply facePast_seed_flow_orthogonal_of_gradient e U hχ hz hd hsize ht
  intro s hs
  have h := e.evolution _ d (CarrierLabels.smoothLabels c z) hsize hd
  exact facePast_gradient_rotate e U (h.1.2 s hs).1

end QG.Scalar.Laboratory

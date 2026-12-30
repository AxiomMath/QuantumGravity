import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMixedJet
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexRegular
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The first variation of the actual affine geodesic at the marked tip. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Laboratory

open private flatBlock flatBlock_det freeMetricEntry flatCone_metric_block
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private freeVariationTensor flatDirection_affine zeroAmplitude_metric
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private annularPosition_contDiff_one from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexRegular
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private matchedSky_joint_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMixedJet

private theorem freeVariationTensor_contDiff_one (c : Constants) {z : Amp} (hz : Annular z)
    (i j : Index) : ContDiff ℝ 1 (fun p => freeVariationTensor c z p i j) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact contDiff_const
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact contDiff_const
    · exact contDiff_const.mul (annularPosition_contDiff_one c hz (tt i j))

private theorem flatCone_metric_entry_eq (c : Constants) (z : Amp) (a : ℝ) (p : Four)
    (i j : Index) :
    Canonical.FlatCone.metric c z a p i j = flatBlock 1 i j + a * freeVariationTensor c z p i j := by
  rw [flatCone_metric_block]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [flatBlock, freeVariationTensor]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [flatBlock, freeVariationTensor]
    · rfl

private theorem flatCone_metric_d4 (c : Constants) {z : Amp} (hz : Annular z) (a : ℝ) (p : Four)
    (i j k : Index) :
    d4 (fun q => Canonical.FlatCone.metric c z a q i j) k p =
      a * d4 (fun q => freeVariationTensor c z q i j) k p := by
  simp only [flatCone_metric_entry_eq, d4]
  have hd := (freeVariationTensor_contDiff_one c hz i j).differentiable one_ne_zero p
  rw [fderiv_fun_add (differentiableAt_const (flatBlock 1 i j)) (hd.const_mul a),
    fderiv_const_mul hd]
  simp

private def flatConnectionNumerator (G : Metric4) (p : Four) (b i j : Index) : ℝ :=
  d4 (fun q => G q b j) i p + d4 (fun q => G q b i) j p - d4 (fun q => G q i j) b p

private theorem flatConnectionNumerator_continuous (c : Constants) {z : Amp} (hz : Annular z)
    (b i j : Index) : Continuous (fun p => flatConnectionNumerator (freeVariationTensor c z) p b i j) := by
  have h (x y w : Index) : Continuous (fun p => d4 (fun q => freeVariationTensor c z q x y) w p) :=
    ((freeVariationTensor_contDiff_one c hz x y).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  exact ((h b j i).add (h b i j)).sub (h i j b)

private theorem flatCone_connection_factor (c : Constants) {z : Amp} (hz : Annular z)
    (a : ℝ) (p : Four) (l i j : Index) :
    connection (Canonical.FlatCone.metric c z a) p l i j =
      a * ((∑ b, (Canonical.FlatCone.metric c z a p)⁻¹ l b *
        flatConnectionNumerator (freeVariationTensor c z) p b i j) / 2) := by
  unfold connection
  simp only [flatCone_metric_d4 c hz, ← mul_add, ← mul_sub, flatConnectionNumerator]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem hasDerivAt_parameter_mul {F : ℝ → ℝ} (hF : ContinuousAt F 0) :
    HasDerivAt (fun a => a * F a) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (hF.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hn : a ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using ha
  simp [smul_eq_mul, hn]

/-- The actual spatial and time acceleration variation comes from the
first metric jet at the corresponding point of the marked flat ray.
The inverse matrix is the flat one, since the background connection vanishes. -/
theorem matchedSky_acceleration_firstVariation
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle) {r : ℝ} (hr : 0 < r) (l : Index) :
    let p : Four := (2 * I.center-r,r • n.val)
    let K : Four := (-1,n.val)
    at4 (deriv (deriv (fun t => rayDisplacement U (n.val,t))) r) l =
      -(∑ i, ∑ j, ((∑ b, (flatBlock 1)⁻¹ l b *
        flatConnectionNumerator (freeVariationTensor c z) p b i j) / 2) *
        at4 K i * at4 K j) := by
  intro p K
  let x (a : ℝ) := U a n.val r
  let v (a : ℝ) := deriv (U a n.val) r
  let G (a : ℝ) := Canonical.FlatCone.metric c z a (x a)
  let C (a : ℝ) (i j : Index) := (∑ b, (G a)⁻¹ l b *
    flatConnectionNumerator (freeVariationTensor c z) (x a) b i j) / 2
  let F (a : ℝ) := -(∑ i, ∑ j, C a i j * at4 (v a) i * at4 (v a) j)
  have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
  have hx : ContinuousAt x 0 := by
    have hLine : ContDiff ℝ 1 (fun a : ℝ => (a,n.val,r)) := by fun_prop
    exact ((matchedSky_joint_contDiffAt hU hn hr 1).comp 0 hLine.contDiffAt).continuousAt
  have hv : ContinuousAt v 0 := (matchedSky_affineDisplacement_hasDerivAt hU hn hr).continuousAt
  have hv₁ (i : Index) : ContinuousAt (fun a => at4 (v a) i) 0 := by
    simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
      (QG.Scalar.Geometry.Gauge.coordinate i).continuous.continuousAt.comp hv
  have hG : ContinuousAt G 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [G, flatCone_metric_entry_eq]
    exact continuousAt_const.add (continuous_id.continuousAt.mul
      ((freeVariationTensor_contDiff_one c hz i j).continuous.continuousAt.comp hx))
  have hG₀ : G 0 = flatBlock 1 := zeroAmplitude_metric c z (x 0)
  have hInv : ContinuousAt (fun a => (G a)⁻¹) 0 := by
    apply ContinuousAt.comp (f := G) (g := Inv.inv) _ hG
    apply continuousAt_matrix_inv
    rw [hG₀, flatBlock_det, Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by norm_num)
  have hC (i j : Index) : ContinuousAt (fun a => C a i j) 0 := by
    apply ContinuousAt.div_const
    apply tendsto_finsetSum
    intro b _
    have hB : Continuous (fun M : Tensor => M l b) := (continuous_apply b).comp (continuous_apply l)
    exact (hB.continuousAt.comp hInv).mul
      ((flatConnectionNumerator_continuous c hz b i j).continuousAt.comp hx)
  have hF : ContinuousAt F 0 := by
    apply ContinuousAt.neg
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact ((hC i j).mul (hv₁ i)).mul (hv₁ j)
  have hGeo : (fun a => at4 (deriv (deriv (U a n.val)) r) l) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => a * F a) := by
    filter_upwards [hU.2.2 (r+1) (by linarith)] with a ha
    have he := (ha n.val (mem_sphere_zero_iff_norm.mp n.property)).2 r ⟨hr.le,by linarith⟩ l
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at he
    change at4 (deriv (deriv (U a n.val)) r) l +
      (∑ i, ∑ j, connection (Canonical.FlatCone.metric c z a) (x a) l i j *
        at4 (v a) i * at4 (v a) j) = 0 at he
    simp only [flatCone_connection_factor c hz] at he
    change _ + (∑ i, ∑ j, a * C a i j * at4 (v a) i * at4 (v a) j) = 0 at he
    simp only [mul_assoc, ← Finset.mul_sum] at he
    simp only [F, mul_assoc, mul_neg]
    linarith
  have hA := (QG.Scalar.Geometry.Gauge.coordinate l).hasFDerivAt.comp_hasDerivAt 0
    (matchedSky_accelerationDisplacement_hasDerivAt hU hn hr)
  simp only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] at hA
  have hEq := hA.unique ((hasDerivAt_parameter_mul hF).congr_of_eventuallyEq hGeo)
  have hx₀ : x 0 = p := by
    dsimp [x,p]
    rw [hU.1 n.val r]
    simp [Prod.smul_mk]
    ring
  simpa only [QG.Scalar.Geometry.Gauge.coordinate_apply, F, C, hG₀, hx₀,
    show v 0 = K from flatDirection_affine hU n.val r] using hEq

private theorem flatBlock_one_inverse : (flatBlock 1)⁻¹ = flatBlock 1 := by
  apply Matrix.inv_eq_right_inv
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, flatBlock, Matrix.one_apply]
  exact (Fin.succ_ne_zero j).symm

/-- Spatial acceleration of the affine first variation, with the
generator held fixed in the spacetime directional derivatives. -/
theorem matchedSky_spatialAcceleration_firstVariation
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle) {r : ℝ} (hr : 0 < r) (l : Axis) :
    let p : Four := (2 * I.center-r,r • n.val)
    let K : Four := (-1,n.val)
    (deriv (deriv (fun t => rayDisplacement U (n.val,t))) r).2 l =
      -(∑ j : Axis, n.val j * fderiv ℝ (fun q => freeMetricEntry c z q l j) p K) +
        (∑ i : Axis, ∑ j : Axis, n.val i * n.val j *
          d4 (fun q => freeMetricEntry c z q i j) l.succ p) / 2 := by
  intro p K
  have he := matchedSky_acceleration_firstVariation hz hU n hr l.succ
  dsimp only at he
  change _ = -(∑ i, ∑ j, ((∑ b, (flatBlock 1)⁻¹ l.succ b *
    flatConnectionNumerator (freeVariationTensor c z) p b i j) / 2) * at4 K i * at4 K j) at he
  have hInv (f : Index → ℝ) : (∑ b, (flatBlock 1)⁻¹ l.succ b * f b) = f l.succ := by
    rw [flatBlock_one_inverse, Fin.sum_univ_succ]
    simp [flatBlock, Matrix.one_apply]
  have hJet (i j : Index) :
      flatConnectionNumerator (freeVariationTensor c z) p l.succ i j =
        d4 (fun q => freeVariationTensor c z q l.succ j) i p +
        d4 (fun q => freeVariationTensor c z q l.succ i) j p -
        d4 (fun q => freeVariationTensor c z q i j) l.succ p := rfl
  have hSplit (i j : Index) (X Y Z : ℝ) :
      (X + Y - Z) / 2 * at4 K i * at4 K j =
      X * at4 K i * at4 K j / 2 + Y * at4 K j * at4 K i / 2 -
        Z * at4 K i * at4 K j / 2 := by ring
  simp_rw [hInv, hJet, hSplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at he
  let F (j : Index) := fun q => freeVariationTensor c z q l.succ j
  let A := ∑ j : Index, ∑ i : Index, d4 (F j) i p * at4 K i * at4 K j
  let B := ∑ i : Index, ∑ j : Index, d4 (fun q => freeVariationTensor c z q i j) l.succ p *
    at4 K i * at4 K j
  have hA : A = ∑ j : Axis, n.val j * fderiv ℝ (fun q => freeMetricEntry c z q l j) p K := by
    have hTerm (j : Index) : (∑ i : Index, d4 (F j) i p * at4 K i * at4 K j) =
        at4 K j * fderiv ℝ (F j) p K := by
      rw [QG.Scalar.Geometry.Gauge.linear_expansion, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [d4, smul_eq_mul]; ring
    unfold A
    simp_rw [hTerm]
    rw [Fin.sum_univ_succ]
    simp only [F, freeVariationTensor, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
      fderiv_const_apply, _root_.zero_apply, mul_zero, zero_add]
    rfl
  have hB : B = ∑ i : Axis, ∑ j : Axis, n.val i * n.val j *
      d4 (fun q => freeMetricEntry c z q i j) l.succ p := by
    unfold B
    rw [Fin.sum_univ_succ]
    simp only [freeVariationTensor, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, d4,
      fderiv_const_apply, _root_.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, fderiv_const_apply, _root_.zero_apply,
      zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ => by
      change _ * n.val i * n.val j = _
      ring
  rw [Finset.sum_comm (f := fun i j => d4 (F j) i p * at4 K i * at4 K j)] at he
  change (deriv (deriv (fun t => rayDisplacement U (n.val,t))) r).2 l = -(A / 2 + A / 2 - B / 2) at he
  rw [he, hA, hB]
  ring


end QG.Scalar.Laboratory

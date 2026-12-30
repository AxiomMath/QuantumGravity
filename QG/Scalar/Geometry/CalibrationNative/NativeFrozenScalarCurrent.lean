import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceVelocityCorrection
import QG.Scalar.Geometry.Dirichlet.TensorMomentum
import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

/-! The fixed-auxiliary derivative on a scalar ray, with the physical
configuration rate and the momentum current kept in weak form. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open private scalarForm scalarForm_ray scalarGradientEnergy_eq
  scalarConfigurationRay_partialD from QG.Scalar.Geometry.Dirichlet.ScalarConfiguration
open private quadraticIntegral_deriv from QG.Scalar.Geometry.Dirichlet.TensorMomentum
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private inverseReal_tendsto_cocompact from QG.Scalar.Geometry.ForwardRates.PositionInput
open private exists_norm_bound_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayCentreValues
open private exists_uniform_pos_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayMargin
open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- A frozen scalar ray at a stationary slice has finite canonical action.
The metric is fixed on the ray, giving one global positive determinant
floor. Free scalar rates and fixed auxiliary gradients are in Lebesgue L². -/
theorem scalar_frozen_action_finite {y v : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (ha : Energy.Stationary units y 0 a)
    (hScalar : ScalarOnly v) (t : ℝ) : Energy.finite units (y + t • v) 0 a := by
  let H (x : Space3) := (baseDensityValues units y a x).coords
  have hr := Energy.regularPoint_of_stationary ha hy
  have hCont : Continuous H := by
    exact (continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous).prodMk
      (hr.n.continuous.prodMk (continuous_pi fun i => (hr.v i).continuous))
  have hEndAux (l : AuxiliarySlot) :
      Tendsto (auxiliarySlot a l) (Bornology.cobounded Space3) (𝓝 0) :=
    (ha.regular _ (auxiliarySlot_mem a l)).2.1
  have hEndMetric : Tendsto ((Energy.data y).metric units (Energy.potentials a))
      (Bornology.cobounded Space3) (𝓝 (1 : Mat3)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hEndQ : Tendsto (position y (tt i j)) (Bornology.cobounded Space3) (𝓝 0) := by
      rw [Metric.cobounded_eq_cocompact]
      exact inverseReal_tendsto_cocompact _
    have he : (1 : Mat3) i j = kr i j := by simp [kr, Matrix.one_apply]
    rw [he]
    change Tendsto (fun x => (1 + a.1.1 x) * kr i j + units.kappa * position y (tt i j) x)
      (Bornology.cobounded Space3) (𝓝 (kr i j))
    simpa only [auxiliarySlot, add_zero, one_mul, mul_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hEndAux (false, none))).mul_const (kr i j)).add
        (hEndQ.const_mul units.kappa)
  have hEnd : Tendsto H (Bornology.cobounded Space3) (𝓝 (((1 : Mat3), 0, 0) : ValueCoordinates)) :=
    hEndMetric.prodMk_nhds ((hEndAux (true, none)).prodMk_nhds (tendsto_pi_nhds.mpr
      fun i => hEndAux (true, some i)))
  obtain ⟨R, hR⟩ := exists_norm_bound_of_cobounded_end hCont hEnd
  have hPos (x : Space3) : 0 < Matrix.det (H x).1 := (hr.positive x).det_pos
  have hEndDet : Tendsto (fun x => Matrix.det (H x).1) (Bornology.cobounded Space3) (𝓝 1) := by
    have hcDet : Continuous (fun M : Mat3 => M.det) := continuous_id.matrix_det
    have he := (hcDet.continuousAt (x := (1 : Mat3))).tendsto.comp hEndMetric
    change Tendsto (fun x => Matrix.det (H x).1) _ (𝓝 ((1 : Mat3).det)) at he
    simpa only [Matrix.det_one] using he
  obtain ⟨m, hm, hDet⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one
    (hCont.fst.matrix_det) hPos hEndDet
  have hPhys (x : Space3) : (baseDensityValues units (y + t • v) a x).coords = H x := by
    refine Prod.ext ?_ rfl
    ext i j
    change (1 + a.1.1 x) * kr i j + units.kappa * position (y + t • v) (tt i j) x =
      (1 + a.1.1 x) * kr i j + units.kappa * position y (tt i j) x
    rw [(massRay_freeField_affine (hy 2) (hv 2) t).1, (scalar_tensor_fields hScalar i j).1,
      smul_zero, add_zero]
  apply zeroSource_finite_of_bounded_values units (y + t • v) a hm
  · simpa only [hPhys] using hCont
  · simpa only [hPhys] using hR
  · intro x
    have he := congrArg Prod.fst (hPhys x)
    change (baseDensityValues units (y + t • v) a x).metric = (H x).1 at he
    rw [he]
    exact hDet x
  · intro i
    have hyv : SmoothEnergy (y + t • v) := fun n => x_add (hy n) (x_smul t (hv n))
    have haux (f : Function3) (hf : f ∈ auxFields a) : Differentiable ℝ f :=
      ((ha.regular f hf).1 1).differentiable one_ne_zero
    have he (x : Space3) :
        (baseDensityRates units (y + t • v) a x).entry i = freeMassRate (y + t • v) i x +
          ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i * partialD (auxiliarySlot a l.1) l.2 x := by
      rw [baseDensityRates_eq_free_add hyv haux, congrFun (rateDirection_eq_sum a i) x, Finset.sum_apply]
      rfl
    simp_rw [he]
    exact (freeMassRate_memLp hyv i).add (memLp_finsetSum _ fun l _ =>
      ((ha.regular _ (auxiliarySlot_mem a l.1)).2.2 l.2).const_mul (rateGradientEntry l i))

/-- The scalar direction may vary its position and momentum simultaneously.
The weak current is paired with the spatial gradient of the scalar test. -/
theorem scalar_frozen_action_hasDerivAt {c : Constants} {y v : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (ha : Energy.Stationary c y 0 a)
    (hTensor : ∀ i j, position v (tt i j) = 0 ∧ velocity v (tt i j) = 0)
    (hFinite : ∀ᶠ t : ℝ in 𝓝 0, Energy.finite c (y + t • v) 0 a) :
    let L := fun x => (generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 x).phi *
        velocity v sc x +
        ∑ i, scalarFlow ((Energy.data y).metric c (Energy.potentials a)) (Energy.data y)
          (1 + a.2.1) a.2.2 i x * partialD (position v sc) i x
    Integrable L ∧ HasDerivAt (fun t : ℝ => Energy.action c (y + t • v) 0 a) (∫ x, L x) 0 := by
  intro L
  let z := Energy.data y
  let p := Energy.potentials a
  let q := position v sc
  let u := velocity v sc
  let h := z.metric c p
  let d (x : Space3) := Real.sqrt (h x).det
  let N (x : Space3) := 1 + a.2.1 x
  let g (x : Space3) (i : Axis) := partialD z.phi i x
  let b (x : Space3) (i : Axis) := partialD q i x
  let Q (x : Space3) :=
    N x * (u x ^ 2 / (2 * d x) + scalarForm (densInv h x) (b x) (b x) / 2) +
    ∑ i, a.2.2 i x * u x * b x i
  let zt (t : ℝ) := scalarMomentumRay (scalarConfigurationRay z q t) u t
  have hData (t : ℝ) : Energy.data (y + t • v) = zt t := by
    obtain ⟨hp, hm⟩ := massRay_freeField_affine (hy 2) (hv 2) t
    simp only [zt, z, Energy.data, scalarMomentumRay, scalarConfigurationRay, hp, hm,
      fun i j => (hTensor i j).1, fun i j => (hTensor i j).2, smul_zero, add_zero]
    rfl
  have hMetric (t : ℝ) : (zt t).metric c (Energy.potentials a) =
      (Energy.data y).metric c (Energy.potentials a) := rfl
  have hMomentum (t : ℝ) : (zt t).momentum c (Energy.potentials a) =
      (Energy.data y).momentum c (Energy.potentials a) := rfl
  have hGradient (t : ℝ) (i : Axis) (x : Space3) :
      partialD (zt t).phi i x = g x i + t * b x i :=
    scalarConfigurationRay_partialD z ((Energy.position_smooth hy sc).of_le (by norm_num))
      ((Energy.position_smooth hv sc).of_le (by norm_num)) t i x
  have hSym (x : Space3) : (densInv h x).IsSymm :=
    ((Matrix.isHermitian_iff_isSymm.mp ((Energy.regularPoint_of_stationary ha hy).positive x).1).inv).smul _
  have hDensity (t : ℝ) (x : Space3) :
      Energy.density c (y + t • v) 0 a x =
        Energy.density c y 0 a x + t * L x + t ^ 2 * Q x := by
    have hSource (w : Amp) : Energy.source c w 0 a x = 0 :=
      Energy.source_off c w 0 a x rfl
    have hShift (i : Axis) :
        Energy.shift c (zt t) (Energy.potentials a) i (a.2.2 i) x =
          Energy.shift c z p i (a.2.2 i) x +
          t * (u x * (a.2.2 i x * g x i) + (a.2.2 i x * z.pi x) * b x i) +
          t ^ 2 * (a.2.2 i x * u x * b x i) := by
      unfold Energy.shift
      rw [hMetric t, hMomentum t, hGradient t i x]
      simp only [zt, scalarMomentumRay, scalarConfigurationRay, g, z, p]
      ring
    have hCurrent :
        (∑ i, scalarFlow h z (1 + a.2.1) a.2.2 i x * b x i) =
          N x * scalarForm (densInv h x) (g x) (b x) +
          ∑ i, (a.2.2 i x * z.pi x) * b x i := by
      simp only [scalarFlow, N, Pi.add_apply, Pi.one_apply, scalarForm, g]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Energy.density, hData, hSource, add_zero, hShift, Energy.lapse, Energy.bulk,
      Fields.kinetic, hMetric, hMomentum, hGradient, scalarGradientEnergy_eq]
    have hForm := scalarForm_ray (densInv h x) (hSym x) (g x) (b x) t
    have hForm' : scalarForm (densInv ((Energy.data y).metric c (Energy.potentials a)) x)
        (fun i => g x i + t * b x i) (fun i => g x i + t * b x i) / 2 = _ := hForm
    rw [hForm']
    have hCurrent' :
        (∑ i, scalarFlow ((Energy.data y).metric c (Energy.potentials a)) (Energy.data y)
          (1 + a.2.1) a.2.2 i x * partialD (position v sc) i x) = _ := hCurrent
    simp only [L, Q, hCurrent', generator, N, Pi.add_apply, Pi.one_apply, zt,
      scalarMomentumRay, scalarConfigurationRay, d, g, z, p, h, u, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hInt : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun x => Energy.density c y 0 a x +
      t * L x + t ^ 2 * Q x) := by
    filter_upwards [hFinite] with t ht
    simpa only [← hDensity t] using (Energy.integral_density ht).1
  obtain ⟨hL, hd⟩ := quadraticIntegral_deriv (Energy.density c y 0 a) L Q hInt
  refine ⟨hL, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hFinite] with t ht
  rw [← (Energy.integral_density ht).2]
  exact integral_congr_ae (.of_forall (hDensity t))

/-- In the scalar action, subtraction of the physical flat pairing
leaves exactly the configuration correction and the current correction.
Both test slots remain on the same prepared base and ray. -/
theorem scalar_frozen_action_sub_flat_pair {y v : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (ha : Energy.Stationary units y 0 a) (hScalar : ScalarOnly v) :
    deriv (fun t : ℝ => Energy.action units (y + t • v) 0 a) 0 -
      (∫ x, velocity y sc x * velocity v sc x +
        ∑ i, partialD (position y sc) i x * partialD (position v sc) i x) =
      ∫ x, scalarConfigurationCorrection units y a x * velocity v sc x +
        ∑ i, scalarMomentumCurrentCorrection units y a i x * partialD (position v sc) i x := by
  have hV (w : Amp) (hw : SmoothEnergy w) : MemLp (velocity w sc) 2 volume :=
    freeMassRate_memLp hw (.inr (.inr (.inl ())))
  have hD (w : Amp) (hw : SmoothEnergy w) (i : Axis) :
      MemLp (partialD (position w sc) i) 2 volume :=
    freeMassRate_memLp hw (.inr (.inr (.inr (.inl i))))
  have hF : Integrable (fun x => velocity y sc x * velocity v sc x +
      ∑ i, partialD (position y sc) i x * partialD (position v sc) i x) :=
    ((hV _ hy).integrable_mul (hV _ hv)).add
      (integrable_finsetSum _ fun i _ => (hD _ hy i).integrable_mul (hD _ hv i))
  have hRay := scalar_frozen_action_hasDerivAt hy hv ha (scalar_tensor_fields hScalar)
    (.of_forall (scalar_frozen_action_finite hy hv ha hScalar))
  rw [hRay.2.deriv]
  let z := Energy.data y
  let p := Energy.potentials a
  let G (x : Space3) := (generator units z p (1 + a.2.1) a.2.2 x).phi
  let J := scalarFlow (z.metric units p) z (1 + a.2.1) a.2.2
  let H (x : Space3) := G x * velocity v sc x + ∑ i, J i x * partialD (position v sc) i x
  have hH : Integrable H := hRay.1
  change (∫ x, H x) - _ = _
  rw [← integral_sub hH hF]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [scalarConfigurationCorrection, scalarMomentumCurrentCorrection]
  calc
    _ = (G x - velocity y sc x) * velocity v sc x +
        ∑ i, (J i x * partialD (position v sc) i x -
          partialD (position y sc) i x * partialD (position v sc) i x) := by
      unfold H
      rw [Finset.sum_sub_distrib]
      ring
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

end QG.Scalar.Geometry.Dirichlet

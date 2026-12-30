import QG.Scalar.Geometry.Radial.Evolution.RadialSmallChart

/-! Orthogonal covariance of the unsourced canonical stationary class at
smooth scalar radial data for arbitrary physical constants. -/

noncomputable section
open Filter MeasureTheory Matrix Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Geometry QG.Canonical QG.Scalar.Geometry
open QG.Canonical.SmallBranch QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private pureRotation rotation_point longitudinal_rotate rotate_mat_mem
  from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private conformal_inv conformal_sqrt_det conformal_connBulk
  from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian
open private rotation_fields rotation_grad rotation_smooth rotation_bounded auxiliary_rotation_gradients
  bounded_of_decay variation_rotation rotatedAux_line rotatedAux_inverse rotated_conformal_slot
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
open private rotateSmallSlots rotateSmallSlots_refl continuous_rotateSmallSlots realizeAux_rotateSmallSlots
  from QG.Scalar.Geometry.Radial.Evolution.RadialSmallChart

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

variable {c : Constants}

private theorem conformal_kinetic {y : Amp} {a : Aux} {u : Function3} (x : Space3)
    (hm : spatialMetric c y a = Energy.conformalMetric u)
    (hp : 0 < u x) (ht : (spatialMomentum c y a x).trace = 0) :
    (Energy.data y).kinetic c (Energy.potentials a) x =
      c.gamma * u x ^ 2 * dot3 (spatialMomentum c y a x) (spatialMomentum c y a x) +
      (velocity y sc x)^2 / (2 * u x ^ 6) +
      u x ^ 2 / 2 * ∑ i, partialD (position y sc) i x ^ 2 := by
  let P := spatialMomentum c y a x
  have hd : dot3 (Energy.conformalMetric u x) P = 0 := by
    rw [dot3_trace, Energy.conformalMetric, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, one_mul, Matrix.trace_smul, ht, smul_zero]
  have hdot : dot3 P (Energy.conformalMetric u x * P * Energy.conformalMetric u x) =
      u x ^ 8 * dot3 P P := by
    rw [Energy.conformalMetric, Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← pow_add]
    norm_num
    rw [dot3_trace, Matrix.mul_smul, Matrix.trace_smul, ← dot3_trace]
    rfl
  have hinvSum : (∑ i, ∑ j, (Energy.conformalMetric u x)⁻¹ i j *
      partialD (position y sc) i x * partialD (position y sc) j x) =
      (u x ^ 4)⁻¹ * ∑ i, partialD (position y sc) i x ^ 2 := by
    simp [conformal_inv u x hp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, ite_mul, Finset.mul_sum, pow_two, mul_assoc]
  unfold Fields.kinetic
  simp only [Energy.metric_data, Energy.momentum_data, hm]
  rw [hd, hdot, conformal_sqrt_det u x hp]
  change c.gamma / u x ^ 6 * (u x ^ 8 * dot3 P P - (0 : ℝ)^2 / 2) +
    (velocity y sc x)^2 / (2 * u x ^ 6) + u x ^ 6 / 2 * (∑ i, ∑ j,
      (Energy.conformalMetric u x)⁻¹ i j * partialD (position y sc) i x *
        partialD (position y sc) j x) = _
  rw [hinvSum]
  field_simp [hp.ne']
  ring

private theorem shift_conformal (y : Amp) (a : Aux) (hy : ScalarOnly y) (i : Axis) (x : Space3) :
    Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i) x =
      a.2.2 i x * (velocity y sc x * partialD (position y sc) i x) +
        2 * (1 + a.1.1 x) * ∑ k, partialD (a.2.2 i) k x * spatialMomentum c y a x i k := by
  have hmetric : spatialMetric c y a = fun x => (1 + a.1.1 x) • (1 : Mat3) := by
    ext x j k
    simp [spatialMetric, (scalar_tensor_fields hy j k).1, Matrix.one_apply, kr]
  have hentry (k l : Axis) :
      entryD (spatialMetric c y a) i k l x = (1 : Mat3) k l * partialD (1 + a.1.1) i x := by
    rw [hmetric]
    simp only [entryD, Matrix.smul_apply, smul_eq_mul, mul_comm _ ((1 : Mat3) k l)]
    exact congrFun (partialD_scale ((1 : Mat3) k l) (1 + a.1.1) i) x
  have ht := scalar_momentum_trace c hy a x
  have hcontract : (∑ k, ∑ l, spatialMomentum c y a x k l *
      entryD (spatialMetric c y a) i k l x) = 0 := by
    simp only [hentry, ← mul_assoc, ← Finset.sum_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change (spatialMomentum c y a x).trace * partialD (1 + a.1.1) i x = 0
    rw [ht, zero_mul]
  have hvec (k : Axis) : momentumVector (spatialMetric c y a) (spatialMomentum c y a) i k x =
      (1 + a.1.1 x) * spatialMomentum c y a x i k := by
    change ((spatialMetric c y a x) * (spatialMomentum c y a x)) i k = _
    rw [hmetric, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [Energy.shift, Energy.momentum_data, Energy.metric_data, hcontract, add_zero]
  simp only [hvec, Energy.data, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem rotation_densities (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hφ : Differentiable ℝ (position y sc))
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (hs : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hpos : ∀ x, 0 < 1 + a.1.1 x) (x : Space3) :
    let z := Energy.data y
    let b := rotatedAux U a
    let p := Energy.potentials a
    let p' := Energy.potentials b
    let X := U.symm x
    Energy.bulk c z p' x = Energy.bulk c z p X ∧
      Energy.lapse c z p' b.2.1 x = Energy.lapse c z p a.2.1 X ∧
      (∑ i, Energy.shift c z p' i (b.2.2 i) x) =
        ∑ i, Energy.shift c z p i (a.2.2 i) X := by
  intro z b p p' X
  let T := pureRotation U
  let ψ : Function3 := fun x => (1 + a.1.1 x) ^ ((4 : ℝ)⁻¹)
  have hψ : ∀ x, 0 < ψ x := fun x => Real.rpow_pos_of_pos (hpos x) _
  have hψs : ContDiff ℝ 2 ψ :=
    (contDiff_const.add (hs _ (by simp [auxFields]))).rpow_const_of_ne (fun x => (hpos x).ne')
  have hψ₄ (x : Space3) : ψ x ^ 4 = 1 + a.1.1 x := by
    dsimp only [ψ]
    nth_rw 1 [← Real.rpow_natCast]
    rw [← Real.rpow_mul (hpos x).le]
    norm_num
  have hΨs : ContDiff ℝ 2 (ψ ∘ T.point) := by
    have he : T.point = U.symm := funext (rotation_point U)
    rw [he]
    exact hψs.comp U.symm.toContinuousLinearEquiv.contDiff
  have ha : ∀ x, a.1.1 x = ψ x ^ 4 - 1 := fun x => by rw [hψ₄]; ring
  have hb : ∀ x, b.1.1 x = (ψ ∘ T.point) x ^ 4 - 1 := fun x => ha (T.point x)
  have hm := Energy.spatialMetric_conformal_of_scalarOnly (c := c) hy ha
  have hm' := Energy.spatialMetric_conformal_of_scalarOnly (c := c) hy hb
  let M := spatialMomentum c y a X
  have hM : spatialMomentum c y b x = T.mat M := by
    dsimp only [M]
    rw [scalar_momentum_longitudinal c hy, scalar_momentum_longitudinal c hy]
    have hY (i : Axis) : Differentiable ℝ (a.1.2 i) :=
      (hs _ (auxiliarySlot_mem a (false, some i))).differentiable (by decide)
    change radialLongitudinal (T.vector a.1.2) x = _
    rw [longitudinal_rotate U hY]
    simp only [SpatialSimilarity.metric, rotation_point, T, X]
  have hpoint : T.point x = X := rotation_point U x
  have hg (f : Function3) (h : Differentiable ℝ f) :
      (fun i => partialD (f ∘ T.point) i x) = T.vec (fun i => partialD f i X) := by
    rw [← hpoint]
    exact rotation_grad U h x
  have hf : position y sc ∘ T.point = position y sc := funext fun x => by
    change position y sc (T.point x) = _
    rw [show T.point x = U.symm x from rotation_point U x, hφr]
  have hgφ := hg _ hφ
  rw [hf] at hgφ
  have hgn := hg a.2.1 ((hs _ (auxiliarySlot_mem a (true, none))).differentiable (by decide))
  have hgψ := hg ψ (hψs.differentiable (by decide))
  have hnorm (f g : Axis → ℝ) : (∑ i, T.vec f i * T.vec g i) = ∑ i, f i * g i :=
    T.vec_dot f g
  have hsq (f : Axis → ℝ) : (∑ i, T.vec f i ^ 2) = ∑ i, f i ^ 2 := by
    simpa only [pow_two] using hnorm f f
  have hbulk : Energy.bulk c z p' x = Energy.bulk c z p X := by
    change (Energy.data y).kinetic c (Energy.potentials b) x -
        connBulk (densInv (spatialMetric c y b) x) (gamma3 (spatialMetric c y b) x) / c.gamma =
      (Energy.data y).kinetic c (Energy.potentials a) X -
        connBulk (densInv (spatialMetric c y a) X) (gamma3 (spatialMetric c y a) X) / c.gamma
    rw [hm', hm, conformal_connBulk (u := ψ ∘ T.point) (hψ (T.point x))
      (hΨs.differentiable (by decide) x), conformal_connBulk (hψ X) (hψs.differentiable (by decide) X),
      conformal_kinetic x hm' (hψ (T.point x)) (scalar_momentum_trace c hy b x),
      conformal_kinetic X hm (hψ X) (scalar_momentum_trace c hy a X), hM, T.mat_dot, ← hπr x]
    simp only [Function.comp_apply, hpoint]
    rw [show (∑ i, partialD (position y sc) i x ^ 2) =
        ∑ i, partialD (position y sc) i X ^ 2 from
      (congrArg (fun v : Axis → ℝ => ∑ i, v i ^ 2) hgφ).trans (hsq _)]
    rw [show (∑ i, partialD (ψ ∘ T.point) i x ^ 2) =
        ∑ i, partialD ψ i X ^ 2 from
      (congrArg (fun v : Axis → ℝ => ∑ i, v i ^ 2) hgψ).trans (hsq _)]
  refine ⟨hbulk, ?_, ?_⟩
  · unfold Energy.lapse
    rw [hbulk, Energy.metric_data, Energy.metric_data, hm', hm]
    have he (i : Axis) : partialD b.2.1 i x = T.vec (fun i => partialD a.2.1 i X) i :=
      congrFun hgn i
    have hflux (i : Axis) : Energy.flux (Energy.conformalMetric (ψ ∘ T.point)) i x =
        -8 * ψ X * T.vec (fun i => partialD ψ i X) i := by
      rw [Energy.flux_conformal (ψ := ψ ∘ T.point) (fun x => hψ (T.point x)) hΨs, congrFun hgψ i]
      simp only [Function.comp_apply, hpoint]
    rw [show b.2.1 x = a.2.1 X from congrArg a.2.1 hpoint]
    simp_rw [he, hflux, Energy.flux_conformal hψ hψs]
    congr 2
    simp_rw [mul_left_comm _ (-8 * ψ X), ← Finset.mul_sum]
    rw [hnorm]
  · change (∑ i, Energy.shift c (Energy.data y) (Energy.potentials b) i (b.2.2 i) x) =
      ∑ i, Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i) X
    simp_rw [shift_conformal y b hy, shift_conformal y a hy]
    have hV (i : Axis) : b.2.2 i x = T.vec (fun j => a.2.2 j X) i := by
      change T.vec (fun j => a.2.2 j (T.point x)) i = _
      rw [hpoint]
    let D (V : Vector3) (x : Space3) : Mat3 := Matrix.of fun i j => partialD (V i) j x
    have hD : D b.2.2 x = T.mat (D a.2.2 X) := by
      have he := T.vector_diff (V := a.2.2)
        (fun i => (hs _ (auxiliarySlot_mem a (true, some i))).differentiable (by decide)) x
      change D (T.vector a.2.2) x = T.mat (D a.2.2 X)
      simpa only [show T.length⁻¹ = 1 by norm_num [T, pureRotation], one_smul, hpoint] using he
    have hdot (V : Vector3) (P : Mat3) (x : Space3) :
        (∑ i, ∑ k, partialD (V i) k x * P i k) = dot3 (D V x) P := rfl
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdot, hdot, hD, hM, T.mat_dot, rotated_conformal_slot U a x, ← hπr x]
    congr 1
    calc
      _ = velocity y sc X * (∑ i, T.vec (fun j => a.2.2 j X) i *
          T.vec (fun j => partialD (position y sc) j X) i) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hV, congrFun hgφ i]; ring
      _ = _ := by
        rw [hnorm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring


private theorem shift_integrable_of_scalar {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hc : ∀ f ∈ auxFields a, Continuous f)
    (hd : ∀ f ∈ auxFields a, Tendsto f (Bornology.cobounded Space3) (𝓝 0))
    (hg : ∀ f ∈ auxFields a, ∀ j, MemLp (partialD f j) 2 volume) (i : Axis) :
    Integrable (Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i)) := by
  have hπ : MemLp (velocity y sc) 2 volume :=
    (velocityDerivative_l2_xNorm_two [] (by simp) hs sc).1
  have hφ : MemLp (partialD (position y sc) i) 2 volume :=
    (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hs sc).1
  have hP (i j : Axis) : MemLp (fun x => spatialMomentum c y a x i j) 2 volume := by
    rw [scalar_momentum_longitudinal c hy]
    have h (i j : Axis) := hg _ (auxiliarySlot_mem a (false, some i)) j
    exact ((h i j).add (h j i)).sub
      ((memLp_finsetSum _ fun k _ => h k k).const_mul (2 / 3 * kr i j))
  obtain ⟨C, hC⟩ := bounded_of_decay (hc _ (auxiliarySlot_mem a (true, some i)))
    (hd _ (auxiliarySlot_mem a (true, some i)))
  obtain ⟨K, hK⟩ := bounded_of_decay (hc _ (auxiliarySlot_mem a (false, none)))
    (hd _ (auxiliarySlot_mem a (false, none)))
  have h₁ : Integrable (fun x => a.2.2 i x * (velocity y sc x * partialD (position y sc) i x)) :=
    (hπ.integrable_mul hφ).bdd_mul (hc _ (auxiliarySlot_mem a (true, some i))).aestronglyMeasurable
      (.of_forall hC)
  have h₂ : Integrable (fun x => ∑ k, partialD (a.2.2 i) k x * spatialMomentum c y a x i k) :=
    integrable_finsetSum _ fun k _ => (hg _ (auxiliarySlot_mem a (true, some i)) k).integrable_mul (hP i k)
  have h₃ : Integrable (fun x => 2 * (1 + a.1.1 x) *
      ∑ k, partialD (a.2.2 i) k x * spatialMomentum c y a x i k) := by
    apply h₂.bdd_mul ((continuous_const.add (hc _ (auxiliarySlot_mem a (false, none)))).const_mul 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right (hK x) _)) (by norm_num)
  rw [funext (shift_conformal y a hy i)]
  exact h₁.add h₃

private theorem scalar_conformal_entry_pos {y : Amp} {a : Aux} (hy : ScalarOnly y) {x : Space3}
    (h : (spatialMetric c y a x).PosDef) : 0 < 1 + a.1.1 x := by
  have hdiag := h.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
  simpa [spatialMetric, (scalar_tensor_fields hy 0 0).1, kr] using hdiag

private theorem finite_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (ha : Energy.Stationary c y 0 a)
    (hsm : ∀ f ∈ auxFields (rotatedAux U a), ContDiff ℝ 1 f)
    (hdec : ∀ f ∈ auxFields (rotatedAux U a), Tendsto f (Bornology.cobounded Space3) (𝓝 0))
    (hgrad : ∀ f ∈ auxFields (rotatedAux U a), ∀ j, MemLp (partialD f j) 2 volume) :
    Energy.finite c y 0 (rotatedAux U a) := by
  let z := Energy.data y
  let b := rotatedAux U a
  let p := Energy.potentials a
  let p' := Energy.potentials b
  have he x := rotation_densities (c := c) U hy ((Energy.position_smooth hs sc).differentiable (by decide))
    hφr hπr (fun f hf => (ha.regular f hf).1 2) (fun x => scalar_conformal_entry_pos hy (ha.margins x).1) x
  rcases ha.defined with ⟨hb, hn, _, hs₀⟩
  refine ⟨?_, ?_, shift_integrable_of_scalar hy hs (fun f hf => (hsm f hf).continuous) hdec hgrad, ?_⟩
  · change Integrable (Energy.bulk c z p') volume
    rw [funext fun x => (he x).1]
    exact U.symm.measurePreserving.integrable_comp_of_integrable hb
  · change Integrable (Energy.lapse c z p' b.2.1) volume
    rw [funext fun x => (he x).2.1]
    exact U.symm.measurePreserving.integrable_comp_of_integrable hn
  · change Integrable (Energy.source c y 0 b) volume
    rw [show Energy.source c y 0 b = Energy.source c y 0 a from
      funext fun x => (Energy.source_off c y 0 b x rfl).trans (Energy.source_off c y 0 a x rfl).symm]
    exact hs₀

private theorem action_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hp : ∀ x, 0 < 1 + a.1.1 x)
    (hfin : Energy.finite c y 0 a) (hfin' : Energy.finite c y 0 (rotatedAux U a)) :
    Energy.action c y 0 (rotatedAux U a) = Energy.action c y 0 a := by
  have he x := rotation_densities (c := c) U hy ((Energy.position_smooth hs sc).differentiable (by decide))
    hφr hπr ha hp x
  have hbulk := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).1)
  have hlapse := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).2.1)
  have hshift := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).2.2)
  have hintegral (f : Function3) : (∫ x, f (U.symm x)) = ∫ x, f x :=
    U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding f
  rw [hintegral] at hbulk hlapse
  rw [hintegral (fun x => ∑ i, Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i) x)] at hshift
  simp only [Energy.action, Energy.functional, Energy.source_off c y 0 _ _ rfl,
    integral_zero, add_zero]
  change _ + (∫ x, Energy.lapse c (Energy.data y) (Energy.potentials (rotatedAux U a))
    (rotatedAux U a).2.1 x) + _ =
    _ + (∫ x, Energy.lapse c (Energy.data y) (Energy.potentials a) a.2.1 x) + _
  rw [hbulk, hlapse]
  congr 1
  rw [← integral_finsetSum _ (fun i _ => hfin'.2.2.1 i),
    ← integral_finsetSum _ (fun i _ => hfin.2.2.1 i)]
  exact hshift

/-- The full unsourced stationary proposition, with all compact test lines
and two-parameter planes, is invariant under simultaneous rotation of the
auxiliaries when the two physical scalar data fields are rotation invariant. -/
theorem stationary_rotated_aux_general (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (ha : Energy.Stationary c y 0 a) :
    Energy.Stationary c y 0 (rotatedAux U a) := by
  let b := rotatedAux U a
  have hsm (f : Function3) (hf : f ∈ auxFields b) (n : ℕ) : ContDiff ℝ n f :=
    rotation_smooth U (fun f hf => (ha.regular f hf).1 n) f hf
  have hdec := rotation_bounded U (fun f hf => (ha.regular f hf).2.1)
  have hgrad := auxiliary_rotation_gradients U
    (fun f hf => ((ha.regular f hf).1 1).differentiable (by simp)) (fun f hf => (ha.regular f hf).2.2)
  have hlp : ∀ f ∈ auxFields b, MemLp f 6 volume := by
    apply rotation_fields U ha.dirichlet
    · intro f hf
      exact hf.comp_measurePreserving U.symm.measurePreserving
    · intro r f hf
      exact memLp_finsetSum _ fun i _ => (hf i).const_mul _
  have hmetric (a' : Aux) (x : Space3) :
      spatialMetric c y (rotatedAux U a') x = spatialMetric c y a' (U.symm x) := by
    ext i j
    simp only [spatialMetric, Matrix.of_apply, (scalar_tensor_fields hy i j).1, Pi.zero_apply,
      mul_zero, add_zero, rotated_conformal_slot]
  have hm (x : Space3) : (spatialMetric c y b x).PosDef ∧ 0 < 1 + b.2.1 x := by
    rw [hmetric]
    refine ⟨(ha.margins (U.symm x)).1, ?_⟩
    change 0 < 1 + a.2.1 ((pureRotation U).point x)
    rw [rotation_point]
    exact (ha.margins (U.symm x)).2.1
  have hbfin := finite_rotation U hy hs hφr hπr ha (fun f hf => hsm f hf 1) hdec hgrad
  have hreg := regularPoint_of_smooth_fields hs hsm hm
  have hplanes := fun v w hv hw => zeroSource_planes_of_regular hreg hs hsm hbfin (v := v) (w := w) hv hw
  refine ⟨fun f hf => ⟨hsm f hf, hdec f hf, hgrad f hf⟩, hlp,
    fun x => ⟨(hm x).1, (hm x).2, zeroSource_margins (hm x).1 (hm x).2⟩, hbfin, ?_, hplanes⟩
  intro v hv
  let V := rotatedAux U.symm v
  have hV : variation V := variation_rotation U.symm hv
  have he (t : ℝ) : rotatedAux U (a + t • V) = b + t • v := by
    rw [rotatedAux_line, rotatedAux_inverse]
  have hline : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  apply (ha.critical V hV).congr_of_eventuallyEq
  filter_upwards [hline.eventually (ha.planes V 0 hV compactVariation_zero).1,
    hline.eventually (hplanes v 0 hv compactVariation_zero).1,
    hline.eventually (Energy.plane_margins (Energy.regularPoint_of_stationary ha hs)
      hV compactVariation_zero)] with t hfin hfin' hpos
  change Energy.action c y 0 (b + t • v) = Energy.action c y 0 (a + t • V)
  rw [← he]
  apply action_rotation U hy hs hφr hπr
  · intro f hf
    obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
    have he : auxiliarySlot (a + t • V) i = auxiliarySlot a i + t • auxiliarySlot V i := by
      simpa only [zero_smul, add_zero] using auxiliarySlot_plane a V 0 t 0 i
    rw [he]
    exact ((ha.regular _ (auxiliarySlot_mem a i)).1 2).add
      (((hV _ (auxiliarySlot_mem V i)).2 2).const_smul t)
  · intro x
    exact scalar_conformal_entry_pos hy (by simpa only [zero_smul, add_zero] using (hpos x).1)
  · simpa only [zero_smul, add_zero] using hfin
  · rw [he]
    simpa only [zero_smul, add_zero] using hfin'

/-- The exact small stationary class fixes nearby rotations at every
smooth scalar-radial input in its full domain. The strict physical
auxiliary norm radius supplies the neighborhood of the identity. -/
theorem smallStationaryClass_nearby_rotations_fix {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass c R solve) {y : Amp} (hy : inBall R y) (hs : SmoothEnergy y)
    (hScalar : ScalarOnly y) (hStat : Energy.Stationary c y 0 (solve y))
    {α : Type} [TopologicalSpace α] {r₀ : α} (U : α → Rotation)
    (hU : ∀ i : Axis, Continuous (fun r => U r (axis i)))
    (hU₀ : U r₀ = LinearIsometryEquiv.refl ℝ Space3)
    (hPosition : ∀ r x, position y sc ((U r).symm x) = position y sc x)
    (hVelocity : ∀ r x, velocity y sc ((U r).symm x) = velocity y sc x) :
    ∀ᶠ r in 𝓝 r₀, rotatedAux (U r) (solve y) = solve y := by
  let a := solve y
  have ha := B.chosen y hy hs
  obtain ⟨p, hp, hCoord, _⟩ := exists_auxiliary_of_smooth a
    (fun f hf => (hStat.regular f hf).1) hStat.dirichlet ha.1
  let w (r : α) := assembleAux (rotateSmallSlots (U r) p)
  have hw (r : α) : realizeAux (w r) = rotatedAux (U r) a := by
    change realizeAux (assembleAux (rotateSmallSlots (U r) p)) = _
    rw [realizeAux_rotateSmallSlots, hp]
  have hc : Continuous w := by
    change Continuous (fun r => ((_, _), _, _))
    exact (continuous_apply (false, none) |>.comp (continuous_rotateSmallSlots U hU p)).prodMk
      (assembleVector.continuous.comp (continuous_pi fun i =>
        (continuous_apply (false, some i)).comp (continuous_rotateSmallSlots U hU p))) |>.prodMk
      (((continuous_apply (true, none)).comp (continuous_rotateSmallSlots U hU p)).prodMk
        (assembleVector.continuous.comp (continuous_pi fun i =>
          (continuous_apply (true, some i)).comp (continuous_rotateSmallSlots U hU p))))
  have hw₀ : w r₀ = p := by
    simp [w, hU₀, rotateSmallSlots_refl]
  let N (r : α) := ∑ q : AuxCoordinate, ‖strongCoordinates (w r) q‖
  have hN : Continuous N := continuous_finsetSum _ fun q _ =>
    ((continuous_apply q).comp (strongCoordinates.continuous.comp hc)).norm
  have hN₀ : N r₀ < B.auxRadius := by
    simpa only [N, hw₀, hCoord, auxNorm] using ha.2
  filter_upwards [hN.continuousAt.tendsto.eventually_lt_const hN₀] with r hr
  have hrot := stationary_rotated_aux_general (U r) hScalar hs (hPosition r) (hVelocity r) hStat
  have hSmooth : ∀ f ∈ auxFields (realizeAux (w r)), ∀ n : ℕ, ContDiff ℝ n f := by
    rw [hw]
    exact fun f hf => (hrot.regular f hf).1
  have hsmall : smallAux B.auxRadius (realizeAux (w r)) :=
    ⟨memLp_derivative_realizeAux hSmooth,
      by simpa only [auxNorm, auxCoordinates_realizeAux hSmooth] using hr⟩
  rw [hw] at hsmall
  exact B.unique y hy hs _ hrot hsmall


private def fixesAuxReadings (a : Aux) : Subgroup Rotation where
  carrier := {U |
    (∀ y, a.1.1 (U y) = a.1.1 y) ∧
    (∀ y, a.2.1 (U y) = a.2.1 y) ∧
    (∀ y, (WithLp.toLp 2 (fun i : Axis => a.2.2 i (U y)) : Space3) =
      U (WithLp.toLp 2 (fun i : Axis => a.2.2 i y)))}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem' {U V} hU hV := by
    obtain ⟨hU₁,hU₂,hU₃⟩ := hU
    obtain ⟨hV₁,hV₂,hV₃⟩ := hV
    exact ⟨fun y => (hU₁ (V y)).trans (hV₁ y),
      fun y => (hU₂ (V y)).trans (hV₂ y),
      fun y => (hU₃ (V y)).trans (congrArg U (hV₃ y))⟩
  inv_mem' {U} hU := by
    obtain ⟨hU₁,hU₂,hU₃⟩ := hU
    change (∀ y, a.1.1 (U.symm y) = _) ∧ (∀ y, a.2.1 (U.symm y) = _) ∧ _
    refine ⟨fun y => ?_,fun y => ?_,fun y => ?_⟩
    · simpa only [U.apply_symm_apply] using (hU₁ (U.symm y)).symm
    · simpa only [U.apply_symm_apply] using (hU₂ (U.symm y)).symm
    · simp only [LinearIsometryEquiv.coe_inv]
      simpa only [U.apply_symm_apply,U.symm_apply_apply] using
        (congrArg U.symm (hU₃ (U.symm y))).symm

private theorem fixes_of_rotatedAux_eq {a : Aux} {U : Rotation}
    (h : rotatedAux U a = a) : U ∈ fixesAuxReadings a := by
  have h₁ (y : Space3) := congrArg (fun b : Aux => b.1.1 (U y)) h
  have h₂ (y : Space3) := congrArg (fun b : Aux => b.2.1 (U y)) h
  have hr (y : Space3) : (pureRotation U).point (U y) = y :=
    (rotation_point U (U y)).trans (U.symm_apply_apply y)
  refine ⟨?_,?_,?_⟩
  · intro y
    have hRead := h₁ y
    change a.1.1 ((pureRotation U).point (U y)) = a.1.1 (U y) at hRead
    simpa only [hr] using hRead.symm
  · intro y
    have hRead := h₂ y
    change a.2.1 ((pureRotation U).point (U y)) = a.2.1 (U y) at hRead
    simpa only [hr] using hRead.symm
  · intro y
    ext i
    have hi := congrArg (fun b : Aux => b.2.2 i (U y)) h
    change (pureRotation U).vec (fun j => a.2.2 j ((pureRotation U).point (U y))) i =
      a.2.2 i (U y) at hi
    rw [hr] at hi
    change a.2.2 i (U y) =
      (U (WithLp.toLp 2 (fun j : Axis => a.2.2 j y))) i
    exact hi.symm.trans ((pureRotation U).rotation_vec
      (WithLp.toLp 2 (fun j : Axis => a.2.2 j y)) i).symm

private theorem nearby_fixes_all {a : Aux}
    (hfix : ∀ {α : Type} [TopologicalSpace α] {r₀ : α} (U : α → Rotation),
      (∀ i : Axis, Continuous (fun r => U r (axis i))) →
      U r₀ = LinearIsometryEquiv.refl ℝ Space3 →
      ∀ᶠ r in 𝓝 r₀, U r ∈ fixesAuxReadings a) :
    ∀ U : Rotation, U ∈ fixesAuxReadings a := by
  classical
  let K := fixesAuxReadings a
  let R (v : Space3) : Rotation := (ℝ ∙ v)ᗮ.reflection
  have hRR (v : Space3) : R v * R v = 1 := Submodule.reflection_mul_reflection _
  let N : Set Space3 := ({0} : Set Space3)ᶜ
  have hRank : 1 < Module.rank ℝ Space3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank hRank 0).isConnected.isPreconnected
  have hPair (v w : Space3) (hv : v ≠ 0) (hw : w ≠ 0) : R v * R w ∈ K := by
    let F (u : N) : Prop := R v * R u ∈ K
    have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).mpr (by
      intro u
      let U (r : N) : Rotation := R u * R r
      have hU (i : Axis) : Continuous (fun r => U r (axis i)) := by
        change Continuous (fun r : N => R u (R r (axis i)))
        apply (R u).continuous.comp
        simp only [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        exact (((continuous_const (y := (2 : ℕ))).smul
          (((continuous_subtype_val.inner continuous_const).div (continuous_subtype_val.norm.pow 2)
            (fun r : N => pow_ne_zero _ (norm_ne_zero_iff.mpr r.property))).smul
            continuous_subtype_val)).sub continuous_const).neg
      have hId : U u = LinearIsometryEquiv.refl ℝ Space3 := hRR u
      filter_upwards [hfix (r₀ := u) U hU hId] with r hr
      change (R v * R r ∈ K) = (R v * R u ∈ K)
      have he : R v * R r = (R v * R u) * U r := by
        change _ = (R v * R u) * (R u * R r)
        simp only [← mul_assoc, mul_assoc (R v), hRR, mul_one]
      rw [he]
      exact propext (K.mul_mem_cancel_right hr))
    have he := hF.apply_eq_of_preconnectedSpace (⟨w,hw⟩ : N) (⟨v,hv⟩ : N)
    change (R v * R w ∈ K) = (R v * R v ∈ K) at he
    rw [he,hRR]
    exact K.one_mem
  have hRefl (v : Space3) : R v ∈ K := by
    by_cases hv : v = 0
    · subst v
      have he : R 0 = 1 := by
        apply LinearIsometryEquiv.ext
        intro x
        change (ℝ ∙ (0 : Space3))ᗮ.reflection x = x
        apply Submodule.reflection_mem_subspace_eq_self
        simp
      rw [he]
      exact K.one_mem
    let V := fun x : Space3 => (WithLp.toLp 2 (fun i : Axis => a.2.2 i x) : Space3)
    have h (x : Space3) :
        a.1.1 (R v x) = a.1.1 x ∧ a.2.1 (R v x) = a.2.1 x ∧ V (R v x) = R v (V x) := by
      let W := Submodule.span ℝ ({x,V x} : Set Space3)
      have hW : Module.finrank ℝ W ≤ 2 := by
        let s : Finset Space3 := {x,V x}
        have hs : (s : Set Space3) = {x,V x} := by simp [s]
        have h := finrank_span_finset_le_card (R := ℝ) s
        change Module.finrank ℝ (Submodule.span ℝ (s : Set Space3)) ≤ s.card at h
        rw [hs] at h
        exact h.trans ((Finset.card_insert_le _ _).trans_eq (by simp))
      have hDim := W.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at hDim
      have hNe : Wᗮ ≠ ⊥ := by
        intro h
        rw [h,finrank_bot] at hDim
        simp at hDim
        omega
      obtain ⟨w,hw,hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
      have hFix (y : Space3) (hy : y ∈ W) : R w y = y :=
        Submodule.reflection_mem_subspace_eq_self
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
            ((Submodule.mem_orthogonal W w).mp hw y hy))
      have h₁ := hFix x (Submodule.subset_span (by simp))
      have h₂ := hFix (V x) (Submodule.subset_span (by simp))
      obtain ⟨h₀,hN,hV⟩ := hPair v w hv hwn
      have hx₀ := h₀ x
      have hxN := hN x
      have hxV := hV x
      change a.1.1 (R v (R w x)) = a.1.1 x at hx₀
      change a.2.1 (R v (R w x)) = a.2.1 x at hxN
      change V (R v (R w x)) = R v (R w (V x)) at hxV
      exact ⟨by simpa only [h₁] using hx₀,by simpa only [h₁] using hxN,
        by simpa only [h₁,h₂] using hxV⟩
    exact ⟨fun x => (h x).1,fun x => (h x).2.1,fun x => (h x).2.2⟩
  intro U
  obtain ⟨l,_,hl⟩ := U.reflections_generate_dim
  rw [hl]
  change (l.map R).prod ∈ K
  exact K.list_prod_mem fun W hW => by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hW
    exact hRefl v

/-- On a smooth spherical scalar slice the chosen small stationary lift
has orthogonally invariant scalar slots and an equivariant shift. -/
theorem smallStationaryClass_orthogonal_readings {R : ℝ} {solve : Amp → Aux}
    (B : StationaryClass c R solve) {y : Amp} (hy : inBall R y) (hs : SmoothEnergy y)
    (hScalar : ScalarOnly y) (hStat : Energy.Stationary c y 0 (solve y))
    (hPosition : ∀ (U : Rotation) x, position y sc (U x) = position y sc x)
    (hVelocity : ∀ (U : Rotation) x, velocity y sc (U x) = velocity y sc x) :
    let a := solve y
    (∀ (U : Rotation) x, a.1.1 (U x) = a.1.1 x) ∧
    (∀ (U : Rotation) x, a.2.1 (U x) = a.2.1 x) ∧
    (∀ (U : Rotation) x, (WithLp.toLp 2 (fun i : Axis => a.2.2 i (U x)) : Space3) =
      U (WithLp.toLp 2 (fun i : Axis => a.2.2 i x))) := by
  have h := nearby_fixes_all (a := solve y) (by
    intro α _ r₀ U hU hU₀
    exact (smallStationaryClass_nearby_rotations_fix B hy hs hScalar hStat U hU hU₀
      (fun r => hPosition (U r).symm) (fun r => hVelocity (U r).symm)).mono
        (fun _ hr => fixes_of_rotatedAux_eq hr))
  exact ⟨fun U => (h U).1,fun U => (h U).2.1,fun U => (h U).2.2⟩

end QG.Scalar.Laboratory

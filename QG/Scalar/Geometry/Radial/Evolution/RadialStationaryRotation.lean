import QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian
import QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
import QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall
import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.FirstVariationAction
import QG.Geometry.Constraints.SimilarityScalar

/-! Orthogonal covariance of the literal action on scalar-only data. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.ScalarModel.BH (units)

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

open private pureRotation rotation_point longitudinal_rotate rotate_mat_mem
  from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private stationary_scalar_conformal_positive from QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall
open private conformal_connBulk conformal_kinetic
  from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian

/-- Pull back the two scalar slots and rotate the two spatial vectors. -/
def rotatedAux (U : Space3 ≃ₗᵢ[ℝ] Space3) (a : Aux) : Aux :=
  Energy.aux ((pureRotation U).potentials (Energy.potentials a))
    ((pureRotation U).potentials (Energy.multipliers a))

private theorem rotation_grad (U : Space3 ≃ₗᵢ[ℝ] Space3) {f : Function3}
    (hf : Differentiable ℝ f) (x : Space3) :
    (fun i => partialD (f ∘ (pureRotation U).point) i x) =
      (pureRotation U).vec (fun i => partialD f i ((pureRotation U).point x)) := by
  funext i
  simpa [pureRotation] using (pureRotation U).partial_pull (hf _) i

private theorem rotated_conformal_slot (U : Space3 ≃ₗᵢ[ℝ] Space3) (a : Aux) (x : Space3) :
    (rotatedAux U a).1.1 x = a.1.1 (U.symm x) := by
  exact congrArg a.1.1 (rotation_point U x)

private theorem shift_conformal (y : Amp) (a : Aux) (hy : ScalarOnly y) (i : Axis) (x : Space3) :
    Energy.shift units (Energy.data y) (Energy.potentials a) i (a.2.2 i) x =
      a.2.2 i x * (velocity y sc x * partialD (position y sc) i x) +
        2 * (1 + a.1.1 x) * ∑ k, partialD (a.2.2 i) k x * spatialMomentum units y a x i k := by
  have hmetric : spatialMetric units y a = fun x => (1 + a.1.1 x) • (1 : Mat3) := by
    ext x j k
    simp [spatialMetric, (scalar_tensor_fields hy j k).1, Matrix.one_apply, kr]
  have hentry (k l : Axis) :
      entryD (spatialMetric units y a) i k l x = (1 : Mat3) k l * partialD (1 + a.1.1) i x := by
    rw [hmetric]
    simp only [entryD, Matrix.smul_apply, smul_eq_mul, mul_comm _ ((1 : Mat3) k l)]
    exact congrFun (partialD_scale ((1 : Mat3) k l) (1 + a.1.1) i) x
  have ht := scalar_momentum_trace units hy a x
  have hcontract : (∑ k, ∑ l, spatialMomentum units y a x k l *
      entryD (spatialMetric units y a) i k l x) = 0 := by
    simp only [hentry, ← mul_assoc, ← Finset.sum_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change (spatialMomentum units y a x).trace * partialD (1 + a.1.1) i x = 0
    rw [ht, zero_mul]
  have hvec (k : Axis) : momentumVector (spatialMetric units y a) (spatialMomentum units y a) i k x =
      (1 + a.1.1 x) * spatialMomentum units y a x i k := by
    change ((spatialMetric units y a x) * (spatialMomentum units y a x)) i k = _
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
    Energy.bulk units z p' x = Energy.bulk units z p X ∧
      Energy.lapse units z p' b.2.1 x = Energy.lapse units z p a.2.1 X ∧
      (∑ i, Energy.shift units z p' i (b.2.2 i) x) =
        ∑ i, Energy.shift units z p i (a.2.2 i) X := by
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
  have hm := Energy.spatialMetric_conformal_of_scalarOnly (c := units) hy ha
  have hm' := Energy.spatialMetric_conformal_of_scalarOnly (c := units) hy hb
  let M := spatialMomentum units y a X
  have hM : spatialMomentum units y b x = T.mat M := by
    dsimp only [M]
    rw [scalar_momentum_longitudinal units hy, scalar_momentum_longitudinal units hy]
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
  have hbulk : Energy.bulk units z p' x = Energy.bulk units z p X := by
    change (Energy.data y).kinetic units (Energy.potentials b) x -
        connBulk (densInv (spatialMetric units y b) x) (gamma3 (spatialMetric units y b) x) / units.gamma =
      (Energy.data y).kinetic units (Energy.potentials a) X -
        connBulk (densInv (spatialMetric units y a) X) (gamma3 (spatialMetric units y a) X) / units.gamma
    rw [hm', hm, conformal_connBulk (u := ψ ∘ T.point) (hψ (T.point x))
      (hΨs.differentiable (by decide) x), conformal_connBulk (hψ X) (hψs.differentiable (by decide) X),
      conformal_kinetic x hm' (hψ (T.point x)) (scalar_momentum_trace units hy b x),
      conformal_kinetic X hm (hψ X) (scalar_momentum_trace units hy a X), hM, T.mat_dot, ← hπr x]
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
  · change (∑ i, Energy.shift units (Energy.data y) (Energy.potentials b) i (b.2.2 i) x) =
      ∑ i, Energy.shift units (Energy.data y) (Energy.potentials a) i (a.2.2 i) X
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


private theorem rotation_fields (U : Space3 ≃ₗᵢ[ℝ] Space3) {a : Aux} {P : Function3 → Prop}
    (h : ∀ f ∈ auxFields a, P f)
    (hpull : ∀ f, P f → P (f ∘ U.symm))
    (hsum : ∀ (r : Axis → ℝ) (f : Axis → Function3), (∀ j, P (f j)) →
      P (fun x => ∑ j, r j * f j x)) :
    ∀ f ∈ auxFields (rotatedAux U a), P f := by
  intro f hf
  obtain ⟨⟨b, i⟩, rfl⟩ := mem_auxFields_iff.mp hf
  let T := pureRotation U
  have hslot (i : AuxiliarySlot) := h _ (auxiliarySlot_mem a i)
  have hvector (Y : Vector3) (i : Axis) :
      T.vector Y i = fun x => ∑ j, T.R i j * (Y j ∘ U.symm) x := by
    funext x
    change (∑ j, T.R i j * Y j (T.point x)) = _
    rw [show T.point x = U.symm x from rotation_point U x]
    rfl
  rcases b with _ | _ <;> rcases i with _ | i
  · change P (a.1.1 ∘ T.point)
    rw [show T.point = U.symm from funext (rotation_point U)]
    exact hpull _ (hslot (false, none))
  · change P (T.vector a.1.2 i)
    rw [hvector]
    exact hsum _ _ fun j => hpull _ (hslot (false, some j))
  · change P (a.2.1 ∘ T.point)
    rw [show T.point = U.symm from funext (rotation_point U)]
    exact hpull _ (hslot (true, none))
  · change P (T.vector a.2.2 i)
    rw [hvector]
    exact hsum _ _ fun j => hpull _ (hslot (true, some j))

private theorem variation_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {v : Aux} (hv : variation v) :
    variation (rotatedAux U v) := by
  apply rotation_fields U hv
  · intro f hf
    exact ⟨hf.1.comp_homeomorph U.symm.toHomeomorph,
      fun n => (hf.2 n).comp U.symm.toContinuousLinearEquiv.contDiff⟩
  · intro r f hf
    refine ⟨?_, fun n => ContDiff.sum fun i _ => contDiff_const.mul ((hf i).2 n)⟩
    have he : (fun x => ∑ j, r j * f j x) = ∑ j, (fun x => r j * f j x) :=
      funext fun x => by rw [Finset.sum_apply]
    rw [he]
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun j _ => (hf j).1.mul_left

private theorem auxiliary_rotation_gradients (U : Space3 ≃ₗᵢ[ℝ] Space3) {a : Aux}
    (hs : ∀ f ∈ auxFields a, Differentiable ℝ f)
    (hL : ∀ f ∈ auxFields a, ∀ j, MemLp (partialD f j) 2 volume) :
    ∀ f ∈ auxFields (rotatedAux U a), ∀ j, MemLp (partialD f j) 2 volume := by
  intro f hf j
  obtain ⟨⟨b, i⟩, rfl⟩ := mem_auxFields_iff.mp hf
  let T := pureRotation U
  have hscalar (f : Function3) (hd : Differentiable ℝ f) (hl : ∀ k, MemLp (partialD f k) 2 volume) :
      MemLp (partialD (f ∘ T.point) j) 2 volume := by
    have he : partialD (f ∘ T.point) j =
        fun x => ∑ k, T.R j k * partialD f k (U.symm x) := by
      funext x
      have hh := congrFun (rotation_grad U hd x) j
      change _ = (∑ k, T.R j k * partialD f k (U.symm x))
      rwa [show U.symm x = T.point x from (rotation_point U x).symm]
    rw [he]
    exact memLp_finsetSum _ fun k _ => ((hl k).comp_measurePreserving U.symm.measurePreserving).const_mul _
  have hvector (V : Vector3) (hd : ∀ i, Differentiable ℝ (V i))
      (hl : ∀ i k, MemLp (partialD (V i) k) 2 volume) (i : Axis) :
      MemLp (partialD (T.vector V i) j) 2 volume := by
    let D : Metric3 := fun x => Matrix.of fun k l => partialD (V k) l x
    have he : partialD (T.vector V i) j = fun x => T.metric D x i j := by
      funext x
      have hh := congrArg (fun A : Mat3 => A i j) (T.vector_diff hd x)
      simpa only [Matrix.of_apply, show T.length⁻¹ = 1 by norm_num [T, pureRotation],
        one_smul, SpatialSimilarity.metric, D] using hh
    rw [he]
    exact rotate_mat_mem U hl i j
  rcases b with _ | _ <;> rcases i with _ | i
  · exact hscalar _ (hs _ (auxiliarySlot_mem a (false, none))) (hL _ (auxiliarySlot_mem a (false, none)))
  · exact hvector _ (fun i => hs _ (auxiliarySlot_mem a (false, some i)))
      (fun i => hL _ (auxiliarySlot_mem a (false, some i))) i
  · exact hscalar _ (hs _ (auxiliarySlot_mem a (true, none))) (hL _ (auxiliarySlot_mem a (true, none)))
  · exact hvector _ (fun i => hs _ (auxiliarySlot_mem a (true, some i)))
      (fun i => hL _ (auxiliarySlot_mem a (true, some i))) i

private theorem rotation_smooth (U : Space3 ≃ₗᵢ[ℝ] Space3) {a : Aux} {n : ℕ}
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ n f) :
    ∀ f ∈ auxFields (rotatedAux U a), ContDiff ℝ n f :=
  rotation_fields U ha (fun _ hf => hf.comp U.symm.toContinuousLinearEquiv.contDiff)
    (fun _ _ h => ContDiff.sum fun i _ => contDiff_const.mul (h i))

private theorem rotation_bounded (U : Space3 ≃ₗᵢ[ℝ] Space3) {a : Aux}
    (ha : ∀ f ∈ auxFields a, Tendsto f (Bornology.cobounded Space3) (𝓝 0)) :
    ∀ f ∈ auxFields (rotatedAux U a), Tendsto f (Bornology.cobounded Space3) (𝓝 0) := by
  apply rotation_fields U ha
  · intro f hf
    have hU : Tendsto U.symm (Bornology.cobounded Space3) (Bornology.cobounded Space3) := by
      rw [Metric.cobounded_eq_cocompact]
      exact U.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    exact hf.comp hU
  · intro r f hf
    simpa only [mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (tendsto_const_nhds (x := r i)).mul (hf i))

private theorem bounded_of_decay {f : Function3} (hc : Continuous f)
    (hd : Tendsto f (Bornology.cobounded Space3) (𝓝 0)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  have hbound : f =O[Filter.cocompact Space3] (1 : Space3 → ℝ) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hd.norm.eventually_lt_const (show ‖(0 : ℝ)‖ < 1 by simp)] with x hx
    simpa using hx.le
  obtain ⟨C, hC⟩ := (hc.isBounded_range_iff_isBigO.mpr hbound).exists_norm_le
  exact ⟨C, fun x => hC (f x) (Set.mem_range_self x)⟩

private theorem shift_integrable_of_scalar {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hc : ∀ f ∈ auxFields a, Continuous f)
    (hd : ∀ f ∈ auxFields a, Tendsto f (Bornology.cobounded Space3) (𝓝 0))
    (hg : ∀ f ∈ auxFields a, ∀ j, MemLp (partialD f j) 2 volume) (i : Axis) :
    Integrable (Energy.shift units (Energy.data y) (Energy.potentials a) i (a.2.2 i)) := by
  have hπ : MemLp (velocity y sc) 2 volume :=
    (velocityDerivative_l2_xNorm_two [] (by simp) hs sc).1
  have hφ : MemLp (partialD (position y sc) i) 2 volume :=
    (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hs sc).1
  have hP (i j : Axis) : MemLp (fun x => spatialMomentum units y a x i j) 2 volume := by
    rw [scalar_momentum_longitudinal units hy]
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
  have h₂ : Integrable (fun x => ∑ k, partialD (a.2.2 i) k x * spatialMomentum units y a x i k) :=
    integrable_finsetSum _ fun k _ => (hg _ (auxiliarySlot_mem a (true, some i)) k).integrable_mul (hP i k)
  have h₃ : Integrable (fun x => 2 * (1 + a.1.1 x) *
      ∑ k, partialD (a.2.2 i) k x * spatialMomentum units y a x i k) := by
    apply h₂.bdd_mul ((continuous_const.add (hc _ (auxiliarySlot_mem a (false, none)))).const_mul 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right (hK x) _)) (by norm_num)
  rw [funext (shift_conformal y a hy i)]
  exact h₁.add h₃

private theorem rotatedAux_line (U : Space3 ≃ₗᵢ[ℝ] Space3) (a v : Aux) (t : ℝ) :
    rotatedAux U (a + t • v) = rotatedAux U a + t • rotatedAux U v := by
  let T := pureRotation U
  have hV (Y Z : Vector3) : T.vector (Y + t • Z) = T.vector Y + t • T.vector Z := by
    funext i x
    change T.vec ((fun j => Y j (T.point x)) + t • (fun j => Z j (T.point x))) i =
      (T.vec (fun j => Y j (T.point x)) + t • T.vec (fun j => Z j (T.point x))) i
    rw [T.vec_add, T.vec_smul]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · rfl
  · exact hV a.1.2 v.1.2
  · rfl
  · exact hV a.2.2 v.2.2

private theorem rotatedAux_inverse (U : Space3 ≃ₗᵢ[ℝ] Space3) (a : Aux) :
    rotatedAux U (rotatedAux U.symm a) = a := by
  let T := pureRotation U
  let S := pureRotation U.symm
  have hp (x : Space3) : S.point (T.point x) = x := by simp [S, T, rotation_point]
  have hR : S.R = T.Rᵀ := by
    ext i j
    exact T.symm_axis j i
  have hv (V : Vector3) : T.vector (S.vector V) = V := by
    funext i x
    change T.vec (S.vec (fun j => V j (S.point (T.point x)))) i = V i x
    rw [hp, SpatialSimilarity.vec, SpatialSimilarity.vec, Matrix.mulVec_mulVec, hR, T.ortho',
      Matrix.one_mulVec]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact funext fun x => congrArg a.1.1 (hp x)
  · exact hv a.1.2
  · exact funext fun x => congrArg a.2.1 (hp x)
  · exact hv a.2.2


private theorem scalar_conformal_entry_pos {y : Amp} {a : Aux} (hy : ScalarOnly y) {x : Space3}
    (h : (spatialMetric units y a x).PosDef) : 0 < 1 + a.1.1 x := by
  have hdiag := h.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
  simpa [spatialMetric, (scalar_tensor_fields hy 0 0).1, kr] using hdiag

private theorem finite_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (ha : Energy.Stationary units y 0 a)
    (hsm : ∀ f ∈ auxFields (rotatedAux U a), ContDiff ℝ 1 f)
    (hdec : ∀ f ∈ auxFields (rotatedAux U a), Tendsto f (Bornology.cobounded Space3) (𝓝 0))
    (hgrad : ∀ f ∈ auxFields (rotatedAux U a), ∀ j, MemLp (partialD f j) 2 volume) :
    Energy.finite units y 0 (rotatedAux U a) := by
  let z := Energy.data y
  let b := rotatedAux U a
  let p := Energy.potentials a
  let p' := Energy.potentials b
  have he x := rotation_densities U hy ((Energy.position_smooth hs sc).differentiable (by decide))
    hφr hπr (fun f hf => (ha.regular f hf).1 2) (stationary_scalar_conformal_positive ha hy) x
  rcases ha.defined with ⟨hb, hn, _, hs₀⟩
  refine ⟨?_, ?_, shift_integrable_of_scalar hy hs (fun f hf => (hsm f hf).continuous) hdec hgrad, ?_⟩
  · change Integrable (Energy.bulk units z p') volume
    rw [funext fun x => (he x).1]
    exact U.symm.measurePreserving.integrable_comp_of_integrable hb
  · change Integrable (Energy.lapse units z p' b.2.1) volume
    rw [funext fun x => (he x).2.1]
    exact U.symm.measurePreserving.integrable_comp_of_integrable hn
  · change Integrable (Energy.source units y 0 b) volume
    rw [show Energy.source units y 0 b = Energy.source units y 0 a from
      funext fun x => (Energy.source_off units y 0 b x rfl).trans (Energy.source_off units y 0 a x rfl).symm]
    exact hs₀

private theorem action_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hp : ∀ x, 0 < 1 + a.1.1 x)
    (hfin : Energy.finite units y 0 a) (hfin' : Energy.finite units y 0 (rotatedAux U a)) :
    Energy.action units y 0 (rotatedAux U a) = Energy.action units y 0 a := by
  have he x := rotation_densities U hy ((Energy.position_smooth hs sc).differentiable (by decide))
    hφr hπr ha hp x
  have hbulk := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).1)
  have hlapse := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).2.1)
  have hshift := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).2.2)
  have hintegral (f : Function3) : (∫ x, f (U.symm x)) = ∫ x, f x :=
    U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding f
  rw [hintegral] at hbulk hlapse
  rw [hintegral (fun x => ∑ i, Energy.shift units (Energy.data y) (Energy.potentials a) i (a.2.2 i) x)] at hshift
  simp only [Energy.action, Energy.functional, Energy.source_off units y 0 _ _ rfl,
    integral_zero, add_zero]
  change _ + (∫ x, Energy.lapse units (Energy.data y) (Energy.potentials (rotatedAux U a))
    (rotatedAux U a).2.1 x) + _ =
    _ + (∫ x, Energy.lapse units (Energy.data y) (Energy.potentials a) a.2.1 x) + _
  rw [hbulk, hlapse]
  congr 1
  rw [← integral_finsetSum _ (fun i _ => hfin'.2.2.1 i),
    ← integral_finsetSum _ (fun i _ => hfin.2.2.1 i)]
  exact hshift

/-- The full unsourced stationary proposition, with all compact test lines
and two-parameter planes, is invariant under simultaneous rotation of the
auxiliaries when the two physical scalar data fields are rotation invariant. -/
theorem stationary_rotated_aux (U : Space3 ≃ₗᵢ[ℝ] Space3) {y : Amp} {a : Aux}
    (hy : ScalarOnly y) (hs : SmoothEnergy y)
    (hφr : ∀ x, position y sc (U.symm x) = position y sc x)
    (hπr : ∀ x, velocity y sc (U.symm x) = velocity y sc x)
    (ha : Energy.Stationary units y 0 a) :
    Energy.Stationary units y 0 (rotatedAux U a) := by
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
      spatialMetric units y (rotatedAux U a') x = spatialMetric units y a' (U.symm x) := by
    ext i j
    simp only [spatialMetric, Matrix.of_apply, (scalar_tensor_fields hy i j).1, Pi.zero_apply,
      mul_zero, add_zero, rotated_conformal_slot]
  have hm (x : Space3) : (spatialMetric units y b x).PosDef ∧ 0 < 1 + b.2.1 x := by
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
  change Energy.action units y 0 (b + t • v) = Energy.action units y 0 (a + t • V)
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

open QG.ScalarModel.BH (Schedule)
open QG.Canonical.BH.FractionSymbol

/-- At a native stage input, uniqueness against the rotated stationary
auxiliaries makes the selected conformal slot radial on physical spheres. -/
theorem stage_conformal_radial_of_stationary_unique {s : Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) (solve : Amp → Aux)
    (hs : let u := toEnergy units (S.radialData z)
      Energy.Stationary units u 0 (solve u))
    (hunique : let u := toEnergy units (S.radialData z)
      ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3), Energy.Stationary units u 0 (rotatedAux U (solve u)) →
        (rotatedAux U (solve u)).1.1 = (solve u).1.1) :
    let u := toEnergy units (S.radialData z)
    ∀ x x' : Space3, ‖x‖ = ‖x'‖ → (solve u).1.1 x = (solve u).1.1 x' := by
  intro u x x' h
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - x'))ᗮ.reflection
  have hUx : U x = x' := Submodule.reflection_sub h
  have hr := stationary_rotated_aux U.symm (scalarOnly_spherical_energy _)
    (stage_radialData_smoothEnergy S hz)
    (fun x => (radial_scalar_fields (spherical_is_radial _) U.symm.symm x).1)
    (fun x => (radial_scalar_fields (spherical_is_radial _) U.symm.symm x).2) hs
  have he := congrFun (hunique U.symm hr) x
  rw [rotated_conformal_slot, LinearIsometryEquiv.symm_symm, hUx] at he
  exact he.symm

/-- A small stationary chart supplies the required uniqueness whenever
the original input is inside its X₂ ball and every rotated auxiliary
belongs to its small auxiliary class. -/
theorem stage_conformal_radial_of_small_class {s : Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) {solve : Amp → Aux} {r : ℝ}
    (B : SmallBranch.StationaryClass units r solve)
    (hy : inBall r (toEnergy units (S.radialData z)))
    (hs : let u := toEnergy units (S.radialData z)
      Energy.Stationary units u 0 (solve u))
    (hsmall : let u := toEnergy units (S.radialData z)
      ∀ U, SmallBranch.smallAux B.auxRadius (rotatedAux U (solve u))) :
    let u := toEnergy units (S.radialData z)
    ∀ x x' : Space3, ‖x‖ = ‖x'‖ → (solve u).1.1 x = (solve u).1.1 x' :=
  stage_conformal_radial_of_stationary_unique S hz solve hs fun U hU =>
    congrArg (fun a : Aux => a.1.1)
      (B.unique _ hy (stage_radialData_smoothEnergy S hz) _ hU (hsmall U))

end QG.Scalar.Geometry

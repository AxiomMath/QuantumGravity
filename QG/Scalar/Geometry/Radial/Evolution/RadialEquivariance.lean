import QG.Scalar.Geometry.Radial.Mesh.RadialMomentum
import QG.Scalar.Geometry.Radial.Evolution.RadialUniqueness
import QG.Geometry.Constraints.LabelRotation

/-! Rotating a scalar conformal solution preserves its longitudinal momentum. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Matrix
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol

private def pureRotation (U : Space3 ≃ₗᵢ[ℝ] Space3) : SpatialSimilarity := ⟨U, 1, one_pos, 0⟩

private theorem rotation_point (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    (pureRotation U).point x = U.symm x := by
  simp [pureRotation, SpatialSimilarity.point, SpatialSimilarity.linear]

private theorem longitudinal_eq (Y : Vector3) (x : Space3) :
    radialLongitudinal Y x =
      let D : Mat3 := Matrix.of fun i j => partialD (Y i) j x
      D + Dᵀ - ((2 / 3 : ℝ) * D.trace) • (1 : Mat3) := by
  ext i j
  simp only [radialLongitudinal, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, kr]
  ring

private theorem longitudinal_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Vector3}
    (hY : ∀ i, Differentiable ℝ (Y i)) :
    radialLongitudinal ((pureRotation U).vector Y) =
      (pureRotation U).metric (radialLongitudinal Y) := by
  let T := pureRotation U
  funext x
  change radialLongitudinal (T.vector Y) x = T.mat (radialLongitudinal Y (T.point x))
  rw [longitudinal_eq, longitudinal_eq, T.vector_diff hY x]
  simp only [T.mat_sub, T.mat_add, T.mat_smul, T.mat_one, ← T.mat_transpose]
  have hL : T.length⁻¹ = 1 := by simp [T, pureRotation]
  rw [hL, one_smul, T.mat_trace]

private theorem longitudinal_sub {Y Z : Vector3}
    (hY : ∀ i, Differentiable ℝ (Y i)) (hZ : ∀ i, Differentiable ℝ (Z i)) :
    radialLongitudinal (Y - Z) = radialLongitudinal Y - radialLongitudinal Z := by
  funext x i j
  have hd (k l : Axis) :
      partialD (Y k - Z k) l x = partialD (Y k) l x - partialD (Z k) l x := by
    simp only [partialD, fderiv_sub (hY k x) (hZ k x), _root_.sub_apply]
  simp only [Pi.sub_apply, radialLongitudinal, Matrix.of_apply, Matrix.sub_apply, hd, Finset.sum_sub_distrib]
  ring

private theorem rotate_mat_smooth (U : Space3 ≃ₗᵢ[ℝ] Space3) {P : Metric3} (hP : MatSmooth 1 P) :
    MatSmooth 1 ((pureRotation U).metric P) := by
  intro i j
  simp only [SpatialSimilarity.metric, SpatialSimilarity.matrix_entries, rotation_point]
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    contDiff_const.mul ((hP a b).comp U.symm.toContinuousLinearEquiv.contDiff)

private theorem rotate_mat_mem (U : Space3 ≃ₗᵢ[ℝ] Space3) {P : Metric3}
    (hP : ∀ i j, MemLp (fun x => P x i j) 2 volume) (i j : Axis) :
    MemLp (fun x => (pureRotation U).metric P x i j) 2 volume := by
  simp only [SpatialSimilarity.metric, SpatialSimilarity.matrix_entries, rotation_point]
  exact memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ =>
    ((hP a b).comp_measurePreserving U.symm.measurePreserving).const_mul _

private theorem rotate_vec_smooth (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Vector3}
    (hY : ∀ i, ContDiff ℝ 2 (Y i)) (i : Axis) :
    ContDiff ℝ 2 ((pureRotation U).vector Y i) := by
  change ContDiff ℝ 2 (fun x => ∑ j, (pureRotation U).R i j * Y j ((pureRotation U).point x))
  simp only [rotation_point]
  exact ContDiff.sum fun j _ =>
    contDiff_const.mul ((hY j).comp U.symm.toContinuousLinearEquiv.contDiff)

private theorem rotate_vec_mem (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Vector3}
    (hY : ∀ i, MemLp (Y i) 6 volume) (i : Axis) :
    MemLp ((pureRotation U).vector Y i) 6 volume := by
  change MemLp (fun x => ∑ j, (pureRotation U).R i j * Y j ((pureRotation U).point x)) 6 volume
  simp only [rotation_point]
  exact memLp_finsetSum _ fun j _ =>
    ((hY j).comp_measurePreserving U.symm.measurePreserving).const_mul _

/-- Stationarity determines the rotation covariance of the longitudinal
momentum when the conformal factor and the two scalar data fields are radial. -/
theorem conformal_momentum_covariance {y : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : Energy.Stationary units y 0 a) (hs : SmoothEnergy y) (hy : ScalarOnly y)
    (hu : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hn : ∀ x : Space3, 0 ≤ ψ ‖x‖)
    (hφ : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x, position y sc (U x) = position y sc x)
    (hπ : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x, velocity y sc (U x) = velocity y sc x)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    spatialMomentum units y a (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat
      (spatialMomentum units y a x) := by
  let u : Function3 := fun x => ψ ‖x‖
  let P : Metric3 := spatialMomentum units y a
  let A : Metric3 := fun x => u x ^ 4 • P x
  let Y := a.1.2
  let T := pureRotation U
  let Z := T.vector Y - Y
  obtain ⟨hm, hp, _, he⟩ := conformal_stationary_geometry h hy hu hn
  obtain ⟨_, _, _, _, _, hA⟩ := Energy.radial_fields h hy hu hn he
  have hP : P = radialLongitudinal Y := scalar_momentum_longitudinal units hy a
  have hY (i : Axis) : Y i ∈ auxFields a := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  have hYs (i : Axis) := (h.regular _ (hY i)).1 2
  have hYd (i : Axis) := (hYs i).differentiable (by decide)
  have hYm (i : Axis) := h.dirichlet _ (hY i)
  have hYg (i j : Axis) := (h.regular _ (hY i)).2.2 j
  have hRs (i : Axis) : ContDiff ℝ 2 (T.vector Y i) := rotate_vec_smooth U hYs i
  have hRd (i : Axis) := (hRs i).differentiable (by decide)
  have hRm (i : Axis) : MemLp (T.vector Y i) 6 volume := rotate_vec_mem U hYm i
  have hRg (i j : Axis) : MemLp (partialD (T.vector Y i) j) 2 volume := by
    let D : Metric3 := fun z => Matrix.of fun k l => partialD (Y k) l z
    have heq : partialD (T.vector Y i) j = fun z => T.metric D z i j := by
      funext z
      have hz := congrArg (fun B : Mat3 => B i j) (T.vector_diff hYd z)
      simpa only [Matrix.of_apply, SpatialSimilarity.metric, D,
        show T.length⁻¹ = 1 by simp [T, pureRotation], one_smul] using hz
    rw [heq]
    exact rotate_mat_mem U hYg i j
  have hAZ : (fun z => u z ^ 4 • radialLongitudinal Z z) = T.metric A - A := by
    change (fun z => u z ^ 4 • radialLongitudinal (T.vector Y - Y) z) = _
    rw [longitudinal_sub hRd hYd, longitudinal_rotate U hYd, ← hP]
    funext z
    change u z ^ 4 • (T.mat (P (T.point z)) - P z) =
      T.mat (u (T.point z) ^ 4 • P (T.point z)) - u z ^ 4 • P z
    rw [smul_sub, T.mat_smul, show u (T.point z) = u z by
      simp [u, T, rotation_point, U.symm.norm_map]]
  have hVA (i j : Axis) : momentumVector ((Energy.data y).metric units (Energy.potentials a))
      ((Energy.data y).momentum units (Energy.potentials a)) i j = fun z => A z i j := by
    rw [Energy.metric_data, Energy.momentum_data, hm]
    funext z
    change ((Energy.conformalMetric u z) * P z) i j = _
    rw [Energy.conformalMetric, Matrix.smul_mul, Matrix.one_mul]
  have hAs (i j : Axis) : ContDiff ℝ 1 (fun z => A z i j) := hVA i j ▸ (hA i).1 j
  have hAm (i j : Axis) : MemLp (fun z => A z i j) 2 volume := hVA i j ▸ (hA i).2 j
  have hARs : MatSmooth 1 (T.metric A) := rotate_mat_smooth U hAs
  have hARm (i j : Axis) : MemLp (fun z => T.metric A z i j) 2 volume := rotate_mat_mem U hAm i j
  have hAdiv (i : Axis) (z : Space3) :
      divergence (fun j w => A w i j) z =
        velocity y sc z * partialD (position y sc) i z / 2 :=
    conformal_shift_equation h hs hy hu hn i z
  have hARdiv (i : Axis) (z : Space3) :
      divergence (fun j w => T.metric A w i j) z = divergence (fun j w => A w i j) z := by
    change (∑ j, entryD (T.metric A) j i j z) = _
    rw [T.div_metric hAs, show T.length⁻¹ = 1 by simp [T, pureRotation], one_mul, hAdiv]
    change T.vec (fun j => divergence (fun k w => A w j k) (T.point z)) i = _
    simp_rw [hAdiv]
    have hv : velocity y sc (T.point z) = velocity y sc z := by
      rw [show T.point z = U.symm z from rotation_point U z, hπ]
    have hf : position y sc ∘ T.point = position y sc := by
      funext w
      change position y sc (T.point w) = _
      rw [show T.point w = U.symm w from rotation_point U w, hφ]
    have hgrad := T.partial_pull ((Energy.position_smooth hs sc).differentiable (by decide) (T.point z)) i
    rw [hf, show T.length⁻¹ = 1 by simp [T, pureRotation], one_mul] at hgrad
    have hvec : (fun j => velocity y sc (T.point z) *
        partialD (position y sc) j (T.point z) / 2) =
        (velocity y sc z / 2) • (fun j => partialD (position y sc) j (T.point z)) := by
      funext j
      rw [hv]
      change velocity y sc z * _ / 2 = (velocity y sc z / 2) * _
      ring
    rw [hvec, T.vec_smul, Pi.smul_apply, smul_eq_mul, ← hgrad]
    ring
  have hZdiv (i : Axis) (z : Space3) :
      (∑ j, partialD (fun w => (u w ^ 4 • radialLongitudinal Z w) i j) j z) = 0 := by
    have heq : (fun j w => (u w ^ 4 • radialLongitudinal Z w) i j) =
        (fun j w => T.metric A w i j) - (fun j w => A w i j) := by
      funext j w
      exact congrArg (fun B : Mat3 => B i j) (congrFun hAZ w)
    change divergence (fun j w => (u w ^ 4 • radialLongitudinal Z w) i j) z = _
    rw [heq, Current.div_sub (fun j => hARs i j) (fun j => hAs i j), hARdiv, sub_self]
  have hZg (i j : Axis) : MemLp (partialD (Z i) j) 2 volume := by
    have heq : partialD (Z i) j = partialD (T.vector Y i) j - partialD (Y i) j := by
      funext z
      simp only [Z, Pi.sub_apply, partialD, fderiv_sub (hRd i z) (hYd i z),
        _root_.sub_apply]
    rw [heq]
    exact (hRg i j).sub (hYg i j)
  have hZA_s : MatSmooth 1 (fun z => u z ^ 4 • radialLongitudinal Z z) := by
    rw [hAZ]
    exact fun i j => (hARs i j).sub (hAs i j)
  have hZA_m (i j : Axis) : MemLp (fun z => (u z ^ 4 • radialLongitudinal Z z) i j) 2 volume := by
    have heq : (fun z => (u z ^ 4 • radialLongitudinal Z z) i j) =
        (fun z => T.metric A z i j) - (fun z => A z i j) :=
      funext fun z => congrArg (fun B : Mat3 => B i j) (congrFun hAZ z)
    rw [heq]
    exact (hARm i j).sub (hAm i j)
  have hzero := longitudinal_zero_of_divergence_zero hp
    (fun i => (hRs i).sub (hYs i)) (fun i => (hRm i).sub (hYm i)) hZg hZA_s hZA_m hZdiv (U x)
  change radialLongitudinal (T.vector Y - Y) (U x) = _ at hzero
  rw [longitudinal_sub hRd hYd, longitudinal_rotate U hYd, ← hP] at hzero
  have hz : P (U x) = T.mat (P (T.point (U x))) :=
    (sub_eq_zero.mp hzero).symm
  change P (U x) = T.mat (P x)
  simpa only [T, rotation_point, LinearIsometryEquiv.symm_apply_apply] using hz

end QG.Scalar.Geometry

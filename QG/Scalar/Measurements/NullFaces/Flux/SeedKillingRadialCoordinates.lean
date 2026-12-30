import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingSpatial
import QG.ScalarModel.NullFace

/-! Restriction of the spacetime Lie derivative to the equatorial spatial block. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped RealInnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem equator_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Four → E} {y : Space3} (hf : DifferentiableAt ℝ f (0,y)) (v : Space3) :
    fderiv ℝ (fun z : Space3 => f (0,z)) y v = fderiv ℝ f (0,y) (0,v) := by
  exact congrArg (fun A : Space3 →L[ℝ] E => A v)
    (hf.hasFDerivAt.comp y (ContinuousLinearMap.inr ℝ ℝ Space3).hasFDerivAt).fderiv

private theorem axis_inner_left (i : Axis) (v : Space3) : ⟪axis i,v⟫ = v i := by
  simp [axis, EuclideanSpace.inner_single_left]

private theorem axis_inner_right (i : Axis) (v : Space3) : ⟪v,axis i⟫ = v i := by
  rw [real_inner_comm, axis_inner_left]

private theorem axis_sum (v : Space3) : (∑ i, v i • axis i) = v := by
  simpa [axis] using (EuclideanSpace.basisFun Axis ℝ).sum_repr v

private theorem sum_real_eq_zero_of_axes (F : Space3 → Space3 → ℝ)
    (hA : ∀ i j : Axis, F (axis i) (axis j) = 0)
    (hLeft : ∀ (v : Space3) (w : Space3), F v w = ∑ i, v i * F (axis i) w)
    (hRight : ∀ (v : Space3) (w : Space3), F v w = ∑ j, w j * F v (axis j)) :
    ∀ v w, F v w = 0 := by
  intro v w
  have hZero (i : Axis) : F (axis i) w = 0 := by
    rw [hRight]
    simp [hA]
  rw [hLeft]
  simp [hZero]

private theorem spatialKilling_of_axes {s l : ℝ} (A : Space3 →L[ℝ] Space3)
    (h : ∀ i j : Axis,
      s * kr i j + l * ((A (axis i)) j + (A (axis j)) i) = 0) :
    ∀ v w : Space3, s * ⟪v,w⟫ + l * (⟪A v,w⟫ + ⟪v,A w⟫) = 0 := by
  let F (v w : Space3) := s * ⟪v,w⟫ + l * (⟪A v,w⟫ + ⟪v,A w⟫)
  apply sum_real_eq_zero_of_axes F
  · intro i j
    have hKr : ⟪axis i,axis j⟫ = kr i j := by
      rw [axis_inner_left]
      simp [axis, PiLp.single_apply, kr]
    change s * ⟪axis i,axis j⟫ + l * (⟪A (axis i),axis j⟫ + ⟪axis i,A (axis j)⟫) = 0
    rw [hKr, axis_inner_right, axis_inner_left]
    exact h i j
  · intro v w
    conv_lhs => rw [← axis_sum v]
    simp only [F, map_sum, map_smul, sum_inner, real_inner_smul_left, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro v w
    conv_lhs => rw [← axis_sum w]
    simp only [F, map_sum, map_smul, inner_sum, real_inner_smul_right, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- With zero equatorial shift and zero normal derivative of the spatial
metric, the equatorial spatial components of a spacetime Killing field
satisfy the radial conformal spatial equation. -/
theorem seedSpatialKilling_of_lie {a : ℝ} (ha : 0 < a) {L : ℝ → ℝ}
    {g : Metric4} {X : Four → Four}
    (hL : ∀ r, a < r → DifferentiableAt ℝ L r)
    (hX : ∀ y, a < ‖y‖ → DifferentiableAt ℝ X (0,y))
    (hDiff : ∀ y, a < ‖y‖ → ∀ i j : Axis,
      DifferentiableAt ℝ (fun p => g p i.succ j.succ) (0,y))
    (hSpatial : ∀ y, a < ‖y‖ → ∀ i j : Axis, g (0,y) i.succ j.succ = L ‖y‖ * kr i j)
    (hShift : ∀ (y : Space3) (i : Axis), g (0,y) 0 i.succ = 0 ∧ g (0,y) i.succ 0 = 0)
    (hTime : ∀ y, a < ‖y‖ → ∀ i j : Axis, d4 (fun p => g p i.succ j.succ) 0 (0,y) = 0)
    (hLie : ∀ y, a < ‖y‖ → lie g X (0,y) = 0) :
    SeedSpatialKilling a L (fun y => (X (0,y)).2) := by
  intro y hy
  let Y (v : Space3) := (X (0,v)).2
  let A := fderiv ℝ Y y
  have hny := ha.trans hy
  have hNorm : HasFDerivAt (fun z : Space3 => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hny.ne')
    have hMap : (1 / (2 * ‖y‖)) • (2 : ℕ) • innerSL ℝ y = ‖y‖⁻¹ • innerSL ℝ y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
      congr 1
      field_simp [hny.ne']
    simpa only [Real.sqrt_sq (norm_nonneg _), hMap] using h
  have hLnorm := (hL _ hy).hasDerivAt.comp_hasFDerivAt y hNorm
  have hRowD (i j : Axis) (v : Space3) :
      fderiv ℝ (fun p => g p i.succ j.succ) (0,y) (0,v) =
        (deriv L ‖y‖ * (⟪v,y⟫ / ‖y‖)) * kr i j := by
    have he : (fun z : Space3 => g (0,z) i.succ j.succ) =ᶠ[𝓝 y]
        (fun z => L ‖z‖ * kr i j) := by
      have hOpen : IsOpen {z : Space3 | a < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hOpen.mem_nhds hy] with z hz
      exact hSpatial z hz i j
    rw [← equator_fderiv (hDiff y hy i j) v, he.fderiv_eq]
    have hd := (hLnorm.mul_const (kr i j)).fderiv
    change fderiv ℝ (fun z : Space3 => L ‖z‖ * kr i j) y = _ at hd
    rw [hd]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_comm y v, div_eq_inv_mul]
    ring
  have hDerX (k i : Axis) :
      d4 (fun p => at4 (X p) k.succ) i.succ (0,y) = (A (axis i)) k := by
    let e : Space3 →L[ℝ] ℝ := EuclideanSpace.proj k
    have hY : DifferentiableAt ℝ Y y :=
      ((hX y hy).comp y (ContinuousLinearMap.inr ℝ ℝ Space3).differentiableAt).snd
    have hCoord : DifferentiableAt ℝ (fun p => at4 (X p) k.succ) (0,y) :=
      e.differentiableAt.comp (0,y) (hX y hy).snd
    change fderiv ℝ (fun p => at4 (X p) k.succ) (0,y) (0,axis i) = _
    rw [← equator_fderiv hCoord]
    change fderiv ℝ (e ∘ Y) y (axis i) = _
    rw [fderiv_comp y e.differentiableAt hY, ContinuousLinearMap.comp_apply, e.fderiv]
    rfl
  apply spatialKilling_of_axes A
  intro i j
  have hAdv :
      (∑ k : Axis, Y y k * d4 (fun p => g p i.succ j.succ) k.succ (0,y)) =
        (deriv L ‖y‖ * (⟪Y y,y⟫ / ‖y‖)) * kr i j := by
    have h := hRowD i j (Y y)
    rw [← equator_fderiv (hDiff y hy i j)] at h
    conv_rhs => rw [← h, ← axis_sum (Y y), map_sum]
    simp only [map_smul, smul_eq_mul, d4, unit4, Fin.cases_succ, ← equator_fderiv (hDiff y hy i j)]
  have h := congrArg (fun T : Tensor => T i.succ j.succ) (hLie y hy)
  simp only [lie, Matrix.of_apply, Matrix.zero_apply] at h
  rw [Fin.sum_univ_succ] at h
  simp_rw [hDerX] at h
  simp only [at4, Fin.cases_succ, hTime y hy i j, (hShift y j).1, (hShift y i).2,
    zero_mul, mul_zero, add_zero, zero_add, hSpatial y hy] at h
  simp only [Finset.sum_add_distrib] at h
  change (∑ k : Axis, Y y k * _) + _ + _ = 0 at h
  rw [hAdv] at h
  have hLeft : (∑ k : Axis, (L ‖y‖ * kr k j) * (A (axis i)) k) = L ‖y‖ * (A (axis i)) j := by
    simp [kr, ite_mul, mul_ite]
  have hRight : (∑ k : Axis, (L ‖y‖ * kr i k) * (A (axis j)) k) = L ‖y‖ * (A (axis j)) i := by
    simp [kr, ite_mul, mul_ite]
  rw [hLeft, hRight] at h
  linarith only [h]

end QG.Scalar.Measurements.Stations

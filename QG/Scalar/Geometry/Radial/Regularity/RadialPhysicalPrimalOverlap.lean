import QG.Scalar.Geometry.Radial.Evolution.RadialSolveOverlap

/-! Uniqueness of the primal fields using the physical radiality
of the scalar data, for arbitrary Fourier representatives. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Canonical.BH.FractionSymbol

open private tensor_radial_form tensor_div_axis from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private theorem radial_divergenceFree_traceFree_eq_zero {D : Metric3}
    (hRot : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      D (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (D x))
    (hTr : ∀ x, (D x).trace = 0) (hD : MatSmooth 1 D)
    (hDiv : ∀ x, (∑ i, partialD (fun y => D y 0 i) i x) = 0) :
    ∀ x, D x = 0 := by
  let d (s : ℝ) := D (radialPoint s) 1 1
  let F (s : ℝ) := s ^ 3 * d s
  have hd : ContDiff ℝ 1 d := (hD 1 1).comp (contDiff_id.smul contDiff_const)
  have hF : ContDiff ℝ 1 F := (contDiff_id.pow 3).mul hd
  have hZero (r : ℝ) (hr : 0 < r) : HasDerivAt F 0 r := by
    have h := tensor_div_axis hRot hTr hD hr
    change (∑ i, partialD (fun y => D y 0 i) i (radialPoint r)) = -2 * deriv d r - 6 * d r / r at h
    rw [hDiv] at h
    have hRate : deriv d r = -3 * d r / r := by linear_combination h / 2
    have hF' := ((hasDerivAt_id r).pow 3).mul (hd.differentiable one_ne_zero r).hasDerivAt
    apply hF'.congr_deriv
    simp only [Pi.pow_apply, id_eq, hRate]
    field_simp [hr.ne']
    ring
  have hAxis (r : ℝ) (hr : 0 < r) : d r = 0 := by
    obtain ⟨s, hs, hSlope⟩ := exists_deriv_eq_slope F hr hF.continuous.continuousOn
      (hF.differentiable one_ne_zero).differentiableOn
    have hF₀ : F 0 = 0 := by simp [F]
    rw [(hZero s hs.1).deriv, hF₀, sub_zero, sub_zero] at hSlope
    have h := (div_eq_zero_iff.mp hSlope.symm).resolve_right hr.ne'
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hr.ne')
  have hOff (x : Space3) (hx : x ≠ 0) : D x = 0 := by
    rw [tensor_radial_form hRot hTr hx, show D (radialPoint ‖x‖) 1 1 = d ‖x‖ from rfl,
      hAxis _ (norm_pos_iff.mpr hx), zero_smul]
  intro x
  ext i j
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : Space3)) (hD i j).continuous
    continuous_zero (fun y hy => congrArg (fun M : Mat3 => M i j) (hOff y hy))) x

/-- On the same scalar-only free datum with radial physical configuration
and density, any two conformal stationary solves have equal physical
primal fields. The lapse and shift can differ in the hypotheses. -/
theorem radial_stationary_physical_primal_eq {y : Amp} {a b : Aux} {ψ χ : ℝ → ℝ}
    (hy : SmoothEnergy y) (hS : ScalarOnly y)
    (ha : Energy.Stationary units y 0 a) (hb : Energy.Stationary units y 0 b)
    (hψ : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hχ : ∀ x : Space3, b.1.1 x = χ ‖x‖ ^ 4 - 1)
    (hψ₀ : ∀ x : Space3, 0 ≤ ψ ‖x‖) (hχ₀ : ∀ x : Space3, 0 ≤ χ ‖x‖)
    (hφ : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x, position y sc (U x) = position y sc x)
    (hπ : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x, velocity y sc (U x) = velocity y sc x) :
    a.1.1 = b.1.1 ∧ spatialMomentum units y a = spatialMomentum units y b := by
  let u (x : Space3) := ψ ‖x‖
  let v (x : Space3) := χ ‖x‖
  let A (x : Space3) := u x ^ 4 • spatialMomentum units y a x
  let B (x : Space3) := v x ^ 4 • spatialMomentum units y b x
  obtain ⟨_, hu, huSmooth, huEnd⟩ := conformal_stationary_geometry ha hS hψ hψ₀
  obtain ⟨_, hv, hvSmooth, hvEnd⟩ := conformal_stationary_geometry hb hS hχ hχ₀
  have hOne (c : Aux) (p : Function3) (hp : ContDiff ℝ 1 p)
      (hc : Energy.Stationary units y 0 c) :
      MatSmooth 1 (fun x => p x ^ 4 • spatialMomentum units y c x) := by
    have hGrad (i j : Axis) := partialD_smooth (m := 1)
      ((hc.regular _ (auxiliarySlot_mem c (false, some i))).1 2) j
    intro i j
    rw [scalar_momentum_longitudinal units hS]
    change ContDiff ℝ 1 (fun x => p x ^ 4 *
      (partialD (c.1.2 i) j x + partialD (c.1.2 j) i x -
        2 / 3 * kr i j * ∑ k, partialD (c.1.2 k) k x))
    have hDivergence : ContDiff ℝ 1 (fun x => ∑ k : Axis, partialD (c.1.2 k) k x) :=
      ContDiff.sum fun k _ => hGrad k k
    exact (hp.pow 4).mul (((hGrad i j).add (hGrad j i)).sub
      (contDiff_const.mul hDivergence))
  have hA : MatSmooth 1 A := hOne a u (huSmooth 1) ha
  have hB : MatSmooth 1 B := hOne b v (hvSmooth 1) hb
  have hRot (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      (A - B) (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat ((A - B) x) := by
    simp only [Pi.sub_apply, A, B, u, v, U.norm_map, SpatialSimilarity.mat_sub,
      SpatialSimilarity.mat_smul, conformal_momentum_covariance ha hy hS hψ hψ₀ hφ hπ U x,
      conformal_momentum_covariance hb hy hS hχ hχ₀ hφ hπ U x]
  have hTr (x : Space3) : ((A - B) x).trace = 0 := by
    simp [A, B, Matrix.trace_sub, Matrix.trace_smul, scalar_momentum_trace units hS]
  have hDiv (x : Space3) : (∑ i, partialD (fun y => (A - B) y 0 i) i x) = 0 := by
    have hDiff (i : Axis) :
        partialD (fun y => (A - B) y 0 i) i x =
          partialD (fun y => A y 0 i) i x - partialD (fun y => B y 0 i) i x := by
      let f (y : Space3) := A y 0 i
      let g (y : Space3) := B y 0 i
      change (fderiv ℝ (f - g) x) (axis i) = (fderiv ℝ f x) (axis i) - (fderiv ℝ g x) (axis i)
      rw [fderiv_sub ((hA 0 i).differentiable one_ne_zero x)
        ((hB 0 i).differentiable one_ne_zero x), _root_.sub_apply]
    simp only [hDiff, Finset.sum_sub_distrib, A, B, u, v,
      conformal_shift_equation ha hy hS hψ hψ₀ 0 x,
      conformal_shift_equation hb hy hS hχ hχ₀ 0 x, sub_self]
  have hAB (x : Space3) : A x = B x := sub_eq_zero.mp
    (radial_divergenceFree_traceFree_eq_zero hRot hTr (fun i j => (hA i j).sub (hB i j)) hDiv x)
  let F (x : Space3) := Real.pi * ∑ i, partialD (position y sc) i x ^ 2
  let G (x : Space3) := Real.pi * velocity y sc x ^ 2 + 32 * Real.pi ^ 2 * dot3 (A x) (A x)
  have hG (x : Space3) : 0 ≤ G x := by
    have h : 0 ≤ dot3 (A x) (A x) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    dsimp [G]
    positivity
  have hU (x : Space3) : -grad2 u x = F x * u x + G x * u x ^ (-7 : ℤ) :=
    conformal_lapse_equation ha hy hS hψ hψ₀ x
  have hV (x : Space3) : -grad2 v x = F x * v x + G x * v x ^ (-7 : ℤ) := by
    change _ = F x * v x + (Real.pi * velocity y sc x ^ 2 +
      32 * Real.pi ^ 2 * dot3 (A x) (A x)) * v x ^ (-7 : ℤ)
    rw [hAB]
    exact conformal_lapse_equation hb hy hS hχ hχ₀ x
  have huv := conformal_factor_unique (huSmooth 2) (hvSmooth 2) hu hv huEnd hvEnd hG hU hV
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · exact (hψ x).trans ((congrArg (fun z : ℝ => z ^ 4 - 1) (congrFun huv x)).trans (hχ x).symm)
  · have h := hAB x
    change u x ^ 4 • spatialMomentum units y a x = v x ^ 4 • spatialMomentum units y b x at h
    have he : u x = v x := congrFun huv x
    rw [← he] at h
    exact smul_right_injective _ (pow_ne_zero _ (hu x).ne') h

end QG.Scalar.Geometry

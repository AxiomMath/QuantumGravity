import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumPair
import QG.Scalar.Geometry.Radial.Evolution.RadialSolve
import QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Exact ordinary differential equations on the positive isotropic radius. -/

noncomputable section
open Filter Set Matrix MeasureTheory
open scoped Topology InnerProductSpace ContDiff Matrix

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open private pair_axis from QG.Scalar.Geometry.Radial.Evolution.RadialAngular
open private radial_weighted_momentum_data from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumPair

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem norm_radialPoint_of_pos {r : ℝ} (hr : 0 < r) : ‖radialPoint r‖ = r := by
  simp [radialPoint, norm_smul, axis, abs_of_pos hr]

private theorem radial_profile_contDiffOn {ψ : ℝ → ℝ} {n : ℕ∞ω}
    (h : ContDiff ℝ n (fun x : Space3 => ψ ‖x‖)) :
    ContDiffOn ℝ n ψ (Ioi 0) :=
  ((h.comp (contDiff_id.smul contDiff_const)).contDiffOn :
    ContDiffOn ℝ n (fun r => ψ ‖radialPoint r‖) (Ioi 0)).congr
    fun r hr => by
      change ψ r = ψ ‖radialPoint r‖
      rw [norm_radialPoint_of_pos hr]

private theorem partialD_axis_eq_deriv {f : Space3 → ℝ} {r : ℝ}
    (hf : DifferentiableAt ℝ f (radialPoint r)) :
    partialD f 0 (radialPoint r) = deriv (fun r => f (radialPoint r)) r := by
  have hd := (hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const (axis 0))).deriv
  simpa only [radialPoint, id_eq, one_smul, partialD, Function.comp_def] using hd.symm

private theorem radial_partialD {ψ : ℝ → ℝ} {x : Space3} (hx : x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ‖x‖) (i : Axis) :
    partialD (fun y : Space3 => ψ ‖y‖) i x = deriv ψ ‖x‖ * (x i / ‖x‖) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hr := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  have hd := hψ.hasDerivAt.comp_hasFDerivAt x hr
  change fderiv ℝ (ψ ∘ norm) x (axis i) = _
  rw [hd.fderiv]
  simp [axis, EuclideanSpace.inner_single_right]
  ring_nf
  simp

private theorem partialD_zero_coord_mul {g : Space3 → ℝ} {x : Space3} {i : Axis}
    (hx : x i = 0) (hg : DifferentiableAt ℝ g x) :
    partialD (fun y => y i * g y) i x = g x := by
  let f : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := (f.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (⇑f * g) x (axis i) = _
  rw [hd]
  simp [f, axis, hx]

private theorem radial_laplacian_axis {ψ : ℝ → ℝ} (h : ContDiff ℝ 2 (fun x : Space3 => ψ ‖x‖))
    {r : ℝ} (hr : 0 < r) :
    grad2 (fun x : Space3 => ψ ‖x‖) (radialPoint r) =
      deriv (deriv ψ) r + 2 * deriv ψ r / r := by
  let u (x : Space3) := ψ ‖x‖
  let x := radialPoint r
  have hxnorm : ‖x‖ = r := norm_radialPoint_of_pos hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hxnorm.symm ▸ hr.ne')
  have hψ := radial_profile_contDiffOn h
  have hD (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ ψ t :=
    (hψ.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by decide)
  have hDr : ContDiffOn ℝ 1 (deriv ψ) (Ioi 0) := by
    have hD := hψ.fderiv_of_isOpen isOpen_Ioi (by decide : (1 : ℕ∞ω) + 1 ≤ 2)
    simpa only [fderiv_apply_one_eq_deriv] using hD.clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have h₀ : partialD (partialD u 0) 0 x = deriv (deriv ψ) r := by
    have hU₁ : ContDiff ℝ 1 (partialD u 0) := partialD_smooth h 0
    rw [partialD_axis_eq_deriv (hU₁.differentiable one_ne_zero x)]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [partialD_axis_eq_deriv (h.differentiable (by decide) (radialPoint t))]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrArg ψ (norm_radialPoint_of_pos hs)
  have hAng (i : Axis) (hi : i ≠ 0) : partialD (partialD u i) i x = deriv ψ r / r := by
    have hxi : x i = 0 := by
      simp [x, radialPoint, axis, PiLp.smul_apply, Ne.symm hi]
    have he : partialD u i =ᶠ[𝓝 x] fun y : Space3 => y i * (deriv ψ ‖y‖ / ‖y‖) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set Space3)ᶜ from hx)] with y hy
      rw [radial_partialD hy (hD _ (norm_pos_iff.mpr hy))]
      ring
    have hNorm : DifferentiableAt ℝ (norm : Space3 → ℝ) x :=
      (contDiffAt_id.norm ℝ hx).differentiableAt (n := 1) one_ne_zero
    have hPr : DifferentiableAt ℝ (deriv ψ) ‖x‖ :=
      (hDr.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hx))).differentiableAt one_ne_zero
    have hComp : DifferentiableAt ℝ (fun y : Space3 => deriv ψ ‖y‖) x := hPr.comp x hNorm
    have hReg : DifferentiableAt ℝ (fun y : Space3 => deriv ψ ‖y‖ / ‖y‖) x := by
      simp only [div_eq_mul_inv]
      exact hComp.mul (hNorm.inv (norm_ne_zero_iff.mpr hx))
    change fderiv ℝ (partialD u i) x (axis i) = _
    rw [he.fderiv_eq]
    change partialD (fun y : Space3 => y i * (deriv ψ ‖y‖ / ‖y‖)) i x = _
    rw [partialD_zero_coord_mul hxi hReg, hxnorm]
  change (∑ i, partialD (partialD u i) i x) = _
  rw [Fin.sum_univ_three, h₀, hAng 1 (by decide), hAng 2 (by decide)]
  ring

private def axisFlip (l : Axis) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Axis =>
    if i = l then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem axisFlip_apply (l i : Axis) (u : Space3) :
    axisFlip l u i = if i = l then -u i else u i := by
  by_cases h : i = l <;> simp [axisFlip, h]

private theorem axisFlip_radialPoint {l : Axis} (hl : l ≠ 0) (r : ℝ) :
    axisFlip l (radialPoint r) = radialPoint r := by
  ext i
  rw [axisFlip_apply]
  split
  · rename_i hi
    subst i
    simp [radialPoint, axis, PiLp.smul_apply, Ne.symm hl]
  · rfl

private theorem axisFlip_R (l : Axis) :
    (SpatialSimilarity.mk (axisFlip l) 1 one_pos 0).R =
      diagonal (fun i => (if i = l then -1 else 1 : ℝ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [SpatialSimilarity.R, axisFlip_apply, axis]
  · simp [SpatialSimilarity.R, axisFlip_apply, axis, h]

private theorem tensor_offdiag_axis {A : Metric3}
    (hRot : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      A (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (A x))
    (r : ℝ) {i j : Axis} (hij : i ≠ j) : A (radialPoint r) i j = 0 := by
  let l := if i = 0 then j else i
  have hl : l ≠ 0 := by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := hi ▸ Ne.symm hij
      simpa only [l, ite_eq_left hi] using hj
    · simpa only [l, ite_eq_right hi] using hi
  have he := congrArg (fun M : Mat3 => M i j) (hRot (axisFlip l) (radialPoint r))
  rw [axisFlip_radialPoint hl, SpatialSimilarity.mat, axisFlip_R, diagonal_transpose,
    mul_diagonal, diagonal_mul] at he
  change A (radialPoint r) i j = (if i = l then -1 else 1) *
    A (radialPoint r) i j * (if j = l then -1 else 1) at he
  by_cases h : i = 0
  · have hil : i ≠ l := by simpa only [l, ite_eq_left h] using hij
    have hjl : j = l := by simp only [l, ite_eq_left h]
    simp only [ite_eq_right hil, ite_eq_left hjl, one_mul] at he
    linarith
  · simp [l, h, Ne.symm hij] at he
    linarith

private def radialShape (x : Space3) : Mat3 :=
  1 - (3 : ℝ) • vecMulVec (fun i => x i) (fun i => x i)

private theorem radialShape_apply (u : Space3) (i j : Axis) :
    radialShape u i j = kr i j - 3 * u i * u j := by
  simp [radialShape, kr, Matrix.one_apply, vecMulVec_apply, mul_assoc]

private theorem radialShape_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3) (u : Space3) :
    (SpatialSimilarity.mk U 1 one_pos 0).mat (radialShape u) = radialShape (U u) := by
  let T : SpatialSimilarity := ⟨U, 1, one_pos, 0⟩
  have hVec (w : Space3) : T.R *ᵥ (fun i => w i) = fun i => U w i :=
    funext fun i => (T.rotation_vec w i).symm
  change T.mat (radialShape u) = _
  rw [radialShape, radialShape, T.mat_sub, T.mat_one, T.mat_smul]
  rw [SpatialSimilarity.mat, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hVec]

private theorem tensor_axis_form {A : Metric3}
    (hRot : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      A (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (A x))
    (hTr : ∀ x, (A x).trace = 0) {r : ℝ} (hr : 0 < r) :
    A (radialPoint r) = A (radialPoint r) 1 1 • radialShape (axis 0) := by
  have ht := radial_tensor_angular A hRot hr (norm_radialPoint_of_pos hr)
    (show ‖axis 2‖ = 1 by simp [axis])
    (show ⟪radialPoint r, axis 2⟫_ℝ = 0 by
      simp [radialPoint, axis, EuclideanSpace.inner_single_right])
  rw [pair_axis] at ht
  have h0 := hTr (radialPoint r)
  rw [Matrix.trace, Fin.sum_univ_three] at h0
  simp only [Matrix.diag_apply] at h0
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp [radialShape_apply, kr, axis, ht]
    linarith
  · rw [tensor_offdiag_axis hRot r h, Matrix.smul_apply, radialShape_apply]
    simp only [kr, ite_eq_right h]
    have hAxis : axis (0 : Axis) i * axis (0 : Axis) j = 0 := by
      by_cases hi : i = 0
      · have hj : j ≠ 0 := hi ▸ Ne.symm h
        simp [axis, Ne.symm hj]
      · simp [axis, Ne.symm hi]
    rw [mul_assoc, hAxis]
    simp

private theorem tensor_radial_form {A : Metric3}
    (hRot : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      A (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (A x))
    (hTr : ∀ x, (A x).trace = 0) {x : Space3} (hx : x ≠ 0) :
    A x = A (radialPoint ‖x‖) 1 1 • radialShape (‖x‖⁻¹ • x) := by
  let u := ‖x‖⁻¹ • x
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  let U := (ℝ ∙ (axis 0 - u))ᗮ.reflection
  have hU : U (axis 0) = u := Submodule.reflection_sub (by simp [axis, hu])
  have hUx : U (radialPoint ‖x‖) = x := by
    rw [radialPoint, map_smul, hU, show u = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  calc
    A x = A (U (radialPoint ‖x‖)) := congrArg A hUx.symm
    _ = A (radialPoint ‖x‖) 1 1 • radialShape u := by
      rw [hRot]
      nth_rw 1 [tensor_axis_form hRot hTr hr]
      rw [SpatialSimilarity.mat_smul, radialShape_rotate, hU]

private theorem tensor_square_axis {A : Metric3}
    (hRot : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      A (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (A x))
    (hTr : ∀ x, (A x).trace = 0) {r : ℝ} (hr : 0 < r) :
    dot3 (A (radialPoint r)) (A (radialPoint r)) = 6 * A (radialPoint r) 1 1 ^ 2 := by
  let a := A (radialPoint r) 1 1
  have he : A (radialPoint r) = a • radialShape (axis 0) := tensor_axis_form hRot hTr hr
  change dot3 (A (radialPoint r)) (A (radialPoint r)) = 6 * a ^ 2
  rw [he]
  norm_num [dot3, Fin.sum_univ_three, Matrix.smul_apply, radialShape_apply, kr, axis]
  ring

private theorem tensor_div_axis {A : Metric3}
    (hRot : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      A (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (A x))
    (hTr : ∀ x, (A x).trace = 0) (hA : MatSmooth 1 A) {r : ℝ} (hr : 0 < r) :
    let a (s : ℝ) := A (radialPoint s) 1 1
    (∑ i, partialD (fun x => A x 0 i) i (radialPoint r)) =
      -2 * deriv a r - 6 * a r / r := by
  intro a
  let x := radialPoint r
  have hxnorm : ‖x‖ = r := norm_radialPoint_of_pos hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hxnorm.symm ▸ hr.ne')
  have hx0 : x 0 = r := by simp [x, radialPoint, axis, PiLp.smul_apply]
  have ha : Differentiable ℝ a :=
    ((hA 1 1).comp (contDiff_id.smul contDiff_const)).differentiable one_ne_zero
  have hd₀ : partialD (fun y => A y 0 0) 0 x = -2 * deriv a r := by
    rw [partialD_axis_eq_deriv ((hA 0 0).differentiable one_ne_zero x)]
    have he : (fun r => A (radialPoint r) 0 0) =ᶠ[𝓝 r] fun r => (-2 : ℝ) * a r := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have hf := congrArg (fun M : Mat3 => M 0 0) (tensor_axis_form hRot hTr ht)
      norm_num [a, Matrix.smul_apply, radialShape_apply, kr, axis] at hf ⊢
      linarith
    rw [he.deriv_eq, ((ha r).hasDerivAt.const_mul (-2)).deriv]
  have hdAng (i : Axis) (hi : i ≠ 0) :
      partialD (fun y => A y 0 i) i x = -3 * a r / r := by
    let g (y : Space3) := -3 * a ‖y‖ * y 0 * (‖y‖ ^ 2)⁻¹
    have hxi : x i = 0 := by simp [x, radialPoint, axis, PiLp.smul_apply, Ne.symm hi]
    have he : (fun y => A y 0 i) =ᶠ[𝓝 x] fun y => y i * g y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set Space3)ᶜ from hx)] with y hy
      rw [tensor_radial_form hRot hTr hy, Matrix.smul_apply, radialShape_apply]
      simp [g, a, kr, Ne.symm hi, PiLp.smul_apply, pow_two]
      ring
    have hNorm : DifferentiableAt ℝ (norm : Space3 → ℝ) x :=
      (contDiffAt_id.norm ℝ hx).differentiableAt (n := 1) one_ne_zero
    have hg : DifferentiableAt ℝ g x :=
      (((ha ‖x‖).comp x hNorm).const_mul (-3)).mul (EuclideanSpace.proj 0).differentiableAt |>.mul
        ((hNorm.pow 2).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
    change fderiv ℝ (fun y => A y 0 i) x (axis i) = _
    rw [he.fderiv_eq]
    change partialD (fun y => y i * g y) i x = _
    rw [partialD_zero_coord_mul hxi hg]
    dsimp only [g]
    rw [hxnorm, hx0]
    field_simp [hr.ne']
  change (∑ i, partialD (fun y => A y 0 i) i x) = _
  rw [Fin.sum_univ_three, hd₀, hdAng 1 (by decide), hdAng 2 (by decide)]
  ring

/-- The actual angular entry of the conformally rescaled momentum on
the chosen radial axis. -/
def radialAngularMomentum (q : Amp) (a : Aux) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ψ r ^ 4 * spatialMomentum units (toEnergy units q) a (radialPoint r) 1 1

/-- The positive-radius equations of the original scalar stationary solve.
The curved angular measurement uses the same momentum as both constraints. -/
theorem regularSolve_positive_radius_ode {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : regularSolve q a ψ) (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q)
    {r : ℝ} (hr : 0 < r) :
    let b := radialAngularMomentum q a ψ
    let G (i : Axis) := partialD (position (toEnergy units q) sc) i (radialPoint r)
    let π₀ := velocity (toEnergy units q) sc (radialPoint r)
    HasDerivAt ψ (deriv ψ r) r ∧
    HasDerivAt (deriv ψ)
      (-2 * deriv ψ r / r - Real.pi * (∑ i, G i ^ 2) * ψ r -
        (Real.pi * π₀ ^ 2 + 192 * Real.pi ^ 2 * b r ^ 2) / ψ r ^ 7) r ∧
    HasDerivAt b (-3 * b r / r - π₀ * G 0 / 4) r ∧
    angularCurvature q a r = units.gamma * b r / ψ r ^ 2 := by
  intro b G π₀
  let u (x : Space3) := ψ ‖x‖
  let x := radialPoint r
  let P := spatialMomentum units (toEnergy units q) a
  let A (x : Space3) := u x ^ 4 • P x
  have hn : ‖x‖ = r := norm_radialPoint_of_pos hr
  have hψ : 0 < ψ r := by simpa only [hn] using (h.2.2.1 x).1
  have hStat := h.2.1
  have hConf (x : Space3) : a.1.1 x = u x ^ 4 - 1 := (h.2.2.1 x).2.1
  have hPos (x : Space3) : 0 ≤ u x := (h.2.2.1 x).1.le
  have hTr : ∀ x, (A x).trace = 0 := fun y => (h.2.2.1 y).2.2.1
  have hRot (U : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
      A (U y) = (SpatialSimilarity.mk U 1 one_pos 0).mat (A y) := by
    have hP := conformal_momentum_covariance hStat h.1 hS hConf hPos
      (fun U y => (radial_scalar_fields hq U y).1) (fun U y => (radial_scalar_fields hq U y).2) U y
    have hu : u (U y) = u y := by simp [u, U.norm_map]
    simp only [A, hu, SpatialSimilarity.mat_smul]
    exact congrArg (u y ^ 4 • ·) hP
  have hPA : P = radialLongitudinal a.1.2 := scalar_momentum_longitudinal units hS a
  have hA : MatSmooth 1 A := by
    simp only [A, hPA]
    exact (radial_weighted_momentum_data h hS).1
  have hb : (fun s => A (radialPoint s) 1 1) =ᶠ[𝓝 r] b := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp only [A, P, u, radialAngularMomentum, b, norm_radialPoint_of_pos ht, Matrix.smul_apply,
      smul_eq_mul]
  have hb₀ : A x 1 1 = b r := hb.eq_of_nhds
  have hbD : DifferentiableAt ℝ b r := ((hA 1 1).comp (contDiff_id.smul contDiff_const)).differentiable
    one_ne_zero r |>.congr_of_eventuallyEq hb.symm
  have hB := tensor_div_axis hRot hTr hA hr
  dsimp only at hB
  rw [hb.deriv_eq, hb₀] at hB
  have hMom := (h.2.2.1 x).2.2.2.1 0
  change (∑ i, partialD (fun y => A y 0 i) i x) = π₀ * G 0 / 2 at hMom
  rw [hB] at hMom
  have hb' : deriv b r = -3 * b r / r - π₀ * G 0 / 4 := by
    linear_combination -hMom / 2
  have hHam := (h.2.2.1 x).2.2.2.2
  change -grad2 u x = Real.pi * (∑ i, G i ^ 2) * ψ ‖x‖ +
    (Real.pi * π₀ ^ 2 + 32 * Real.pi ^ 2 * dot3 (A x) (A x)) * ψ ‖x‖ ^ (-7 : ℤ) at hHam
  rw [radial_laplacian_axis (h.2.2.2.1 2) hr, tensor_square_axis hRot hTr hr, hn, hb₀] at hHam
  have hψ₁ := (radial_profile_contDiffOn (h.2.2.2.1 2)).contDiffAt (Ioi_mem_nhds hr)
  have hψ₂ : ContDiffAt ℝ 1 (deriv ψ) r := by
    have hD := (radial_profile_contDiffOn (h.2.2.2.1 2)).fderiv_of_isOpen isOpen_Ioi
      (by decide : (1 : ℕ∞ω) + 1 ≤ 2)
    exact (by
      simpa only [fderiv_apply_one_eq_deriv] using
        hD.clm_apply (contDiffOn_const (c := (1 : ℝ))) :
      ContDiffOn ℝ 1 (deriv ψ) (Ioi 0)).contDiffAt (Ioi_mem_nhds hr)
  refine ⟨(hψ₁.differentiableAt (by decide)).hasDerivAt, ?_,
    hb' ▸ hbD.hasDerivAt, ?_⟩
  · convert (hψ₂.differentiableAt one_ne_zero).hasDerivAt using 1
    have hPow : ψ r ^ (-7 : ℤ) = (ψ r)⁻¹ ^ (7 : ℕ) := calc
      _ = (ψ r ^ ((7 : ℕ) : ℤ))⁻¹ := _root_.zpow_neg _ _
      _ = (ψ r ^ (7 : ℕ))⁻¹ := congrArg Inv.inv (_root_.zpow_natCast _ _)
      _ = _ := (inv_pow _ _).symm
    rw [hPow] at hHam
    linear_combination hHam
  · have hm := Energy.spatialMetric_conformal_of_scalarOnly (c := units) hS hConf
    change (CommonDevelopment.cauchyData units a (toEnergy units q)).curvature x 1 1 = _
    rw [conformal_curvature hm (h.2.2.1 x).1 (scalar_momentum_trace units hS a x)]
    change (units.gamma * ψ ‖x‖ ^ 2) * P x 1 1 = units.gamma * (ψ r ^ 4 * P x 1 1) / ψ r ^ 2
    rw [hn]
    field_simp [hψ.ne']

/-- Conservative positive-radius forms of the Hamiltonian and momentum
constraints, with the original scalar data and weighted momentum. -/
theorem regularSolve_positive_radius_fluxes {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : regularSolve q a ψ) (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q)
    {r : ℝ} (hr : 0 < r) :
    let b := radialAngularMomentum q a ψ
    let G (i : Axis) := partialD (position (toEnergy units q) sc) i (radialPoint r)
    let π₀ := velocity (toEnergy units q) sc (radialPoint r)
    HasDerivAt (fun s => s ^ 2 * deriv ψ s)
      (-r ^ 2 * (Real.pi * (∑ i, G i ^ 2) * ψ r +
        (Real.pi * π₀ ^ 2 + 192 * Real.pi ^ 2 * b r ^ 2) / ψ r ^ 7)) r ∧
    HasDerivAt (fun s => s ^ 3 * b s) (-(r ^ 3 * π₀ * G 0) / 4) r := by
  intro b G π₀
  obtain ⟨_, hHamiltonian, hMomentum, _⟩ := regularSolve_positive_radius_ode h hS hq hr
  have hψ : 0 < ψ r := by
    simpa only [norm_radialPoint_of_pos hr] using (h.2.2.1 (radialPoint r)).1
  constructor
  · convert ((hasDerivAt_id r).pow 2).mul hHamiltonian using 1
    · rfl
    · norm_num [Pi.pow_apply, b, G, π₀]
      field_simp [hr.ne', hψ.ne']
      ring
  · convert ((hasDerivAt_id r).pow 3).mul hMomentum using 1
    · rfl
    · norm_num [Pi.pow_apply, b, G, π₀]
      field_simp [hr.ne']
      ring

end QG.Scalar.Geometry

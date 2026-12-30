import QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

/-! The null radial Einstein constraint in the stereographic areal chart. -/

noncomputable section
open QG.ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Gauge Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

open private base radius slopeR pole_coords rad_diff dcoord dconst gammaTable gamma_areal
  ricci_table areal_det_unit base_d4 from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

/-- For either sign of the mixed metric coefficient, the (rr)
component of Ricci is (2 K_r/(r K)). -/
theorem faceAreal_radialRicci {K E : (ℝ × ℝ) → ℝ} {u r : ℝ} (hr : r ≠ 0)
    (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r)) (hk : K (u,r) ≠ 0) :
    ricci (facePastArealMetric K E) (facePastArealPole u r) 1 1 =
      2 * deriv (fun s => K (u,s)) r / (r * K (u,r)) := by
  let p := facePastArealPole u r
  have hb : base p = (u,r) := (pole_coords u r).1
  have hrad : radius p = r := (pole_coords u r).2.1
  have hBase : ContinuousAt base p := ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
  have hBt : Tendsto base (𝓝 p) (𝓝 (u,r)) := hb ▸ hBase
  have hpR : radius p ≠ 0 := hrad.symm ▸ hr
  have hR : ∀ᶠ q in 𝓝 p, radius q ≠ 0 :=
    (show ContinuousAt radius p from (coordinate 1).continuous.continuousAt).eventually_ne hpR
  have hg : ∀ᶠ q in 𝓝 p, ∀ i, gamma (facePastArealMetric K E) i q = gammaTable K E i q := by
    filter_upwards [hBt.eventually (hK.eventually (by norm_num)),
      hBt.eventually (hE.eventually (by norm_num)),
      hBt.eventually (hK.continuousAt.eventually_ne hk), hR] with q hqK hqE hqk hqr
    exact gamma_areal (hqK.differentiableAt (by norm_num))
      (hqE.differentiableAt (by norm_num)) hqk hqr
  have hInv : d4 (fun q => (radius q)⁻¹) 1 p = -(radius p)⁻¹ ^ 2 := by
    change fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ radius) p (unit4 1) = _
    rw [((hasFDerivAt_inv hpR).comp p (rad_diff p).hasFDerivAt).fderiv]
    have hOne : fderiv ℝ radius p (unit4 1) = 1 := by
      change d4 (coordinate 1) 1 p = 1
      norm_num [dcoord]
    simp [hOne,inv_pow]
  have hAxis : HasDerivAt (fun s : ℝ => (u,s)) ((0,1) : ℝ × ℝ) r :=
    (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
  have hKr : HasDerivAt (fun s => K (u,s)) (slopeR K p) r := by
    rw [slopeR,hb]
    exact (hK.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hAxis
  change ricci (facePastArealMetric K E) p 1 1 = _
  rw [hKr.deriv,ricci_table hg]
  simp [Fin.sum_univ_four,gammaTable,dconst,hInv,hb,hrad]
  field_simp
  ring

open private ricci_congr scalarDyad_pullback from QG.Scalar.Geometry.Spacetime.IsometryConnection

/-- The radial constraint on the original field, with the scalar
and metric both pulled back by the same areal chart. -/
theorem faceAreal_radialEinstein_of_pullback {c : Constants} {g : Metric4} {f : Function4}
    {χ : Four → Four} {O : Set Four} (hO : IsOpen O)
    {K E Φ : (ℝ × ℝ) → ℝ} {u r : ℝ} (hr : r ≠ 0)
    (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r)) (hk : K (u,r) ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ (u,r))
    (hχ : ContDiffAt ℝ 3 χ (facePastArealPole u r))
    (hχO : χ (facePastArealPole u r) ∈ O) (hg : ContDiffOn ℝ 2 g O)
    (hs : ∀ y ∈ O, (g y)ᵀ = g y)
    (hf : DifferentiableAt ℝ f (χ (facePastArealPole u r)))
    (hmetric : pullMetric χ g =ᶠ[𝓝 (facePastArealPole u r)] facePastArealMetric K E)
    (hscalar : f ∘ χ =ᶠ[𝓝 (facePastArealPole u r)] Φ ∘ base)
    (hField : fieldEq c g f (χ (facePastArealPole u r)) = 0) :
    HasDerivAt (fun s => K (u,s))
      (c.gamma / 4 * r * K (u,r) * (deriv (fun s => Φ (u,s)) r)^2) r := by
  let p := facePastArealPole u r
  obtain ⟨hb,hrad,_,_⟩ := pole_coords u r
  have hA : IsUnit (facePastArealMetric K E p).det := areal_det_unit (hb.symm ▸ hk) (hrad.symm ▸ hr)
  have hDet : (jacobian χ p).det * (g (χ p)).det * (jacobian χ p).det ≠ 0 := by
    have h : (pullMetric χ g p).det ≠ 0 := hmetric.eq_of_nhds.symm ▸ hA.ne_zero
    simpa only [pullMetric,Matrix.det_mul,Matrix.det_transpose] using h
  have hJac : IsUnit (jacobian χ p).det := isUnit_iff_ne_zero.mpr fun hz => by
    simp [hz] at hDet
  have hG : IsUnit (g (χ p)).det := isUnit_iff_ne_zero.mpr fun hz => by
    simp [hz] at hDet
  obtain ⟨W,hW,hχW⟩ := hχ.contDiffOn (m := 3) le_rfl (by norm_num)
  obtain ⟨U,hUW,hU,hp⟩ := mem_nhds_iff.mp hW
  have hRic : ricci (facePastArealMetric K E) p = (c.gamma/2) • ADM.scalarDyad (f ∘ χ) p := by
    rw [← ricci_congr hmetric,ricci_pullback_on hU hO hp hχO (hχW.mono hUW) hg hs hJac hG,
      (ricci_eq_scalarDyad_of_fieldEq hG (hs _ hχO) hField).1,
      scalarDyad_pullback (hχ.differentiableAt (by norm_num)) hf,Matrix.mul_smul,Matrix.smul_mul]
  have hScalarSlope : d4 (f ∘ χ) 1 p = deriv (fun s => Φ (u,s)) r := by
    have hAxis : HasDerivAt (fun s : ℝ => (u,s)) ((0,1) : ℝ × ℝ) r :=
      (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
    have hDerivative : d4 (f ∘ χ) 1 p = d4 (fun y => Φ (base y)) 1 p := by
      change fderiv ℝ (f ∘ χ) p (unit4 1) = fderiv ℝ (Φ ∘ base) p (unit4 1)
      exact congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 1)) hscalar.fderiv_eq
    rw [hDerivative,base_d4 (hb.symm ▸ hΦ) 1]
    change slopeR Φ p = _
    rw [slopeR,hb]
    exact (hΦ.hasFDerivAt.comp_hasDerivAt r hAxis).deriv.symm
  have hEq := faceAreal_radialRicci hr hK hE hk
  rw [hRic] at hEq
  simp only [ADM.scalarDyad,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,hScalarSlope] at hEq
  have hDeriv : deriv (fun s => K (u,s)) r =
      c.gamma / 4 * r * K (u,r) * (deriv (fun s => Φ (u,s)) r)^2 := by
    have h := (eq_div_iff (mul_ne_zero hr hk)).mp hEq
    linear_combination -h / 2
  have hDiff : DifferentiableAt ℝ (fun s => K (u,s)) r :=
    (hK.differentiableAt (by norm_num)).comp r
      ((differentiableAt_const u).prodMk differentiableAt_id)
  exact hDeriv ▸ hDiff.hasDerivAt

end QG.Scalar.Laboratory

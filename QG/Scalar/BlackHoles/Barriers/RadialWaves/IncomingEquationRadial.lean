import QG.Scalar.BlackHoles.Barriers.RadialWaves.HorizonFactor
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Tortoise
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentEnergy
import Mathlib.Analysis.Analytic.Uniqueness

/-! The regular equation for a Jost mode with its horizon phase removed. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Barriers

private theorem cis_mul_opposite (x : ℝ) : cis (-x) * cis x = 1 := by
  simp only [cis, Complex.ofReal_neg, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem radialV_eq_collarPotential_mul {i : ModeIndex} {r : ℝ} (hr : 2 < r) :
    radialV i.type i.degree r = (1-2/r) * collarPotential i r := by
  have hr₀ : 0 < r := by linarith
  cases h : i.type
  · simp [radialV, collarPotential, h, eTerm]
  · have hn : Species.odd ≠ .scalar := by decide
    simp only [radialV, collarPotential, h, eTerm, hn, ite_false, add_zero]
    field_simp [hr₀.ne']
    ring
  · have hl : (2 : ℝ) ≤ i.degree := by exact_mod_cast i.high (by rw [h]; decide)
    let m : ℝ := ((i.degree : ℝ) * (i.degree+1)-2)/2
    have hm : 0 < m := by
      dsimp [m]
      nlinarith only [hl, mul_nonneg (show (0 : ℝ) ≤ (i.degree : ℝ) - 2 by linarith)
        (show (0 : ℝ) ≤ (i.degree : ℝ) by positivity)]
    have hd : 0 < m*r+3 := by positivity
    have hd' : 0 < m+3/r := by positivity
    have hn : Species.polar ≠ .scalar := by decide
    simp only [radialV, collarPotential, h, eTerm, hn, ite_false, add_zero]
    have he : (1 - (1 - 2/r))/2 = 1/r := by ring
    rw [he]
    change 2 * (1-2/r) * (m^2*(m+1)*r^3+3*m^2*r^2+9*m*r+9)/(r^3*(m*r+3)^2) =
      (1-2/r) * (2*(m^2*(m+1)+3*m^2*(1/r)+9*m*(1/r)^2+9*(1/r)^3)/(m+3*(1/r))^2/r^2)
    field_simp [hr₀.ne', hd.ne', hd'.ne']

variable {i : ModeIndex} {k : ℝ} {u : Jost i.type i.degree k}

private def incomingStripped (u : Jost i.type i.degree k) (x : ℝ) : ℂ :=
  cis (-k*x) * u.χ x

private theorem incomingStripped_hasDerivAt (x : ℝ) :
    HasDerivAt (incomingStripped u)
      (cis (-k*x) * (deriv u.χ x - Complex.I*k*u.χ x)) x := by
  have hχ := (u.equation.1.differentiable (by norm_num) x).hasDerivAt
  refine ((hasDerivAt_cis (-k) x).mul hχ).congr_deriv ?_
  rw [Complex.ofReal_neg]
  ring

private theorem incomingStripped_second (x : ℝ) :
    HasDerivAt (deriv (incomingStripped u))
      ((radialV i.type i.degree (radius x) : ℂ) * incomingStripped u x -
        2*Complex.I*k*deriv (incomingStripped u) x) x := by
  have he (z : ℝ) : -iteratedDeriv 2 u.χ z +
      radialV i.type i.degree (radius z) * u.χ z = (k : ℂ)^2 * u.χ z := by
    simpa only [tortoise_radius] using u.equation.2 (radius z) (radius_gt z)
  have hχ := (u.equation.1.differentiable (by norm_num) x).hasDerivAt
  have hχ₂ := hasDerivAt_jost_deriv u.equation.1 he x
  have h := (hasDerivAt_cis (-k) x).mul (hχ₂.sub (hχ.const_mul (Complex.I*k)))
  have hD (z : ℝ) : deriv (incomingStripped u) z =
      cis (-k*z) * (deriv u.χ z - Complex.I*k*u.χ z) := (incomingStripped_hasDerivAt z).deriv
  apply (h.congr_of_eventuallyEq (Eventually.of_forall hD)).congr_deriv
  rw [hD, Complex.ofReal_neg]
  unfold incomingStripped
  simp only [Pi.sub_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem horizonFactor_eq_stripped (v : HorizonFactor u) {r : ℝ} (hr : 2 < r) :
    v.value r = incomingStripped u (tortoise r) := by
  rw [incomingStripped, v.exterior r hr, ← mul_assoc, neg_mul, cis_mul_opposite, one_mul]

private theorem exteriorFactor_tortoise_scale {r : ℝ} (hr : 2 < r) :
    (1-2/r) * (r/(r-2)) = 1 := by
  have hr₀ : r ≠ 0 := by linarith
  have hr₂ : r-2 ≠ 0 := by linarith
  field_simp [hr₀, hr₂]

/-- The exterior Jost equation in the radius after removing the singular
tortoise phase. Its weighted second derivative has a coefficient regular
on the positive collar. -/
theorem horizonFactor_radial_equation_exterior (v : HorizonFactor u) {r : ℝ} (hr : 2 < r) :
    deriv (fun s => (1-2/s) • deriv v.value s) r + 2*Complex.I*k*deriv v.value r =
      (collarPotential i r : ℂ)*v.value r := by
  have hRep (x : ℝ) (hx : 2 < x) :
      v.value =ᶠ[𝓝 x] fun s => incomingStripped u (tortoise s) := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    exact horizonFactor_eq_stripped v hs
  have hDer (x : ℝ) (hx : 2 < x) :
      deriv v.value x = (x/(x-2)) • deriv (incomingStripped u) (tortoise x) :=
    (((incomingStripped_hasDerivAt (tortoise x)).differentiableAt.hasDerivAt.scomp x
      (hasDerivAt_tortoise hx)).congr_of_eventuallyEq (hRep x hx)).deriv
  have hWeighted (x : ℝ) (hx : 2 < x) :
      (1-2/x) • deriv v.value x = deriv (incomingStripped u) (tortoise x) := by
    rw [hDer x hx, smul_smul, exteriorFactor_tortoise_scale hx, one_smul]
  have hWeightedEq : (fun s => (1-2/s) • deriv v.value s) =ᶠ[𝓝 r]
      fun s => deriv (incomingStripped u) (tortoise s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hWeighted s hs
  have hS := (((incomingStripped_second (u := u) (tortoise r)).scomp r
    (hasDerivAt_tortoise hr)).congr_of_eventuallyEq hWeightedEq).deriv
  rw [hS, hDer r hr, radius_tortoise hr, radialV_eq_collarPotential_mul hr,
    ← horizonFactor_eq_stripped v hr]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have hScale : ((r/(r-2) : ℝ) : ℂ) * ((1-2/r : ℝ) : ℂ) = 1 := by
    rw [mul_comm, ← Complex.ofReal_mul, exteriorFactor_tortoise_scale hr, Complex.ofReal_one]
  calc
    _ = (((r/(r-2) : ℝ) : ℂ) * ((1-2/r : ℝ) : ℂ)) *
      ((collarPotential i r : ℂ) * v.value r) := by ring
    _ = _ := by rw [hScale, one_mul]

/-- The same regular equation holds at and below the horizon by the real
analytic identity theorem, with the exterior equation supplying an open
interval of agreement. -/
theorem horizonFactor_radial_equation (v : HorizonFactor u)
    (hAna : AnalyticOnNhd ℝ (collarPotential i) (Ioi 0)) {r : ℝ} (hr : r ∈ Ioo 1.98 3) :
    deriv (fun s => (1-2/s) • deriv v.value s) r + 2*Complex.I*k*deriv v.value r =
      (collarPotential i r : ℂ)*v.value r := by
  by_cases hr₂ : 2 < r
  · exact horizonFactor_radial_equation_exterior v hr₂
  have hCoeff : AnalyticOnNhd ℝ (fun s : ℝ => 1-2/s) (Ioo 1.98 2.1) := by
    intro x hx
    have hx₀ : x ≠ 0 := by linarith only [hx.1]
    exact analyticAt_const.sub (analyticAt_const.div analyticAt_id hx₀)
  have hL : AnalyticOnNhd ℝ
      (fun r => deriv (fun s => (1-2/s) • deriv v.value s) r +
        2*Complex.I*k*deriv v.value r) (Ioo 1.98 2.1) :=
    (hCoeff.smul v.analytic.deriv).deriv.add (analyticOnNhd_const.mul v.analytic.deriv)
  have hR : AnalyticOnNhd ℝ (fun r => (collarPotential i r : ℂ)*v.value r) (Ioo 1.98 2.1) :=
    ((hAna.mono (fun x hx => (by norm_num : (0 : ℝ) < 1.98).trans hx.1)).smul v.analytic)
  have he : (fun r => deriv (fun s => (1-2/s) • deriv v.value s) r + 2*Complex.I*k*deriv v.value r)
      =ᶠ[𝓝 (2.05 : ℝ)] fun r => (collarPotential i r : ℂ)*v.value r := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 2.05)] with s hs
    exact horizonFactor_radial_equation_exterior v hs
  have hEq := hL.eqOn_of_preconnected_of_eventuallyEq hR
    (convex_Ioo (1.98 : ℝ) 2.1).isPreconnected
    (show (2.05 : ℝ) ∈ Ioo 1.98 2.1 from ⟨by norm_num, by norm_num⟩) he
  exact hEq ⟨hr.1, (le_of_not_gt hr₂).trans_lt (by norm_num)⟩

end QG.Scalar.Barriers

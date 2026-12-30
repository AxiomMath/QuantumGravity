import QG.Scalar.BlackHoles.Barriers.RadialWaves.ModeCurrent
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Conservation of the separated-mode current on the advanced collar. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.ScalarModel.BH.Late (vacMetric)
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

private theorem mode_time_slice {Z : Plane → ℂ} {t r : ℝ}
    (hZ : DifferentiableAt ℝ Z (t,r)) :
    HasDerivAt (fun u => Z (u,r)) (fderiv ℝ Z (t,r) (1,0)) t := by
  have hpath := (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  exact hZ.hasFDerivAt.comp_hasDerivAt t hpath

private theorem mode_radial_slice {Z : Plane → ℂ} {t r : ℝ}
    (hZ : DifferentiableAt ℝ Z (t,r)) :
    HasDerivAt (fun u => Z (t,u)) (fderiv ℝ Z (t,r) (0,1)) r := by
  have hpath := (hasDerivAt_const r t).prodMk (hasDerivAt_id' r)
  exact hZ.hasFDerivAt.comp_hasDerivAt r hpath

private theorem mode_time_derivative {Z : Plane → ℂ} {k t r : ℝ}
    (hZ : DifferentiableAt ℝ Z (t,r))
    (hphase : ∀ u : ℝ, Z (u,r) = cis (-k*u)*Z (0,r)) :
    fderiv ℝ Z (t,r) (1,0) = -Complex.I * k * Z (t,r) := by
  have hD := ((hasDerivAt_cis (-k) t).mul_const (Z (0,r))).deriv
  have hslice := (mode_time_slice hZ).deriv
  rw [funext hphase, hD] at hslice
  rw [← hslice, hphase t, Complex.ofReal_neg]
  ring

private theorem advanced_radial_phase {Y : Plane → ℂ} {k a t r : ℝ}
    (hY : ∀ p : Plane, a < p.2 → DifferentiableAt ℝ Y p)
    (hphase : ∀ p : Plane, p.2 ∈ Ioo a 3 → Y p = cis (-k*p.1)*Y (0,p.2))
    (hr : r ∈ Ioo a 3) :
    fderiv ℝ Y (t,r) (0,1) = cis (-k*t) * fderiv ℝ Y (0,r) (0,1) := by
  have h := (mode_radial_slice (hY (0,r) hr.1)).const_mul (cis (-k*t))
  have he : (fun u => Y (t,u)) =ᶠ[𝓝 r] fun u => cis (-k*t)*Y (0,u) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
    exact hphase (t,u) hu
  exact (mode_radial_slice (hY (t,r) hr.1)).deriv.symm.trans
    (h.congr_of_eventuallyEq he).deriv

private theorem advanced_current_derivative_zero (y z : ℂ) (k F E : ℝ) :
    (conj z * (-Complex.I * k * y + (F : ℂ) * z) +
      conj y * (-Complex.I * k * z + ((E : ℂ) * y + 2 * Complex.I * k * z))).im = 0 := by
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.add_re, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  ring

/-- The advanced branch is harmonic in time and its radial current agrees
with the current at the collar reference sphere, including at radius two. -/
theorem advanced_modeCurrent {i : ModeIndex} {k a : ℝ} {b : ℝ → ℝ} {Y : Plane → ℂ}
    (ha₀ : 0 < a) (ha : a < 2) (hb : step (fun r => (1-b r)/2) 3 5)
    (hy : QG.Canonical.BH.Late.advanced i k a b Y)
    (hs : ∀ n : ℕ, ContDiffOn ℝ n Y {p | a < p.2}) (p : Plane) (hp : p.2 ∈ Ioo a 3) :
    ModeHarmonicAt k Y p ∧ modeCurrent b Y p = modeCurrent b Y (p.1, (5/2:ℝ)) := by
  let Z (q : Plane) := fderiv ℝ Y q (0,1)
  let S (q : Plane) := (1-2/q.2) • Z q
  let V := potential (fun _ => 1) i.type i.degree (vacMetric 1 b) Prod.snd
  have hOpen : IsOpen {q : Plane | a < q.2} := isOpen_lt continuous_const continuous_snd
  have hY (q : Plane) (hq : a < q.2) : DifferentiableAt ℝ Y q :=
    ((hs 1).contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
  have hZ (q : Plane) (hq : a < q.2) : DifferentiableAt ℝ Z q :=
    ((((hs 2).contDiffAt (hOpen.mem_nhds hq)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hPhase (q : Plane) (hq : q.2 ∈ Ioo a 3) :
      Y q = cis (-k*q.1)*Y (0,q.2) := (hy q hq).1
  have hTime (t r : ℝ) (hr : r ∈ Ioo a 3) :
      fderiv ℝ Y (t,r) (1,0) = -Complex.I * k * Y (t,r) :=
    mode_time_derivative (hY (t,r) hr.1) (fun u => hPhase (u,r) hr)
  have hTimeZ (t r : ℝ) (hr : r ∈ Ioo a 3) :
      fderiv ℝ Z (t,r) (1,0) = -Complex.I * k * Z (t,r) :=
    mode_time_derivative (hZ (t,r) hr.1) (fun u => advanced_radial_phase hY hPhase hr)
  have hbOne (r : ℝ) (hr : r < 3) : b r = 1 := by
    have h := hb.2.2.2.1 r hr.le
    linarith only [h]
  have hSlope (t r : ℝ) (hr : r ∈ Ioo a 3) :
      HasDerivAt (fun u => modeCurrent b Y (t,u)) 0 r := by
    have hYr := mode_radial_slice (hY (t,r) hr.1)
    have hRadius : DifferentiableAt ℝ (Prod.snd : Plane → ℝ) (t,r) := differentiableAt_snd
    have hTwo : DifferentiableAt ℝ (fun _ : Plane => (2 : ℝ)) (t,r) := differentiableAt_const _
    have hR0 : (Prod.snd : Plane → ℝ) (t,r) ≠ 0 := (ha₀.trans hr.1).ne'
    have hCoeff : DifferentiableAt ℝ (fun q : Plane => 1-2/q.2) (t,r) := by
      simpa only [div_eq_mul_inv, Pi.sub_def, Pi.mul_def, Pi.inv_def] using
        (differentiableAt_const (1 : ℝ)).sub (hTwo.mul (hRadius.inv hR0))
    have hSdiff : DifferentiableAt ℝ S (t,r) := hCoeff.smul (hZ (t,r) hr.1)
    have hPDE : 2 • fderiv ℝ Z (t,r) (1,0) + fderiv ℝ S (t,r) (0,1) =
        V (t,r) • Y (t,r) := (hy (t,r) hr).2
    have hSr : fderiv ℝ S (t,r) (0,1) = V (t,r) • Y (t,r) + 2 * Complex.I * k * Z (t,r) := by
      rw [hTimeZ t r hr] at hPDE
      simp only [Complex.real_smul] at hPDE ⊢
      linear_combination hPDE
    have hFlux := (hYr.const_mul (-Complex.I * k)).add
      ((mode_radial_slice hSdiff).congr_deriv hSr)
    have hDer := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hYr.star.mul hFlux)
    have he : (fun u => modeCurrent b Y (t,u)) =ᶠ[𝓝 r]
        fun u => (conj (Y (t,u)) * (-Complex.I*k*Y (t,u) + S (t,u))).im := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
      simp [modeCurrent, hbOne u hu.2, hTime t u hu, S, Z, Complex.real_smul]
    have hZero : (conj (Z (t,r)) * (-Complex.I*k*Y (t,r) + S (t,r)) +
        conj (Y (t,r)) * (-Complex.I*k*Z (t,r) +
          (V (t,r) • Y (t,r) + 2*Complex.I*k*Z (t,r)))).im = 0 := by
      simp only [S, Complex.real_smul]
      exact advanced_current_derivative_zero (Y (t,r)) (Z (t,r)) k (1-2/r) (V (t,r))
    exact (hDer.congr_of_eventuallyEq he).congr_deriv hZero
  rcases p with ⟨t,r⟩
  refine ⟨⟨hY (t,r) hp.1, hTime t r hp⟩, ?_⟩
  have hRef : (5/2 : ℝ) ∈ Ioo a 3 := ⟨by linarith only [ha], by norm_num⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a (3 : ℝ)).isPreconnected
    (fun u hu => (hSlope t u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hSlope t u hu).deriv) hp hRef


/-- The conserved collar flux equals the squared modulus of the advanced
mode at the horizon with its time phase removed. -/
theorem advanced_modeCurrent_eq_horizon {i : ModeIndex} {k a : ℝ}
    {b : ℝ → ℝ} {Y : Plane → ℂ} (ha₀ : 0 < a) (ha : a < 2)
    (hb : step (fun r => (1-b r)/2) 3 5)
    (hy : QG.Canonical.BH.Late.advanced i k a b Y)
    (hs : ∀ n : ℕ, ContDiffOn ℝ n Y {p | a < p.2})
    (p : Plane) (hp : p.2 ∈ Ioo a 3) :
    modeCurrent b Y p = -k * ‖Y (0,2)‖^2 := by
  have h2 : (2 : ℝ) ∈ Ioo a 3 := ⟨ha, by norm_num⟩
  have hh := advanced_modeCurrent ha₀ ha hb hy hs (p.1,2) h2
  have hShift : b 2 = 1 := by
    have h := hb.2.2.2.1 2 (by norm_num)
    linarith only [h]
  have hNorm : ‖Y (p.1,2)‖ = ‖Y (0,2)‖ := by
    rw [(hy (p.1,2) h2).1, norm_mul, norm_cis, one_mul]
  rw [(advanced_modeCurrent ha₀ ha hb hy hs p hp).2, ← hh.2]
  unfold modeCurrent
  simp only [hShift, Complex.ofReal_one, one_mul, hh.1.2]
  rw [show (1-2/(2 : ℝ)) = 0 by norm_num, Complex.ofReal_zero, zero_mul, add_zero]
  have hForm : conj (Y (p.1,2)) * (-Complex.I * k * Y (p.1,2)) =
      -Complex.I * (k * (‖Y (p.1,2)‖ : ℂ)^2) := by
    rw [← Complex.conj_mul']
    ring
  rw [hForm, neg_mul, Complex.neg_im, Complex.I_mul_im,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, hNorm]
  ring

end QG.Scalar.Barriers

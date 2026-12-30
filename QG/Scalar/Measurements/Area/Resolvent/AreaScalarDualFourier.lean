import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualKernel

/-! The scalar spectral multiplier of the ordinary weighted commutant trial. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel

namespace QG.Scalar.Laboratory

open private areaLogit_interior_image areaLogit_interior_injOn from
  QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
open private areaLogit_exp_cosh from QG.Scalar.Measurements.Area.Modular.AreaReflectedLogit
open private areaDualDensity from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualKernel

private theorem scalarSech_beta (p : ℝ) :
    (∫ y : ℝ, cis (p*y) * ((1 / (2 * Real.cosh (y/2)) : ℝ) : ℂ)) =
      Complex.betaIntegral (1/2 + Complex.I * (p : ℂ)) (1/2 - Complex.I * (p : ℂ)) := by
  let u := areaLogitRadius 0 1 1
  let ip := Complex.I * (p : ℂ)
  let k (r : ℝ) : ℂ := (r : ℂ) ^ ((1/2 + ip) - 1) * (1 - (r : ℂ)) ^ ((1/2 - ip) - 1)
  have h01 : (0 : ℝ) < 1 := by norm_num
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (areaLogitRadius_deriv 0 1 1 x (by positivity)).hasDerivWithinAt)
    (areaLogit_interior_injOn h01) k
  rw [areaLogit_interior_image h01, Measure.restrict_univ] at he
  have hB : Complex.betaIntegral (1/2 + ip) (1/2 - ip) = ∫ r in Ioo (0 : ℝ) 1, k r := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  change _ = Complex.betaIntegral (1/2 + ip) (1/2 - ip)
  rw [hB, he]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hu : u y ∈ Ioo (0 : ℝ) 1 := areaLogitRadius_mem_interval h01 y
  have hpos : 0 < 1 - u y := sub_pos.mpr hu.2
  have hx : 1 + Real.exp y ≠ 0 := by positivity
  have hu' : (u y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hv' : 1 - (u y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  let C := 2 * Real.cosh (y/2)
  have hC : 0 < C := mul_pos (by norm_num) (Real.cosh_pos _)
  have hJ : areaLogitJacobian 0 1 1 y = (C^2)⁻¹ := by
    simp only [areaLogitJacobian, sub_zero, one_mul]
    have hs := areaLogit_exp_cosh y 0
    simp only [sub_zero, Real.exp_zero, mul_one] at hs
    field_simp [hx, pow_ne_zero _ hC.ne']
    dsimp only [C]
    linear_combination hs
  have huCoord : u y = Real.exp y / (1 + Real.exp y) := by
    simp [u, areaLogitRadius, areaProjectiveRadius]
  have huProd : u y * (1-u y) = areaLogitJacobian 0 1 1 y := by
    rw [huCoord]
    simp only [areaLogitJacobian, sub_zero, one_mul]
    field_simp [hx]
    ring
  have hlogD : Real.log (u y) - Real.log (1-u y) = y := by
    rw [← Real.log_div hu.1.ne' hpos.ne']
    have hq := areaProjectiveRadius_coordinate h01 (u := Real.exp y) hx
    simp only [sub_zero] at hq
    rw [show u y = areaProjectiveRadius 0 1 (Real.exp y) by simp [u, areaLogitRadius], hq, Real.log_exp]
  have hlogS : Real.log (u y) + Real.log (1-u y) = -2 * Real.log C := by
    rw [← Real.log_mul hu.1.ne' hpos.ne', huProd, hJ, Real.log_inv, Real.log_pow]
    norm_num
  have hlogD' : ((Real.log (u y) : ℝ) : ℂ) - (Real.log (1-u y) : ℂ) = (y : ℂ) := by
    exact_mod_cast hlogD
  have hlogS' : ((Real.log (u y) : ℝ) : ℂ) + (Real.log (1-u y) : ℂ) = -2 * (Real.log C : ℂ) := by
    exact_mod_cast hlogS
  have hk : k (u y) = (C : ℂ) * cis (p*y) := by
    dsimp only [k]
    rw [Complex.cpow_def_of_ne_zero hu', Complex.cpow_def_of_ne_zero hv', ← Complex.exp_add,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log hu.1.le,
      ← Complex.ofReal_log hpos.le]
    have hc : (Real.log (u y) : ℂ) * ((1/2 + ip) - 1) +
        (Real.log (1-u y) : ℂ) * ((1/2 - ip) - 1) = (Real.log C : ℂ) + Complex.I * ((p*y : ℝ) : ℂ) := by
      push_cast
      linear_combination ip * hlogD' - (1/2 : ℂ) * hlogS'
    simp only [Complex.ofReal_one]
    rw [hc, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hC]
    rfl
  change cis (p*y) * ((1 / C : ℝ) : ℂ) = |areaLogitJacobian 0 1 1 y| • k (u y)
  rw [hJ, abs_of_nonneg (by positivity), Complex.real_smul, hk]
  push_cast
  have hC₀ : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  field_simp [hC₀]

private theorem scalarSech_fourier (p : ℝ) :
    (∫ y : ℝ, cis (p*y) * ((1 / (2 * Real.cosh (y/2)) : ℝ) : ℂ)) =
      ((Real.pi / Real.cosh (Real.pi * p) : ℝ) : ℂ) := by
  rw [scalarSech_beta]
  let z : ℂ := Complex.I * (p : ℂ)
  have hz : z.re = 0 := by simp [z, Complex.mul_re]
  change Complex.betaIntegral (1/2 + z) (1/2 - z) = _
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1/2+z) (t := 1/2-z)
    (by simp [Complex.add_re, hz]) (by simp [Complex.sub_re, hz])
  rw [show 1/2+z+(1/2-z) = (1 : ℂ) by ring, Complex.Gamma_one, one_mul] at h
  have hR := Complex.Gamma_mul_Gamma_one_sub (1/2+z)
  rw [show 1-(1/2+z) = (1/2-z : ℂ) by ring,
    show (Real.pi : ℂ) * (1/2+z) = (Real.pi : ℂ)/2 - -(((Real.pi*p : ℝ) : ℂ) * Complex.I) by
      simp only [z, Complex.ofReal_mul]; ring,
    Complex.sin_pi_div_two_sub, Complex.cos_neg, Complex.cos_mul_I, ← Complex.ofReal_cosh] at hR
  rw [← h, hR, Complex.ofReal_div]

private theorem areaDualDensity_fourier (η : ℝ) :
    (∫ t : ℝ, cis (η*t) * (areaDualDensity t : ℂ)) =
      ((1 / (2 * Real.cosh (η/2)) : ℝ) : ℂ) := by
  let L := 2 * Real.pi
  let G (y : ℝ) := cis ((η/L)*y) * ((1 / (2 * Real.cosh (y/2)) : ℝ) : ℂ)
  have hL : 0 < L := by dsimp [L]; positivity
  have he (t : ℝ) : cis (η*t) * (areaDualDensity t : ℂ) = G (L*t) := by
    have harg : η/L*(L*t) = η*t := by field_simp [hL.ne']
    have hhalf : L*t/2 = Real.pi*t := by dsimp [L]; ring
    simp only [G, harg, hhalf, areaDualDensity, one_div]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hL.le),
    scalarSech_fourier (η/L), Complex.real_smul]
  have hp : Real.pi * (η/L) = η/2 := by dsimp [L]; field_simp [Real.pi_ne_zero]
  rw [hp, ← Complex.ofReal_mul]
  congr 1
  have hc := (Real.cosh_pos (η/2)).ne'
  dsimp [L]
  field_simp [Real.pi_ne_zero, hc]

/-- The oscillatory scalar weight in the ordinary upper commutant trial. -/
theorem areaScalarDualKernel_fourier (s ω : ℝ) :
    (∫ t : ℝ, areaScalarDualKernel s t * cis (ω*t)) =
      ((Real.sqrt s / (2 * Real.cosh ((ω - Real.log s)/2)) : ℝ) : ℂ) := by
  have he (t : ℝ) : areaScalarDualKernel s t * cis (ω*t) =
      (Real.sqrt s : ℂ) * (cis ((ω-Real.log s)*t) * (areaDualDensity t : ℂ)) := by
    simp only [areaScalarDualKernel, cis, Complex.ofReal_mul]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, mul_comm (areaDualDensity t : ℂ)]
    congr 3
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, areaDualDensity_fourier, ← Complex.ofReal_mul, mul_one_div]

/-- On each real spectral value the weighted trial gives the complement of the
ordinary resolvent multiplier. -/
theorem areaScalarDualKernel_resolvent {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    (Real.exp (-ω/2) : ℂ) * (∫ t : ℝ, areaScalarDualKernel s t * cis (ω*t)) =
      ((1 - (1 + s * Real.exp (-ω))⁻¹ : ℝ) : ℂ) := by
  rw [areaScalarDualKernel_fourier, ← Complex.ofReal_mul]
  congr 1
  let a := Real.log s
  let b := (ω-a)/2
  have hA : Real.exp a = s := Real.exp_log hs
  have hS : Real.exp (a/2) = Real.sqrt s := by
    rw [Real.exp_half, hA]
  have hnum : Real.exp (-ω/2) * Real.sqrt s = Real.exp (-b) := by
    rw [← hS, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  have hs' : s * Real.exp (-ω) = Real.exp (-b)^2 := by
    rw [← hA, ← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  change Real.exp (-ω/2) * (Real.sqrt s / (2 * Real.cosh b)) = _
  rw [← mul_div_assoc, hnum, hs', Real.cosh_eq, Real.exp_neg b]
  have hp : 0 < Real.exp b := Real.exp_pos _
  field_simp [hp.ne', show 0 < Real.exp b + (Real.exp b)⁻¹ by positivity,
    show 0 < 1 + ((Real.exp b)⁻¹)^2 by positivity]
  ring

/-- The two ordinary column penalties attain the resolvent multiplier on each spectral value. -/
theorem areaScalarDualKernel_quadratic {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    let y := ((Real.exp (-ω/2) : ℂ) * (∫ t : ℝ, areaScalarDualKernel s t * cis (ω*t))).re
    (1-y)^2 + s⁻¹ * Real.exp ω * y^2 = (1 + s * Real.exp (-ω))⁻¹ := by
  dsimp only
  rw [areaScalarDualKernel_resolvent hs, Complex.ofReal_re]
  let a := s * Real.exp (-ω)
  have ha : 0 < a := mul_pos hs (Real.exp_pos _)
  have he : s⁻¹ * Real.exp ω = a⁻¹ := by
    rw [show a = s * Real.exp (-ω) from rfl, mul_inv_rev, Real.exp_neg, inv_inv, mul_comm]
  change (1-(1-(1+a)⁻¹))^2 + s⁻¹ * Real.exp ω * (1-(1+a)⁻¹)^2 = (1+a)⁻¹
  rw [he, sub_sub_cancel]
  field_simp [ha.ne', (show 0 < 1+a by positivity).ne']
  ring

end QG.Scalar.Laboratory

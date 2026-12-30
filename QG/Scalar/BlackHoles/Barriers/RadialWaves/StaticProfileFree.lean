import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperCoefficients

/-! Exact stationary scattering modes beyond the potential taper. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

private theorem planeField_second (k x : ℝ) (A B : ℂ) :
    HasDerivAt (deriv (planeField k A B)) (-(k:ℂ)^2 * planeField k A B x) x := by
  rw [show deriv (planeField k A B) = planeVelocity k A B from
    funext fun y => (planeField_deriv k y A B).deriv]
  unfold planeVelocity
  have h₁ := (hasDerivAt_cis k x).const_mul A
  have h₂ := (hasDerivAt_cis (-k) x).const_mul B
  refine ((h₁.sub h₂).const_mul (Complex.I*k)).congr_deriv ?_
  simp only [planeField,Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem freeBracket_at {f : Wave} {V : ℝ → ℝ} {k x : ℝ} {A B : ℂ}
    (hf : ContDiff ℝ 2 f)
    (he : ∀ y, -iteratedDeriv 2 f y + V y * f y = (k:ℂ)^2*f y)
    (hzero : ∀ y ≥ x, V y = 0) (hasy : asymptote f k atTop A B) (C D : ℂ) :
    waveBracket f (planeField k C D) x = 2 * Complex.I * k * (A*D-B*C) := by
  have hp : asymptote (planeField k C D) k atTop C D := by
    simp only [asymptote,planeField,add_sub_cancel_left,sub_self,deriv_const']
    exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  have hlim := waveBracket_limit (.of_forall (hf.differentiable (by decide)))
    (.of_forall fun y => (planeField_deriv k y C D).differentiableAt) hasy hp
  apply tendsto_nhds_unique _ hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop x] with y hy
  have hd (u : ℝ) (hu : u ∈ uIcc x y) :
      HasDerivAt (waveBracket f (planeField k C D)) 0 u := by
    have hfu := hasDerivAt_jost_deriv hf he u
    rw [uIcc_of_le hy] at hu
    rw [hzero u hu.1,Complex.ofReal_zero,zero_sub] at hfu
    simpa using waveBracket_deriv (E := 0) (hf.differentiable (by decide) u)
      (planeField_deriv k u C D).differentiableAt hfu
      (by simpa using planeField_second k u C D)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hh
  exact (sub_eq_zero.mp hh.symm).symm

/-- A solution whose potential vanishes on the entire right ray is
exactly its asymptotic plane pair there, including the first derivative. -/
theorem wave_eq_plane_of_free_tail {V : ℝ → ℝ} {f : Wave} {k x : ℝ} {A B : ℂ}
    (hk : 0 < k) (hf : ContDiff ℝ 2 f)
    (he : ∀ y, -iteratedDeriv 2 f y + V y * f y = (k:ℂ)^2*f y)
    (hzero : ∀ y ≥ x, V y = 0) (hasy : asymptote f k atTop A B) :
    sameData f (planeField k A B) x := by
  have hplus := freeBracket_at hf he hzero hasy 1 0
  have hminus := freeBracket_at hf he hzero hasy 0 1
  have hunit : cis (k*x)*cis (-k*x) = 1 := by
    simp [cis,← Complex.exp_add,Complex.ofReal_mul]
  simp only [waveBracket, (planeField_deriv k x 1 0).deriv,
    (planeField_deriv k x 0 1).deriv, planeField,planeVelocity,zero_mul,one_mul,
    add_zero,zero_add,sub_zero,mul_zero,mul_one,zero_sub] at hplus hminus
  have h₁ := congrArg (· * cis (-k*x)) hplus
  have h₂ := congrArg (· * cis (k*x)) hminus
  have h₁' : deriv f x - f x*(Complex.I*k) =
      -(2*Complex.I*k*(B*cis (-k*x))) := by
    calc
      _ = (deriv f x * cis (k*x) - f x*(Complex.I*k*cis (k*x)))*cis (-k*x) := by
        calc
          _ = (deriv f x-f x*(Complex.I*k))*(cis (k*x)*cis (-k*x)) := by rw [hunit,mul_one]
          _ = _ := by ring
      _ = _ := by rw [h₁]; ring
  have h₂' : deriv f x + f x*(Complex.I*k) =
      2*Complex.I*k*(A*cis (k*x)) := by
    calc
      _ = (deriv f x * cis (-k*x) - f x*(Complex.I*k*(-cis (-k*x))))*cis (k*x) := by
        calc
          _ = (deriv f x+f x*(Complex.I*k))*(cis (k*x)*cis (-k*x)) := by rw [hunit,mul_one]
          _ = _ := by ring
      _ = _ := by rw [h₂]; ring
  have hne : 2*Complex.I*(k:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk.ne')
  refine ⟨mul_left_cancel₀ hne ?_,?_⟩
  · unfold planeField
    linear_combination h₂' - h₁'
  · rw [(planeField_deriv k x A B).deriv]
    unfold planeVelocity
    linear_combination (h₁'+h₂')/2

theorem taper_wave_plane (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k r : ℝ} (hk : 0 < k) (hr : 3*d.D/4 ≤ r) :
    sameData (d.χ i k) (planeField k (d.A i k) (d.B i k)) (tortoise r) := by
  obtain ⟨hf,he,_,hout,_⟩ := d.jost i hi k hk
  have hr' : 2 < r := by linarith only [d.limits.1,hr]
  refine wave_eq_plane_of_free_tail (V := taperedV d.ζ i) hk hf (fun u => ?_) (fun u hu => ?_) hout
  · simpa only [taperedV, untaperedV, tortoise_radius, Complex.ofReal_mul] using
      he (radius u) (radius_gt u)
  · have hR : r ≤ radius u := by rw [← radius_tortoise hr']; exact strictMono_radius.monotone hu
    simp only [taperedV, untaperedV,d.fade.2.2.2 _ (hr.trans hR),zero_mul]

/-- Exact exterior outgoing mode emitted from the horizon port. -/
theorem profileWave_free_hole (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) {p : Plane} (hp : 3*d.D/4 ≤ p.2) :
    profileWave d i k true p =
      cis (-k*(p.1-tortoise p.2)) / (conj (d.A i k)*Real.sqrt (4*Real.pi*k)) := by
  have hA : d.A i k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (taper_A_lower d hi hk))
  have hAn : conj (d.A i k) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hA
  have flux := (d.jost i hi k hk).2.2.2.2
  have hflux : d.A i k*conj (d.A i k) - d.B i k*conj (d.B i k) = 1 := by
    rw [Complex.mul_conj',Complex.mul_conj']
    exact_mod_cast flux
  have hconj (s : ℝ) : conj (cis s) = cis (-s) := by simp [cis,← Complex.exp_conj]
  have hphase (s t : ℝ) : cis s * cis t = cis (s+t) := by
    simp only [cis,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [profileWave,(taper_wave_plane d hi hk hp).1]
  simp only [ite_true,planeField,map_add,map_mul,hconj,neg_mul,neg_neg]
  rw [show -(k*(p.1-tortoise p.2)) = -(k*p.1)+k*tortoise p.2 by ring,← hphase]
  rw [← div_div]
  congr 1
  field_simp [hAn]
  linear_combination (cis (-(k*p.1))*cis (k*tortoise p.2))*hflux

/-- Exact exterior mode entering from infinity, with its reflected
outgoing component and the same normalization as the horizon mode. -/
theorem profileWave_free_in (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) {p : Plane} (hp : 3*d.D/4 ≤ p.2) :
    profileWave d i k false p =
      (cis (-k*(p.1+tortoise p.2)) +
        (conj (d.B i k)/conj (d.A i k))*cis (-k*(p.1-tortoise p.2))) /
          Real.sqrt (4*Real.pi*k) := by
  have hA : d.A i k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (taper_A_lower d hi hk))
  have hAn : conj (d.A i k) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hA
  have hconj (s : ℝ) : conj (cis s) = cis (-s) := by simp [cis,← Complex.exp_conj]
  have hphase (s t : ℝ) : cis s * cis t = cis (s+t) := by
    simp only [cis,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [profileWave,(taper_wave_plane d hi hk hp).1]
  simp only [Bool.false_eq_true,ite_false,planeField,map_add,map_mul,hconj,neg_mul,neg_neg]
  rw [show -(k*(p.1-tortoise p.2)) = -(k*p.1)+k*tortoise p.2 by ring,← hphase,
    show -(k*(p.1+tortoise p.2)) = -(k*p.1)+ -(k*tortoise p.2) by ring,← hphase]
  congr 1
  field_simp

end QG.Scalar.Barriers

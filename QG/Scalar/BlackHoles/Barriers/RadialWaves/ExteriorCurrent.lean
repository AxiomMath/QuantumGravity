import QG.Scalar.BlackHoles.Barriers.RadialWaves.Flux
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ModeCurrent
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Tortoise
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperCoefficients

/-! The signed exterior flux of each stationary comparison mode. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

/-- The cross terms for a superposition with the conjugate wave contribute only to the real part. -/
private theorem radial_sub_conj_current (c w d : ℂ) :
    (conj (w - c * conj w) * (d - c * conj d)).im =
      (1 - ‖c‖ ^ 2) * (conj w * d).im := by
  have he : conj (w - c * conj w) * (d - c * conj d) =
      conj w * d + (conj c * c) * conj (conj w * d) -
        (conj c * w * d + conj (conj c * w * d)) := by
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  rw [he, Complex.conj_mul', ← Complex.ofReal_pow]
  simp only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.conj_im]
  ring

private theorem radial_mul_conj_current (c w d : ℂ) :
    (conj (c * conj w) * (c * conj d)).im = -‖c‖ ^ 2 * (conj w * d).im := by
  have he : conj (c * conj w) * (c * conj d) =
      (conj c * c) * conj (conj w * d) := by
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [he, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.conj_im]
  ring

private def radialComparison {s : Species} {l : ℕ} {k : ℝ} (u : Jost s l k) (h : Bool) :
    Wave := fun x =>
  if h then u.χ x - u.B / conj u.A * conj (u.χ x) else conj (u.χ x) / conj u.A

private theorem radialComparison_differentiableAt {s : Species} {l : ℕ} {k : ℝ}
    (u : Jost s l k) (h : Bool) (x : ℝ) :
    DifferentiableAt ℝ (radialComparison u h) x := by
  have hd := u.equation.1.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) x
  have hc : DifferentiableAt ℝ (fun t => conj (u.χ t)) x :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x hd
  cases h
  · change DifferentiableAt ℝ (fun t => conj (u.χ t) / conj u.A) x
    simpa only [div_eq_mul_inv] using hc.mul_const (conj u.A)⁻¹
  · exact hd.sub (hc.const_mul (u.B / conj u.A))

private theorem radial_ports_current {χ : Wave} {A B : ℂ} {k : ℝ}
    (hd : DifferentiableAt ℝ χ x) (hj : (conj (χ x) * deriv χ x).im = k)
    (hflux : ‖A‖^2-‖B‖^2 = 1) (h : Bool) :
    let f (t : ℝ) := if h then χ t-B/conj A*conj (χ t) else conj (χ t)/conj A
    DifferentiableAt ℝ f x ∧ (conj (f x)*deriv f x).im =
      (if h then 1 else -1)*k*‖A⁻¹‖^2 := by
  have hc : HasDerivAt (fun t => conj (χ t)) (conj (deriv χ x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
  cases h
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul]
    let f (t : ℝ) := conj (χ t)/conj A
    change DifferentiableAt ℝ f x ∧ (conj (f x)*deriv f x).im = -k*‖A⁻¹‖^2
    have hder : HasDerivAt f ((conj A)⁻¹*conj (deriv χ x)) x := by
      simpa only [f, div_eq_mul_inv, mul_comm] using hc.const_mul (conj A)⁻¹
    refine ⟨hder.differentiableAt,?_⟩
    rw [hder.deriv]
    simp only [f, div_eq_mul_inv]
    rw [mul_comm (conj (χ x)), radial_mul_conj_current, hj]
    simp only [norm_inv, Complex.norm_conj]
    ring
  · simp only [ite_true, one_mul]
    let f (t : ℝ) := χ t-B/conj A*conj (χ t)
    change DifferentiableAt ℝ f x ∧ (conj (f x)*deriv f x).im = k*‖A⁻¹‖^2
    have hder : HasDerivAt f (deriv χ x-B/conj A*conj (deriv χ x)) x :=
      hd.hasDerivAt.sub (hc.const_mul _)
    refine ⟨hder.differentiableAt,?_⟩
    rw [hder.deriv]
    simp only [f]
    rw [radial_sub_conj_current, hj]
    have hA : ‖A‖ ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hflux
      nlinarith only [hflux, sq_nonneg ‖B‖]
    have hnorm : 1-‖B/conj A‖^2 = ‖A⁻¹‖^2 := by
      rw [norm_div, Complex.norm_conj, norm_inv, div_pow, inv_pow]
      calc
        _ = (‖A‖^2-‖B‖^2)/‖A‖^2 := by field_simp
        _ = _ := by rw [hflux, one_div]
    rw [hnorm, mul_comm]

private theorem radialComparison_current {s : Species} {l : ℕ} {k : ℝ}
    (u : Jost s l k) (hk : 0 < k) (h : Bool) (x : ℝ) :
    (conj (radialComparison u h x) * deriv (radialComparison u h) x).im =
      (if h then 1 else -1) * k * ‖u.A⁻¹‖ ^ 2 := by
  have heq (v : ℝ) :
      -iteratedDeriv 2 u.χ v + radialV s l (radius v) * u.χ v =
        (k : ℂ)^2 * u.χ v := by
    simpa only [tortoise_radius] using u.equation.2 (radius v) (radius_gt v)
  exact (radial_ports_current (u.equation.1.differentiable (by decide) x)
    (current_eq u.equation.1 heq u.inWave x)
    (flux hk u.equation.1 heq u.inWave u.outWave) h).2

def schwarzschildFactor (r : ℝ) := 1 - 2 / r

theorem schwarzschildFactor_pos {r : ℝ} (hr : 2 < r) :
    0 < schwarzschildFactor r := by
  unfold schwarzschildFactor
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < r)).2 (by simpa using hr))

def comparisonShift (b : ℝ → ℝ) (r : ℝ) :=
  tortoise 5 - ∫ s in (5 : ℝ)..r, b s / schwarzschildFactor s

theorem comparisonShift_hasDerivAt {b : ℝ → ℝ} (hb : Continuous b) {r : ℝ}
    (hr : 2 < r) :
    HasDerivAt (comparisonShift b) (-(b r / schwarzschildFactor r)) r := by
  let f : ℝ → ℝ := fun s => b s / schwarzschildFactor s
  have hC : ContinuousOn f (Ioi 2) := by
    have hD : ContinuousOn schwarzschildFactor (Ioi 2) :=
      continuousOn_const.sub (continuousOn_const.div continuousOn_id fun s hs => by
        have hs' : 2 < s := hs
        linarith)
    exact hb.continuousOn.div hD (fun s hs => (schwarzschildFactor_pos hs).ne')
  have hseg : uIcc (5 : ℝ) r ⊆ Ioi 2 := fun _ hs =>
    (lt_min (by norm_num) hr).trans_le hs.1
  have hInt : IntervalIntegrable f MeasureTheory.volume 5 r :=
    (hC.mono hseg).intervalIntegrable
  have hprim := intervalIntegral.integral_hasDerivAt_right hInt
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hC r hr)
    (hC.continuousAt (Ioi_mem_nhds hr))
  exact hprim.const_sub _

private theorem cis_conj_mul_self (t : ℝ) : conj (cis t) * cis t = 1 := by
  rw [Complex.conj_mul', norm_cis]
  norm_num

/-- On the exterior, the time shift cancels from the stationary mode current. -/
private theorem separated_modeCurrent {k : ℝ} {b : ℝ → ℝ} {R : Wave} {Y : Plane → ℂ}
    (hb : Continuous b) (p : Plane) (hp : 2 < p.2) (offset : ℝ)
    (hd : DifferentiableAt ℝ R (tortoise p.2))
    (hy : ∀ q : Plane, 2 < q.2 →
      Y q = cis (-k * (q.1 + (offset + comparisonShift b q.2))) *
        R (tortoise q.2)) :
    ModeHarmonicAt k Y p ∧ modeCurrent b Y p = (conj (R (tortoise p.2)) * deriv R (tortoise p.2)).im := by
  let η : Plane → ℝ := fun q => q.1 + (offset + comparisonShift b q.2)
  let P : Plane → ℂ := fun q => cis (-k * η q)
  let Q : Plane → ℂ := fun q => R (tortoise q.2)
  let e := schwarzschildFactor p.2
  let a := b p.2 / e
  let d := p.2 / (p.2 - 2)
  let α : ℂ := -Complex.I * k
  let v : ℂ := deriv R (tortoise p.2)
  have he : 0 < e := schwarzschildFactor_pos hp
  have hd' : e * d = 1 := by
    dsimp [e, d, schwarzschildFactor]
    field_simp [show p.2 ≠ 0 by linarith, show p.2 - 2 ≠ 0 by linarith]
  have ha' : e * a = b p.2 := by
    dsimp [a]
    field_simp [he.ne']
  have hdC : (e : ℂ) * (d : ℂ) = 1 := by exact_mod_cast hd'
  have haC : (e : ℂ) * (a : ℂ) = (b p.2 : ℂ) := by exact_mod_cast ha'
  have hη := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p) |>.add
    (((comparisonShift_hasDerivAt hb hp).const_add offset).comp_hasFDerivAt p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)))
  have hη' : HasFDerivAt η (ContinuousLinearMap.fst ℝ ℝ ℝ + (-a) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hη
  have hP := (hasDerivAt_cis (-k) (η p)).hasFDerivAt.comp p hη'
  have hP' : HasFDerivAt P ((ContinuousLinearMap.toSpanSingleton ℝ (α * P p)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ + (-a) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa only [P, α, Function.comp_def, Complex.ofReal_neg, mul_neg, neg_mul] using hP
  have hQ := (hd.hasDerivAt.scomp p.2 (hasDerivAt_tortoise hp)).hasFDerivAt.comp p
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
  have hQ' : HasFDerivAt Q ((ContinuousLinearMap.toSpanSingleton ℝ (d • v)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := hQ
  have hloc : Y =ᶠ[𝓝 p] (P * Q) := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)] with q hq
    exact hy q hq
  have hv : Y p = P p * Q p := hloc.eq_of_nhds
  have hY := (hP'.mul hQ').congr_of_eventuallyEq hloc
  have ht : fderiv ℝ Y p (1,0) = α * Y p := by
    rw [hY.fderiv, hv]
    simp [Complex.real_smul]
    ring
  have hr : fderiv ℝ Y p (0,1) = P p * ((d : ℂ) * v) - (a : ℂ) * α * P p * Q p := by
    rw [hY.fderiv]
    simp [Complex.real_smul]
    ring
  refine ⟨⟨hY.differentiableAt, ht⟩, ?_⟩
  have hflux : (b p.2 : ℂ) * fderiv ℝ Y p (1,0) +
      (e : ℂ) * fderiv ℝ Y p (0,1) = P p * v := by
    rw [ht, hr, hv]
    calc
      _ = ((b p.2 : ℂ) - (e : ℂ) * (a : ℂ)) * (α * P p * Q p) +
          ((e : ℂ) * (d : ℂ)) * (P p * v) := by ring
      _ = _ := by rw [haC, hdC, sub_self, zero_mul, zero_add, one_mul]
  have hunit : conj (P p) * P p = 1 := cis_conj_mul_self _
  unfold modeCurrent
  change (conj (Y p) * ((b p.2 : ℂ) * fderiv ℝ Y p (1,0) +
    (e : ℂ) * fderiv ℝ Y p (0,1))).im = _
  rw [hflux, hv, map_mul]
  have hprod : conj (P p) * conj (Q p) * (P p * v) =
      (conj (P p) * P p) * (conj (Q p) * v) := by ring
  rw [hprod, hunit, one_mul]

/-- The two stationary comparison modes have equal and opposite currents. -/
theorem comparison_modeCurrent {F : Barrier} {i : ModeIndex} {k : ℝ} {b : ℝ → ℝ}
    {h : Bool} {Y : Plane → ℂ} (hk : 0 < k) (hb : step (fun r => (1 - b r) / 2) 3 5)
    (hy : QG.ScalarModel.BH.Late.comparison F i k 1 b h Y) (p : Plane) (hp : 2 < p.2) :
    ModeHarmonicAt k Y p ∧ modeCurrent b Y p = (if h then 1 else -1) * k * Γ F i.type i.degree k := by
  obtain ⟨u, hA, _, hu⟩ := hy
  have hbc : Continuous b := by
    have he : (fun r => 1 - 2 * ((1 - b r) / 2)) = b := by
      funext r
      ring
    rw [← he]
    exact continuous_const.sub (continuous_const.mul (hb.2.1 0).continuous)
  have hy' (q : Plane) (hq : 2 < q.2) :
      Y q = cis (-k * (q.1 + (tortoise 5 - ∫ s in (5 : ℝ)..q.2, b s / (1 - 2 / s)))) *
        radialComparison u h (tortoise q.2) := by
    rw [hu q (by simpa only [mul_one] using hq)]
    simp only [QG.ScalarModel.BH.Late.oneWave, div_one, radialComparison]
  have hy'' (q : Plane) (hq : 2 < q.2) :
      Y q = cis (-k*(q.1+(0+comparisonShift b q.2)))*radialComparison u h (tortoise q.2) := by
    rw [zero_add]
    exact hy' q hq
  obtain ⟨hh, hj⟩ := separated_modeCurrent hbc p hp 0
    (radialComparison_differentiableAt u h (tortoise p.2)) hy''
  exact ⟨hh, hj.trans (by simpa only [Γ, ← hA] using radialComparison_current u hk h (tortoise p.2))⟩

/-- The signed current of the actual modes in the tapered covariance.
The (1/\sqrt{4\pi k}) normalization is included. -/
theorem stationary_profileWave_current (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) (h : Bool) (p : Plane) (hp : 2 < p.2) :
    ModeHarmonicAt k (profileWave d i k h) p ∧
      modeCurrent (fun _ => 0) (profileWave d i k h) p =
        (if h then 1 else -1)*‖(d.A i k)⁻¹‖^2/(4*Real.pi) := by
  let z := tortoise p.2
  let χ := d.χ i k
  let f (t : ℝ) := if h then χ t-d.B i k/conj (d.A i k)*conj (χ t)
    else conj (χ t)/conj (d.A i k)
  let n := Real.sqrt (4*Real.pi*k)
  let R (t : ℝ) := f t/(n:ℂ)
  obtain ⟨hs,he,hin,_,hf⟩ := d.jost i hi k hk
  have heq (t : ℝ) : -iteratedDeriv 2 χ t + taperedV d.ζ i t*χ t = (k:ℂ)^2*χ t := by
    simpa only [χ,taperedV,untaperedV,tortoise_radius,Complex.ofReal_mul] using
      he (radius t) (radius_gt t)
  obtain ⟨hd,hc⟩ := radial_ports_current (hs.differentiable (by decide) z)
    (current_eq hs heq hin z) hf h
  have hR : HasDerivAt R (deriv f z/(n:ℂ)) z := hd.hasDerivAt.div_const _
  have hY (q : Plane) (_ : 2 < q.2) :
      profileWave d i k h q = cis (-k*(q.1+(-tortoise 5+comparisonShift (fun _ => 0) q.2)))*
        R (tortoise q.2) := by
    simp only [comparisonShift, zero_div, intervalIntegral.integral_zero, sub_zero, neg_add_cancel,
      add_zero, profileWave, R, f, χ, n, mul_div_assoc]
  obtain ⟨hh, hj⟩ := separated_modeCurrent continuous_const p hp (-tortoise 5) hR.differentiableAt hY
  refine ⟨hh,?_⟩
  rw [hj]
  change (conj (R z) * deriv R z).im = _
  rw [hR.deriv]
  have hn : 0 < n := Real.sqrt_pos.mpr (by positivity)
  have hnC : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have ht : conj (R z)*(deriv f z/(n:ℂ)) =
      ((n^2)⁻¹:ℝ) • (conj (f z)*deriv f z) := by
    simp only [R, map_div₀, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow]
    field_simp [hnC]
  rw [ht]
  simp only [Complex.smul_im, smul_eq_mul]
  rw [hc, show n^2 = 4*Real.pi*k from Real.sq_sqrt (by positivity)]
  field_simp [hk.ne', Real.pi_ne_zero]

end QG.Scalar.Barriers

import QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticFreeBounds
import QG.Scalar.BlackHoles.Barriers.RadialWaves.AffineAbelValue

/-! The crossed part of the stationary ground covariance on the free end. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

def freeReflection (d : Taper) (i : Multiplet) (k : ℝ) : ℂ :=
  conj (d.B i k)/conj (d.A i k)

theorem freeReflection_continuousOn (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    ContinuousOn (freeReflection d i) (Ioi 0) := by
  refine (Complex.continuous_conj.comp_continuousOn (taper_exit_continuous d hi).snd).div
    (Complex.continuous_conj.comp_continuousOn (taper_exit_continuous d hi).fst) ?_
  intro k hk
  exact (map_ne_zero (starRingEnd ℂ)).mpr
    (norm_pos_iff.mp (zero_lt_one.trans_le (taper_A_lower d hi hk)))

private theorem norm_cis_sub_cis_le (s t : ℝ) : ‖cis s - cis t‖ ≤ |s-t| := by
  have hd (x : ℝ) : ‖deriv cis x‖ ≤ 1 := by
    have h : HasDerivAt cis (Complex.I * cis x) x := by
      simpa only [one_mul, Complex.ofReal_one, mul_one] using hasDerivAt_cis 1 x
    rw [h.deriv,norm_mul,Complex.norm_I,norm_cis,mul_one]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := cis) (fun x _ => by
      simpa using (hasDerivAt_cis 1 x).differentiableAt) (fun x _ => hd x)
    (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs,one_mul] using h

/-- The threshold reflection coefficient tends to minus one at least
linearly. This follows from the cancelled incoming Jost mode at one
fixed point beyond the support of the potential. -/
theorem taper_reflection_threshold (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    ∃ C > (0:ℝ), ∃ e ∈ Ioc (0:ℝ) 1, ∀ k ∈ Ioc 0 e,
      ‖conj (d.B i k)/conj (d.A i k) + 1‖ ≤ C*k := by
  let p : Plane := (0,d.D)
  have hp : 3*d.D/4 ≤ p.2 := by
    change _ ≤ d.D
    linarith only [d.limits.1]
  obtain ⟨C,hC,e,he,hsmall⟩ := profileWave_free_threshold_bound d hi hp
  let u := p.1-tortoise p.2
  let v := p.1+tortoise p.2
  refine ⟨C+|v-u|,by positivity,e,he,?_⟩
  intro k hk
  have hk₀ : 0 < k := hk.1
  have hsqrt : 0 < Real.sqrt (4*Real.pi*k) := Real.sqrt_pos.2 (by positivity)
  have h := hsmall k hk false
  rw [profileWave_free_in d hi hk₀ hp,norm_div,Complex.norm_real,
    Real.norm_of_nonneg hsqrt.le] at h
  have hsum := (div_le_div_iff_of_pos_right hsqrt).mp h
  let B := freeReflection d i k
  change ‖cis (-k*v)+B*cis (-k*u)‖ ≤ C*k at hsum
  have hphase : ‖cis (-k*u)-cis (-k*v)‖ ≤ |v-u| * k := by
    refine (norm_cis_sub_cis_le _ _).trans_eq ?_
    rw [show -k*u - -k*v = (v-u)*k by ring,abs_mul,abs_of_pos hk₀]
  change ‖B+1‖ ≤ _
  calc
    _ = ‖(B+1)*cis (-k*u)‖ := by rw [norm_mul,norm_cis,mul_one]
    _ = ‖(cis (-k*v)+B*cis (-k*u))+(cis (-k*u)-cis (-k*v))‖ := by
      congr 1
      ring
    _ ≤ C*k+|v-u| * k := (norm_add_le _ _).trans (add_le_add hsum hphase)
    _ = _ := by ring

/-- The real reflected covariance density with the same reference as the
direct Abel logarithm. Each crossed term cancels one infrared reference. -/
def staticReflectionDensity (d : Taper) (i : Multiplet) (s k : ℝ) : ℝ :=
  ((freeReflection d i k * cis (-k*s)).re + Real.exp (-k))/k

theorem staticReflectionDensity_continuousOn (d : Taper) {i : Multiplet}
    (hi : i ∈ d.list) (s : ℝ) : ContinuousOn (staticReflectionDensity d i s) (Ioi 0) := by
  have hcis : Continuous (fun k => cis (-k*s)) := by unfold cis; fun_prop
  have hexp : Continuous (fun k : ℝ => Real.exp (-k)) := by fun_prop
  exact ((Complex.continuous_re.comp_continuousOn
    ((freeReflection_continuousOn d hi).mul hcis.continuousOn)).add
    hexp.continuousOn).div continuous_id.continuousOn fun k hk => (show 0 < k from hk).ne'

private theorem staticReflectionDensity_low_bound (d : Taper) {i : Multiplet}
    (hi : i ∈ d.list) :
    ∃ C > (0:ℝ), ∃ e ∈ Ioc (0:ℝ) 1, ∀ k ∈ Ioc 0 e, ∀ s,
      ‖staticReflectionDensity d i s k‖ ≤ C+|s|+2 := by
  obtain ⟨C,hC,e,he,hsmall⟩ := taper_reflection_threshold d hi
  refine ⟨C,hC,e,he,?_⟩
  intro k hk s
  have hk₀ : 0 < k := hk.1
  let B := freeReflection d i k
  let U := cis (-k*s)
  have hU : ‖1-U‖ ≤ k * |s| := by
    have hh := norm_cis_sub_cis_le 0 (-k*s)
    rw [show cis 0 = 1 by simp [cis], zero_sub, abs_neg, abs_mul, abs_neg, abs_of_pos hk₀] at hh
    exact hh
  have hB : ‖B+1‖ ≤ C*k := hsmall k hk
  have hZ : ‖B*U+1‖ ≤ (C+|s|)*k := calc
    _ = ‖(B+1)*U+(1-U)‖ := by congr 1; ring
    _ ≤ ‖(B+1)*U‖+‖1-U‖ := norm_add_le _ _
    _ ≤ C*k+k * |s| := by rw [norm_mul,norm_cis,mul_one]; exact add_le_add hB hU
    _ = _ := by ring
  have hE : ‖Real.exp (-k)-1‖ ≤ 2*k := by
    simpa only [Real.norm_eq_abs,abs_neg,abs_of_pos hk₀] using
      Real.abs_exp_sub_one_le (show |-k| ≤ 1 by rw [abs_neg,abs_of_pos hk₀]; exact hk.2.trans he.2)
  unfold staticReflectionDensity
  rw [norm_div,Real.norm_of_nonneg hk₀.le]
  apply (div_le_iff₀ hk₀).mpr
  change ‖(B*U).re+Real.exp (-k)‖ ≤ _
  calc
    _ = ‖(B*U+1).re+(Real.exp (-k)-1)‖ := by rw [Complex.add_re,Complex.one_re]; congr 1; ring
    _ ≤ ‖(B*U+1).re‖+‖Real.exp (-k)-1‖ := norm_add_le _ _
    _ ≤ (C+|s|)*k+2*k := add_le_add ((Complex.abs_re_le_norm _).trans hZ) hE
    _ = _ := by ring

/-- The crossed covariance is absolutely integrable for each separation,
including coincidence. The low-frequency cancellation uses the two
direct phases of the actual unitary scatterer. -/
theorem staticReflectionDensity_integrable (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    (s : ℝ) : IntegrableOn (staticReflectionDensity d i s) (Ioi 0) := by
  obtain ⟨C,_,e,he,hsmall⟩ := staticReflectionDensity_low_bound d hi
  let L := ∫ x, |taperedV d.ζ i x|
  let A := L*Real.exp L
  have hcont := staticReflectionDensity_continuousOn d hi s
  have hlo : IntegrableOn (staticReflectionDensity d i s) (Ioc 0 e) := by
    refine (integrableOn_const (C := C+|s|+2) (by simp)).mono'
      ((hcont.mono (Ioc_subset_Ioi_self : Ioc (0:ℝ) e ⊆ Ioi 0)).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := e))] with k hk
    exact hsmall k hk s
  have hmid : IntegrableOn (staticReflectionDensity d i s) (Ioc e 1) := by
    have hsub : Icc e 1 ⊆ Ioi (0:ℝ) := fun _ hk => he.1.trans_le hk.1
    exact ((hcont.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpow : IntegrableOn (fun k : ℝ => A/k^2) (Ioi 1) := by
    have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)
    have hm : IntegrableOn (fun k : ℝ => A * k ^ (-2:ℝ)) (Ioi 1) := hi.const_mul A
    refine hm.congr_fun (fun k _ => ?_) measurableSet_Ioi
    change A * k ^ (-2:ℝ) = A / k^2
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
    simp [div_eq_mul_inv]
  have hhi : IntegrableOn (staticReflectionDensity d i s) (Ioi 1) := by
    refine (hpow.add (by simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1))).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with k hk
    have hk₁ : 1 ≤ k := le_of_lt hk
    have hk₀ : 0 < k := zero_lt_one.trans_le hk₁
    have hB := taper_reflection_high_le d hi hk₁
    change ‖freeReflection d i k‖ ≤ A/k at hB
    have hphase : ‖(freeReflection d i k * cis (-k*s)).re‖ ≤ A/k := calc
      _ ≤ ‖freeReflection d i k * cis (-k*s)‖ := Complex.abs_re_le_norm _
      _ ≤ A/k := by rw [norm_mul,norm_cis,mul_one]; exact hB
    rw [staticReflectionDensity,norm_div,Real.norm_of_nonneg hk₀.le]
    calc
      _ ≤ (A/k+Real.exp (-k))/k := div_le_div_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add hphase (le_of_eq (Real.norm_of_nonneg (Real.exp_pos _).le))))
        hk₀.le
      _ = A/k^2+Real.exp (-k)/k := by rw [add_div,div_div,pow_two]
      _ ≤ _ := add_le_add le_rfl (div_le_self (Real.exp_pos _).le hk₁)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, ← Ioc_union_Ioc_eq_Ioc he.1.le he.2]
  exact (hlo.union hmid).union hhi

/-- The real crossed covariance at a signed null separation. -/
def staticReflectionValue (d : Taper) (i : Multiplet) (s : ℝ) : ℝ :=
  ∫ k in Ioi (0:ℝ), staticReflectionDensity d i s k

theorem staticReflectionValue_abel (d : Taper) {i : Multiplet} (hi : i ∈ d.list) (s : ℝ) :
    Tendsto (fun ε : ℝ => ∫ k in Ioi (0:ℝ),
      Real.exp (-ε*k)*staticReflectionDensity d i s k)
      (𝓝[>] (0:ℝ)) (𝓝 (staticReflectionValue d i s)) := by
  have hint := staticReflectionDensity_integrable d hi s
  have hK := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => ‖staticReflectionDensity d i s k‖) (.of_forall fun ε => ?_) ?_ hint.norm ?_
  · have hc : Continuous (fun k : ℝ => Real.exp (-ε*k)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hint.aestronglyMeasurable
  · refine hε.mono fun ε hε => hK.mono fun k hk => ?_
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (le_of_lt hk)))
  · exact .of_forall fun k => by
      have ht : ContinuousWithinAt (fun ε : ℝ => Real.exp (-ε*k)*staticReflectionDensity d i s k)
          (Ioi (0:ℝ)) 0 := (by fun_prop : Continuous _).continuousWithinAt
      simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul] using ht.tendsto

/-- The real covariance density of the two stationary ground ports. -/
def staticGroundDensity (d : Taper) (i : Multiplet) (p q : Plane) (k : ℝ) : ℝ :=
  (profileWave d i k true p * conj (profileWave d i k true q) +
    profileWave d i k false p * conj (profileWave d i k false q)).re

private def freeU (p : Plane) := p.1-tortoise p.2
private def freeV (p : Plane) := p.1+tortoise p.2

private theorem staticGroundDensity_split (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {p q : Plane} (hp : 3*d.D/4 ≤ p.2) (hq : 3*d.D/4 ≤ q.2) {k : ℝ} (hk : 0 < k)
    (ε : ℝ) :
    Real.exp (-ε*k)*staticGroundDensity d i p q k =
      ((affineAbelSubtractedDensity ε (freeU p-freeU q) k +
        affineAbelSubtractedDensity ε (freeV p-freeV q) k) +
      (Real.exp (-ε*k)*staticReflectionDensity d i (freeU p-freeV q) k +
        Real.exp (-ε*k)*staticReflectionDensity d i (freeU q-freeV p) k))/(4*Real.pi) := by
  rw [staticGroundDensity,profileWave_free_ground d hi hk hp hq]
  change Real.exp (-ε*k) * ((cis (-k*(freeU p-freeU q)) + cis (-k*(freeV p-freeV q)) +
    freeReflection d i k * cis (-k*(freeU p-freeV q)) +
    conj (freeReflection d i k) * cis (-k*(freeV p-freeU q)))/((4*Real.pi*k : ℝ):ℂ)).re = _
  have hcis (s : ℝ) : (cis (-k*s)).re = Real.cos (s*k) := by
    rw [show -k*s = -(s*k) by ring]
    simp [cis, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hconj : cis (-k*(freeV p-freeU q)) = conj (cis (-k*(freeU q-freeV p))) := by
    rw [show -k*(freeV p-freeU q) = -(-k*(freeU q-freeV p)) by ring]
    simp [cis,← Complex.exp_conj]
  rw [hconj,← map_mul]
  simp only [Complex.div_ofReal_re,Complex.add_re,hcis,Complex.conj_re,
    staticReflectionDensity,affineAbelSubtractedDensity]
  ring

private theorem staticReflectionDensity_regulated_integrable (d : Taper) {i : Multiplet}
    (hi : i ∈ d.list) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    IntegrableOn (fun k => Real.exp (-ε*k)*staticReflectionDensity d i s k) (Ioi 0) := by
  have h := staticReflectionDensity_integrable d hi s
  have hc : Continuous (fun k : ℝ => Real.exp (-ε*k)) := by fun_prop
  refine h.norm.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with k hk
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (le_of_lt hk)))

/-- For a positive regulator the actual two-port ground spectrum is
integrable on the positive frequency line even at coincidence. -/
theorem staticGroundDensity_regulated_integrable (d : Taper) {i : Multiplet}
    (hi : i ∈ d.list) {p q : Plane} (hp : 3*d.D/4 ≤ p.2) (hq : 3*d.D/4 ≤ q.2)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun k => Real.exp (-ε*k)*staticGroundDensity d i p q k) (Ioi 0) := by
  have hD := (affineAbelSubtractedDensity_integrable hε (freeU p-freeU q)).add
    (affineAbelSubtractedDensity_integrable hε (freeV p-freeV q))
  have hR := (staticReflectionDensity_regulated_integrable d hi hε (freeU p-freeV q)).add
    (staticReflectionDensity_regulated_integrable d hi hε (freeU q-freeV p))
  refine ((hD.add hR).div_const (4*Real.pi)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with k hk
  exact (staticGroundDensity_split d hi hp hq hk ε).symm

/-- The stationary ground covariance has the two direct null logarithms
and two crossed terms. Each crossed term is an ordinary absolutely
convergent integral of the actual reflection coefficient with the
common infrared reference. -/
theorem staticGroundValue_abel (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {p q : Plane} (hp : 3*d.D/4 ≤ p.2) (hq : 3*d.D/4 ≤ q.2)
    (hu : p.1-tortoise p.2 ≠ q.1-tortoise q.2) (hv : p.1+tortoise p.2 ≠ q.1+tortoise q.2) :
    Tendsto (fun ε : ℝ => ∫ k in Ioi (0:ℝ), Real.exp (-ε*k)*staticGroundDensity d i p q k)
      (𝓝[>] (0:ℝ))
      (𝓝 (((-Real.log |freeU p-freeU q| + -Real.log |freeV p-freeV q|) +
        (staticReflectionValue d i (freeU p-freeV q) +
          staticReflectionValue d i (freeU q-freeV p)))/(4*Real.pi))) := by
  have hD := (affineAbelSubtractedValue_tendsto (sub_ne_zero.mpr hu)).add
    (affineAbelSubtractedValue_tendsto (sub_ne_zero.mpr hv))
  have hR := (staticReflectionValue_abel d hi (freeU p-freeV q)).add
    (staticReflectionValue_abel d hi (freeU q-freeV p))
  refine ((hD.add hR).div_const (4*Real.pi)).congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)] with ε hε
  let D₁ := affineAbelSubtractedDensity ε (freeU p-freeU q)
  let D₂ := affineAbelSubtractedDensity ε (freeV p-freeV q)
  let R₁ (k : ℝ) := Real.exp (-ε*k)*staticReflectionDensity d i (freeU p-freeV q) k
  let R₂ (k : ℝ) := Real.exp (-ε*k)*staticReflectionDensity d i (freeU q-freeV p) k
  have hD₁ : IntegrableOn D₁ (Ioi 0) := affineAbelSubtractedDensity_integrable hε _
  have hD₂ : IntegrableOn D₂ (Ioi 0) := affineAbelSubtractedDensity_integrable hε _
  have hR₁ : IntegrableOn R₁ (Ioi 0) := staticReflectionDensity_regulated_integrable d hi hε _
  have hR₂ : IntegrableOn R₂ (Ioi 0) := staticReflectionDensity_regulated_integrable d hi hε _
  change (((∫ k in Ioi (0:ℝ), D₁ k)+(∫ k in Ioi (0:ℝ), D₂ k))+
    ((∫ k in Ioi (0:ℝ), R₁ k)+(∫ k in Ioi (0:ℝ), R₂ k)))/(4*Real.pi) = _
  have hsum := integral_add (hD₁.add hD₂) (hR₁.add hR₂)
  simp only [Pi.add_apply] at hsum
  rw [← integral_add hD₁ hD₂, ← integral_add hR₁ hR₂, ← hsum, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with k hk
  exact (staticGroundDensity_split d hi hp hq hk ε).symm

end QG.Scalar.Barriers

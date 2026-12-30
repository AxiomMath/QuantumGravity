import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

/-! The radial kernel for the degree-two tensor primitive, with the exterior
part retained in the pairing. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

private def profilePrimitive (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, g s

private theorem profilePrimitive_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    HasDerivAt (profilePrimitive g) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
    (hg.stronglyMeasurableAtFilter volume (𝓝 r)) hg.continuousAt

private theorem profilePrimitive_div_sq_hasDerivAt {g : ℝ → ℝ}
    (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => profilePrimitive g s / s^2) (tensorT g r / r^2) r := by
  convert (profilePrimitive_hasDerivAt hg r).div ((hasDerivAt_id r).pow 2)
    (pow_ne_zero 2 hr.ne') using 1
  · rfl
  · unfold tensorT profilePrimitive
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr.ne']
    ring

private theorem profilePrimitive_div_cube_hasDerivAt {g : ℝ → ℝ}
    (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => profilePrimitive g s / s^3)
      (g r / r^3 - 3 * profilePrimitive g r / r^4) r := by
  convert (profilePrimitive_hasDerivAt hg r).div ((hasDerivAt_id r).pow 3)
    (pow_ne_zero 3 hr.ne') using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    field_simp [hr.ne']
    ring

/-- The compact Fourier profile obtained when the degree-two radial pairing
acts on the original tensor test through its whole-cone Volterra primitive. -/
def oddQuadrupoleRadialProfile (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r - 4*r^2 * ∫ s in Ioi r, g s / s^3

/-- At a finite radial cutoff, the exact discrepancy is the common primitive
at the cutoff multiplied by an explicit quadratic polynomial. -/
theorem scalarQuadrupoleRadialProfile_tensorT {g : ℝ → ℝ} (hg : Continuous g)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    scalarQuadrupoleRadialProfile R (tensorT g) r =
      g r - 4*r^2 * (∫ s in r..R, g s / s^3) +
        (6*r/R^2 - 8*r^2/R^3) * profilePrimitive g R := by
  have hs (s : ℝ) (hs : s ∈ uIcc r R) : 0 < s := by
    rw [uIcc_of_le hR] at hs
    exact hr.trans_le hs.1
  have hP : Continuous (profilePrimitive g) :=
    continuous_iff_continuousAt.mpr fun s => (profilePrimitive_hasDerivAt hg s).continuousAt
  have hne (s : ℝ) (hm : s ∈ uIcc r R) : s ≠ 0 := (hs s hm).ne'
  have hPower (n : ℕ) : ContinuousOn (fun s => s^n) (uIcc r R) := continuous_id.pow n |>.continuousOn
  have hG (n : ℕ) : IntervalIntegrable (fun s => g s / s^n) volume r R :=
    (hg.continuousOn.div (hPower n) (fun s hm => pow_ne_zero n (hne s hm))).intervalIntegrable
  have hP4 : IntervalIntegrable (fun s => profilePrimitive g s / s^4) volume r R :=
    (hP.continuousOn.div (hPower 4) (fun s hm => pow_ne_zero 4 (hne s hm))).intervalIntegrable
  have h2 : (∫ s in r..R, tensorT g s / s^2) =
      profilePrimitive g R / R^2 - profilePrimitive g r / r^2 := by
    have hc : ContinuousOn (fun s => tensorT g s / s^2) (uIcc r R) := by
      unfold tensorT
      exact (hg.continuousOn.sub ((continuousOn_const.div continuousOn_id hne).mul
        hP.continuousOn)).div (hPower 2) (fun s hm => pow_ne_zero 2 (hne s hm))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hm => profilePrimitive_div_sq_hasDerivAt hg (hs s hm)) hc.intervalIntegrable
  have h3 : (∫ s in r..R, g s / s^3 - 3 * (profilePrimitive g s / s^4)) =
      profilePrimitive g R / R^3 - profilePrimitive g r / r^3 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((hG 3).sub (hP4.const_mul 3))
    intro s hm
    simpa only [mul_div_assoc] using profilePrimitive_div_cube_hasDerivAt hg (hs s hm)
  rw [intervalIntegral.integral_sub (hG 3) (hP4.const_mul 3),
    intervalIntegral.integral_const_mul] at h3
  have hT3 : (∫ s in r..R, tensorT g s / s^3) =
      (∫ s in r..R, g s / s^3) - 2 * (∫ s in r..R, profilePrimitive g s / s^4) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hG 3) (hP4.const_mul 2)]
    apply intervalIntegral.integral_congr fun s hm => ?_
    unfold tensorT profilePrimitive
    field_simp [hne s hm]
  rw [scalarQuadrupoleRadialProfile, h2, hT3, tensorT]
  change _ - _ + _ - _ = _
  have hMoment : (∫ s in r..R, profilePrimitive g s / s^4) =
      ((∫ s in r..R, g s / s^3) - (profilePrimitive g R / R^3 -
        profilePrimitive g r / r^3)) / 3 := by linarith
  rw [hMoment]
  unfold profilePrimitive
  field_simp [hr.ne', (hr.trans_le hR).ne']
  ring

/-- For radii above the band the compact Fourier profile vanishes exactly.
The original tensor primitive still has its reciprocal exterior part. -/
theorem oddQuadrupoleRadialProfile_zero_above {g : ℝ → ℝ} {r b : ℝ}
    (hg : ∀ s ≥ b, g s = 0) (hr : b ≤ r) :
    oddQuadrupoleRadialProfile g r = 0 := by
  have hzero : (∫ s in Ioi r, g s / s^3) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun s hs => show g s / s^3 = (0 : ℝ) by rw [hg s (hr.trans hs.le), zero_div])]
    exact integral_zero _ _
  rw [oddQuadrupoleRadialProfile, hg r hr, hzero, mul_zero, sub_zero]

open private rayExp rayExp_hasDerivAt rayIntegral rayIntegral_zero
  rayMomentOne rayMomentOne_hasDerivAt rayMomentTwo rayMomentTwo_hasDerivAt
  quadrupole_moment_pairing from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

private def reciprocalKernelPrimitive (j : ℂ) (r : ℝ) : ℂ :=
  4 * rayMomentTwo j r / (r : ℂ)^3 - 3 * rayMomentOne j r / (r : ℂ)^2

private theorem reciprocalKernelPrimitive_hasDerivAt {j : ℂ} (hj : j ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (reciprocalKernelPrimitive j)
      ((rayExp j r + 6 * rayMomentOne j r / (r : ℂ)^2 -
        12 * rayMomentTwo j r / (r : ℂ)^3) / (r : ℂ)) r := by
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h2 := ((rayMomentTwo_hasDerivAt hj r).const_mul 4).div
    ((hasDerivAt_id' r).ofReal_comp.pow 3) (pow_ne_zero 3 hn)
  have h1 := ((rayMomentOne_hasDerivAt hj r).const_mul 3).div
    ((hasDerivAt_id' r).ofReal_comp.pow 2) (pow_ne_zero 2 hn)
  refine (h2.sub h1).congr_deriv ?_
  simp only [Complex.ofReal_one, Pi.pow_apply]
  field_simp [hn]
  ring

/-- Integration by parts on a finite segment with a collar of zero data at
the tip. The boundary price at its outer end is explicit. -/
theorem scalarQuadrupoleRadialCone_tensorT_cutoff_flux {j : ℂ} (hj : j ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (h0 : ∀ r ≤ a, g r = 0) :
    let K := reciprocalKernelPrimitive j
    (∫ r in a..R, deriv (scalarQuadrupoleRadialCone j) r * (tensorT g r : ℂ)) =
      (j^2 / 4) * ((∫ r in 0..R, rayExp j r *
        ((g r - 4*r^2 * (∫ s in r..R, g s / s^3)) : ℝ)) -
          2 * (profilePrimitive g R : ℂ) * K R) := by
  let E := rayExp j
  let J := rayMomentTwo j
  let K := reciprocalKernelPrimitive j
  let P := fun r => (profilePrimitive g r : ℂ)
  let A := fun r => E r + 6 * rayMomentOne j r / (r : ℂ)^2 - 12 * J r / (r : ℂ)^3
  let p := fun r => g r / r^3
  have hcG : Continuous (fun r => (g r : ℂ)) := Complex.continuous_ofReal.comp hg
  have hcE : Continuous E := continuous_iff_continuousAt.mpr fun r =>
    (rayExp_hasDerivAt j r).continuousAt
  have hcJ : Continuous J := continuous_iff_continuousAt.mpr fun r =>
    (rayMomentTwo_hasDerivAt hj r).continuousAt
  have hcJ₁ : Continuous (rayMomentOne j) := continuous_iff_continuousAt.mpr fun r =>
    (rayMomentOne_hasDerivAt hj r).continuousAt
  have hcP : Continuous P := continuous_iff_continuousAt.mpr fun r =>
    ((profilePrimitive_hasDerivAt hg r).ofReal_comp).continuousAt
  have hcR : Continuous (fun r : ℝ => (r : ℂ)) := Complex.continuous_ofReal
  have hapos (r : ℝ) (hr : r ∈ uIcc a R) : 0 < r := by
    rw [uIcc_of_le haR.le] at hr
    exact ha.trans_le hr.1
  have hne (r : ℝ) (hr : r ∈ uIcc a R) : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hapos r hr).ne'
  have hpow (n : ℕ) (r : ℝ) (hr : r ∈ uIcc a R) : (r : ℂ)^n ≠ 0 :=
    pow_ne_zero n (hne r hr)
  have hc2 : ContinuousOn (fun r => rayMomentOne j r / (r : ℂ)^2) (uIcc a R) :=
    hcJ₁.continuousOn.div (hcR.pow 2).continuousOn (hpow 2)
  have hc3 : ContinuousOn (fun r => J r / (r : ℂ)^3) (uIcc a R) :=
    hcJ.continuousOn.div (hcR.pow 3).continuousOn (hpow 3)
  have hcA : ContinuousOn A (uIcc a R) := by
    dsimp only [A]
    simp only [mul_div_assoc]
    exact (hcE.continuousOn.add ((continuousOn_const (c := (6 : ℂ))).mul hc2)).sub
      ((continuousOn_const (c := (12 : ℂ))).mul hc3)
  have hcK : ContinuousOn K (uIcc a R) := by
    change ContinuousOn (fun r => 4 * rayMomentTwo j r / (r : ℂ)^3 -
      3 * rayMomentOne j r / (r : ℂ)^2) (uIcc a R)
    simp only [mul_div_assoc]
    exact ((continuousOn_const (c := (4 : ℂ))).mul hc3).sub
      ((continuousOn_const (c := (3 : ℂ))).mul hc2)
  have hcD : ContinuousOn (fun r => A r / (r : ℂ)) (uIcc a R) :=
    hcA.div hcR.continuousOn hne
  have hPa : P a = 0 := by
    have h : profilePrimitive g a = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Eventually.of_forall fun r hr => h0 r ?_
      rw [uIoc_of_le ha.le] at hr
      exact hr.2
    simp [P, h]
  have hParts : (∫ r in a..R, P r * (A r / (r : ℂ))) =
      P R * K R - ∫ r in a..R, (g r : ℂ) * K r := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hcP.continuousOn hcK (fun r _ => (profilePrimitive_hasDerivAt hg r).ofReal_comp)
      (fun r hr => reciprocalKernelPrimitive_hasDerivAt hj
        (ha.trans (by simpa [min_eq_left haR.le] using hr.1))) (hcG.intervalIntegrable a R)
      hcD.intervalIntegrable, hPa, zero_mul, sub_zero]
  have hKernel (r : ℝ) (hr : 0 < r) :
      A r * (tensorT g r : ℂ) =
        ((g r : ℂ) * A r + 2 * ((g r : ℂ) * K r)) -
          2 * (((g r : ℂ) * K r) + P r * (A r / (r : ℂ))) := by
    unfold tensorT A P K profilePrimitive
    push_cast
    ring
  have hReduce (r : ℝ) : (g r : ℂ) * A r + 2 * ((g r : ℂ) * K r) =
      E r * (g r : ℂ) - 4 * ((p r : ℂ) * J r) := by
    unfold A K p reciprocalKernelPrimitive
    push_cast
    ring
  have hCut : (∫ r in a..R, E r * (g r : ℂ) - 4*((p r : ℂ) * J r)) =
      ∫ r in 0..R, E r * (g r : ℂ) - 4*((p r : ℂ) * J r) := by
    rw [intervalIntegral.integral_of_le haR.le, intervalIntegral.integral_of_le (ha.trans haR).le]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left ha.le)
    intro r hr
    have hra : r ≤ a := le_of_not_gt fun h => hr.2 ⟨h, hr.1.2⟩
    simp [p, h0 r hra]
  have hRadial : (∫ r in a..R, A r * (tensorT g r : ℂ)) =
      (∫ r in 0..R, E r * (g r : ℂ) - 4 * ((p r : ℂ) * J r)) -
        2 * (P R * K R) := by
    have hi1 : IntervalIntegrable (fun r => (g r : ℂ) * A r) volume a R :=
      (hcG.continuousOn.mul hcA).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r => (g r : ℂ) * K r) volume a R :=
      (hcG.continuousOn.mul hcK).intervalIntegrable
    have hi3 : IntervalIntegrable (fun r => P r * (A r / (r : ℂ))) volume a R :=
      (hcP.continuousOn.mul hcD).intervalIntegrable
    calc
      _ = ∫ r in a..R, ((g r : ℂ) * A r + 2 * ((g r : ℂ) * K r)) -
            2 * (((g r : ℂ) * K r) + P r * (A r / (r : ℂ))) := by
        apply intervalIntegral.integral_congr
        intro r hr
        exact hKernel r (hapos _ hr)
      _ = _ := by
        rw [intervalIntegral.integral_sub (hi1.add (hi2.const_mul 2))
          ((hi2.add hi3).const_mul 2), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hi2 hi3, hParts]
        simp_rw [hReduce]
        rw [hCut]
        ring
  have hpc : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).congr
      filter_upwards [gt_mem_nhds ha] with y hy
      simp [p, h0 _ hy.le]
    · exact hg.continuousAt.div (continuousAt_id.pow 3) (pow_ne_zero 3 hr)
  have hGc : Continuous (fun r => ∫ s in r..R, (p s : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have h := Complex.continuous_ofReal.comp hpc
    exact (intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable r R)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt
  have hJ0 : J 0 = 0 := by simp [J, rayMomentTwo, rayMomentOne, rayIntegral_zero]
  have hFourier : (∫ r in 0..R, E r * (g r : ℂ) - 4 * ((p r : ℂ) * J r)) =
      ∫ r in 0..R, E r * ((g r - 4*r^2 * (∫ s in r..R, g s / s^3)) : ℝ) := by
    have hi : IntervalIntegrable (fun r => E r * (g r : ℂ)) volume 0 R :=
      (hcE.mul hcG).intervalIntegrable 0 R
    have hpj : IntervalIntegrable (fun r => (p r : ℂ) * J r) volume 0 R :=
      ((Complex.continuous_ofReal.comp hpc).mul hcJ).intervalIntegrable 0 R
    have hiG : IntervalIntegrable
        (fun r => (∫ s in r..R, (p s : ℂ)) * ((r : ℂ)^2 * E r)) volume 0 R :=
      (hGc.mul ((hcR.pow 2).mul hcE)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_sub hi (hpj.const_mul 4), intervalIntegral.integral_const_mul,
      quadrupole_moment_pairing j R p hpc 2 J hJ0 (rayMomentTwo_hasDerivAt hj),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi (hiG.const_mul 4)]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    have hPcast : (∫ s in r..R, (p s : ℂ)) = ((∫ s in r..R, p s : ℝ) : ℂ) := by
      unfold intervalIntegral
      simp only [Complex.ofReal_sub]
      exact congrArg₂ (· - ·)
        (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioc r R)) (f := p))
        (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioc R r)) (f := p))
    rw [hPcast]
    change _ = E r * ((g r - 4*r^2 * (∫ s in r..R, p s) : ℝ) : ℂ)
    push_cast
    ring
  change _ = (j^2 / 4) * (_ - 2 * P R * K R)
  calc
    _ = (j^2 / 4) * ∫ r in a..R, A r * (tensorT g r : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r hr
      dsimp only
      rw [(scalarQuadrupoleRadialCone_hasDerivAt hj (hapos r hr)).deriv]
      dsimp only [A, J, E]
      ring
    _ = _ := by rw [hRadial, hFourier]; ring

end QG.Scalar.Laboratory

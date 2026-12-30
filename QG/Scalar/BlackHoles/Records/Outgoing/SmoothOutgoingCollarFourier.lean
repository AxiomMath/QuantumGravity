import QG.Canonical.BlackHoles.ReferenceShell
import QG.Canonical.RadialDelay
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Plancherel with the exact physical units of ReferenceShell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH ScalarModel.BH.Body QG.Canonical
open QG.Canonical.RadialDelay (Position)
open private toShell toShell_preserving curry from QG.Canonical.RadialDelay
open private profile_compact from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket

private def splitCoordinates (n : ℕ) : Position n ≃ᵐ Shell n :=
  ((MeasurableEquiv.toLp 2 (Fin n × Axis → ℝ)).symm.trans (curry n)).trans
    (MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.toLp 2 (Axis → ℝ))

private def toShellLinear (n : ℕ) : Position n ≃L[ℝ] Shell n :=
  (LinearEquiv.ofBijective
    ({ toFun := toShell
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Position n →ₗ[ℝ] Shell n)
    (splitCoordinates n).bijective).toContinuousLinearEquiv

private theorem shell_integral {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : Shell n → F) :
    (∫ z : Position n, f (toShell z)) = ∫ k, f k :=
  (toShell_preserving n).integral_comp (splitCoordinates n).measurableEmbedding f

private theorem shell_inner {n : ℕ} (z x : Position n) :
    ⟪z, x⟫_ℝ = ∑ i : Fin n, ⟪toShell z i, toShell x i⟫_ℝ := by
  simp only [PiLp.inner_apply, toShell]
  exact Fintype.sum_prod_type _

private theorem phase_coefficient_smooth (c : Constants) (b : Radius) {g : Shell 8 → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (haway : ∀ k ∈ tsupport g, ∀ i, k i ≠ 0) :
    ContDiff ℝ ∞ (ReferenceShell.coefficient c b g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k ∈ tsupport g
  · have he : ContDiffAt ℝ ∞ (energy c) k := by
      unfold energy frequency
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.mul ((contDiff_apply ℝ Space3 i).contDiffAt.norm ℝ (haway k hk i))
    have harg := ((contDiffAt_const (c := b.b)).mul (he.pow 2)).div_const 2
    have hcis : ContDiff ℝ ∞ cis := by
      unfold cis
      exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact (hcis.contDiffAt.comp k harg).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k hg.contDiffAt)
  · apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ)))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hk] with l hl
    simp [ReferenceShell.coefficient, image_eq_zero_of_notMem_tsupport hl]

/-- Full Plancherel on the original position integral, including the exact
physical Fourier scaling. -/
theorem position_integral_eq (c : Constants) (b : Radius) {g : Shell 8 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (haway : ∀ k ∈ tsupport g, ∀ i, k i ≠ 0) :
    (∫ y, ‖ReferenceShell.position c b g y‖ ^ 2) = ∫ k, (g k) ^ 2 := by
  let f (z : Position 8) := ReferenceShell.coefficient c b g (toShell z)
  have hf : ContDiff ℝ ∞ f :=
    (phase_coefficient_smooth c b hg haway).comp (toShellLinear 8).contDiff
  have hgc' : HasCompactSupport (fun k => (g k : ℂ)) :=
    hgc.comp_left Complex.ofReal_zero
  have hfc : HasCompactSupport f := by
    have hcc : HasCompactSupport (ReferenceShell.coefficient c b g) := hgc'.mul_left
    exact hcc.comp_homeomorph (toShellLinear 8).toHomeomorph
  let F : 𝓢(Position 8, ℂ) := hfc.toSchwartzMap hf
  have hnorm (z : Position 8) : ‖F z‖ ^ 2 = (g (toShell z)) ^ 2 := by
    change ‖ReferenceShell.coefficient c b g (toShell z)‖ ^ 2 = _
    rw [ReferenceShell.coefficient, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let r : ℝ := c.length / (2 * Real.pi)
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)) (by positivity)
  have hdim : Module.finrank ℝ (Position 8) = 24 := by
    simp [Position, finrank_euclideanSpace, Axis]
  have hposition (z : Position 8) :
      ReferenceShell.position c b g (toShell z) = ((r ^ 12 : ℝ) : ℂ) * 𝓕 F (-(r • z)) := by
    unfold ReferenceShell.position
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    congr 1
    rw [← shell_integral
      (fun k : Shell 8 => cis (c.length * ∑ j, ⟪k j,toShell z j⟫_ℝ) * ReferenceShell.coefficient c b g k)]
    apply integral_congr_ae
    filter_upwards with k
    change cis (c.length * ∑ j, ⟪toShell k j,toShell z j⟫_ℝ) * f k =
      Complex.exp (↑(-2 * Real.pi * ⟪k, -(r • z)⟫_ℝ) * Complex.I) * f k
    rw [← shell_inner, inner_neg_right, real_inner_smul_right]
    have hr' : 2 * Real.pi * r = c.length := by dsimp [r]; field_simp [Real.pi_ne_zero]
    have harg : -2 * Real.pi * -(r * ⟪k,z⟫_ℝ) = c.length * ⟪k,z⟫_ℝ := by
      rw [← hr']
      ring
    rw [harg, cis, mul_comm Complex.I]
  rw [← shell_integral (fun y : Shell 8 => ‖ReferenceShell.position c b g y‖ ^ 2)]
  simp_rw [hposition, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr.le _), mul_pow]
  rw [integral_const_mul]
  have hchange := Measure.integral_comp_smul (volume : Measure (Position 8))
    (fun z : Position 8 => ‖𝓕 F z‖ ^ 2) (-r)
  simp only [hdim, neg_smul, smul_eq_mul] at hchange
  rw [neg_pow, show (-1 : ℝ) ^ 24 = 1 by norm_num, one_mul] at hchange
  have hpos : 0 ≤ (r ^ 24)⁻¹ := inv_nonneg.mpr (pow_nonneg hr.le _)
  rw [abs_of_nonneg hpos] at hchange
  rw [hchange, SchwartzMap.integral_norm_sq_fourier, ← mul_assoc, ← pow_mul]
  norm_num
  rw [mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  simp_rw [hnorm]
  exact shell_integral (fun k : Shell 8 => g k ^ 2)

/-- The centered scalar profile supplies the regularity required by the
canonical Plancherel identity. -/
theorem position_integral_profile (c : Constants) (b : Radius) {m δ s α : ℝ}
    (hδ : 0 < δ) (hm : δ < m / 8) (hs : 0 < s) :
    let g := fun k : Shell 8 => α * profile c m δ (s⁻¹ • k)
    (∫ y, ‖ReferenceShell.position c b g y‖ ^ 2) = ∫ k, (g k) ^ 2 := by
  dsimp only
  let g := fun k : Shell 8 => α * profile c m δ (s⁻¹ • k)
  change (∫ y, ‖ReferenceShell.position c b g y‖ ^ 2) = ∫ k, (g k) ^ 2
  apply position_integral_eq
  · exact contDiff_const.mul ((profile_smooth c hδ hm).comp (contDiff_id.const_smul s⁻¹))
  · exact ((profile_compact c hδ).comp_smul (inv_ne_zero hs.ne')).mul_left
  · intro k hk i hi
    have hc : Continuous (fun u : Shell 8 => frequency c ((s⁻¹ • u) i)) := by
      change Continuous (fun u : Shell 8 => c.length * ‖s⁻¹ • u i‖)
      fun_prop
    have hk0 : frequency c ((s⁻¹ • k) i) < m/8 - δ := by
      rw [Pi.smul_apply, hi, smul_zero, frequency, norm_zero, mul_zero]
      linarith
    have hn := hc.continuousAt (isOpen_Iio.mem_nhds hk0)
    have he : g =ᶠ[𝓝 k] (fun _ => 0) := by
      filter_upwards [hn] with u hu
      change α * profile c m δ (s⁻¹ • u) = 0
      by_cases h : profile c m δ (s⁻¹ • u) = 0
      · simp [h]
      · have hlow := (abs_lt.mp ((profile_support hδ h).1 i)).1
        exact False.elim (by linarith only [show frequency c ((s⁻¹ • u) i) < m/8 - δ from hu, hlow])
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hk


open QG.Scalar.Binding

/-- A physical unit eight-scalar wave has unit canonical position integral,
with no additional normalization after the quadratic phase. -/
theorem position_integral_unit_wave {c : Constants} {b : Radius} (x : Realized c)
    {v : x.H.E} {g : Shell 8 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (haway : ∀ k ∈ tsupport g, ∀ i, k i ≠ 0) (hunit : ‖v‖ = 1)
    (hz : ∀ j, j ≠ 8 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave 8 v =ᵐ[volume] vacancyScalarSector (ReferenceShell.coefficient c b g)) :
    (∫ y, ‖ReferenceShell.position c b g y‖ ^ 2) = 1 := by
  rw [position_integral_eq c b hg hgc haway]
  have he := congrArg Complex.re (vacancyFock_pairing x.F hw hw hz)
  rw [inner_self_eq_norm_sq_to_K, QG.Scalar.Scattering.sectorInner_diag_re] at he
  have hnorm (k : Shell 8) : ‖ReferenceShell.coefficient c b g k‖ ^ 2 = (g k) ^ 2 := by
    rw [ReferenceShell.coefficient, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hscalar (k : Shell 8) :
      (∑ σ, ‖vacancyScalarSector (ReferenceShell.coefficient c b g) k σ‖ ^ 2) = (g k) ^ 2 := by
    simpa [vacancyScalarSector, apply_ite] using hnorm k
  simp_rw [hscalar] at he
  simpa [hunit] using he.symm

end QG.Scalar.Records.SmoothOutgoingHard

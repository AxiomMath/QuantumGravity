import QG.Canonical.RegularSlices
import QG.Canonical.BlackHoles.RegularFlow
import QG.Boson.AmpSpace
import QG.Canonical.StrongFields
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The oscillatory multiplier in Lebesgue L² and its spatial derivatives. -/

noncomputable section
open Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical ContDiff

namespace QG.Scalar.Geometry

open ScalarModel

abbrev FourierLp := Lp ℂ 2 (volume : Measure Space3)

private theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_remainder (t : ℝ) : ‖cis t - 1 - (t : ℂ)*Complex.I‖ ≤ 3*‖t‖^2 := by
  have hn : ‖(t : ℂ) * Complex.I‖ = ‖t‖ := by simp
  by_cases h : ‖t‖ ≤ 1
  · have hs := Complex.norm_exp_sub_one_sub_id_le (hn.symm ▸ h)
    rw [hn] at hs
    have hbound : ‖t‖^2 ≤ 3*‖t‖^2 := by nlinarith [sq_nonneg ‖t‖]
    simpa only [cis, mul_comm Complex.I] using hs.trans hbound
  · calc
      _ ≤ ‖cis t - 1‖ + ‖(t : ℂ)*Complex.I‖ := norm_sub_le _ _
      _ ≤ ‖cis t‖ + ‖(1 : ℂ)‖ + ‖(t : ℂ)*Complex.I‖ :=
        add_le_add_left (norm_sub_le _ _) _
      _ ≤ 3*‖t‖^2 := by
        rw [cis_norm, norm_one, hn]
        have ht : 1 < ‖t‖ := lt_of_not_ge h
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (norm_nonneg t)]

/-- The L² multiplier for the phase at a spatial point. -/
def fourierKernel (w : Space3 → ℂ) (x : Space3) : FourierLp :=
  if h : MemLp (fun k => cis ⟪k,x⟫_ℝ * w k) 2 volume then h.toLp _ else 0

private theorem kernel_memLp {w : Space3 → ℂ} (hw : MemLp w 2 volume) (x : Space3) :
    MemLp (fun k => cis ⟪k,x⟫_ℝ * w k) 2 volume := by
  have hmeas : Continuous (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by unfold cis; fun_prop
  refine hw.mono (hmeas.aestronglyMeasurable.mul hw.aestronglyMeasurable) (.of_forall fun k => ?_)
  simp only [norm_mul, cis_norm, one_mul, le_refl]

theorem fourierKernel_ae {w : Space3 → ℂ} (hw : MemLp w 2 volume) (x : Space3) :
    (fourierKernel w x : Space3 → ℂ) =ᵐ[volume] fun k => cis ⟪k,x⟫_ℝ * w k := by
  rw [fourierKernel, dite_eq_left (kernel_memLp hw x)]
  exact (kernel_memLp hw x).coeFn_toLp

theorem fourierKernel_norm {w : Space3 → ℂ} (hw : MemLp w 2 volume) (x : Space3) :
    ‖fourierKernel w x‖ = ‖hw.toLp w‖ := by
  have h : ∀ᵐ k ∂volume, ‖fourierKernel w x k‖ = ‖hw.toLp w k‖ := by
    filter_upwards [fourierKernel_ae hw x, hw.coeFn_toLp] with k h1 h2
    simp only [h1, h2, norm_mul, cis_norm, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono (fun _ hk => hk.le)))
    (Lp.norm_le_norm_of_ae_le (h.mono (fun _ hk => hk.ge)))

def moment (j : ℕ) (w : Space3 → ℂ) : Space3 → ℂ := fun k => ‖k‖^j • w k

private theorem moment_zero (w : Space3 → ℂ) : moment 0 w = w := by
  funext k
  simp [moment]

def derivWeight (i : Axis) (w : Space3 → ℂ) : Space3 → ℂ :=
  fun k => (k i : ℂ) * Complex.I * w k

private theorem derivWeight_memLp {w : Space3 → ℂ} {j : ℕ} (hw : MemLp w 2 volume)
    (h : MemLp (moment (j+1) w) 2 volume) (i : Axis) : MemLp (moment j (derivWeight i w)) 2 volume := by
  have hc : Continuous (fun k : Space3 => (k i : ℂ) * Complex.I) := by fun_prop
  refine h.mono ((measurable_norm.pow_const j).aestronglyMeasurable.smul
    (hc.aestronglyMeasurable.mul hw.aestronglyMeasurable)) (.of_forall fun k => ?_)
  simp only [moment, derivWeight, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _), pow_succ,
    Real.norm_of_nonneg (norm_nonneg k)]
  have hk : ‖k i‖ ≤ ‖k‖ := PiLp.norm_apply_le k i
  calc
    ‖k‖ ^ j * (‖k i‖ * ‖w k‖) ≤ ‖k‖ ^ j * (‖k‖ * ‖w k‖) := by gcongr
    _ = (‖k‖ ^ j * ‖k‖) * ‖w k‖ := (mul_assoc _ _ _).symm

private theorem derivWeight_memLp_zero {w : Space3 → ℂ} (hw : MemLp w 2 volume)
    (h : MemLp (moment 1 w) 2 volume) (i : Axis) : MemLp (derivWeight i w) 2 volume := by
  simpa only [moment_zero] using derivWeight_memLp hw h i

private def kernelDeriv (w : Space3 → ℂ) (x : Space3) : Space3 →L[ℝ] FourierLp :=
  ∑ i : Axis, (EuclideanSpace.proj i).smulRight (fourierKernel (derivWeight i w) x)

private theorem kernelDeriv_ae {w : Space3 → ℂ} (hw : MemLp w 2 volume)
    (h : MemLp (moment 1 w) 2 volume) (x u : Space3) :
    (kernelDeriv w x u : Space3 → ℂ) =ᵐ[volume]
      fun k => cis ⟪k,x⟫_ℝ * (⟪k,u⟫_ℝ : ℂ) * Complex.I * w k := by
  have hs : (kernelDeriv w x u : Space3 → ℂ) =ᵐ[volume]
      fun k => ∑ i : Axis, u i • fourierKernel (derivWeight i w) x k := by
    simp only [kernelDeriv, sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj]
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => Lp.coeFn_smul (u i) _)
  apply hs.trans
  have hd : ∀ᵐ k ∂volume, ∀ i : Axis,
      fourierKernel (derivWeight i w) x k = cis ⟪k,x⟫_ℝ * derivWeight i w k :=
    ae_all_iff.mpr fun i => fourierKernel_ae (derivWeight_memLp_zero hw h i) x
  filter_upwards [hd] with k hk
  simp only [hk, derivWeight, Complex.real_smul, PiLp.inner_apply, RCLike.inner_apply',
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem kernelRemainder {w : Space3 → ℂ} (hw : MemLp w 2 volume)
    (h1 : MemLp (moment 1 w) 2 volume) (h2 : MemLp (moment 2 w) 2 volume) (x u : Space3) :
    ‖fourierKernel w (x+u) - fourierKernel w x - kernelDeriv w x u‖ ≤
      3 * ‖u‖^2 * ‖h2.toLp _‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hs := ((Lp.coeFn_sub (fourierKernel w (x+u) - fourierKernel w x) (kernelDeriv w x u)).trans
    ((Lp.coeFn_sub (fourierKernel w (x+u)) (fourierKernel w x)).sub (kernelDeriv_ae hw h1 x u)))
  filter_upwards [hs, fourierKernel_ae hw (x+u), fourierKernel_ae hw x, h2.coeFn_toLp] with k hs hxu hx h2k
  simp only [hs, Pi.sub_apply, hxu, hx, h2k, inner_add_right, cis_add, moment, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) 2)]
  have he : cis ⟪k,x⟫_ℝ * cis ⟪k,u⟫_ℝ * w k - cis ⟪k,x⟫_ℝ * w k -
      cis ⟪k,x⟫_ℝ * (⟪k,u⟫_ℝ : ℂ) * Complex.I * w k =
      cis ⟪k,x⟫_ℝ * (cis ⟪k,u⟫_ℝ - 1 - (⟪k,u⟫_ℝ : ℂ)*Complex.I) * w k := by ring
  rw [he, norm_mul, norm_mul, cis_norm, one_mul]
  calc
    _ ≤ 3 * ‖⟪k,u⟫_ℝ‖^2 * ‖w k‖ := mul_le_mul_of_nonneg_right (cis_remainder _) (norm_nonneg _)
    _ ≤ 3 * (‖k‖ * ‖u‖)^2 * ‖w k‖ := by gcongr; exact norm_inner_le_norm k u
    _ = 3 * ‖u‖^2 * (‖k‖^2 * ‖w k‖) := by ring

private theorem kernel_hasFDerivAt {w : Space3 → ℂ} (hw : MemLp w 2 volume)
    (h1 : MemLp (moment 1 w) 2 volume) (h2 : MemLp (moment 2 w) 2 volume) (x : Space3) :
    HasFDerivAt (fourierKernel w) (kernelDeriv w x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound (3 * ‖h2.toLp _‖) (?_ : ∀ᶠ u in 𝓝 (0 : Space3),
    ‖fourierKernel w (x+u) - fourierKernel w x - kernelDeriv w x u‖ ≤
      (3 * ‖h2.toLp _‖) * ‖‖u‖^2‖)).trans_isLittleO (isLittleO_norm_pow_id one_lt_two)
  exact Eventually.of_forall fun u => by
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖u‖), mul_right_comm] using kernelRemainder hw h1 h2 x u

theorem kernel_contDiff {w : Space3 → ℂ} (n : ℕ)
    (hw : ∀ j ≤ n+2, MemLp (moment j w) 2 volume) : ContDiff ℝ n (fourierKernel w) := by
  induction n generalizing w with
  | zero =>
    have h0 : MemLp w 2 volume := by simpa only [moment_zero] using hw 0 (by omega)
    exact contDiff_zero.mpr (continuous_iff_continuousAt.2 fun x =>
      (kernel_hasFDerivAt h0 (hw 1 (by omega)) (hw 2 (by omega)) x).continuousAt)
  | succ n ih =>
    have h0 : MemLp w 2 volume := by simpa only [moment_zero] using hw 0 (by omega)
    have hd (x : Space3) := kernel_hasFDerivAt h0 (hw 1 (by omega)) (hw 2 (by omega)) x
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (fourierKernel w) = kernelDeriv w := funext fun x => (hd x).fderiv
    rw [he]
    unfold kernelDeriv
    apply ContDiff.sum
    intro i _
    have hi : ContDiff ℝ n (fourierKernel (derivWeight i w)) :=
      ih (fun j hj => derivWeight_memLp h0 (hw (j+1) (by omega)) i)
    exact contDiff_const.smulRight hi


private def momentumDecay (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

private theorem momentumDecay_memLp : MemLp momentumDecay 2 volume := by
  have hm : Measurable momentumDecay := by unfold momentumDecay; fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine h.congr (Eventually.of_forall fun k => ?_)
  simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2), Real.rpow_two, momentumDecay, inv_pow]

private def localInvNorm (k : Space3) : ℝ := if ‖k‖ < 1 then ‖k‖⁻¹ else 0

private theorem localInvNorm_memLp : MemLp localInvNorm 2 volume := by
  have hm : Measurable localInvNorm :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_norm.inv
      measurable_const
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hball : IntegrableOn (fun k : Space3 => (‖k‖⁻¹)^2) (Metric.ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by norm_num [Space3])
      (by norm_num [Space3]) _ (by fun_prop)
    exact Eventually.of_forall fun k => by
      simp [Real.rpow_neg (norm_nonneg k), inv_pow]
  have heq : (fun k => localInvNorm k ^ 2) =
      (Metric.ball (0 : Space3) 1).indicator (fun k => (‖k‖⁻¹)^2) := by
    funext k
    by_cases hk : ‖k‖ < 1 <;> simp [localInvNorm, Set.indicator, Metric.mem_ball, dist_zero_right, hk]
  rw [heq]
  exact hball.integrable_indicator measurableSet_ball

/-- The infrared position factor in the specified inverse Fourier reconstruction. -/
def positionFourierWeight (k : Space3) : ℂ := ((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ)⁻¹

/-- The momentum factor in the specified inverse Fourier reconstruction. -/
def velocityFourierWeight (_ : Space3) : ℂ := -Complex.I / Real.sqrt 2

private theorem position_weight_memLp :
    MemLp (fun k : Space3 => ‖positionFourierWeight k‖ * momentumDecay k) 2 volume := by
  refine (momentumDecay_memLp.add localInvNorm_memLp).mono (by
    unfold positionFourierWeight momentumDecay; fun_prop) (Eventually.of_forall fun k => ?_)
  have hd : 0 < momentumDecay k := by unfold momentumDecay; positivity
  have hd₁ : momentumDecay k ≤ 1 := by
    unfold momentumDecay
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  have hs : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  have hn : 0 ≤ ‖k‖⁻¹ := inv_nonneg.mpr (norm_nonneg k)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hd.le), positionFourierWeight, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg k)), mul_inv_rev,
    Pi.add_apply, Real.norm_of_nonneg (add_nonneg hd.le (by unfold localInvNorm; split <;> positivity))]
  calc
    ‖k‖⁻¹ * (Real.sqrt 2)⁻¹ * momentumDecay k ≤ ‖k‖⁻¹ * momentumDecay k :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn (inv_le_one_of_one_le₀ hs)) hd.le
    _ ≤ momentumDecay k + localInvNorm k := by
      by_cases hk : ‖k‖ < 1
      · rw [localInvNorm, ite_eq_left hk]
        exact (mul_le_of_le_one_right hn hd₁).trans (le_add_of_nonneg_left hd.le)
      · rw [localInvNorm, ite_eq_right hk, add_zero]
        exact mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ (le_of_not_gt hk))

private theorem velocity_weight_memLp :
    MemLp (fun k : Space3 => ‖velocityFourierWeight k‖ * momentumDecay k) 2 volume :=
  momentumDecay_memLp.const_mul ‖-Complex.I / Real.sqrt 2‖

/-- Divide by the weight used to define the stored Fourier coordinates. -/
def energyFourierWeight (m : ℕ) (w : Space3 → ℂ) (k : Space3) : ℂ :=
  (bracket k ^ m)⁻¹ • w k

private theorem weighted_moment_memLp {w : Space3 → ℂ} (hw : Measurable w)
    (hd : MemLp (fun k => ‖w k‖ * momentumDecay k) 2 volume) {j m : ℕ} (hjm : j+2 ≤ m) :
    MemLp (moment j (energyFourierWeight m w)) 2 volume := by
  have hm : Measurable (moment j (energyFourierWeight m w)) := by
    unfold moment energyFourierWeight bracket
    fun_prop
  refine hd.mono hm.aestronglyMeasurable (.of_forall fun k => ?_)
  have hb : 0 < bracket k := by unfold bracket; positivity
  have hbk : ‖k‖ ≤ bracket k := by unfold bracket; exact Real.le_sqrt_of_sq_le (by linarith)
  have hb1 : 1 ≤ bracket k := by unfold bracket; exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  have hsq : bracket k ^ 2 = 1 + ‖k‖^2 := Real.sq_sqrt (by positivity)
  have hpow : ‖k‖^j * bracket k ^ 2 ≤ bracket k ^ m := by
    calc
      ‖k‖^j * bracket k ^ 2 ≤ bracket k ^ j * bracket k ^ 2 := by gcongr
      _ = bracket k ^ (j+2) := (pow_add _ _ _).symm
      _ ≤ bracket k ^ m := pow_le_pow_right₀ hb1 hjm
  have hratio : ‖k‖^j * (bracket k ^ m)⁻¹ ≤ (bracket k ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ (pow_pos hb _) (pow_pos hb _)).2 (by simpa only [one_mul] using hpow)
  have hdn : 0 ≤ ‖w k‖ * momentumDecay k := by unfold momentumDecay; positivity
  change ‖moment j (energyFourierWeight m w) k‖ ≤ ‖‖w k‖ * momentumDecay k‖
  rw [Real.norm_of_nonneg hdn]
  simp only [moment, energyFourierWeight, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) j),
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le m)),
    ← mul_assoc, momentumDecay, ← hsq]
  exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans (by rw [mul_comm])

private theorem positionWeightedMoments {j m : ℕ} (h : j+2 ≤ m) :
    MemLp (moment j (energyFourierWeight m positionFourierWeight)) 2 volume :=
  weighted_moment_memLp (by unfold positionFourierWeight; fun_prop) position_weight_memLp h

private theorem velocityWeightedMoments {j m : ℕ} (h : j+2 ≤ m) :
    MemLp (moment j (energyFourierWeight m velocityFourierWeight)) 2 volume :=
  weighted_moment_memLp measurable_const velocity_weight_memLp h

private def reflectLp : FourierLp →L[ℝ] FourierLp := by
  let hneg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  let addMap : FourierLp →+ FourierLp := Lp.compMeasurePreserving (fun k : Space3 => -k) hneg
  let linMap : FourierLp →ₗ[ℝ] FourierLp := {
    addMap with
    map_smul' := fun r f => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (r • f) hneg,
        hneg.quasiMeasurePreserving.ae (Lp.coeFn_smul r f), Lp.coeFn_smul r (addMap f),
        Lp.coeFn_compMeasurePreserving f hneg] with k h1 h2 h3 h4
      exact h1.trans (h2.trans (h3.trans (congrArg (r • ·) h4)).symm) }
  refine linMap.mkContinuous 1 (fun f => ?_)
  change ‖addMap f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact (Lp.norm_compMeasurePreserving f hneg).le

private theorem reflectLp_ae (u : FourierLp) :
    ⇑(reflectLp u) =ᵐ[volume] fun k => u (-k) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

private def mateLp : FourierLp →L[ℝ] FourierLp :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume ∘L reflectLp

private theorem mateLp_ae (u : FourierLp) : ⇑(mateLp u) =ᵐ[volume] fun k => conj (u (-k)) := by
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (reflectLp u)).trans
    ((reflectLp_ae u).mono fun k hk => by
      change Complex.conjCLE (reflectLp u k) = conj (u (-k))
      rw [hk]
      rfl)

private def lpMultiply : FourierLp →L[ℝ] FourierLp →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).lpPairing volume 2 2

private theorem lpMultiply_eq (u v : FourierLp) : lpMultiply u v = ∫ k, u k * v k :=
  (ContinuousLinearMap.mul ℝ ℂ).lpPairing_eq_integral u v


open QG.Canonical.BH.RegularFlow (Phase coordinates)

def fourierSlot (sign : ℝ) (i : Component) : Phase →L[ℝ] FourierLp :=
  (ContinuousLinearMap.id ℝ FourierLp + sign • mateLp) ∘L ContinuousLinearMap.proj i

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => bracket k ^ m • y k i := by
  simp only [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

theorem fourierSlot_ae {m : ℕ} {y : Amp} (hy : X m y) (sign : ℝ) (i : Component) :
    ⇑(fourierSlot sign i (coordinates m y)) =ᵐ[volume]
      fun k => bracket k ^ m • (y k i + sign • realMate y k i) := by
  let u := coordinates m y i
  have hm : ⇑(mateLp u) =ᵐ[volume] fun k => bracket k ^ m • realMate y k i := by
    apply (mateLp_ae u).trans
    have hn := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (coordinates_ae hy i)
    filter_upwards [hn] with k hk
    simp only [u, hk, bracket, norm_neg, Complex.real_smul, map_mul, Complex.conj_ofReal, realMate]
  have ha := (Lp.coeFn_add u (sign • mateLp u)).trans ((coordinates_ae hy i).add
    ((Lp.coeFn_smul sign (mateLp u)).trans (hm.const_smul sign)))
  have he : (fun k => bracket k ^ m • y k i + sign • (bracket k ^ m • realMate y k i)) =
      fun k => bracket k ^ m • (y k i + sign • realMate y k i) := by
    funext k
    simp only [smul_add, smul_smul]
    rw [mul_comm sign (bracket k ^ m)]
  change ⇑(u + sign • mateLp u) =ᵐ[volume] _
  rw [← he]
  exact ha

private def fourierNormalization : ℝ := (2 * Real.pi) ^ (-3/2 : ℝ)

private def fourierEval (w : Space3 → ℂ) (B : Phase →L[ℝ] FourierLp) (x : Space3) :
    Phase →L[ℝ] ℝ :=
  (fourierNormalization • Complex.reCLM) ∘L (lpMultiply (fourierKernel w x)) ∘L B

private theorem fourierEval_norm {w : Space3 → ℂ} (hw : MemLp w 2 volume)
    (B : Phase →L[ℝ] FourierLp) (x : Space3) : ‖fourierEval w B x‖ ≤
      ‖fourierNormalization • Complex.reCLM‖ * (‖lpMultiply‖ * ‖hw.toLp w‖) * ‖B‖ := by
  unfold fourierEval
  calc
    _ ≤ (‖fourierNormalization • Complex.reCLM‖ * ‖lpMultiply (fourierKernel w x)‖) * ‖B‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ _ := by
      rw [← fourierKernel_norm hw x]
      gcongr
      exact lpMultiply.le_opNorm _

private theorem fourierEval_coordinates {w : Space3 → ℂ} {m : ℕ} {y : Amp} (hy : X m y)
    (hw : MemLp (energyFourierWeight m w) 2 volume) (sign : ℝ) (i : Component) (x : Space3) :
    fourierEval (energyFourierWeight m w) (fourierSlot sign i) x (coordinates m y) =
      inverseReal (fun k => w k * (y k i + sign • realMate y k i)) x := by
  have he : lpMultiply (fourierKernel (energyFourierWeight m w) x) (fourierSlot sign i (coordinates m y)) =
      ∫ k, cis ⟪k,x⟫_ℝ * (w k * (y k i + sign • realMate y k i)) := by
    rw [lpMultiply_eq]
    apply integral_congr_ae
    filter_upwards [fourierKernel_ae hw x, fourierSlot_ae hy sign i] with k hk hb
    have hne : ((bracket k ^ m : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero m (show bracket k ≠ 0 by unfold bracket; positivity))
    rw [hk, hb]
    simp only [energyFourierWeight, Complex.real_smul, Complex.ofReal_inv]
    calc
      _ = cis ⟪k,x⟫_ℝ * (((bracket k ^ m : ℝ) : ℂ)⁻¹ * ((bracket k ^ m : ℝ) : ℂ)) *
          (w k * (y k i + (sign : ℂ) * realMate y k i)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hne, mul_one]
  exact congrArg (fun z : ℂ => fourierNormalization * z.re) he

/-- Pointwise position reconstruction on the stored weighted Fourier coordinates. -/
def positionEvaluation (m : ℕ) (i : Component) (x : Space3) : Phase →L[ℝ] ℝ :=
  fourierEval (energyFourierWeight m positionFourierWeight) (fourierSlot 1 i) x

/-- Pointwise velocity reconstruction on the stored weighted Fourier coordinates. -/
def velocityEvaluation (m : ℕ) (i : Component) (x : Space3) : Phase →L[ℝ] ℝ :=
  fourierEval (energyFourierWeight m velocityFourierWeight) (fourierSlot (-1) i) x

theorem positionEvaluation_eq {m : ℕ} {y : Amp} (hm : 2 ≤ m) (hy : X m y)
    (i : Component) (x : Space3) : positionEvaluation m i x (coordinates m y) = position y i x := by
  have hw : MemLp (energyFourierWeight m positionFourierWeight) 2 volume := by
    simpa only [moment_zero] using positionWeightedMoments (j := 0) hm
  rw [positionEvaluation, fourierEval_coordinates hy hw]
  simp only [one_smul, positionFourierWeight, position, div_eq_mul_inv]
  congr 2
  funext k
  exact mul_comm _ _

theorem velocityEvaluation_eq {m : ℕ} {y : Amp} (hm : 2 ≤ m) (hy : X m y)
    (i : Component) (x : Space3) : velocityEvaluation m i x (coordinates m y) = velocity y i x := by
  have hw : MemLp (energyFourierWeight m velocityFourierWeight) 2 volume := by
    simpa only [moment_zero] using velocityWeightedMoments (j := 0) hm
  rw [velocityEvaluation, fourierEval_coordinates hy hw]
  simp only [neg_one_smul, ← sub_eq_add_neg, velocityFourierWeight, velocity, div_eq_mul_inv]
  congr 2
  funext k
  ring

private theorem fourierEvaluation_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : Space3 → ℂ} {n : ℕ} {z : P → Phase} {O : Set P} (B : Phase →L[ℝ] FourierLp)
    (hw : ∀ j ≤ n+2, MemLp (moment j w) 2 volume) (hz : ContDiffOn ℝ n z O) :
    ContDiffOn ℝ n (fun p : P × Space3 => fourierEval w B p.2 (z p.1)) (O ×ˢ Set.univ) := by
  have hk : ContDiff ℝ n (fun p : P × Space3 => lpMultiply (fourierKernel w p.2)) :=
    lpMultiply.contDiff.comp ((kernel_contDiff n hw).comp contDiff_snd)
  have hd : ContDiffOn ℝ n (fun p : P × Space3 => B (z p.1)) (O ×ˢ Set.univ) :=
    B.contDiff.comp_contDiffOn (hz.comp contDiff_fst.contDiffOn fun _ hp => hp.1)
  exact (fourierNormalization • Complex.reCLM).contDiff.comp_contDiffOn (hk.contDiffOn.clm_apply hd)

/-- A smooth time family in every weighted coordinate space reconstructs a
jointly smooth position field on its actual time domain. -/
theorem position_contDiffOn_of_coordinates {I : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ t ∈ I, SmoothEnergy (f t)) (hz : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I)
    (i : Component) : ContDiffOn ℝ ∞ (fun p : Four => position (f p.1) i p.2) (I ×ˢ Set.univ) := by
  apply contDiffOn_infty.mpr
  intro n
  have h := fourierEvaluation_contDiffOn (n := n) (fourierSlot 1 i)
    (w := energyFourierWeight (n+4) positionFourierWeight)
    (fun j hj => positionWeightedMoments (by omega : j + 2 ≤ n + 4)) ((hz (n+4)).of_le (by simp))
  exact h.congr (fun p hp => (positionEvaluation_eq (by omega : 2 ≤ n+4) (hf p.1 hp.1 (n+4)) i p.2).symm)

/-- The analogous time and space regularity for the actual velocity field. -/
theorem velocity_contDiffOn_of_coordinates {I : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ t ∈ I, SmoothEnergy (f t)) (hz : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I)
    (i : Component) : ContDiffOn ℝ ∞ (fun p : Four => velocity (f p.1) i p.2) (I ×ˢ Set.univ) := by
  apply contDiffOn_infty.mpr
  intro n
  have h := fourierEvaluation_contDiffOn (n := n) (fourierSlot (-1) i)
    (w := energyFourierWeight (n+4) velocityFourierWeight)
    (fun j hj => velocityWeightedMoments (by omega : j + 2 ≤ n + 4)) ((hz (n+4)).of_le (by simp))
  exact h.congr (fun p hp => (velocityEvaluation_eq (by omega : 2 ≤ n+4) (hf p.1 hp.1 (n+4)) i p.2).symm)


def spatialWeight (a : List Axis) (w : Space3 → ℂ) : Space3 → ℂ :=
  a.foldr derivWeight w

private theorem spatialWeight_memLp {w : Space3 → ℂ} {a : List Axis} {j : ℕ}
    (hw : ∀ l ≤ j + a.length, MemLp (moment l w) 2 volume) :
    MemLp (moment j (spatialWeight a w)) 2 volume := by
  induction a generalizing j with
  | nil => exact hw j (by simp)
  | cons i a ih =>
    apply derivWeight_memLp
    · change MemLp (spatialWeight a w) 2 volume
      rw [← moment_zero (spatialWeight a w)]
      exact ih (fun l hl => hw l (by simp only [List.length_cons]; omega))
    · exact ih (fun l hl => hw l (by simp only [List.length_cons]; omega))

private theorem kernelDeriv_axis (w : Space3 → ℂ) (x : Space3) (i : Axis) :
    kernelDeriv w x (axis i) = fourierKernel (derivWeight i w) x := by
  simp only [kernelDeriv, sum_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, axis, EuclideanSpace.single, PiLp.single_apply]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem fourierEval_partialD {w : Space3 → ℂ}
    (hw : ∀ j ≤ 2, MemLp (moment j w) 2 volume) (B : Phase →L[ℝ] FourierLp) (p : Phase) (i : Axis) :
    partialD (fun x => fourierEval w B x p) i = fun x => fourierEval (derivWeight i w) B x p := by
  let L : FourierLp →L[ℝ] ℝ := (fourierNormalization • Complex.reCLM) ∘L lpMultiply.flip (B p)
  funext x
  have h0 : MemLp w 2 volume := by simpa only [moment_zero] using hw 0 (by omega)
  have hd := L.hasFDerivAt.comp x (kernel_hasFDerivAt h0 (hw 1 (by omega)) (hw 2 le_rfl) x)
  change fderiv ℝ (fun x => L (fourierKernel w x)) x (axis i) = L (fourierKernel (derivWeight i w) x)
  rw [show fderiv ℝ (fun x => L (fourierKernel w x)) x = L ∘L kernelDeriv w x from hd.fderiv]
  rw [ContinuousLinearMap.comp_apply, kernelDeriv_axis]

private theorem fourierEval_spatialDerivative {w : Space3 → ℂ} (a : List Axis)
    (hw : ∀ j ≤ a.length + 2, MemLp (moment j w) 2 volume) (B : Phase →L[ℝ] FourierLp) (p : Phase) :
    spatialDerivative (fun x => fourierEval w B x p) a = fun x => fourierEval (spatialWeight a w) B x p := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative _ a) i = _
    rw [ih (fun j hj => hw j (by simp only [List.length_cons]; omega))]
    exact fourierEval_partialD (fun j hj => spatialWeight_memLp (fun l hl => hw l (by
      simp only [List.length_cons]; omega))) B p i

theorem spatialWeight_energyFourierWeight (m : ℕ) (w : Space3 → ℂ) (a : List Axis) :
    spatialWeight a (energyFourierWeight m w) = energyFourierWeight m (spatialWeight a w) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change derivWeight i (spatialWeight a (energyFourierWeight m w)) =
      energyFourierWeight m (derivWeight i (spatialWeight a w))
    rw [ih]
    funext k
    simp only [derivWeight, energyFourierWeight, Complex.real_smul]
    ring

/-- Evaluate an ordered spatial derivative of position from the weighted Fourier data. -/
def positionDerivativeEvaluation (m : ℕ) (a : List Axis) (i : Component) (x : Space3) :
    Phase →L[ℝ] ℝ :=
  fourierEval (spatialWeight a (energyFourierWeight m positionFourierWeight)) (fourierSlot 1 i) x

/-- Evaluate an ordered spatial derivative of velocity from the weighted Fourier data. -/
def velocityDerivativeEvaluation (m : ℕ) (a : List Axis) (i : Component) (x : Space3) :
    Phase →L[ℝ] ℝ :=
  fourierEval (spatialWeight a (energyFourierWeight m velocityFourierWeight)) (fourierSlot (-1) i) x

private theorem positionDerivativeEvaluation_eq_of_moments {m : ℕ} {a : List Axis} {y : Amp}
    (hy : SmoothEnergy y)
    (hw : MemLp (spatialWeight a (energyFourierWeight m positionFourierWeight)) 2 volume)
    (i : Component) (x : Space3) : positionDerivativeEvaluation m a i x (coordinates m y) =
      spatialDerivative (position y i) a x := by
  set M := a.length + 4 with hM
  have he (r : Space3) : positionEvaluation M i r (coordinates M y) = position y i r :=
    positionEvaluation_eq (by omega) (hy M) i r
  have hd := congrFun (fourierEval_spatialDerivative a
    (w := energyFourierWeight M positionFourierWeight)
    (fun j hj => positionWeightedMoments (by omega : j+2 ≤ M)) (fourierSlot 1 i) (coordinates M y)) x
  change spatialDerivative (fun r => positionEvaluation M i r (coordinates M y)) a x =
    positionDerivativeEvaluation M a i x (coordinates M y) at hd
  rw [funext he] at hd
  rw [hd]
  unfold positionDerivativeEvaluation
  rw [spatialWeight_energyFourierWeight m] at hw
  rw [spatialWeight_energyFourierWeight m, spatialWeight_energyFourierWeight M]
  have hMlp : MemLp (energyFourierWeight M (spatialWeight a positionFourierWeight)) 2 volume := by
    rw [← spatialWeight_energyFourierWeight]
    rw [← moment_zero (spatialWeight a (energyFourierWeight M positionFourierWeight))]
    exact spatialWeight_memLp (fun l hl => positionWeightedMoments (by omega : l+2 ≤ M))
  rw [fourierEval_coordinates (hy m) hw, fourierEval_coordinates (hy M) hMlp]

private theorem velocityDerivativeEvaluation_eq_of_moments {m : ℕ} {a : List Axis} {y : Amp}
    (hy : SmoothEnergy y)
    (hw : MemLp (spatialWeight a (energyFourierWeight m velocityFourierWeight)) 2 volume)
    (i : Component) (x : Space3) : velocityDerivativeEvaluation m a i x (coordinates m y) =
      spatialDerivative (velocity y i) a x := by
  set M := a.length + 4 with hM
  have he (r : Space3) : velocityEvaluation M i r (coordinates M y) = velocity y i r :=
    velocityEvaluation_eq (by omega) (hy M) i r
  have hd := congrFun (fourierEval_spatialDerivative a
    (w := energyFourierWeight M velocityFourierWeight)
    (fun j hj => velocityWeightedMoments (by omega : j+2 ≤ M)) (fourierSlot (-1) i) (coordinates M y)) x
  change spatialDerivative (fun r => velocityEvaluation M i r (coordinates M y)) a x =
    velocityDerivativeEvaluation M a i x (coordinates M y) at hd
  rw [funext he] at hd
  rw [hd]
  unfold velocityDerivativeEvaluation
  rw [spatialWeight_energyFourierWeight m] at hw
  rw [spatialWeight_energyFourierWeight m, spatialWeight_energyFourierWeight M]
  have hMlp : MemLp (energyFourierWeight M (spatialWeight a velocityFourierWeight)) 2 volume := by
    rw [← spatialWeight_energyFourierWeight]
    rw [← moment_zero (spatialWeight a (energyFourierWeight M velocityFourierWeight))]
    exact spatialWeight_memLp (fun l hl => velocityWeightedMoments (by omega : l+2 ≤ M))
  rw [fourierEval_coordinates (hy m) hw, fourierEval_coordinates (hy M) hMlp]

theorem positionDerivativeEvaluation_eq {m : ℕ} {a : List Axis} {y : Amp} (hm : a.length + 2 ≤ m)
    (hy : SmoothEnergy y) (i : Component) (x : Space3) :
    positionDerivativeEvaluation m a i x (coordinates m y) = spatialDerivative (position y i) a x := by
  apply positionDerivativeEvaluation_eq_of_moments hy _ i x
  rw [← moment_zero (spatialWeight a (energyFourierWeight m positionFourierWeight))]
  exact spatialWeight_memLp (fun l hl => positionWeightedMoments (by omega : l+2 ≤ m))

theorem velocityDerivativeEvaluation_eq {m : ℕ} {a : List Axis} {y : Amp} (hm : a.length + 2 ≤ m)
    (hy : SmoothEnergy y) (i : Component) (x : Space3) :
    velocityDerivativeEvaluation m a i x (coordinates m y) = spatialDerivative (velocity y i) a x := by
  apply velocityDerivativeEvaluation_eq_of_moments hy _ i x
  rw [← moment_zero (spatialWeight a (energyFourierWeight m velocityFourierWeight))]
  exact spatialWeight_memLp (fun l hl => velocityWeightedMoments (by omega : l+2 ≤ m))


/-- The position derivative is reconstructed from its exact ordered Fourier multiplier. -/
theorem positionDerivative_spectrum {m : ℕ} {a : List Axis} {y : Amp} (hm : a.length + 2 ≤ m)
    (hy : SmoothEnergy y) (i : Component) :
    MemLp (energyFourierWeight m (spatialWeight a positionFourierWeight)) 2 volume ∧
      spatialDerivative (position y i) a =
        inverseReal (fun k => spatialWeight a positionFourierWeight k * (y k i + (1 : ℝ) • realMate y k i)) := by
  have h : MemLp (energyFourierWeight m (spatialWeight a positionFourierWeight)) 2 volume := by
    rw [← spatialWeight_energyFourierWeight, ← moment_zero (spatialWeight a (energyFourierWeight m positionFourierWeight))]
    exact spatialWeight_memLp (fun l hl => positionWeightedMoments (by omega : l + 2 ≤ m))
  refine ⟨h, funext fun x => ?_⟩
  rw [← positionDerivativeEvaluation_eq hm hy, positionDerivativeEvaluation, spatialWeight_energyFourierWeight]
  exact fourierEval_coordinates (hy m) h 1 i x

/-- The velocity derivative is reconstructed from its exact ordered Fourier multiplier. -/
theorem velocityDerivative_spectrum {m : ℕ} {a : List Axis} {y : Amp} (hm : a.length + 2 ≤ m)
    (hy : SmoothEnergy y) (i : Component) :
    MemLp (energyFourierWeight m (spatialWeight a velocityFourierWeight)) 2 volume ∧
      spatialDerivative (velocity y i) a =
        inverseReal (fun k => spatialWeight a velocityFourierWeight k * (y k i + (-1 : ℝ) • realMate y k i)) := by
  have h : MemLp (energyFourierWeight m (spatialWeight a velocityFourierWeight)) 2 volume := by
    rw [← spatialWeight_energyFourierWeight, ← moment_zero (spatialWeight a (energyFourierWeight m velocityFourierWeight))]
    exact spatialWeight_memLp (fun l hl => velocityWeightedMoments (by omega : l + 2 ≤ m))
  refine ⟨h, funext fun x => ?_⟩
  rw [← velocityDerivativeEvaluation_eq hm hy, velocityDerivativeEvaluation, spatialWeight_energyFourierWeight]
  exact fourierEval_coordinates (hy m) h (-1) i x

private theorem position_first_moment_memLp :
    MemLp (moment 1 (energyFourierWeight 2 positionFourierWeight)) 2 volume := by
  have hm : Measurable (moment 1 (energyFourierWeight 2 positionFourierWeight)) := by
    unfold moment energyFourierWeight positionFourierWeight bracket
    fun_prop
  refine momentumDecay_memLp.mono hm.aestronglyMeasurable (.of_forall fun k => ?_)
  have hsq : bracket k ^ 2 = 1 + ‖k‖^2 := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ momentumDecay k := by unfold momentumDecay; positivity
  have h := inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  have hk : ‖k‖ * ‖k‖⁻¹ ≤ 1 := by
    by_cases he : ‖k‖ = 0
    · simp [he]
    · simp [he]
  change ‖moment 1 (energyFourierWeight 2 positionFourierWeight) k‖ ≤ ‖momentumDecay k‖
  rw [Real.norm_of_nonneg hd]
  have hbr : ‖(1 + ‖k‖ ^ 2 : ℝ)‖ = (1 + ‖k‖ ^ 2 : ℝ) := Real.norm_of_nonneg (by positivity)
  simp only [moment, energyFourierWeight, positionFourierWeight, norm_smul, pow_one, hsq,
    Real.norm_of_nonneg (norm_nonneg k), norm_inv, hbr,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg k)),
    mul_inv_rev]
  calc
    ‖k‖ * (momentumDecay k * (‖k‖⁻¹ * (Real.sqrt 2)⁻¹)) =
        momentumDecay k * ((‖k‖ * ‖k‖⁻¹) * (Real.sqrt 2)⁻¹) := by ring
    _ ≤ momentumDecay k * (1 * 1) := by gcongr
    _ = momentumDecay k := by simp

private theorem position_gradient_weight_memLp (j : Axis) :
    MemLp (spatialWeight [j] (energyFourierWeight 2 positionFourierWeight)) 2 volume :=
  derivWeight_memLp_zero (by simpa only [moment_zero] using positionWeightedMoments (j := 0) (m := 2) le_rfl)
    position_first_moment_memLp j

/-- One spatial position derivative already has a bounded point evaluation on X₂.
The derivative factor absorbs the infrared singularity. -/
theorem positionGradientEvaluation_eq {y : Amp} (hy : SmoothEnergy y)
    (j : Axis) (i : Component) (x : Space3) :
    positionDerivativeEvaluation 2 [j] i x (coordinates 2 y) = partialD (position y i) j x :=
  positionDerivativeEvaluation_eq_of_moments hy (position_gradient_weight_memLp j) i x

theorem fourierSlot_norm (sign : ℝ) (i : Component) : ‖fourierSlot sign i‖ ≤ 1 + ‖sign‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hm : ‖mateLp (u i)‖ ≤ ‖u i‖ := by
    calc
      ‖mateLp (u i)‖ ≤ ‖reflectLp (u i)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [mateLp_ae (u i), reflectLp_ae (u i)] with k hm hr
        simp only [hm, hr, Complex.norm_conj, le_refl]
      _ = ‖u i‖ := Lp.norm_compMeasurePreserving _ (Measure.measurePreserving_neg volume)
  change ‖u i + sign • mateLp (u i)‖ ≤ (1 + ‖sign‖) * ‖u‖
  calc
    _ ≤ ‖u i‖ + ‖sign‖ * ‖mateLp (u i)‖ := by rw [← norm_smul]; exact norm_add_le _ _
    _ ≤ ‖u‖ + ‖sign‖ * ‖u‖ := add_le_add (norm_le_pi_norm _ _)
      (mul_le_mul_of_nonneg_left (hm.trans (norm_le_pi_norm _ _)) (norm_nonneg _))
    _ = _ := by ring

private theorem fourierEval_bound {w : Space3 → ℂ} (hw : MemLp w 2 volume) (sign : ℝ) :
    ∃ K > (0 : ℝ), ∀ i x, ‖fourierEval w (fourierSlot sign i) x‖ ≤ K := by
  let K := ‖fourierNormalization • Complex.reCLM‖ * (‖lpMultiply‖ * ‖hw.toLp w‖) * (1 + ‖sign‖)
  refine ⟨K+1, by dsimp [K]; positivity, fun i x => ?_⟩
  exact (fourierEval_norm hw _ x).trans ((mul_le_mul_of_nonneg_left (fourierSlot_norm _ _)
    (by positivity)).trans (le_add_of_nonneg_right zero_le_one))

/-- For every admissible weight, the norms of the position derivative readings
are bounded independently of position and polarization. -/
theorem positionDerivativeEvaluation_bound {m : ℕ} {a : List Axis} (hm : a.length + 2 ≤ m) :
    ∃ K > (0 : ℝ), ∀ i x, ‖positionDerivativeEvaluation m a i x‖ ≤ K := by
  have h : MemLp (spatialWeight a (energyFourierWeight m positionFourierWeight)) 2 volume := by
    rw [← moment_zero (spatialWeight a (energyFourierWeight m positionFourierWeight))]
    exact spatialWeight_memLp (fun l hl => positionWeightedMoments (by omega : l+2 ≤ m))
  exact fourierEval_bound h 1

/-- The uniform operator bound for velocity and its ordered spatial derivatives. -/
theorem velocityDerivativeEvaluation_bound {m : ℕ} {a : List Axis} (hm : a.length + 2 ≤ m) :
    ∃ K > (0 : ℝ), ∀ i x, ‖velocityDerivativeEvaluation m a i x‖ ≤ K := by
  have h : MemLp (spatialWeight a (energyFourierWeight m velocityFourierWeight)) 2 volume := by
    rw [← moment_zero (spatialWeight a (energyFourierWeight m velocityFourierWeight))]
    exact spatialWeight_memLp (fun l hl => velocityWeightedMoments (by omega : l+2 ≤ m))
  exact fourierEval_bound h (-1)

theorem positionGradientEvaluation_bound (j : Axis) :
    ∃ K > (0 : ℝ), ∀ i x, ‖positionDerivativeEvaluation 2 [j] i x‖ ≤ K :=
  fourierEval_bound (position_gradient_weight_memLp j) 1

/-- The stored weighted coordinate norm is bounded by the physical energy norm. -/
theorem coordinates_norm_le_xNorm {m : ℕ} {y : Amp} (hy : X m y) :
    ‖coordinates m y‖ ≤ xNorm m y := by
  rw [xNorm, ← QG.Boson.ampLp_norm hy]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coordinates_ae hy i, QG.Boson.frameRep_ampLp hy] with k hc hf
  rw [hc]
  have he := congrFun hf i
  change (QG.Boson.ampLp (xWeight m y) k).ofLp i = bracket k ^ m • y k i at he
  rw [← he]
  exact PiLp.norm_apply_le _ i

/-- X₂ uniformly controls the position, its first spatial derivatives and the
velocity pointwise, with the reconstruction's exact infrared weight. -/
theorem pointwiseFields_xNorm_two : ∃ K > (0 : ℝ), ∀ y, SmoothEnergy y → ∀ i x,
    ‖position y i x‖ + ‖velocity y i x‖ + ∑ j : Axis, ‖partialD (position y i) j x‖ ≤ K * xNorm 2 y := by
  obtain ⟨A, hA, hp⟩ := positionDerivativeEvaluation_bound (m := 2) (a := []) (by decide)
  obtain ⟨B, hB, hv⟩ := velocityDerivativeEvaluation_bound (m := 2) (a := []) (by decide)
  choose G hG hg using positionGradientEvaluation_bound
  have hsum : 0 ≤ ∑ j : Axis, G j := Finset.sum_nonneg fun j _ => (hG j).le
  refine ⟨A+B+∑ j : Axis, G j, by linarith, fun y hy i x => ?_⟩
  have hc := coordinates_norm_le_xNorm (hy 2)
  have hread {L : Phase →L[ℝ] ℝ} {K : ℝ} (hK : ‖L‖ ≤ K) :
      ‖L (coordinates 2 y)‖ ≤ K * xNorm 2 y :=
    (L.le_opNorm _).trans (mul_le_mul hK hc (norm_nonneg _) ((norm_nonneg L).trans hK))
  have hpos : ‖position y i x‖ ≤ A * xNorm 2 y := by
    rw [← positionEvaluation_eq le_rfl (hy 2) i x]
    exact hread (hp i x)
  have hvel : ‖velocity y i x‖ ≤ B * xNorm 2 y := by
    rw [← velocityEvaluation_eq le_rfl (hy 2) i x]
    exact hread (hv i x)
  have hgrad (j : Axis) : ‖partialD (position y i) j x‖ ≤ G j * xNorm 2 y := by
    rw [← positionGradientEvaluation_eq hy j i x]
    exact hread (hg j i x)
  calc
    _ ≤ A * xNorm 2 y + B * xNorm 2 y + ∑ j : Axis, G j * xNorm 2 y := by
      gcongr
      exact hgrad _
    _ = _ := by rw [← Finset.sum_mul]; ring

end QG.Scalar.Geometry

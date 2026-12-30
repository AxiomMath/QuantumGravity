import QG.Scalar.BlackHoles.Binding.Pressure.PressureFockCounts
import QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricFourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The exact exterior cutoffs and the reference loss on the bounded hard count. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical ComplexConjugate ComplexOrder ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Geometry QG.Scalar.Records
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureFourierThreshold
open QG.Scalar.Binding.PressureSymmetricCounts QG.Scalar.Binding.PressureFockCounts

namespace QG.Scalar.Binding.PressureExteriorReference

open private multiply multiply_ae exterior_measurable exterior_bound from QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold
open private pull_left_nonneg pull_left_mono sandwich_nonneg from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private orderedProduct_total from QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts

/-- The sharp scalar band in the Fourier coordinates `k = R • k_ph`. -/
def hardBand (R : ℝ) : Set Space3 := {k | 0.08 * R ^ 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 0.17 * R ^ 2}

theorem hardBand_physical {R : ℝ} (hR : 0 < R) (k : Space3) :
    R • k ∈ hardBand R ↔ 0.08 * R ≤ ‖k‖ ∧ ‖k‖ ≤ 0.17 * R := by
  change (0.08 * R ^ 2 ≤ ‖R • k‖ ∧ ‖R • k‖ ≤ 0.17 * R ^ 2) ↔ _
  rw [norm_smul, Real.norm_of_nonneg hR.le, show 0.08 * R ^ 2 = R * (0.08 * R) by ring,
    show 0.17 * R ^ 2 = R * (0.17 * R) by ring, mul_le_mul_iff_right₀ hR,
    mul_le_mul_iff_right₀ hR]

theorem hardBand_measurable (R : ℝ) : MeasurableSet (hardBand R) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const) |>.measurableSet

theorem hardBand_volume_lt_top (R : ℝ) : volume (hardBand R) < ∞ := by
  refine (measure_mono (t := Metric.closedBall (0 : Space3) (0.17 * R ^ 2)) ?_).trans_lt
    measure_closedBall_lt_top
  intro k hk
  simpa only [Metric.mem_closedBall, dist_zero_right] using hk.2

private def taperProfile (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 0.06 ^ 2) / (0.08 ^ 2 - 0.06 ^ 2)) *
    Real.smoothTransition ((0.20 ^ 2 - s) / (0.20 ^ 2 - 0.17 ^ 2))

/-- The smooth momentum taper has a fixed profile in `k / R²`. -/
def taper (R : ℝ) (k : Space3) : ℝ := taperProfile (‖k‖ ^ 2 / R ^ 4)

theorem taper_smooth (R : ℝ) (n : ℕ∞) : ContDiff ℝ n (taper R) := by
  have hNorm : ContDiff ℝ n (fun x : Space3 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold taper taperProfile
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp
      (((hNorm.div_const _).sub contDiff_const).div_const _)
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (hNorm.div_const _)).div_const _)

private theorem taper_continuous (R : ℝ) : Continuous (taper R) :=
  (taper_smooth R 0).continuous

theorem taper_Icc (R : ℝ) (k : Space3) : taper R k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold taper taperProfile
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  refine (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans ?_
  rw [one_mul]
  exact Real.smoothTransition.le_one _

private theorem scaled_norm_sq_le {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (k : Space3) :
    ‖k‖ ^ 2 / R ^ 4 ≤ a ^ 2 ↔ ‖k‖ ≤ a * R ^ 2 := by
  rw [div_le_iff₀ (pow_pos hR _), show a ^ 2 * R ^ 4 = (a * R ^ 2) ^ 2 by ring]
  exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (sq_nonneg _))

private theorem le_scaled_norm_sq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (k : Space3) :
    a ^ 2 ≤ ‖k‖ ^ 2 / R ^ 4 ↔ a * R ^ 2 ≤ ‖k‖ := by
  rw [le_div_iff₀ (pow_pos hR _), show a ^ 2 * R ^ 4 = (a * R ^ 2) ^ 2 by ring]
  exact sq_le_sq₀ (mul_nonneg ha (sq_nonneg _)) (norm_nonneg _)

theorem taper_one_on_band {R : ℝ} (hR : 0 < R) {k : Space3} (hk : k ∈ hardBand R) :
    taper R k = 1 := by
  have h₁ := (le_scaled_norm_sq hR (by norm_num : (0 : ℝ) ≤ 0.08) k).mpr hk.1
  have h₂ := (scaled_norm_sq_le hR (by norm_num : (0 : ℝ) ≤ 0.17) k).mpr hk.2
  unfold taper taperProfile
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).mpr (by linarith)), one_mul]

theorem taper_support {R : ℝ} (hR : 0 < R) :
    tsupport (taper R) ⊆ {k : Space3 | 0.06 * R ^ 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 0.20 * R ^ 2} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro k hk
  change taper R k ≠ 0 at hk
  constructor
  · by_contra hh
    have hu := (scaled_norm_sq_le hR (by norm_num : (0 : ℝ) ≤ 0.06) k).mpr (le_of_not_ge hh)
    apply hk
    unfold taper taperProfile
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) (by norm_num)), zero_mul]
  · by_contra hh
    have hu := (le_scaled_norm_sq hR (by norm_num : (0 : ℝ) ≤ 0.20) k).mpr (le_of_not_ge hh)
    apply hk
    unfold taper taperProfile
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) (by norm_num)), mul_zero]

/-- The spatial exterior cutoff is zero through radius 4 and one from 5. -/
def cutoff (x : Space3) : ℝ := Real.smoothTransition ((‖x‖ ^ 2 - 16) / 9)

theorem cutoff_smooth (n : ℕ∞) : ContDiff ℝ n cutoff := by
  have hNorm : ContDiff ℝ n (fun x : Space3 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp ((hNorm.sub contDiff_const).div_const _)

private theorem cutoff_continuous : Continuous cutoff := (cutoff_smooth 0).continuous

theorem cutoff_Icc (x : Space3) : cutoff x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_zero {x : Space3} (hx : ‖x‖ ≤ 4) : cutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by norm_num)

theorem cutoff_one {x : Space3} (hx : 5 ≤ ‖x‖) : cutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (by norm_num)).mpr (by nlinarith [norm_nonneg x])

theorem cutoff_one_off_ball :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Space3) 5 → cutoff x = 1 := by
  exact Eventually.of_forall fun x hx => cutoff_one (le_of_lt
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx))

private theorem realMultiplier_measurable {m : Space3 → ℝ} (hm : Measurable m) :
    Measurable (fun p => (m p : ℂ)) := Complex.continuous_ofReal.measurable.comp hm

private theorem realMultiplier_bound {m : Space3 → ℝ} (hm : ∀ p, m p ∈ Set.Icc 0 1) (p : Space3) :
    ‖(m p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (hm p).1]
  exact (hm p).2

private def realMultiplier {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, m p ∈ Set.Icc 0 1) : FourierLp →L[ℂ] FourierLp :=
  multiply (realMultiplier_measurable hm) (realMultiplier_bound hb)

private theorem realMultiplier_ae {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, m p ∈ Set.Icc 0 1) (f : FourierLp) :
    ⇑(realMultiplier hm hb f : FourierLp) =ᵐ[volume] fun p => (m p : ℂ) * f p :=
  multiply_ae (realMultiplier_measurable hm) (realMultiplier_bound hb) f

private theorem realMultiplier_gram {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, m p ∈ Set.Icc 0 1) : 0 ≤ realMultiplier hm hb := by
  let q := fun p => Real.sqrt (m p)
  have hqm : Measurable q := Real.continuous_sqrt.measurable.comp hm
  have hqb (p : Space3) : q p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr (hb p).2⟩
  let A := realMultiplier hqm hqb
  have hEq : A.adjoint.comp A = realMultiplier hm hb := by
    ext1 f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(A g : FourierLp), (A f : FourierLp)⟫_ℂ =
      ⟪(g : FourierLp), (realMultiplier hm hb f : FourierLp)⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [realMultiplier_ae hqm hqb g, realMultiplier_ae hqm hqb f,
      realMultiplier_ae hm hb f] with p hg hf hm'
    change ⟪(A g : FourierLp) p, (A f : FourierLp) p⟫_ℂ =
      ⟪(g : FourierLp) p, (realMultiplier hm hb f : FourierLp) p⟫_ℂ
    rw [hg, hf, hm', RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hq : (q p : ℂ) * (q p : ℂ) = (m p : ℂ) := by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hb p).1]
    linear_combination f p * conj (g p) * hq
  rw [← hEq]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)

/-- Multiplication by the exact momentum taper. -/
def beta (R : ℝ) : FourierLp →L[ℂ] FourierLp :=
  realMultiplier (taper_continuous R).measurable (taper_Icc R)

theorem beta_ae (R : ℝ) (f : FourierLp) :
    ⇑(beta R f : FourierLp) =ᵐ[volume] fun k => (taper R k : ℂ) * f k :=
  realMultiplier_ae _ _ f

theorem beta_nonneg (R : ℝ) : 0 ≤ beta R := realMultiplier_gram _ _

theorem beta_selfAdjoint (R : ℝ) : IsSelfAdjoint (beta R) :=
  IsSelfAdjoint.of_nonneg (beta_nonneg R)

theorem beta_square_le_one (R : ℝ) : beta R * beta R ≤ 1 := by
  let m := fun p => 1 - taper R p ^ 2
  have hm : Measurable m :=
    measurable_const.sub ((taper_continuous R).measurable.pow_const _)
  have hb (p : Space3) : m p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (taper_Icc R p).1 (taper_Icc R p).2),
      sub_le_self _ (sq_nonneg _)⟩
  apply sub_nonneg.mp
  have hEq : (1 : FourierLp →L[ℂ] FourierLp) - beta R * beta R = realMultiplier hm hb := by
    ext1 f
    let f₀ : FourierLp := f
    change f₀ - beta R (beta R f₀) = (realMultiplier hm hb f₀ : FourierLp)
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub f₀ (beta R (beta R f₀)), beta_ae R (beta R f₀), beta_ae R f₀,
      realMultiplier_ae hm hb f₀] with p hsub hββ hβ hm'
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hββ, hβ, hm']
    simp only [m, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  rw [hEq]
  exact realMultiplier_gram hm hb

theorem beta_fixes_band {R : ℝ} (hR : 0 < R)
    (v : (bandSpace (hardBand R) (hardBand_measurable R)).E) :
    beta R (bandInclusion (hardBand R) (hardBand_measurable R) v) =
      (bandInclusion (hardBand R) (hardBand_measurable R) v : FourierLp) := by
  apply Lp.ext
  filter_upwards [beta_ae R (bandInclusion (hardBand R) (hardBand_measurable R) v),
    bandInclusion_support (hardBand R) (hardBand_measurable R) v] with k hb hz
  rw [hb]
  by_cases hk : k ∈ hardBand R
  · simp [taper_one_on_band hR hk]
  · simp [hz hk]

theorem band_mul_beta {R : ℝ} (hR : 0 < R) :
    let V : Iso (bandSpace (hardBand R) (hardBand_measurable R)) ambientSpace :=
      bandInclusion (hardBand R) (hardBand_measurable R)
    projector V * (show Op ambientSpace from beta R) = projector V := by
  let V : Iso (bandSpace (hardBand R) (hardBand_measurable R)) ambientSpace :=
    bandInclusion (hardBand R) (hardBand_measurable R)
  have h : (show Op ambientSpace from beta R) * projector V = projector V := by
    ext1 f
    change beta R (V (V.toContinuousLinearMap.adjoint f)) = V (V.toContinuousLinearMap.adjoint f)
    exact beta_fixes_band hR _
  have hJ : IsSelfAdjoint (projector V) :=
    (ContinuousLinearMap.isPositive_self_comp_adjoint V.toContinuousLinearMap).isSelfAdjoint
  let β : Op ambientSpace := beta R
  have hβ : IsSelfAdjoint β := beta_selfAdjoint R
  change β * projector V = projector V at h
  change projector V * β = projector V
  simpa only [star_mul, hβ.star_eq, hJ.star_eq] using congrArg star h

def exterior : Op ambientSpace := exteriorMask cutoff_continuous.measurable cutoff_Icc

theorem exterior_contraction : 0 ≤ exterior ∧ exterior ≤ 1 :=
  exteriorMask_positive_contraction _ _

/-- The tapered angular exterior generator on one scalar leg. -/
def oneBodyExterior (R : ℝ) : Op ambientSpace :=
  let β : Op ambientSpace := beta R
  β * exterior * β

theorem oneBodyExterior_contraction (R : ℝ) :
    0 ≤ oneBodyExterior R ∧ oneBodyExterior R ≤ 1 := by
  let β : Op ambientSpace := beta R
  have hβ : IsSelfAdjoint β := beta_selfAdjoint R
  have hb : β * β ≤ 1 := beta_square_le_one R
  refine ⟨hβ.conjugate_nonneg exterior_contraction.1, ?_⟩
  exact (hβ.conjugate_le_conjugate exterior_contraction.2).trans
    (by simpa only [mul_one] using hb)

/-- A one-particle comparison wave supported through radius four lies
in the kernel of the un-tapered transported exterior multiplier. -/
theorem exterior_eq_zero_of_interior (f : FourierLp)
    (hf : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Space3) 4 → inverseAngular f x = 0) :
    exterior f = 0 := by
  unfold exterior exteriorMask
  let hm := exterior_measurable cutoff_continuous.measurable
  let hb := exterior_bound cutoff_Icc
  have he : multiply hm hb (inverseAngular f) = 0 := by
    apply Lp.ext
    filter_upwards [multiply_ae hm hb (inverseAngular f), hf,
      Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with x hmul hfx hzero
    rw [hmul, hzero]
    by_cases hx : x ∈ Metric.closedBall (0 : Space3) 4
    · simp [cutoff_zero (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)]
    · simp [hfx hx]
  change inverseAngular.adjoint (multiply hm hb (inverseAngular f)) = 0
  rw [he, map_zero]

private instance : CompleteSpace exterior.ker := exterior.isClosed_ker.completeSpace_coe

/-- The one-body projection onto the kernel of the transported exterior cutoff.
In particular it fixes waves supported in the interior ball after the angular
inverse Fourier transform. -/
def interiorLegProjection : Op ambientSpace := exterior.ker.starProjection

theorem interiorLegProjection_fixes (f : FourierLp)
    (hf : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Space3) 4 → inverseAngular f x = 0) :
    interiorLegProjection f = f :=
  Submodule.starProjection_eq_self_iff.mpr (exterior_eq_zero_of_interior f hf)

private theorem exterior_mul_interiorLegProjection : exterior * interiorLegProjection = 0 := by
  ext1 f
  exact exterior.ker.starProjection_apply_mem f

section Tensor

variable {H K G : Hilbert} (T : TensorModel H)

private theorem tensorOperator_mul' {S : Split H K G} (A C : Op H) (B D : Op K) :
    tensorOperator S A B * tensorOperator S C D = tensorOperator S (A * C) (B * D) := by
  apply onTotal (pairTotal S)
  rintro ⟨x,y⟩
  simp only [mul_apply_eq_comp, tensorOperator_pair]

private theorem tensorGenerator_succ' (A : Op H) (n : ℕ) :
    tensorGenerator T A (n + 1) = tensorOperator (T.split n) A 1 +
      tensorOperator (T.split n) 1 (tensorGenerator T A n) := by
  simp only [tensorGenerator, tensorOperator, (T.split n).left.total,
    (T.split n).right.total, one_mul, mul_one]

private theorem tensorGenerator_nonneg {A : Op H} (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ tensorGenerator T A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [tensorGenerator_succ']
    exact add_nonneg (tensorOperator_nonneg _ hA zero_le_one)
      (tensorOperator_nonneg _ zero_le_one ih)

private theorem tensorGenerator_le_count {A : Op H} (hA : A ≤ 1) (n : ℕ) :
    tensorGenerator T A n ≤ (n : ℝ) • (1 : Op (T.carrier n)) := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    have h₁ := pull_left_mono (T.split n) hA
    have h₂ := pull_left_mono (swapLegs (T.split n)) ih
    change (T.split n).right.pull (tensorGenerator T A n) ≤
      (T.split n).right.pull ((n : ℝ) • (1 : Op (T.carrier n))) at h₂
    have h := add_le_add h₁ h₂
    simpa only [tensorGenerator, (T.split n).left.total, (T.split n).right.total,
      ContinuousLinearMap.map_smul_of_tower, Nat.cast_succ, add_smul, one_smul, add_comm] using h

private theorem tensorGenerator_kills_power {A Q : Op H} (hAQ : A * Q = 0) (n : ℕ) :
    tensorGenerator T A n * tensorPower T Q n = 0 := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    rw [tensorGenerator_succ', tensorPower, add_mul, tensorOperator_mul', tensorOperator_mul',
      hAQ, ih]
    simp [tensorOperator]

private theorem tensorGenerator_band_eq {J A B : Op H} (hJ : J * J = J)
    (hAB : J * A * J = J * B * J) (n : ℕ) :
    tensorPower T J n * tensorGenerator T A n * tensorPower T J n =
      tensorPower T J n * tensorGenerator T B n * tensorPower T J n := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    change tensorOperator (T.split n) J (tensorPower T J n) *
        tensorGenerator T A (n + 1) * tensorOperator (T.split n) J (tensorPower T J n) =
      tensorOperator (T.split n) J (tensorPower T J n) *
        tensorGenerator T B (n + 1) * tensorOperator (T.split n) J (tensorPower T J n)
    simp only [tensorGenerator_succ', mul_add, add_mul, tensorOperator_mul', mul_one, hJ, hAB, ih]

private theorem inner_self_mono {A B : Op H} (h : A ≤ B) (v : H.E) :
    (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  simpa only [sub_apply, inner_sub_right, RCLike.re_eq_complex_re, Complex.sub_re, sub_nonneg] using
    hPos.re_inner_nonneg_right v

private theorem tensorGenerator_moment_of_near_kernel {A Q : Op H} (hA : 0 ≤ A)
    (hA₁ : A ≤ 1) (hAQ : A * Q = 0) (n : ℕ) (v w : (T.carrier n).E)
    (hw : tensorPower T Q n w = w) :
    (⟪v, tensorGenerator T A n v⟫_ℂ).re ≤ (n : ℝ) * ‖v - w‖ ^ 2 := by
  let D := tensorGenerator T A n
  have hD : IsSelfAdjoint D := tensorGenerator_selfAdjoint T (IsSelfAdjoint.of_nonneg hA) n
  have hZero : D w = 0 := by
    have h := DFunLike.congr_fun (tensorGenerator_kills_power T hAQ n) w
    change D (tensorPower T Q n w) = 0 at h
    rwa [hw] at h
  have hMoment : ⟪v - w, D (v - w)⟫_ℂ = ⟪v, D v⟫_ℂ := by
    rw [map_sub, hZero, sub_zero, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left D v w,
      hD.adjoint_eq, hZero, inner_zero_left, sub_zero]
  rw [← hMoment]
  let x := v - w
  calc
    _ ≤ (⟪x, ((n : ℝ) • (1 : Op (T.carrier n))) x⟫_ℂ).re :=
      inner_self_mono (tensorGenerator_le_count T hA₁ n) x
    _ = _ := by
      rw [smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
      rw [← RCLike.re_eq_complex_re, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

/-- A bounded positive generator loses at most its first moment times `l`
under the exponential exterior effect. -/
theorem exponential_loss_le (D : Op H) (hD : 0 ≤ D) {l : ℝ} (hl : 0 ≤ l) (v : H.E) :
    0 ≤ (⟪v, (1 - exp ((-l) • D)) v⟫_ℂ).re ∧
    (⟪v, (1 - exp ((-l) • D)) v⟫_ℂ).re ≤ l * (⟪v, D v⟫_ℂ).re := by
  by_cases hSub : Subsingleton (Op H)
  · have h : (1 : Op H) - exp ((-l) • D) = 0 := hSub.elim _ _
    rw [h, show D = 0 from hSub.elim _ _]
    simp
  let _ : Nontrivial (Op H) := not_subsingleton_iff_nontrivial.mp hSub
  have hsa := IsSelfAdjoint.of_nonneg hD
  have hs := (IsSelfAdjoint.all (-l)).smul hsa
  have hExp : cfc (fun x : ℝ => Real.exp (-l * x)) D = exp ((-l) • D) := by
    rw [cfc_comp_const_mul (-l) Real.exp D (by fun_prop) hsa,
      CFC.real_exp_eq_normedSpace_exp hs]
  have hUp : exp ((-l) • D) ≤ 1 := by
    have h : cfc (fun x : ℝ => Real.exp (-l * x)) D ≤ cfc (fun _ : ℝ => (1 : ℝ)) D :=
      cfc_mono (fun x hx => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (spectrum_nonneg_of_nonneg hD hx)))
        (by fun_prop) (by fun_prop)
    simpa only [hExp, cfc_const (1 : ℝ) D hsa, map_one] using h
  have hLow : 1 + (-l) • D ≤ exp ((-l) • D) := by
    have h : cfc (fun x : ℝ => 1 + (-l * x)) D ≤ cfc (fun x : ℝ => Real.exp (-l * x)) D :=
      cfc_mono (fun x _ => by simpa only [add_comm] using Real.add_one_le_exp (-l * x))
        (by fun_prop) (by fun_prop)
    rw [hExp, cfc_const_add .., cfc_const_mul .., cfc_id' .., map_one] at h
    exact h
  have hLoss : (1 : Op H) - exp ((-l) • D) ≤ l • D := by
    calc
      _ ≤ 1 - (1 + (-l) • D) := sub_le_sub_left hLow _
      _ = _ := by rw [neg_smul]; abel
  refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hUp)).re_inner_nonneg_right v, ?_⟩
  simpa only [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    ← RCLike.re_eq_complex_re, RCLike.re_ofReal_mul] using inner_self_mono hLoss v

end Tensor

abbrev hardBandSpace (R : ℝ) : Hilbert := bandSpace (hardBand R) (hardBand_measurable R)

def hardBandIso (R : ℝ) : Iso (hardBandSpace R) ambientSpace :=
  bandInclusion (hardBand R) (hardBand_measurable R)

def hardBandProjection (R : ℝ) : Op ambientSpace := projector (hardBandIso R)

theorem hardBandProjection_project (R : ℝ) : IsStarProjection (hardBandProjection R) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    simp only [hardBandProjection, projector, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, adjointIso]
  · exact (ContinuousLinearMap.isPositive_self_comp_adjoint
      (hardBandIso R).toContinuousLinearMap).isSelfAdjoint

private theorem hardBandProjection_beta {R : ℝ} (hR : 0 < R) :
    hardBandProjection R * (show Op ambientSpace from beta R) = hardBandProjection R :=
  band_mul_beta hR

private theorem beta_hardBandProjection {R : ℝ} (hR : 0 < R) :
    (show Op ambientSpace from beta R) * hardBandProjection R = hardBandProjection R := by
  let β : Op ambientSpace := beta R
  have hβ : IsSelfAdjoint β := beta_selfAdjoint R
  have h : hardBandProjection R * β = hardBandProjection R := hardBandProjection_beta hR
  have hEq := congrArg (star : Op ambientSpace → Op ambientSpace) h
  change β * hardBandProjection R = hardBandProjection R
  simpa only [star_mul, hβ.star_eq, (hardBandProjection_project R).isSelfAdjoint.star_eq] using hEq

private theorem hardBand_oneBody_eq {R : ℝ} (hR : 0 < R) :
    hardBandProjection R * oneBodyExterior R * hardBandProjection R =
      hardBandProjection R * exterior * hardBandProjection R := by
  let β : Op ambientSpace := beta R
  let J := hardBandProjection R
  have hJβ : J * β = J := hardBandProjection_beta hR
  have hβJ : β * J = J := beta_hardBandProjection hR
  change J * (β * exterior * β) * J = J * exterior * J
  calc
    _ = (J * β) * exterior * (β * J) := by noncomm_ring
    _ = _ := by rw [hJβ, hβJ]

variable (T : TensorModel ambientSpace)

theorem interior_count_fixes_product (n : ℕ) (f : Fin n → FourierLp)
    (z : (T.carrier 0).E)
    (h : ∀ i, ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Space3) 4 → inverseAngular (f i) x = 0) :
    tensorPower T interiorLegProjection n (orderedProduct T n f z) = orderedProduct T n f z := by
  rw [tensorPower_orderedProduct T interiorLegProjection n f z]
  congr 1
  funext i
  exact interiorLegProjection_fixes (f i) (h i)

theorem hardBand_count_fixes {R : ℝ} (T₀ : TensorModel (hardBandSpace R)) (n : ℕ)
    (u : (T₀.carrier n).E) :
    tensorPower T (hardBandProjection R) n
      (tensorBandEmbedding (T := T) T₀ (hardBandIso R) n u) =
      tensorBandEmbedding (T := T) T₀ (hardBandIso R) n u := by
  let W := tensorBandEmbedding (T := T) T₀ (hardBandIso R) n
  have h : (tensorPower T (hardBandProjection R) n).comp W.toContinuousLinearMap =
      W.toContinuousLinearMap := by
    apply onTotal (orderedProduct_total T₀ n)
    rintro ⟨f,z⟩
    change tensorPower T (hardBandProjection R) n (W (orderedProduct T₀ n f z)) =
      W (orderedProduct T₀ n f z)
    rw [show W = tensorBandEmbedding (T := T) T₀ (hardBandIso R) n from rfl,
      tensorBandEmbedding_orderedProduct, tensorPower_orderedProduct]
    congr 1
    funext i
    change hardBandIso R ((hardBandIso R).toContinuousLinearMap.adjoint (hardBandIso R (f i))) =
      hardBandIso R (f i)
    rw [adjointIso]
  exact DFunLike.congr_fun h u

theorem hardBand_symmetric_fixes {R : ℝ} (T₀ : TensorModel (hardBandSpace R)) (n : ℕ)
    (u : (symmetricHilbert T₀ n).E) :
    let V := hardBandIso R
    let W := tensorBandEmbedding (T := T) T₀ V
    let v := symmetricInclusion T n
      (symmetricBandEmbedding T₀ V W (tensorBandEmbedding_pair (T := T) T₀ V) n u)
    tensorPower T (hardBandProjection R) n v = v := by
  dsimp only
  rw [symmetricBandEmbedding_inclusion]
  exact hardBand_count_fixes T T₀ n (symmetricInclusion T₀ n u)

/-- A compact interior comparison controls the first moment of the
tapered exterior leg sum on the sharp band. The comparison wave belongs
to the tensor power of the kernel containing the radius-four interior waves. -/
theorem hardBand_generator_moment {R : ℝ} (hR : 0 < R) (n : ℕ)
    (v w : (T.carrier n).E)
    (hv : tensorPower T (hardBandProjection R) n v = v)
    (hw : tensorPower T interiorLegProjection n w = w) :
    (⟪v, tensorGenerator T (oneBodyExterior R) n v⟫_ℂ).re ≤ (n : ℝ) * ‖v - w‖ ^ 2 := by
  let P := tensorPower T (hardBandProjection R) n
  have hP : IsSelfAdjoint P := (tensorPower_project T (hardBandProjection_project R) n).isSelfAdjoint
  have he := tensorGenerator_band_eq T (hardBandProjection_project R).isIdempotentElem.eq
    (hardBand_oneBody_eq hR) n
  change P * tensorGenerator T (oneBodyExterior R) n * P = P * tensorGenerator T exterior n * P at he
  have hInner (A : Op ambientSpace) :
      ⟪v, (P * tensorGenerator T A n * P) v⟫_ℂ = ⟪v, tensorGenerator T A n v⟫_ℂ := by
    have hv' : P v = v := hv
    simp only [mul_apply_eq_comp, hv']
    rw [← hP.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hv']
  have hh := congrArg (fun D : Op (T.carrier n) => ⟪v, D v⟫_ℂ) he
  change ⟪v, (P * tensorGenerator T (oneBodyExterior R) n * P) v⟫_ℂ =
    ⟪v, (P * tensorGenerator T exterior n * P) v⟫_ℂ at hh
  rw [hInner, hInner] at hh
  rw [hh]
  exact tensorGenerator_moment_of_near_kernel T exterior_contraction.1 exterior_contraction.2
    exterior_mul_interiorLegProjection n v w hw

private theorem includeOp_nonneg {H G : Hilbert} (j : Iso H G) {A : Op H} (hA : 0 ≤ A) :
    0 ≤ includeOp j A := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  simpa only [includeOp, ContinuousLinearMap.comp_assoc] using
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).conj_adjoint j.toContinuousLinearMap

variable {G : Hilbert}

theorem twoCountGenerator_nonneg (F : CountEmbeddings T G) (R : ℝ) :
    0 ≤ twoCountGenerator T F (oneBodyExterior R) :=
  add_nonneg
    (includeOp_nonneg F.eight (sandwich_nonneg _ (tensorGenerator_nonneg T (oneBodyExterior_contraction R).1 8)))
    (includeOp_nonneg F.nine (sandwich_nonneg _ (tensorGenerator_nonneg T (oneBodyExterior_contraction R).1 9)))

/-- Reference loss on the actual embedded hard-factor counts. The hypotheses
give sharp-band support and the two interior comparison waves. All norms use
the ordered momentum-shell Hilbert spaces. -/
theorem reference_exterior_loss {R l : ℝ} (hR : 0 < R) (hl : 0 ≤ l)
    (F : CountEmbeddings T G) (u₈ : (symmetricHilbert T 8).E)
    (u₉ : (symmetricHilbert T 9).E) (w₈ : (T.carrier 8).E) (w₉ : (T.carrier 9).E)
    (h₈ : tensorPower T (hardBandProjection R) 8 (symmetricInclusion T 8 u₈) =
      symmetricInclusion T 8 u₈)
    (h₉ : tensorPower T (hardBandProjection R) 9 (symmetricInclusion T 9 u₉) =
      symmetricInclusion T 9 u₉)
    (hw₈ : tensorPower T interiorLegProjection 8 w₈ = w₈)
    (hw₉ : tensorPower T interiorLegProjection 9 w₉ = w₉) :
    let u := F.eight u₈ + F.nine u₉
    let E := exp ((-l) • twoCountGenerator T F (oneBodyExterior R))
    0 ≤ (⟪u, (1 - E) u⟫_ℂ).re ∧
      (⟪u, (1 - E) u⟫_ℂ).re ≤ l *
        (8 * ‖symmetricInclusion T 8 u₈ - w₈‖ ^ 2 + 9 * ‖symmetricInclusion T 9 u₉ - w₉‖ ^ 2) := by
  let u := F.eight u₈ + F.nine u₉
  let B := oneBodyExterior R
  let D := twoCountGenerator T F B
  have hMoment : ⟪u, D u⟫_ℂ =
      ⟪symmetricInclusion T 8 u₈, tensorGenerator T B 8 (symmetricInclusion T 8 u₈)⟫_ℂ +
        ⟪symmetricInclusion T 9 u₉, tensorGenerator T B 9 (symmetricInclusion T 9 u₉)⟫_ℂ := by
    have hReverse (a : (symmetricHilbert T 9).E) (b : (symmetricHilbert T 8).E) :
        ⟪F.nine a, F.eight b⟫_ℂ = 0 := by
      rw [← inner_conj_symm, F.orthogonal, map_zero]
    simp only [u, D, map_add, twoCountGenerator_eight, twoCountGenerator_nine, inner_add_left,
      inner_add_right, F.orthogonal, hReverse, LinearIsometry.inner_map_map, add_zero, zero_add,
      onSymmetric, sandwichEntry]
    rfl
  have ha := hardBand_generator_moment T hR 8 _ w₈ h₈ hw₈
  have hb := hardBand_generator_moment T hR 9 _ w₉ h₉ hw₉
  have he := exponential_loss_le D (twoCountGenerator_nonneg T F R) hl u
  refine ⟨he.1, he.2.trans (mul_le_mul_of_nonneg_left ?_ hl)⟩
  rw [hMoment, Complex.add_re]
  exact add_le_add ha hb

/-- The Fourier rank and rejection estimates with the literal hard band and exterior cutoff
on the scalar eight- and nine-particle sectors. -/
theorem literal_fourier_threshold {R l θ hbar : ℝ} (hR : 0 < R) (hl : 0 ≤ l)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (F : Fock G hbar) (T₀ : TensorModel (hardBandSpace R)) :
    let V := hardBandIso R
    let W := tensorBandEmbedding (T := T) T₀ V
    let C := fockCountEmbeddings hR T F
    let C₀ := C.restrictBand T₀ V W (tensorBandEmbedding_pair (T := T) T₀ V)
    let E := exp ((-l) • twoCountGenerator T C (oneBodyExterior R))
    let M := (((2 * Real.pi) ^ 3)⁻¹ * (volume (hardBand R)).toReal) *
      (volume (Metric.closedBall (0 : Space3) 5)).toReal / θ
    ∃ P : Op G, IsStarProjection P ∧ C₀.band * P = P ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ M ^ 8 + M ^ 9 ∧
      ‖(C₀.band - P) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) ∧
      ‖(C₀.band - P) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + θ) := by
  let C := fockCountEmbeddings hR T F
  have hs := twoCountExterior_square T C (oneBodyExterior_contraction R).1.isSelfAdjoint l
  exact fourierThreshold_symmetricCounts (hardBand_measurable R) Metric.isClosed_closedBall.measurableSet
    (hardBand_volume_lt_top R) measure_closedBall_lt_top cutoff_continuous.measurable cutoff_Icc
    cutoff_one_off_ball T T₀ C (beta R) _ (beta_selfAdjoint R) (beta_square_le_one R)
    (band_mul_beta hR) hl hθ hθ₁ hs.1 hs.2

end QG.Scalar.Binding.PressureExteriorReference

import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveJoin
import QG.Scalar.BlackHoles.Records.Memory.Alignment
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold

/-! The old rejection and new admission prices for the literal
opening projection on the doubled one-particle space. -/

noncomputable section

open QG.ScalarModel QG.Witness QG.Scalar.Microscopic
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Records (swapLegs)
open scoped InnerProductSpace ComplexOrder

open private square square_diag diag_mono diag_smul from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
open private pull_left_mono from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private sumLeft from QG.Scalar.BlackHoles.Records.Memory.Alignment
open private openingSelector openingSelector_positive physicalTaper_measurable physicalTaper_bound
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut

namespace QG.Scalar.Evaporation.ClockJoinOneParticle

variable {H : Hilbert}

/-- The two ordinary input labels, with the sum of their squared norms. -/
abbrev WaveInputs (H : Hilbert) : Hilbert := .mk (WithLp 2 (H.E × H.E))

private abbrev old : (WaveInputs H).E →L[ℂ] H.E := WithLp.fstL 2 ℂ _ _
private abbrev new : (WaveInputs H).E →L[ℂ] H.E := WithLp.sndL 2 ℂ _ _
private abbrev embedOld : Iso H (WaveInputs H) := sumLeft H H

/-- Embed the one-particle merge in the first copy, leaving the
output coefficient unchanged under this fixed isometry. -/
def mergeOp (P : Op H) : Op (WaveInputs H) :=
  embedOld.toContinuousLinearMap.comp (P.comp old + (1 - P).comp new)

private def crossSquare {K : Hilbert} (C : H.E →L[ℂ] K.E) : Op H := C.adjoint.comp C

private theorem cross_square_diag {K : Hilbert} (C : H.E →L[ℂ] K.E) (v : H.E) :
    (⟪v, crossSquare C v⟫_ℂ).re = ‖C v‖ ^ 2 := by
  rw [crossSquare, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

/-- The old component rejected by the cut and the new component
admitted by it contribute separate, positive squared effects. -/
def rejection (P : Op H) : Op (WaveInputs H) :=
  let E := (1 - P).comp (old (H := H))
  let N := P.comp (new (H := H))
  crossSquare E + crossSquare N

private theorem keep_compl_inner {P : Op H} (hP : IsStarProjection P) (a b : H.E) :
    ⟪P a, (1 - P) b⟫_ℂ = 0 := by
  rw [← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, ← mul_apply_eq_comp,
    mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self, zero_apply, inner_zero_right]

theorem norm_mergeOp_le_one {P : Op H} (hP : IsStarProjection P) : ‖mergeOp P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg v)
  change ‖embedOld (P (old v) + (1 - P) (new v))‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [LinearIsometry.norm_map, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    _ _ (keep_compl_inner hP _ _), ← pow_two, ← pow_two, WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((P.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (((1 - P).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hP.one_sub.norm_le)) 2)

private theorem norm_add_sq_le (a b : H.E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans (by
    nlinarith only [sq_nonneg (‖a‖ - ‖b‖)])

private theorem norm_sub_sq_le (a b : H.E) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le a (-b)

/-- Changing the dated projection pays the two original one-body
rejections, with no assumption of commutation of the cuts. -/
theorem mergeOp_difference_le (P Q : Op H) :
    square (mergeOp P - mergeOp Q) ≤ (4 : ℝ) • (rejection P + rejection Q) := by
  let M := (4 : ℝ) • (rejection P + rejection Q)
  let N := square (mergeOp P - mergeOp Q)
  change N ≤ M
  have hpos (A : Op H) : 0 ≤ rejection A :=
    add_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (((1 - A).comp (old (H := H))).isPositive_adjoint_comp_self))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((A.comp (new (H := H))).isPositive_adjoint_comp_self))
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp (add_nonneg (hpos P) (hpos Q))
  have hMp : M.IsPositive := by
    change (((↑(4 : ℝ) : ℂ) • (rejection P + rejection Q))).IsPositive
    exact hPos.smul_of_nonneg (by norm_num)
  have hS : IsSelfAdjoint (M - N) := hMp.isSelfAdjoint.sub (IsSelfAdjoint.star_mul_self _)
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨hS, fun v => ?_⟩
  have hRe : 0 ≤ (⟪v, (M - N) v⟫_ℂ).re := by
    dsimp only [M, N]
    rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg, square_diag,
      smul_apply, diag_smul]
    let a := old v
    let b := new v
    have hDiff : (mergeOp P - mergeOp Q) v =
        embedOld (((1 - Q) a - (1 - P) a) + (Q b - P b)) := by
      change embedOld (P a + (1 - P) b) - embedOld (Q a + (1 - Q) b) = _
      rw [← map_sub]
      congr 1
      simp only [sub_apply, one_apply_eq_self]
      abel
    rw [hDiff, LinearIsometry.norm_map]
    simp only [rejection, add_apply, inner_add_right, Complex.add_re]
    rw [cross_square_diag (H := WaveInputs H) ((1 - P).comp old),
      cross_square_diag (H := WaveInputs H) (P.comp new),
      cross_square_diag (H := WaveInputs H) ((1 - Q).comp old),
      cross_square_diag (H := WaveInputs H) (Q.comp new)]
    change ‖((1 - Q) a - (1 - P) a) + (Q b - P b)‖ ^ 2 ≤
      4 * ((‖(1 - P) a‖ ^ 2 + ‖P b‖ ^ 2) + (‖(1 - Q) a‖ ^ 2 + ‖Q b‖ ^ 2))
    linarith only [norm_add_sq_le ((1 - Q) a - (1 - P) a) (Q b - P b),
      norm_sub_sq_le ((1 - Q) a) ((1 - P) a), norm_sub_sq_le (Q b) (P b)]
  refine Complex.nonneg_iff.mpr ⟨?_, (hS.isSymmetric.im_inner_apply_self v).symm⟩
  rw [show ⟪(M - N) v, v⟫_ℂ = ⟪v, (M - N) v⟫_ℂ from hS.isSymmetric v v]
  exact hRe

private theorem tensorGenerator_mono {K : Hilbert} (T : TensorModel K) {A B : Op K}
    (h : A ≤ B) (n : ℕ) : tensorGenerator T A n ≤ tensorGenerator T B n := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    exact add_le_add (pull_left_mono (T.split n) h)
      (pull_left_mono (swapLegs (T.split n)) ih)

/-- On each full symmetric sector the two dated contractions pay
the expected rejected occupation at both cuts, times four times the
sector count. -/
theorem symmetric_merge_difference_sq_le (T : TensorModel (WaveInputs H))
    {P Q : Op H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {n : ℕ} (v : (symmetricHilbert T n).E) :
    ‖onSymmetric T n (tensorPower T (mergeOp P) n) v -
      onSymmetric T n (tensorPower T (mergeOp Q) n) v‖ ^ 2 ≤
      (4 * (n : ℝ)) * (⟪symmetricInclusion T n v,
        tensorGenerator T (rejection P + rejection Q) n (symmetricInclusion T n v)⟫_ℂ).re := by
  refine (ClockJoinTensorComparison.symmetric_difference_sq_le T
    (norm_mergeOp_le_one hP) (norm_mergeOp_le_one hQ) v).trans ?_
  have h := tensorGenerator_mono T (mergeOp_difference_le P Q) n
  rw [tensorGenerator_real_smul] at h
  have hh := diag_mono h (symmetricInclusion T n v)
  rw [smul_apply, diag_smul] at hh
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans_eq ?_
  ring


section Physical

open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson
open MeasureTheory Filter

private abbrev Cartesian := QG.Scalar.Binding.PressureFourierThreshold.ambientSpace

private abbrev length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

private abbrev openingLine (s : IdleLaw.Setting) :=
  openingSelector (openingFrequency_taper s).1 (openingFrequency_taper s).2
    (r s.1 ^ (9 / 4 : ℝ))

private abbrev physicalLine (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :=
  scaledLineCut (length_pos c) (datedLineCut (openingLine s) b)

private theorem physicalLine_project (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    IsStarProjection (physicalLine c s b) :=
  scaledLineCut_project (length_pos c) (datedLineCut_project
    (timeSelector_project (physicalTaper_measurable (openingFrequency_taper s).1)
      (physicalTaper_bound (openingFrequency_taper s).2) _) b)

private theorem physicalLine_positive (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    PositiveFrequencyRange (physicalLine c s b) :=
  scaledLineCut_positiveFrequency (length_pos c)
    (datedLineCut_positiveFrequency
      (openingSelector_positive (openingFrequency_taper s).1 (openingFrequency_taper s).2 _) b)

/-- The date- and length-transported sharp opening cut on every
Cartesian component of the physical amplitude. -/
def physicalCut (c : Constants) (s : IdleLaw.Setting) (b : ℝ) : Op Cartesian :=
  cartesianRadialOperator (physicalLine c s b)

theorem physicalCut_project (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    IsStarProjection (physicalCut c s b) := by
  let T := physicalLine c s b
  let A := cartesianRadialOperator T
  change IsStarProjection A
  constructor
  · change A * A = A
    ext u : 1
    change A (A u) = A u
    exact cartesianRadialOperator_idempotent
      (physicalLine_project c s b).isIdempotentElem (physicalLine_positive c s b) u
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    exact cartesianRadialOperator_symmetric (physicalLine_project c s b).isSelfAdjoint u v

open private cartesianAmp cartesianRadialAmplitude_apply from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection

set_option maxHeartbeats 650000 in
/-- On the original screened amplitude this is the very same
one-particle merge appearing in the installed Fock contraction. -/
theorem openingWaveCombine_component {c : Constants} (x : Realized c)
    (H : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting) (b : ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (j : Component) :
    cartesianAmp (openingWaveCombine_amplitude x H s b hf hg) j =
      physicalCut c s b (cartesianAmp hf j) +
        (1 - physicalCut c s b) (cartesianAmp hg j) := by
  let T := physicalLine c s b
  let A := cartesianRadialOperator T
  let am := (openingWaveCombine x H s).L b f g
  have he : am = cartesianRadialAmplitude T f + (g - cartesianRadialAmplitude T g) := rfl
  apply Lp.ext
  filter_upwards [(openingWaveCombine_amplitude x H s b hf hg |>.1 j).coeFn_toLp,
    (hg.1 j).coeFn_toLp, Lp.coeFn_add (A (cartesianAmp hf j))
      (cartesianAmp hg j - A (cartesianAmp hg j)),
    Lp.coeFn_sub (cartesianAmp hg j) (A (cartesianAmp hg j))] with k h₁ h₂ h₃ h₄
  change cartesianAmp (openingWaveCombine_amplitude x H s b hf hg) j k =
    (A (cartesianAmp hf j) + (1 - A) (cartesianAmp hg j)) k
  rw [sub_apply, one_apply_eq_self]
  change cartesianAmp (openingWaveCombine_amplitude x H s b hf hg) j k = am k j at h₁
  change cartesianAmp hg j k = g k j at h₂
  rw [h₁, he, cartesianRadialAmplitude_apply T hf, cartesianRadialAmplitude_apply T hg,
    h₃]
  change A (cartesianAmp hf j) k + (g k j - A (cartesianAmp hg j) k) =
    A (cartesianAmp hf j) k + (cartesianAmp hg j - A (cartesianAmp hg j)) k
  rw [h₄]
  exact congrArg (fun z : ℂ => A (cartesianAmp hf j) k + (z - A (cartesianAmp hg j) k)) h₂.symm

end Physical

end QG.Scalar.Evaporation.ClockJoinOneParticle

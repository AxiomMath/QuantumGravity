import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalCovariance
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Boson.LabelBounds

/-! The normal free multiplier in Volume I (10.12), `sp:I:eq:physical-trace-correction`. -/

noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson
open private weighted_amp_of_bound normAmp_weighted_le weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

private def ofAmp (f : Amp) (hf : Amplitude f) : screenSpace :=
  ⟨ampLp f, by
    filter_upwards [frameRep_ampLp hf, hf.2] with k he hk
    rwa [he]⟩

private theorem ofAmp_rep (f : Amp) (hf : Amplitude f) :
    frameRep (ofAmp f hf) =ᵐ[volume] f :=
  frameRep_ampLp hf

private theorem screen_complexPair (x y : screenSpace) :
    ⟪(x : RealFrameAmbient), (y : RealFrameAmbient)⟫_ℂ =
      pairAmp (frameRep x) (frameRep y) := by
  rw [← ampLp_inner (screen_valid x) (screen_valid y), screen_rep, screen_rep]

/-- Multiplication by `i` on the original screened Fourier amplitudes. -/
def normalTraceQuarterTurn : screenSpace →L[ℝ] screenSpace :=
  LinearMap.mkContinuous {
    toFun := fun x => ⟨Complex.I • (x : RealFrameAmbient), by
      change ∀ᵐ k ∂volume, Screen k (frameRep (Complex.I • (x : RealFrameAmbient)) k)
      filter_upwards [frameRep_smul Complex.I (x : RealFrameAmbient), x.2] with k he hk
      rw [he]
      exact screen_smul _ hk⟩
    map_add' := fun x y => Subtype.ext (smul_add Complex.I _ _)
    map_smul' := fun t x => Subtype.ext (smul_comm Complex.I t (x : RealFrameAmbient))
  } 1 (fun x => by
    change ‖Complex.I • (x : RealFrameAmbient)‖ ≤ 1 * ‖(x : RealFrameAmbient)‖
    rw [norm_smul, Complex.norm_I])

theorem normalTrace_quarterTurn_rep (x : screenSpace) :
    frameRep (normalTraceQuarterTurn x) =ᵐ[volume] Complex.I • frameRep x :=
  frameRep_smul Complex.I _

theorem normalTrace_quarterTurn_inner (x y : screenSpace) :
    ⟪normalTraceQuarterTurn x, y⟫_ℝ = (pairAmp (frameRep x) (frameRep y)).im := by
  change (⟪Complex.I • (x : RealFrameAmbient), (y : RealFrameAmbient)⟫_ℂ).re = _
  rw [inner_smul_left, screen_complexPair, Complex.conj_I]
  simp [Complex.mul_re]

theorem normalTrace_quarterTurn_isometric (x y : screenSpace) :
    ⟪normalTraceQuarterTurn x, normalTraceQuarterTurn y⟫_ℝ = ⟪x, y⟫_ℝ := by
  change (⟪Complex.I • (x : RealFrameAmbient), Complex.I • (y : RealFrameAmbient)⟫_ℂ).re =
    (⟪(x : RealFrameAmbient), (y : RealFrameAmbient)⟫_ℂ).re
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I]
  simp

/-- The infinitesimal symplectic identity in the physical pairing
puts the two single-shear insertions in opposite quarter-turn diagonals. -/
theorem normalTrace_adjoint_quarterTurn (U : screenSpace →L[ℝ] screenSpace)
    (hU : ∀ x y : screenSpace,
      (pairAmp (frameRep (U x)) (frameRep y)).im +
      (pairAmp (frameRep x) (frameRep (U y))).im = 0)
    (x : screenSpace) :
    U.adjoint (normalTraceQuarterTurn x) = -normalTraceQuarterTurn (U x) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left U y (normalTraceQuarterTurn x), inner_neg_left, normalTrace_quarterTurn_inner,
    normalTrace_quarterTurn_inner]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (hU x y))

private theorem covariance_diagonal_pair {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : H →L[ℝ] H) (J : H → H) (hJ : ∀ x y, ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hU : ∀ x, U.adjoint (J x) = -J (U x)) (x : H) :
    ⟪x, signedLocalCovariance U x⟫_ℝ + ⟪J x, signedLocalCovariance U (J x)⟫_ℝ =
      (1 / 4 : ℝ) * (‖U.adjoint x‖ ^ 2 + ‖U.adjoint (J x)‖ ^ 2) := by
  have hDiag (y : H) : ⟪y, U.adjoint y⟫_ℝ = ⟪y, U y⟫_ℝ :=
    (U.adjoint_inner_right y y).trans (real_inner_comm _ _)
  have hOpp : ⟪J x, U (J x)⟫_ℝ = -⟪x, U x⟫_ℝ := by
    rw [← hDiag (J x), hU x, inner_neg_right, hJ]
  have hExpand (y : H) : ⟪y, signedLocalCovariance U y⟫_ℝ = (4 : ℝ)⁻¹ *
      (⟪y, U y⟫_ℝ + ⟪y, U y⟫_ℝ + ‖U.adjoint y‖ ^ 2) := by
    have hQuad : ⟪y, U (U.adjoint y)⟫_ℝ = ‖U.adjoint y‖ ^ 2 :=
      (U.adjoint_inner_left (U.adjoint y) y).symm.trans (real_inner_self_eq_norm_sq _)
    simp only [signedLocalCovariance, smul_apply, real_inner_smul_right,
      add_apply, inner_add_right, comp_apply, hQuad, hDiag]
  rw [hExpand x, hExpand (J x), hOpp]
  ring

private theorem weight_eq_weighted (w : Space3 → ℝ) (f : Amp) :
    weightAmp w f = weightedAmp f w := by
  funext k i
  simp only [weightAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem weighted_valid {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M) {f : Amp} (hf : Amplitude f) :
    Amplitude (weightAmp w f) := by
  simpa only [weight_eq_weighted] using weighted_amp_of_bound hf hw hM hW

private theorem weighted_norm {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M) {f : Amp} (hf : Amplitude f) :
    normAmp (weightAmp w f) ≤ M * normAmp f := by
  simpa only [weight_eq_weighted] using normAmp_weighted_le hf hw hM hW

private theorem weight_rep_congr (w : Space3 → ℝ) {f g : Amp} (h : f =ᵐ[volume] g) :
    weightAmp w f =ᵐ[volume] weightAmp w g :=
  h.mono fun k hk => by simp only [weightAmp, hk]

/-- The bounded square-root multiplier acts through the literal `weightAmp`
on Fourier amplitudes, for Lebesgue measure in physical momentum. -/
def normalTraceWeight {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M) : screenSpace →L[ℝ] screenSpace :=
  LinearMap.mkContinuous {
    toFun := fun x => ofAmp _ (weighted_valid hw hM hW (screen_valid x))
    map_add' := fun x y => Subtype.ext (by
      have hx := weighted_valid hw hM hW (screen_valid x)
      have hy := weighted_valid hw hM hW (screen_valid y)
      change ampLp (weightAmp w (frameRep (x+y))) =
        ampLp (weightAmp w (frameRep x)) + ampLp (weightAmp w (frameRep y))
      rw [← ampLp_add hx hy]
      apply ampLp_congr (weighted_valid hw hM hW (screen_valid (x+y))) (amplitude_add hx hy)
      filter_upwards [weight_rep_congr w (frameRep_add (x : RealFrameAmbient) y)] with k hk
      change weightAmp w (frameRep ((x : RealFrameAmbient) + (y : RealFrameAmbient))) k = _
      rw [hk]
      exact smul_add _ _ _)
    map_smul' := fun t x => Subtype.ext (by
      have hx := weighted_valid hw hM hW (screen_valid x)
      change ampLp (weightAmp w (frameRep (t • x))) =
        (t : ℂ) • ampLp (weightAmp w (frameRep x))
      rw [← ampLp_smul _ hx]
      apply ampLp_congr (weighted_valid hw hM hW (screen_valid (t • x))) (amplitude_smul _ hx)
      filter_upwards [weight_rep_congr w (frameRep_smul (t : ℂ) (x : RealFrameAmbient))]
        with k hk
      change weightAmp w (frameRep ((t : ℂ) • (x : RealFrameAmbient))) k = _
      rw [hk]
      exact smul_comm (w k : ℂ) (t : ℂ) (frameRep x k))
  } M (fun x => by
    have hx : ‖(x : RealFrameAmbient)‖ = normAmp (frameRep x) :=
      (congrArg norm (screen_rep x)).symm.trans (ampLp_norm (screen_valid x))
    change ‖ampLp (weightAmp w (frameRep x))‖ ≤ M * ‖(x : RealFrameAmbient)‖
    rw [ampLp_norm (weighted_valid hw hM hW (screen_valid x)), hx]
    exact weighted_norm hw hM hW (screen_valid x))

section Weight

variable {w : Space3 → ℝ} (hw : Measurable w) {M : ℝ} (hM : 0 ≤ M)
  (hW : ∀ k, |w k| ≤ M)

theorem normalTrace_weight_rep (x : screenSpace) :
    frameRep (normalTraceWeight hw hM hW x) =ᵐ[volume] weightAmp w (frameRep x) :=
  ofAmp_rep _ (weighted_valid hw hM hW (screen_valid x))

theorem normalTrace_weight_bound (x : screenSpace) :
    ‖normalTraceWeight hw hM hW x‖ ≤ M * ‖x‖ := by
  change ‖ampLp (weightAmp w (frameRep x))‖ ≤ M * ‖(x : RealFrameAmbient)‖
  have hx : ‖(x : RealFrameAmbient)‖ = normAmp (frameRep x) :=
    (congrArg norm (screen_rep x)).symm.trans (ampLp_norm (screen_valid x))
  rw [ampLp_norm (weighted_valid hw hM hW (screen_valid x)), hx]
  exact weighted_norm hw hM hW (screen_valid x)

theorem normalTrace_weight_adjoint :
    (normalTraceWeight hw hM hW).adjoint = normalTraceWeight hw hM hW := by
  ext1 x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left (normalTraceWeight hw hM hW) y x]
  change (⟪(x : RealFrameAmbient), (normalTraceWeight hw hM hW y : RealFrameAmbient)⟫_ℂ).re =
    (⟪(normalTraceWeight hw hM hW x : RealFrameAmbient), (y : RealFrameAmbient)⟫_ℂ).re
  rw [screen_complexPair, screen_complexPair, realFrame_pair_congr EventuallyEq.rfl
    (normalTrace_weight_rep hw hM hW y), realFrame_pair_congr
    (normalTrace_weight_rep hw hM hW x) EventuallyEq.rfl, weight_eq_weighted, weight_eq_weighted, weighted_amp_pair]

theorem normalTrace_weight_quarterTurn (x : screenSpace) :
    normalTraceWeight hw hM hW (normalTraceQuarterTurn x) =
      normalTraceQuarterTurn (normalTraceWeight hw hM hW x) := by
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [normalTrace_weight_rep hw hM hW (normalTraceQuarterTurn x),
    normalTrace_quarterTurn_rep (normalTraceWeight hw hM hW x),
    weight_rep_congr w (normalTrace_quarterTurn_rep x),
    (normalTrace_weight_rep hw hM hW x).const_smul Complex.I] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  exact smul_comm (w k : ℂ) Complex.I (frameRep x k)

end Weight


private def whiteMode (B : WhiteBasis) (i : ℕ) : screenSpace :=
  ofAmp (configuration (B i)) (config_valid (B i))

private theorem whiteMode_pair (B : WhiteBasis) (i j : ℕ) :
    pairAmp (frameRep (whiteMode B i)) (frameRep (whiteMode B j)) =
      (⟪B i, B j⟫_ℝ : ℂ) :=
  (realFrame_pair_congr (ofAmp_rep _ _) (ofAmp_rep _ _)).trans (config_pair _ _)

private theorem whiteMode_inner (B : WhiteBasis) (i j : ℕ) :
    ⟪whiteMode B i, whiteMode B j⟫_ℝ = ⟪B i, B j⟫_ℝ := by
  change (⟪(whiteMode B i : RealFrameAmbient), (whiteMode B j : RealFrameAmbient)⟫_ℂ).re = _
  rw [screen_complexPair, whiteMode_pair, Complex.ofReal_re]

private def whitePair (B : WhiteBasis) (a : ℕ × Bool) : screenSpace :=
  if a.2 then normalTraceQuarterTurn (whiteMode B a.1) else whiteMode B a.1

private theorem whitePair_orthonormal (B : WhiteBasis) : Orthonormal ℝ (whitePair B) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, a⟩ ⟨j, b⟩
  have hmix (m n : ℕ) : ⟪normalTraceQuarterTurn (whiteMode B m), whiteMode B n⟫_ℝ = 0 := by
    rw [normalTrace_quarterTurn_inner, whiteMode_pair, Complex.ofReal_im]
  cases a <;> cases b
  · simp [whitePair, whiteMode_inner, orthonormal_iff_ite.mp B.orthonormal]
  · simpa [whitePair, real_inner_comm (whiteMode B i) (normalTraceQuarterTurn (whiteMode B j))]
      using hmix j i
  · simp [whitePair, hmix]
  · simp [whitePair, normalTrace_quarterTurn_isometric, whiteMode_inner,
      orthonormal_iff_ite.mp B.orthonormal]

private theorem whitePair_total (B : WhiteBasis) :
    (Submodule.span ℝ (Set.range (whitePair B)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  have hz (i : ℕ) : pairAmp (configuration (B i)) (frameRep x) = 0 := by
    have hmem (a : Bool) : whitePair B (i,a) ∈ Submodule.span ℝ (Set.range (whitePair B)) :=
      Submodule.subset_span ⟨(i,a), rfl⟩
    have hr := Submodule.inner_right_of_mem_orthogonal (hmem false) hx
    have hi := Submodule.inner_right_of_mem_orthogonal (hmem true) hx
    change (⟪(whiteMode B i : RealFrameAmbient), (x : RealFrameAmbient)⟫_ℂ).re = 0 at hr
    change ⟪normalTraceQuarterTurn (whiteMode B i), x⟫_ℝ = 0 at hi
    have he : frameRep (whiteMode B i) =ᵐ[volume] configuration (B i) :=
      ofAmp_rep _ (config_valid (B i))
    rw [screen_complexPair, realFrame_pair_congr he EventuallyEq.rfl] at hr
    rw [normalTrace_quarterTurn_inner, realFrame_pair_congr he EventuallyEq.rfl] at hi
    exact Complex.ext (by simpa only [Complex.zero_re] using hr)
      (by simpa only [Complex.zero_im] using hi)
  have htotal : rotateScalar (frameRep x) =ᵐ[volume] 0 := by
    apply real_frame_complex_total (frame_real B) (rotate_valid (screen_valid x))
    intro i
    rw [← undo_pair, undo_rotate]
    exact hz i
  have hzero : frameRep x =ᵐ[volume] 0 := by
    filter_upwards [undo_congr htotal] with k hk
    rw [undo_rotate] at hk
    rw [hk]
    funext j
    simp [undoScalar]
  apply Subtype.ext
  exact frameRep_ext (hzero.trans realFrame_rep_zero.symm)

/-- The configuration white frame and its imaginary companions exhaust the
real Hilbert space of complex screened amplitudes. -/
def normalTraceWhiteBasis (B : WhiteBasis) : HilbertBasis (ℕ × Bool) ℝ screenSpace :=
  HilbertBasis.mkOfOrthogonalEqBot (whitePair_orthonormal B) (whitePair_total B)

theorem normalTrace_white_apply (B : WhiteBasis) (i : ℕ) :
    normalTraceWhiteBasis B (i, true) =
      normalTraceQuarterTurn (normalTraceWhiteBasis B (i, false)) := by
  simp [normalTraceWhiteBasis, whitePair]

theorem normalTrace_white_rep (B : WhiteBasis) (i : ℕ) :
    frameRep (normalTraceWhiteBasis B (i, false)) =ᵐ[volume] configuration (B i) := by
  simpa [normalTraceWhiteBasis, whitePair, whiteMode] using ofAmp_rep _ (config_valid (B i))

section Trace

variable (U : screenSpace →L[ℝ] screenSpace)
  (hU : ∀ x y : screenSpace,
    (pairAmp (frameRep (U x)) (frameRep y)).im +
    (pairAmp (frameRep x) (frameRep (U y))).im = 0)
  {w : Space3 → ℝ} (hw : Measurable w) {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M)

local notation "W" => normalTraceWeight hw hM hW
local notation "J" => normalTraceQuarterTurn

/-- The normal diagonal after contraction with the full white covariance.
The free Hessian contributes a factor two, cancelling the outer half
in `sp:I:eq:physical-trace-correction`. The white covariance factor one
quarter remains inside `signedLocalCovariance`. -/
def normalTraceDiagonal (x : screenSpace) : ℝ :=
  ⟪W x, signedLocalCovariance U (W x)⟫_ℝ

include hU in
/-- Only the positive quadratic covariance insertion survives on a pair. -/
theorem normalTrace_diagonal_pair (x : screenSpace) :
    normalTraceDiagonal U hw hM hW x + normalTraceDiagonal U hw hM hW (J x) =
      (1 / 4 : ℝ) * (‖U.adjoint (W x)‖ ^ 2 + ‖U.adjoint (W (J x))‖ ^ 2) := by
  have h (y : screenSpace) (hy : y = J (W x)) :
      ⟪W x, signedLocalCovariance U (W x)⟫_ℝ + ⟪y, signedLocalCovariance U y⟫_ℝ =
        (1 / 4 : ℝ) * (‖U.adjoint (W x)‖ ^ 2 + ‖U.adjoint y‖ ^ 2) := by
    subst y
    exact covariance_diagonal_pair U J normalTrace_quarterTurn_isometric
      (normalTrace_adjoint_quarterTurn U hU) (W x)
  exact h _ (normalTrace_weight_quarterTurn hw hM hW x)

variable (B : WhiteBasis)

/-- The output trace paired before taking a finite sum. -/
def normalTracePairDiagonal (i : ℕ) : ℝ :=
  normalTraceDiagonal U hw hM hW (normalTraceWhiteBasis B (i, false)) +
    normalTraceDiagonal U hw hM hW (normalTraceWhiteBasis B (i, true))

include hU in
theorem normalTrace_white_diagonal (i : ℕ) :
    normalTracePairDiagonal U hw hM hW B i =
      (1 / 4 : ℝ) *
        (‖U.adjoint (W (normalTraceWhiteBasis B (i, false)))‖ ^ 2 +
         ‖U.adjoint (W (normalTraceWhiteBasis B (i, true)))‖ ^ 2) := by
  simpa only [normalTracePairDiagonal, normalTrace_white_apply] using
    normalTrace_diagonal_pair U hU hw hM hW (normalTraceWhiteBasis B (i, false))

private theorem finite_pair_price (s : Finset ℕ) (a b : ℕ → ℝ) (K : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h₁ : ∀ i, a i ≤ K) (h₂ : ∀ i, b i ≤ K) :
    0 ≤ ∑ i ∈ s, (1 / 4 : ℝ) * (a i ^ 2 + b i ^ 2) ∧
    (∑ i ∈ s, (1 / 4 : ℝ) * (a i ^ 2 + b i ^ 2)) =
      (1 / 4 : ℝ) * ∑ i ∈ s, (a i ^ 2 + b i ^ 2) ∧
    (∑ i ∈ s, (1 / 4 : ℝ) * (a i ^ 2 + b i ^ 2)) ≤ (s.card : ℝ) * K ^ 2 / 2 := by
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_, ?_⟩
  · rw [Finset.mul_sum]
  · calc
      _ ≤ ∑ _i ∈ s, K ^ 2 / 2 := by
        apply Finset.sum_le_sum
        intro i _
        linarith only [pow_le_pow_left₀ (ha i) (h₁ i) 2, pow_le_pow_left₀ (hb i) (h₂ i) 2]
      _ = _ := by simp [div_eq_mul_inv, mul_assoc]

include hU in
theorem normalTrace_finite (s : Finset ℕ) :
    0 ≤ ∑ i ∈ s, normalTracePairDiagonal U hw hM hW B i ∧
    (∑ i ∈ s, normalTracePairDiagonal U hw hM hW B i) =
      (1 / 4 : ℝ) * ∑ i ∈ s,
        (‖U.adjoint (W (normalTraceWhiteBasis B (i, false)))‖ ^ 2 +
         ‖U.adjoint (W (normalTraceWhiteBasis B (i, true)))‖ ^ 2) ∧
    (∑ i ∈ s, normalTracePairDiagonal U hw hM hW B i) ≤
      (s.card : ℝ) * (M * ‖U‖) ^ 2 / 2 := by
  have hCap (a : ℕ × Bool) : ‖U.adjoint (W (normalTraceWhiteBasis B a))‖ ≤ M * ‖U‖ := by
    have h := normalTrace_weight_bound hw hM hW (normalTraceWhiteBasis B a)
    rw [(normalTraceWhiteBasis B).orthonormal.norm_eq_one a, mul_one] at h
    exact (U.adjoint.le_opNorm _).trans (by
      rw [adjoint.norm_map, mul_comm M]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _))
  simpa only [normalTrace_white_diagonal U hU hw hM hW B] using
    finite_pair_price s (fun i => ‖U.adjoint (W (normalTraceWhiteBasis B (i, false)))‖)
      (fun i => ‖U.adjoint (W (normalTraceWhiteBasis B (i, true)))‖) (M * ‖U‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun i => hCap (i, false)) (fun i => hCap (i, true))

/-- A single output diagonal is the contraction against the complete
stochastic white basis, including both linear covariance insertions. -/
theorem normalTrace_diagonal_covariance (x : screenSpace) :
    HasSum (fun a : ℕ × Bool => (4 : ℝ)⁻¹ *
      (⟪W x, U (normalTraceWhiteBasis B a)⟫_ℝ *
          ⟪W x, normalTraceWhiteBasis B a⟫_ℝ +
       ⟪W x, normalTraceWhiteBasis B a⟫_ℝ *
          ⟪W x, U (normalTraceWhiteBasis B a)⟫_ℝ +
       ⟪W x, U (normalTraceWhiteBasis B a)⟫_ℝ ^ 2))
      (normalTraceDiagonal U hw hM hW x) := by
  simpa only [pow_two, normalTraceDiagonal] using
    signedLocalCovariance_rankOne_sum (normalTraceWhiteBasis B) U (W x) (W x)

private theorem hasSum_coordinate_sq {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
    (x : H) : HasSum (fun i => ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  simpa only [pow_two, real_inner_comm x, real_inner_self_eq_norm_mul_norm] using
    b.hasSum_inner_mul_inner x x

private theorem adjoint_square_sums {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    (T : H →L[ℝ] H) (h : Summable fun i => ‖T (b i)‖ ^ 2) :
    HasSum (fun i => ‖T.adjoint (b i)‖ ^ 2) (∑' i, ‖T (b i)‖ ^ 2) := by
  let K : ι × ι → ℝ := fun ij => ⟪b ij.2, T (b ij.1)⟫_ℝ ^ 2
  have hRow (i : ι) : HasSum (fun j => K (i, j)) (‖T (b i)‖ ^ 2) :=
    hasSum_coordinate_sq b (T (b i))
  have hCol (j : ι) : HasSum (fun i => K (i, j)) (‖T.adjoint (b j)‖ ^ 2) := by
    simpa only [K, real_inner_comm (b j), adjoint_inner_right T] using
      hasSum_coordinate_sq b (T.adjoint (b j))
  have hK : Summable K := by
    refine (summable_prod_of_nonneg (f := K) (fun _ => sq_nonneg _)).2
      ⟨fun i => (hRow i).summable, ?_⟩
    simp_rw [fun i => (hRow i).tsum_eq]
    exact h
  have hEq : (∑' ij, K ij) = ∑' i, ‖T (b i)‖ ^ 2 :=
    (hK.hasSum.prod_fiberwise hRow).tsum_eq.symm
  have hSwap : HasSum (fun ij : ι × ι => K ij.swap) (∑' ij, K ij) :=
    (Equiv.prodComm ι ι).hasSum_iff.mpr hK.hasSum
  exact hEq ▸ hSwap.prod_fiberwise hCol

private theorem weighted_adjoint_square_sums {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis (ℕ × Bool) ℝ H) (A V : H →L[ℝ] H) (hW : V.adjoint = V)
    (h : Summable fun a => ‖V (A (b a))‖ ^ 2) :
    HasSum (fun i => (1 / 4 : ℝ) *
      (‖A.adjoint (V (b (i, false)))‖ ^ 2 + ‖A.adjoint (V (b (i, true)))‖ ^ 2))
      ((1 / 4 : ℝ) * ∑' a, ‖V (A (b a))‖ ^ 2) := by
  let T := V.comp A
  have hAdj := adjoint_square_sums b T h
  have hPairs := hAdj.prod_fiberwise (fun i : ℕ => by
    simpa only [Fintype.sum_bool] using
      (hasSum_fintype (fun a : Bool => ‖T.adjoint (b (i, a))‖ ^ 2)))
  simpa only [T, adjoint_comp, hW, comp_apply, add_comm] using hPairs.mul_left (1 / 4 : ℝ)

include hU in
/-- Weighted input-column square summability gives the paired trace limit.
The equality follows from Parseval in both variables of the nonnegative
matrix of the weighted shear. -/
theorem normalTrace_hasSum
    (h : Summable fun a : ℕ × Bool => ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2) :
    HasSum (normalTracePairDiagonal U hw hM hW B)
      ((1 / 4 : ℝ) * ∑' a : ℕ × Bool, ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2) := by
  have hSum := weighted_adjoint_square_sums (normalTraceWhiteBasis B) U W
    (normalTrace_weight_adjoint hw hM hW) h
  exact hSum.congr_fun (normalTrace_white_diagonal U hU hw hM hW B)

include hU in
/-- The uniform summable price obtained from the unweighted shear square sum
and the actual Fourier taper cap. -/
theorem normalTrace_tsum_bound
    (h : Summable fun a : ℕ × Bool => ‖U (normalTraceWhiteBasis B a)‖ ^ 2) :
    Summable (normalTracePairDiagonal U hw hM hW B) ∧
    (∑' i, normalTracePairDiagonal U hw hM hW B i) ≤
      (M ^ 2 / 4) * ∑' a : ℕ × Bool, ‖U (normalTraceWhiteBasis B a)‖ ^ 2 := by
  have hCap (a : ℕ × Bool) :
      ‖W (U (normalTraceWhiteBasis B a))‖ ^ 2 ≤ M ^ 2 * ‖U (normalTraceWhiteBasis B a)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (normalTrace_weight_bound hw hM hW _) 2
  have hMajor := h.mul_left (M ^ 2)
  have hWeighted := hMajor.of_nonneg_of_le (fun a => sq_nonneg _) hCap
  have hTrace := normalTrace_hasSum U hU hw hM hW B hWeighted
  refine ⟨hTrace.summable, ?_⟩
  rw [hTrace.tsum_eq]
  calc
    _ ≤ (1 / 4 : ℝ) * ∑' a : ℕ × Bool, M ^ 2 * ‖U (normalTraceWhiteBasis B a)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hWeighted.tsum_le_tsum hCap hMajor) (by norm_num)
    _ = _ := by rw [tsum_mul_left]; ring

end Trace

end QG.Scalar.Fields

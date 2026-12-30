import QG.Scalar.BlackHoles.Records.OpticalTransport.PositivePulse
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountInvolution
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The carried logarithm of a guarded occupation reflection has a
commutator derivative in operator norm. -/

noncomputable section
open MeasureTheory Set
open scoped Classical Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls

variable {H : Hilbert}

/-- The positive branch of an involution is zero on its fixed subspace. -/
theorem swapLog_twoCycle (S : Unitary H H) (hS : Function.Involutive S) :
    logValue (positiveUnitaryLog S) = (Real.pi / 2) • (1 - unitaryOp S) := by
  ext v
  have h := installed_log_of_two_cycle _ (positiveUnitaryLog_branch S) v (by
    rw [positiveUnitaryLog_applied]
    exact hS v)
  rw [positiveUnitaryLog_applied] at h
  rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl] at h
  simpa only [smul_apply, sub_apply, one_apply_eq_self, Complex.coe_smul] using h

theorem swapLog_norm (S : Unitary H H) (hS : Function.Involutive S) :
    ‖logValue (positiveUnitaryLog S)‖ ≤ Real.pi := by
  have h1 : ‖(1 : Op H)‖ ≤ 1 :=
    (LinearIsometryEquiv.refl ℂ H.E).toLinearIsometry.norm_toContinuousLinearMap_le
  rw [swapLog_twoCycle S hS, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.pi / 2) * (1 + 1) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h1 S.toLinearIsometry.norm_toContinuousLinearMap_le))
      (by positivity)
    _ = Real.pi := by ring

/-- The same positive logarithm after conjugation by the motion of both
axes. The fixed gate can contain the full guard and the counter. -/
def carriedSwapLog (S : Unitary H H) (W : ℝ → Unitary H H) (q : ℝ) : Op H :=
  unitaryOp (W q) * logValue (positiveUnitaryLog S) * (unitaryOp (W q)).adjoint

theorem carriedSwapLog_norm (S : Unitary H H) (hS : Function.Involutive S)
    (W : ℝ → Unitary H H) (q : ℝ) : ‖carriedSwapLog S W q‖ ≤ Real.pi := by
  have hW : ‖unitaryOp (W q)‖ ≤ 1 := (W q).toLinearIsometry.norm_toContinuousLinearMap_le
  have hWa : ‖(unitaryOp (W q)).adjoint‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  unfold carriedSwapLog
  calc
    _ ≤ ‖unitaryOp (W q) * logValue (positiveUnitaryLog S)‖ * ‖(unitaryOp (W q)).adjoint‖ := norm_mul_le _ _
    _ ≤ (‖unitaryOp (W q)‖ * ‖logValue (positiveUnitaryLog S)‖) * 1 := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ (1 * Real.pi) * 1 := by gcongr; exact swapLog_norm S hS
    _ = Real.pi := by ring

/-- Transporting the entire permitted block gives the commutator
with the same positive logarithm, including the fixed branch. -/
theorem carriedSwapLog_hasDerivAt (S : Unitary H H) (W : ℝ → Unitary H H)
    {q : ℝ} {B : Op H} (hB : B.adjoint = -B)
    (hW : HasDerivAt (fun s => unitaryOp (W s)) (B * unitaryOp (W q)) q) :
    HasDerivAt (carriedSwapLog S W)
      (B * carriedSwapLog S W q - carriedSwapLog S W q * B) q := by
  let T := unitaryOp (W q)
  have ha : HasDerivAt (fun s => (unitaryOp (W s)).adjoint) (-(T.adjoint * B)) q := by
    have h := hW.star
    change HasDerivAt (fun s => (unitaryOp (W s)).adjoint) (star (B * T)) q at h
    rw [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      hB, mul_neg] at h
    exact h
  have hd := (hW.mul_const (logValue (positiveUnitaryLog S))).mul ha
  change HasDerivAt (carriedSwapLog S W) _ q at hd
  convert hd using 1
  simp only [carriedSwapLog, T]
  noncomm_ring

/-- Twice the product of the norms bounds the commutator. Consequently
only the rotation speed on the invariant guarded block is needed. -/
theorem carriedSwapLog_deriv_norm (S : Unitary H H) (hS : Function.Involutive S)
    (W : ℝ → Unitary H H) {q : ℝ} {B : Op H} (hB : B.adjoint = -B)
    (hW : HasDerivAt (fun s => unitaryOp (W s)) (B * unitaryOp (W q)) q) :
    ‖deriv (carriedSwapLog S W) q‖ ≤ 2 * Real.pi * ‖B‖ := by
  rw [(carriedSwapLog_hasDerivAt S W hB hW).deriv]
  calc
    _ ≤ ‖B‖ * ‖carriedSwapLog S W q‖ + ‖carriedSwapLog S W q‖ * ‖B‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 2 * Real.pi * ‖B‖ := by
      have h := mul_le_mul_of_nonneg_right (carriedSwapLog_norm S hS W q) (norm_nonneg B)
      rw [mul_comm ‖B‖]
      linarith

/-- The operator-norm variation density of a carried positive swap.
The envelope derivative and simultaneous rotation are paid separately. -/
theorem placedSwapPulse_deriv_norm (S : Unitary H H) (hS : Function.Involutive S)
    (W : ℝ → Unitary H H) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b)
    {q : ℝ} {B : Op H} (hB : B.adjoint = -B)
    (hW : HasDerivAt (fun s => unitaryOp (W s)) (B * unitaryOp (W q)) q) :
    ‖deriv (placedPositivePulse S W hab φ hφ).op q‖ ≤
      Real.pi * ‖deriv φ q‖ + 2 * Real.pi * φ q * ‖B‖ := by
  have hφd : HasDerivAt φ (deriv φ q) q := ((hφ.1 1).differentiable (by decide) q).hasDerivAt
  have hD := hφd.smul (carriedSwapLog_hasDerivAt S W hB hW)
  have heq : (placedPositivePulse S W hab φ hφ).op = φ • carriedSwapLog S W :=
    funext (placedPositivePulse_op S W hab φ hφ)
  rw [← heq] at hD
  rw [hD.deriv]
  calc
    _ ≤ φ q * ‖B * carriedSwapLog S W q - carriedSwapLog S W q * B‖ +
        ‖deriv φ q‖ * ‖carriedSwapLog S W q‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (hφ.2.1 q)] using norm_add_le
        (φ q • (B * carriedSwapLog S W q - carriedSwapLog S W q * B))
        (deriv φ q • carriedSwapLog S W q)
    _ ≤ φ q * (2 * Real.pi * ‖B‖) + ‖deriv φ q‖ * Real.pi := by
      rw [← (carriedSwapLog_hasDerivAt S W hB hW).deriv]
      exact add_le_add (mul_le_mul_of_nonneg_left (carriedSwapLog_deriv_norm S hS W hB hW) (hφ.2.1 q))
        (mul_le_mul_of_nonneg_left (carriedSwapLog_norm S hS W q) (norm_nonneg _))
    _ = _ := by ring

end QG.Scalar.Records

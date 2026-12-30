import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! The free energy and the signed multiplier reading have directional
quadratic prices measured by the weak radius of the chosen directions. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_nonneg weakPair_abs weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    NormedAddCommGroup (P →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    NormedSpace ℝ (P →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem directional_linear_jets {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {u : P} (hu : ‖u‖ ≤ 1) (A : P →L[ℝ] F) : NewtonJets k u A ‖A‖ := by
  refine ⟨A.contDiff, fun i _ => ?_⟩
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (A.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  | succ i =>
    have hA : fderiv ℝ (A : P → F) = fun _ => A := funext fun z => A.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hA]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ i => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using norm_nonneg A

private theorem directional_quadratic (k : ℕ) {f : E → ℝ} (B : E →L[ℝ] E →L[ℝ] ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hValue : ∀ z, f z = (2 : ℝ)⁻¹ * B z z)
    (hDeriv : ∀ z, HasFDerivAt f (B z) z)
    (hBound : ∀ z v, ‖B z v‖ ≤ 2 * K * (weakNorm z * weakNorm v))
    (T : P →L[ℝ] E) {d : ℝ} (hT : ∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d)
    (u : P) (hu : ‖u‖ ≤ 1) : HighDirectionalJets k u T d f (2 * (K * d ^ 2)) := by
  let A := 2 * (K * d ^ 2)
  let Bₜ := B.bilinearComp T T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hUnit (p : P) (hp : ‖p‖ ≤ 1) : weakNorm (T p) ≤ d := hT p (hp.trans (by norm_num))
  have hTest {z v : E} (hz : weakNorm z ≤ d) (hv : weakNorm v ≤ d) : ‖B z v‖ ≤ A := by
    calc
      _ ≤ 2 * K * (weakNorm z * weakNorm v) := hBound z v
      _ ≤ 2 * K * (d * d) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hz hv (weakNorm_nonneg _) ((weakNorm_nonneg _).trans hz)) (by positivity)
      _ = _ := by dsimp only [A]; ring
  have hRestricted : ‖Bₜ‖ ≤ A := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
    intro p hp
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
    intro q hq
    exact hTest (hUnit p hp.le) (hUnit q hq.le)
  have hFirst : fderiv ℝ f = B := funext fun z => (hDeriv z).fderiv
  have hFirstRestricted : fderiv ℝ (f ∘ T) = Bₜ := by
    funext z
    exact ((hDeriv (T z)).comp z T.hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun _ => rfl)
  have hSecond : fderiv ℝ (fderiv ℝ f) = fun _ => B := by
    rw [hFirst]
    funext z
    have h : HasFDerivAt (B : E → (E →L[ℝ] ℝ)) B z := ContinuousLinearMap.hasFDerivAt _
    exact h.fderiv
  have hSmooth : ContDiff ℝ ∞ f := by
    rw [show f = fun z => (2 : ℝ)⁻¹ * B z z from funext hValue]
    exact contDiff_const.mul (B.contDiff.clm_apply contDiff_id)
  refine ⟨hSmooth, ⟨hSmooth.comp_continuousLinearMap, ?_⟩, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, hValue, norm_mul]
      rw [show ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num [Real.norm_eq_abs]]
      exact (mul_le_mul_of_nonneg_left (hTest (hUnit u hu) (hUnit u hu)) (by norm_num)).trans
        (mul_le_of_le_one_left hA (by norm_num))
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, hFirstRestricted]
      exact ((directional_linear_jets k hu Bₜ).bound i (Nat.le_of_succ_le hi)).trans hRestricted
  · intro v hv
    rw [hFirst]
    let D := (B.flip v).comp T
    refine (directional_linear_jets k hu D).mono ?_
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
    intro p hp
    exact hTest (hUnit p hp.le) hv
  · intro v w hv hw
    rw [hSecond]
    refine ⟨contDiff_const, fun i _ => ?_⟩
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hTest hv hw
    | succ i =>
      simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hA

/-- All directional derivatives of the free quadratic and both weak tests
are controlled by the weak radius of the image of the prescribed ball. -/
theorem high_directional_free (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (T : P →L[ℝ] E) {d : ℝ},
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d) →
      ∀ u, ‖u‖ ≤ 1 → HighDirectionalJets k u T d strongFree (C * d ^ 2) := by
  refine ⟨2, by norm_num, ?_⟩
  intro T d hT u hu
  have hValue (z : E) : strongFree z = (2 : ℝ)⁻¹ * trialWeakPhasePair z z := by
    rw [strongFree_weakNorm, weakPair_self]
    ring
  have hBound (z v : E) : ‖trialWeakPhasePair z v‖ ≤ 2 * (1 : ℝ) * (weakNorm z * weakNorm v) := by
    simpa only [Real.norm_eq_abs, mul_one] using weakPair_abs z v
  simpa only [one_mul] using
    directional_quadratic k trialWeakPhasePair zero_le_one hValue strongFree_hasFDerivAt hBound T hT u hu

/-- The signed quadratic reading retains the actual multiplier price in
all directional derivatives and both weak tests. -/
theorem high_directional_reading (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
      (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
      (hW : ∀ q, |w q| ≤ κ * (c.hbar * ‖q‖))
      (T : P →L[ℝ] E) {d : ℝ}, (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d) →
      ∀ u, ‖u‖ ≤ 1 → HighDirectionalJets k u T d (newtonStrongReading hL hr hκ hw hW)
        (C * (L / r * κ * d ^ 2)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro c L r κ w hL hr hκ hw hW T d hT u hu
  let M := newtonEnergyMultiplier hL hr hκ hw hW
  let B := trialWeakPhasePair.comp M
  have hK : 0 ≤ L / r * κ := mul_nonneg (div_nonneg hL.le hr.le) hκ
  have hBound (z v : E) : ‖B z v‖ ≤ 2 * (L / r * κ) * (weakNorm z * weakNorm v) := by
    change ‖trialWeakPhasePair (M z) v‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ 2 * (weakNorm (M z) * weakNorm v) := weakPair_abs _ _
      _ ≤ 2 * ((L / r * κ * weakNorm z) * weakNorm v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (newtonEnergyMultiplier_weak_bound hL hr hκ hw hW z)
            (weakNorm_nonneg _)) (by norm_num)
      _ = _ := by ring
  exact directional_quadratic k B hK (fun _ => rfl)
    (newtonStrongReading_hasFDerivAt hL hr hκ hw hW) hBound T hT u hu

end QG.Scalar.Fields

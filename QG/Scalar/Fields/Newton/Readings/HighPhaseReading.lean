import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseTranslation

/-! Physical variations and all-order estimates for a signed quadratic reading. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private pair_translate from QG.Scalar.Geometry.Dirichlet.TranslationLaw
open private realMultiplier_physical realMultiplier_norm_le
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private linear_jets freePrice freePrice_pos freePrice_two freePrice_pair freePrice_first
  from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The signed reading has the energy multiplier as its physical gradient. -/
theorem high_phase_reading_pair {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    NewtonKernelPair (newtonStrongReading hL hr hκ hw hW) :=
  NewtonKernelPair.of_exists fun x => ⟨_, newtonStrongReading_hasFDerivAt hL hr hκ hw hW x⟩

/-- The signed reading is invariant under the physical spatial translations. -/
theorem high_phase_reading_translate {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) (b : Space3) (z : E) :
    newtonStrongReading hL hr hκ hw hW (newtonTranslate b z) =
      newtonStrongReading hL hr hκ hw hW z := by
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z), newtonTranslate_apply]
  unfold newtonStrongReading newtonEnergyMultiplier
  rw [realMultiplier_physical, realMultiplier_physical,
    trialWeakPhasePair_physical, trialWeakPhasePair_physical]
  have hcomm : weightAmp (newtonEnergyReadingSymbol c L r w) (DS.translate b y) =
      DS.translate b (weightAmp (newtonEnergyReadingSymbol c L r w) y) := by
    funext k i
    simp only [weightAmp, DS.translate, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomm, pair_translate]

/-- A single positive constant bounds the reading, gradient and weak variation
jets of all finite orders on the unit strong ball. -/
theorem high_phase_reading_jets :
    ∃ D > (0 : ℝ), ∀ {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
      (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
      (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) (k : ℕ) (x : E), ‖x‖ ≤ 1 →
      NewtonKernelJets k x (newtonStrongReading hL hr hκ hw hW)
        (D * (L / r * κ)) (D * (L / r * κ)) (D * (L / r * κ)) := by
  refine ⟨freePrice, freePrice_pos, ?_⟩
  intro c L r κ w hL hr hκ hw hW k x hx
  let C := L / r * κ
  let M := newtonEnergyMultiplier hL hr hκ hw hW
  let F := newtonStrongReading hL hr hκ hw hW
  let B := trialWeakPhasePair.comp M
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hL.le hr.le) hκ
  have hD : 0 ≤ freePrice * C := mul_nonneg freePrice_pos.le hC
  have hM : ‖M‖ ≤ C := realMultiplier_norm_le _ _
  have hB : ‖B‖ ≤ ‖trialWeakPhasePair‖ * C :=
    (ContinuousLinearMap.opNorm_comp_le trialWeakPhasePair M).trans
      (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
  have hweak (z : E) : weakNorm (M z) ≤ C * weakNorm z :=
    newtonEnergyMultiplier_weak_bound hL hr hκ hw hW z
  have hweakPair (z v : E) : ‖B z v‖ ≤ (2 * C) * (weakNorm z * weakNorm v) := by
    change ‖trialWeakPhasePair (M z) v‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ 2 * (weakNorm (M z) * weakNorm v) := weakPair_abs _ _
      _ ≤ 2 * ((C * weakNorm z) * weakNorm v) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hweak z) (weakNorm_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hderiv : fderiv ℝ F = B :=
    funext fun z => (newtonStrongReading_hasFDerivAt hL hr hκ hw hW z).fderiv
  have hgrad : newtonGradient F = M :=
    funext fun z => newton_gradient_eq (newtonStrongReading_hasFDerivAt hL hr hκ hw hW z)
  have hsecond : fderiv ℝ (fderiv ℝ F) = fun _ => B := by
    rw [hderiv]
    exact funext fun _ => B.fderiv
  have hsmooth : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun z => (2 : ℝ)⁻¹ * B z z)
    exact contDiff_const.mul (B.contDiff.clm_apply contDiff_id)
  have hvalue : ‖F x‖ ≤ freePrice * C := by
    have hxweak : weakNorm x ≤ ‖weakHilbert‖ :=
      (weakHilbert.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    have hprice : ‖weakHilbert‖ ^ 2 ≤ freePrice := by
      unfold freePrice
      linarith only [norm_nonneg trialWeakPhasePair, norm_nonneg weakHilbert]
    change ‖(2 : ℝ)⁻¹ * B x x‖ ≤ _
    rw [norm_mul, show ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num [Real.norm_eq_abs]]
    calc
      _ ≤ (2 : ℝ)⁻¹ * ((2 * C) * (weakNorm x * weakNorm x)) :=
        mul_le_mul_of_nonneg_left (hweakPair x x) (by norm_num)
      _ = weakNorm x ^ 2 * C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (weakNorm_nonneg _) hxweak 2).trans hprice) hC
  change NewtonKernelJets k x F (freePrice * C) (freePrice * C) (freePrice * C)
  refine ⟨high_phase_reading_pair hL hr hκ hw hW x,
    ⟨hsmooth, ?_⟩, ?_, ?_, ?_, hD⟩
  · intro i hi
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hvalue
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, hderiv]
      exact ((linear_jets (k := k) hx B).bound i (Nat.le_of_succ_le hi)).trans
        (hB.trans (mul_le_mul_of_nonneg_right freePrice_pair hC))
  · rw [hgrad]
    refine (linear_jets hx M).mono (hM.trans ?_)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((by norm_num : (1 : ℝ) ≤ 2).trans freePrice_two) hC
  · intro v
    rw [hderiv]
    refine (linear_jets hx (B.flip v)).mono ?_
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD (weakNorm_nonneg v))
    intro z
    rw [ContinuousLinearMap.flip_apply]
    calc
      _ ≤ (2 * C) * (weakNorm z * weakNorm v) := hweakPair z v
      _ ≤ (2 * C) * ((‖weakHilbert‖ * ‖z‖) * weakNorm v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (weakHilbert.le_opNorm z) (weakNorm_nonneg v)) (by positivity)
      _ = (2 * ‖weakHilbert‖) * (C * weakNorm v * ‖z‖) := by ring
      _ ≤ freePrice * (C * weakNorm v * ‖z‖) := mul_le_mul_of_nonneg_right freePrice_first
        (mul_nonneg (mul_nonneg hC (weakNorm_nonneg v)) (norm_nonneg z))
      _ = _ := by ring
  · intro v u
    rw [hsecond]
    have hb : ‖B v u‖ ≤ (freePrice * C) * weakNorm v * weakNorm u := by
      calc
        _ ≤ (2 * C) * (weakNorm v * weakNorm u) := hweakPair v u
        _ = 2 * (C * weakNorm v * weakNorm u) := by ring
        _ ≤ freePrice * (C * weakNorm v * weakNorm u) := mul_le_mul_of_nonneg_right freePrice_two
          (mul_nonneg (mul_nonneg hC (weakNorm_nonneg v)) (weakNorm_nonneg u))
        _ = _ := by ring
    refine ⟨contDiff_const, fun i _ => ?_⟩
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hb
    | succ i =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans hb

end QG.Scalar.Fields

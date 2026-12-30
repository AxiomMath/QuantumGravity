import QG.Scalar.Fields.Newton.Angular.NewtonBumpLimit
import QG.Scalar.Fields.Newton.Angular.NewtonCutoffClosure
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

/-! Convergence of the translated position cutoff in the order-two Fourier graph. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering
open QG.Scalar.Records (rotorSpatialInverse)
open private deweightWave strongFourierRep_deweight deweightWave_strongFourierRep
  centerMultiply_eq_vectorRealMul from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

/-- Forget the Fourier graph weight, then switch to position coordinates. -/
private def positionEmbedding : Wave →L[ℝ] Wave :=
  ((rotorSpatialInverse V).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L
    deweightWave

private theorem positionEmbedding_injective : Function.Injective positionEmbedding := by
  intro p q he
  have h : deweightWave p = deweightWave q := (rotorSpatialInverse V).injective he
  apply Lp.ext
  refine (strongFourierRep_deweight p).symm.trans ?_
  rw [h]
  exact strongFourierRep_deweight q

set_option maxHeartbeats 1100000 in
private theorem strong_bump_operator {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) :
    ∃ T : Wave →L[ℝ] Wave, (∀ p, ‖T p‖ ≤ (13 * B) * ‖p‖) ∧
      ∀ p, positionEmbedding (T p) = trialEinsteinCenterMultiply f (positionEmbedding p) := by
  let U := rotorSpatialInverse V
  have hStrong (p : Wave) : ∃ q : Wave, ‖q‖ ≤ (13 * B) * ‖p‖ ∧
      positionEmbedding q = trialEinsteinCenterMultiply f (positionEmbedding p) := by
    have hp := (Lp.memLp p).ae_eq (strongFourierRep_deweight p).symm
    have he : hp.toLp _ = p := Lp.ext (hp.coeFn_toLp.trans (strongFourierRep_deweight p))
    obtain ⟨hq,hN⟩ := trialEinsteinStrongPositionMultiply hf (deweightWave p) hp
    refine ⟨hq.toLp _, hN.trans_eq (by rw [he]), ?_⟩
    change U (deweightWave (hq.toLp _)) = trialEinsteinCenterMultiply f (U (deweightWave p))
    rw [deweightWave_strongFourierRep, U.apply_symm_apply]
  choose T hT hEq using hStrong
  let A : Wave →ₗ[ℝ] Wave :=
    { toFun := T
      map_add' := by
        intro x y
        apply positionEmbedding_injective
        simp only [map_add, hEq, centerMultiply_eq_vectorRealMul hf]
      map_smul' := by
        intro a x
        apply positionEmbedding_injective
        simp only [RingHom.id_apply, map_smul, hEq, centerMultiply_eq_vectorRealMul hf] }
  exact ⟨A.mkContinuous (13 * B) hT, hT, hEq⟩

/-- The growing cutoff fixes the image of each earlier cutoff once
its radius doubles. In combination with uniform graph bounds this
lifts position convergence to the strong Fourier norm. -/
theorem newton_strong_bump (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n)
    (hAt : Tendsto A atTop atTop) (b : Space3) {p : ℕ → Wave} {x : Wave}
    (hp : Tendsto p atTop (𝓝 x)) :
    ∃ q : ℕ → Wave, Tendsto q atTop (𝓝 x) ∧ ∀ n,
      deweightWave (q n) = (rotorSpatialInverse V).symm
        (trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump (A n) b)
          (rotorSpatialInverse V (deweightWave (p n)))) := by
  obtain ⟨B,hB₁,hB⟩ := newton_bump_bound
  choose T hT hEq using fun n => strong_bump_operator (hB _ (hA n) b)
  obtain ⟨hLim,hNest⟩ := newton_bump_limit A hA hAt b
  have hStable (m : ℕ) : ∀ᶠ n in atTop, ∀ z, T n (T m z) = T m z := by
    filter_upwards [hNest m] with n hn
    intro z
    apply positionEmbedding_injective
    rw [hEq, hEq, hn]
  have hPos (z : Wave) : Tendsto (fun n => positionEmbedding (T n z)) atTop
      (𝓝 (positionEmbedding z)) := (hLim _).congr fun n => (hEq n z).symm
  have hBound (n : ℕ) : ‖T n‖ ≤ 13 * B :=
    (T n).opNorm_le_bound (by have := zero_lt_one.trans_le hB₁; positivity) (hT n)
  have hFixed := newton_cutoff_closure positionEmbedding positionEmbedding_injective T hBound
    x (fun m => (hStable m).mono fun _ h => h x) (hPos x)
  have hChanging : Tendsto (fun n => T n (p n - x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hT n (p n - x))
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hp).const_mul (13 * B)
  refine ⟨fun n => T n (p n), ?_, fun n => ?_⟩
  · simpa only [map_sub, sub_add_cancel, zero_add] using hChanging.add hFixed
  · exact ((rotorSpatialInverse V).eq_symm_apply).mpr (hEq n (p n))

end QG.Scalar.Fields

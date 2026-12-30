import QG.Scalar.Fields.Newton.Angular.NewtonStrongBump
import QG.Scalar.Fields.Newton.Angular.NewtonPositionLimit
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! Pull the growing position window back to the transverse strong phase. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private phaseVectorIso from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private taperedPosition_adjoint from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinScreenedMultiplier
open private pack phaseRealMul phaseRealMul_norm phaseRealMul_commute
  pack_phaseRealMul pack_adjoint_phaseRealMul deweightPhase deweightWave deweight_measurable deweight_bound
  weakHilbert_eq_deweight deweightPhase_screen_commute
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport
open private tapered_phase_tendsto from QG.Scalar.Fields.Newton.Angular.NewtonPositionLimit

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)
private abbrev E := ↥freeSpace

private theorem phase_mul_limit (θ : ℕ → Space3 → ℝ) (hθ : ∀ n, Measurable (θ n))
    (hθ₁ : ∀ n k, |θ n k| ≤ 1)
    (hθt : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1))
    {p : ℕ → HilbertPhase} {x : HilbertPhase} (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun n => phaseRealMul (hθ n) (hθ₁ n) (p n)) atTop (𝓝 x) := by
  let T n := phaseRealMul (hθ n) (hθ₁ n)
  have hFixed : Tendsto (fun n => T n x) atTop (𝓝 x) := tapered_phase_tendsto θ hθ hθ₁ hθt x
  have hVar : Tendsto (fun n => T n (p n - x)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (phaseRealMul_norm (hθ n) (hθ₁ n) _).trans_eq (one_mul _))
      (tendsto_iff_norm_sub_tendsto_zero.mp hp)
  simpa only [map_sub, sub_add_cancel, zero_add] using hVar.add hFixed

set_option maxHeartbeats 1100000 in
private theorem strong_screen {f θ θ' : Space3 → ℝ}
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1) (x y : E) (q : Wave)
    (hy : weakHilbert y = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply f (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x)))))
    (hq : deweightWave q = (rotorSpatialInverse V).symm (trialEinsteinCenterMultiply f
      (rotorSpatialInverse V (deweightWave (pack (phaseRealMul hθ hθ₁ (phaseEquiv.symm x.val))))))) :
    y.val = phaseEquiv (hilbertFreeSpace.starProjection
      (phaseRealMul hθ' hθ'₁ (pack.adjoint q))) := by
  let s := phaseRealMul hθ' hθ'₁ (pack.adjoint q)
  let z : E := ⟨phaseEquiv (hilbertFreeSpace.starProjection s),
    hilbertFreeSpace.starProjection_apply_mem s⟩
  suffices y = z from congrArg Subtype.val this
  apply weakHilbert_injective
  let U := rotorSpatialInverse V
  have hIn : trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x) =
      U (deweightWave (pack (phaseRealMul hθ hθ₁ (phaseEquiv.symm x.val)))) := by
    change U (pack (phaseRealMul hθ hθ₁ (weakHilbert x))) = _
    rw [weakHilbert_eq_deweight, phaseRealMul_commute, pack_phaseRealMul]
  rw [hy, hIn, taperedPosition_adjoint, ← hq, weakHilbert_eq_deweight]
  change _ = deweightPhase (phaseEquiv.symm (phaseEquiv (hilbertFreeSpace.starProjection s)))
  rw [ContinuousLinearEquiv.symm_apply_apply, deweightPhase_screen_commute]
  dsimp only [s]
  rw [phaseRealMul_commute, pack_adjoint_phaseRealMul deweight_measurable deweight_bound]

set_option maxHeartbeats 1500000 in
/-- Uniformly bounded moving tapers and the translated growing position
window converge on every converging sequence of strong free phases. -/
theorem newton_strong_screen (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n)
    (hAt : Tendsto A atTop atTop) (b : Space3)
    (θ θ' : ℕ → Space3 → ℝ) (hθ : ∀ n, Measurable (θ n)) (hθ₁ : ∀ n k, |θ n k| ≤ 1)
    (hθ' : ∀ n, Measurable (θ' n)) (hθ'₁ : ∀ n k, |θ' n k| ≤ 1)
    (hθt : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1))
    (hθ't : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ' n k) atTop (𝓝 1))
    {u y : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    (hy : ∀ n, weakHilbert (y n) = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition (hθ' n) (hθ'₁ n)).adjoint
        (trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump (A n) b)
          (trialEinsteinTaperedPosition (hθ n) (hθ₁ n) (weakHilbert (u n)))))) :
    Tendsto y atTop (𝓝 x) := by
  have hU := (phaseEquiv.symm.continuous.tendsto _).comp (tendsto_subtype_rng.mp hu)
  have hT := phase_mul_limit θ hθ hθ₁ hθt hU
  obtain ⟨q,hq,hQ⟩ := newton_strong_bump A hA hAt b ((pack.continuous.tendsto _).comp hT)
  have hT' := phase_mul_limit θ' hθ' hθ'₁ hθ't ((pack.adjoint.continuous.tendsto _).comp hq)
  have hProj := (phaseEquiv.continuous.tendsto _).comp
    ((hilbertFreeSpace.starProjection.continuous.tendsto _).comp hT')
  have hIso (v : HilbertPhase) : pack.adjoint (pack v) = v :=
    DFunLike.congr_fun phaseVectorIso.adjoint_comp_self v
  have hx : phaseEquiv.symm x.val ∈ hilbertFreeSpace := by
    change phaseEquiv (phaseEquiv.symm x.val) ∈ freeSpace
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact x.property
  rw [hIso, hilbertFreeSpace.starProjection_eq_self_iff.mpr hx,
    ContinuousLinearEquiv.apply_symm_apply] at hProj
  apply tendsto_subtype_rng.mpr
  exact hProj.congr fun n => (strong_screen (hθ n) (hθ₁ n) (hθ' n) (hθ'₁ n)
    (u n) (y n) (q n) (hy n) (hQ n)).symm

end QG.Scalar.Fields

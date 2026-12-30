import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinScreenedMultiplier
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinBumpBounds

/-! Strong lifts of the two orders of the screened localization and
their exact adjoint identity for the weak physical pairing. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private phaseRealMul_ae deweightPhase deweight_measurable deweight_bound
  weakHilbert_eq_deweight deweight centerMultiply_eq_vectorRealMul vectorRealMul_inner
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)
private abbrev E := ↥freeSpace

private theorem weakHilbert_injective : Function.Injective weakHilbert := by
  intro x y h
  apply Subtype.ext
  apply phaseEquiv.symm.injective
  rw [weakHilbert_eq_deweight, weakHilbert_eq_deweight] at h
  ext i : 2
  have hx := phaseRealMul_ae deweight_measurable deweight_bound (phaseEquiv.symm x.val) i
  have hy := phaseRealMul_ae deweight_measurable deweight_bound (phaseEquiv.symm y.val) i
  have he : ⇑((deweightPhase (phaseEquiv.symm x.val)).ofLp i) =ᵐ[volume]
      ⇑((deweightPhase (phaseEquiv.symm y.val)).ofLp i) :=
    Filter.Eventually.of_forall fun k => congrArg (fun p : HilbertPhase => p.ofLp i k) h
  filter_upwards [hx.symm.trans (he.trans hy)] with k hk
  exact mul_left_cancel₀ (by
    have hpos : 0 < deweight k := by unfold deweight; positivity
    exact_mod_cast hpos.ne') hk

private theorem centerMultiply_add {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (p q : Wave) :
    trialEinsteinCenterMultiply f (p + q) =
      trialEinsteinCenterMultiply f p + trialEinsteinCenterMultiply f q := by
  simp only [centerMultiply_eq_vectorRealMul hf, map_add]

private theorem centerMultiply_smul {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (r : ℝ) (p : Wave) :
    trialEinsteinCenterMultiply f (r • p) = r • trialEinsteinCenterMultiply f p := by
  simp only [centerMultiply_eq_vectorRealMul hf, map_smul]

/-- The two Fourier tapers and the screen define a bounded map on the
strong phase space. Its weak representative is the original tapered
position factorization. -/
theorem trialEinsteinScreenedPositionMap {f θ θ' : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1) :
    ∃ K : E →L[ℝ] E, ∀ x : E,
      weakHilbert (K x) = hilbertFreeSpace.starProjection
        ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
          (trialEinsteinCenterMultiply f
            (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x)))) ∧
      ‖phaseEquiv.symm (K x).val‖ ≤ 13 * B * ‖phaseEquiv.symm x.val‖ := by
  obtain ⟨K, hK⟩ := Classical.skolem.mp
    (trialEinsteinScreenedPositionMultiply hf hθ hθ₁ hθ' hθ'₁)
  let T : E →ₗ[ℝ] E :=
    { toFun := K
      map_add' := fun x y => weakHilbert_injective (by
        simp only [map_add, (hK (x + y)).1, (hK x).1, (hK y).1, centerMultiply_add hf])
      map_smul' := fun r x => weakHilbert_injective (by
        simp only [RingHom.id_apply, map_smul, (hK (r • x)).1, (hK x).1, centerMultiply_smul hf]) }
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf.2.2 0).1
  let C := ‖phaseEquiv.toContinuousLinearMap‖ * (13 * B) * ‖phaseEquiv.symm.toContinuousLinearMap‖
  have hT (x : E) : ‖T x‖ ≤ C * ‖x‖ := by
    have h₁ := phaseEquiv.toContinuousLinearMap.le_opNorm (phaseEquiv.symm (K x).val)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h₁
    have h₂ := phaseEquiv.symm.toContinuousLinearMap.le_opNorm x.val
    change ‖phaseEquiv.symm x.val‖ ≤ ‖phaseEquiv.symm.toContinuousLinearMap‖ * ‖x‖ at h₂
    change ‖(K x).val‖ ≤ _
    calc
      _ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * ‖phaseEquiv.symm (K x).val‖ := h₁
      _ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * (13 * B * ‖phaseEquiv.symm x.val‖) :=
        mul_le_mul_of_nonneg_left (hK x).2 (norm_nonneg _)
      _ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * (13 * B *
          (‖phaseEquiv.symm.toContinuousLinearMap‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (norm_nonneg _)
      _ = _ := by dsimp [C]; ring
  exact ⟨T.mkContinuous C hT, hK⟩

/-- The adjoint is obtained by exchanging the input and output frequency
tapers around the same real translated position window. -/
theorem trialEinsteinScreenedPositionMap_adjoint {f θ θ' : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1)
    (K : E →L[ℝ] E)
    (hK : ∀ x : E, weakHilbert (K x) = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply f
          (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x))))) :
    ∃ K' : E →L[ℝ] E,
      (∀ g v : E, trialWeakPhasePair (K' g) v = trialWeakPhasePair g (K v)) ∧
      ∀ g : E, ‖phaseEquiv.symm (K' g).val‖ ≤ 13 * B * ‖phaseEquiv.symm g.val‖ := by
  obtain ⟨K', hK'⟩ := trialEinsteinScreenedPositionMap hf hθ' hθ'₁ hθ hθ₁
  refine ⟨K', ?_, fun g => (hK' g).2⟩
  intro g v
  change 2 * ⟪weakHilbert (K' g), weakHilbert v⟫_ℝ = 2 * ⟪weakHilbert g, weakHilbert (K v)⟫_ℝ
  rw [(hK' g).1, hK v, hilbertFreeSpace.inner_starProjection_left_eq_right,
    hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem v),
    ← hilbertFreeSpace.inner_starProjection_left_eq_right,
    hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem g),
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  simp only [centerMultiply_eq_vectorRealMul hf, vectorRealMul_inner]

/-- Construct the centre pullback and its weak adjoint using the same
given bound at each translated window. -/
theorem trialEinsteinCenterPullback_of_TaperedPosition_atBound
    {η θ θ' : Space3 → ℝ} {A R B : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hBump : ∀ b, trialEinsteinMultiplierBound (trialEinsteinPositionBump η A b) B)
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1)
    (hK : ∀ b v, weakHilbert (L.localize b v) = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b)
          (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert v))))) :
    ∃ P : TrialEinsteinCenterPullback L, ∀ b g,
      ‖phaseEquiv.symm (P.localizeAdjoint b g).val‖ ≤ 13 * B * ‖phaseEquiv.symm g.val‖ := by
  classical
  let U := trialEinsteinTaperedPosition hθ hθ₁
  let Q (f : Space3 → ℝ) (x : E) := hilbertFreeSpace.starProjection
    (U.adjoint (trialEinsteinCenterMultiply f (U (weakHilbert x))))
  have hG (f : Space3 → ℝ) (x : E) (h : ∃ B, trialEinsteinMultiplierBound f B) :
      ∃ y : E, weakHilbert y = Q f x := by
    obtain ⟨B, hB⟩ := h
    obtain ⟨y, hy, _⟩ := trialEinsteinTaperedPosition_strongPullback hB hθ hθ₁ x
    exact ⟨y, hy⟩
  let G (f : Space3 → ℝ) (x : E) :=
    if h : ∃ B, trialEinsteinMultiplierBound f B then (hG f x h).choose else 0
  have hChoose (f : Space3 → ℝ) (x : E) (h : ∃ B, trialEinsteinMultiplierBound f B) :
      weakHilbert (G f x) = Q f x := by
    rw [show G f x = (hG f x h).choose from dite_eq_left h]
    exact (hG f x h).choose_spec
  choose adj hAdj hBound using fun b =>
    trialEinsteinScreenedPositionMap_adjoint (hBump b) hθ hθ₁ hθ' hθ'₁ (L.localize b) (hK b)
  exact ⟨trialEinsteinCenterPullback_of_L2 L U
    (trialEinsteinTaperedPosition_ae L hθ hθ₁ hθR) G hChoose adj hAdj, hBound⟩

/-- A fixed smooth window supplies a common bound for its dilations and
translations once the installed factorization is known. -/
theorem trialEinsteinCenterPullback_of_TaperedPosition
    {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1)
    (hK : ∀ b v, weakHilbert (L.localize b v) = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b)
          (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert v))))) :
    ∃ (P : TrialEinsteinCenterPullback L) (C : ℝ), 0 ≤ C ∧
      ∀ b g, ‖phaseEquiv.symm (P.localizeAdjoint b g).val‖ ≤ C * ‖phaseEquiv.symm g.val‖ := by
  obtain ⟨B, hB, hBump⟩ := trialEinsteinPositionBump_multiplier_uniform hη hηc hη₀
  obtain ⟨P, hP⟩ := trialEinsteinCenterPullback_of_TaperedPosition_atBound L (hBump A hA)
    hθ hθ₁ hθR hθ' hθ'₁ hK
  exact ⟨P, 13 * B, by positivity, hP⟩

end QG.Scalar.Scattering

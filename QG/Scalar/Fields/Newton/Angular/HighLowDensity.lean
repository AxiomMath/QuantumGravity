import QG.Scalar.Fields.Newton.Angular.HighLowWindow
import QG.Scalar.Fields.Newton.Angular.HighDensityWeak

/-! The weak Taylor density and its Cartesian jets at an installed center. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace
private abbrev PhaseJet := Space3 →L[ℝ] E
private abbrev PhaseDual := E →L[ℝ] ℝ
private abbrev First := Space3 →L[ℝ] ℝ
private abbrev Second := Space3 →L[ℝ] First
private local instance : NormedAddCommGroup PhaseJet := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseJet := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup PhaseDual := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseDual := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup Second := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Second := ContinuousLinearMap.toNormedSpace

/-- Compose a scalar density whose first two derivatives use weak
directions with an installed window whose directions carry inverse widths. -/
theorem high_low_position {K d P ℓ : ℝ}
    (hK : 1 ≤ K) (hd : 0 < d) (hP : 0 ≤ P) (hℓ : 1 ≤ ℓ)
    (f : E → ℝ) (hf : Differentiable ℝ f) (hf₁ : Differentiable ℝ (fderiv ℝ f))
    (q : Space3 → E) (q₁ : Space3 → PhaseJet) (q₂ : Space3 → Space3 →L[ℝ] PhaseJet)
    (hq₁ : ∀ b, HasFDerivAt q (q₁ b) b) (hq₂ : ∀ b, HasFDerivAt q₁ (q₂ b) b)
    (hWeak : ∀ b, weakNorm (q b) ≤ d)
    (hWeak₁ : ∀ b v, weakNorm (q₁ b v) ≤ K * d * ℓ⁻¹ * ‖v‖)
    (hWeak₂ : ∀ b v w, weakNorm (q₂ b v w) ≤ K * d * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖)
    (hValue : ∀ b, |f (q b)| ≤ P * d ^ 3 * weakNorm (q b))
    (hFirst : ∀ b v, |fderiv ℝ f (q b) v| ≤ P * d ^ 3 * weakNorm v)
    (hSecond : ∀ b v w, |fderiv ℝ (fderiv ℝ f) (q b) v w| ≤
      P * d ^ 2 * weakNorm v * weakNorm w) :
    let F := fun b => f (q b)
    let B := (1 + K + K ^ 2) * P * d ^ 4
    Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) ∧
      (∀ b, |F b| ≤ B ∧ ‖fderiv ℝ F b‖ ≤ B * ℓ⁻¹ ∧
        ‖fderiv ℝ (fderiv ℝ F) b‖ ≤ B * (ℓ⁻¹)^2) ∧
      ∀ b, |F b| ≤ B / d * weakNorm (q b) := by
  intro F B
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hInv : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr (zero_le_one.trans hℓ)
  have hC : 1 ≤ 1 + K + K ^ 2 := by linarith only [hK₀, sq_nonneg K]
  have hC₁ : K ≤ 1 + K + K ^ 2 := by linarith only [sq_nonneg K]
  have hC₂ : K ^ 2 + K ≤ 1 + K + K ^ 2 := by linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD (b : Space3) : HasFDerivAt F ((fderiv ℝ f (q b)).comp (q₁ b)) b :=
    ((hf (q b)).hasFDerivAt).comp b (hq₁ b)
  have hD₁ (b : Space3) := (hD b).fderiv
  have hA (b : Space3) : HasFDerivAt (fun s => fderiv ℝ f (q s))
      ((fderiv ℝ (fderiv ℝ f) (q b)).comp (q₁ b)) b :=
    (hf₁ (q b)).hasFDerivAt.comp b (hq₁ b)
  have hD₂ (b : Space3) := (hA b).clm_comp (hq₂ b)
  have hEq : fderiv ℝ F = fun b => (fderiv ℝ f (q b)).comp (q₁ b) := funext hD₁
  have hHess (b v w : Space3) : fderiv ℝ (fderiv ℝ F) b v w =
      fderiv ℝ (fderiv ℝ f) (q b) (q₁ b v) (q₁ b w) +
        fderiv ℝ f (q b) (q₂ b v w) := by
    rw [hEq, (hD₂ b).fderiv]
    change fderiv ℝ f (q b) (q₂ b v w) +
      fderiv ℝ (fderiv ℝ f) (q b) (q₁ b v) (q₁ b w) = _
    exact add_comm _ _
  have hLocal (b : Space3) : |F b| ≤ B / d * weakNorm (q b) := by
    have hQuot : B / d = (1 + K + K ^ 2) * P * d ^ 3 := by
      apply (div_eq_iff hd.ne').mpr
      dsimp only [B]
      ring
    rw [hQuot]
    exact (hValue b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP hC) (by positivity)) (weakNorm_nonneg _))
  refine ⟨fun b => (hD b).differentiableAt, ?_, ?_, hLocal⟩
  · rw [hEq]
    exact fun b => (hD₂ b).differentiableAt
  intro b
  refine ⟨(hLocal b).trans ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hWeak b) (div_nonneg hB hd.le)).trans_eq
      (div_mul_cancel₀ B hd.ne')
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB hInv)
    intro v
    rw [hD₁, ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    refine (hFirst b _).trans ?_
    calc
      _ ≤ P * d ^ 3 * (K * d * ℓ⁻¹ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hWeak₁ b v) (by positivity)
      _ = K * P * d ^ 4 * ℓ⁻¹ * ‖v‖ := by ring
      _ ≤ _ := by dsimp only [B]; gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (sq_nonneg _))
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs, hHess]
    refine (abs_add_le _ _).trans (add_le_add (hSecond b _ _) (hFirst b _) |>.trans ?_)
    calc
      _ ≤ P * d ^ 2 * (K * d * ℓ⁻¹ * ‖v‖) * (K * d * ℓ⁻¹ * ‖w‖) +
          P * d ^ 3 * (K * d * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖) := by
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left (hWeak₁ b v) (by positivity))
            (hWeak₁ b w) (weakNorm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hWeak₂ b v w) (by positivity))
      _ = (K ^ 2 + K) * P * d ^ 4 * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖ := by ring
      _ ≤ B * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖ := by dsimp only [B]; gcongr

/-- The installed density has weak quartic cost and one strong smallness
factor. The local envelope retains one factor of the localized weak norm. -/
theorem high_low_density (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ}
      (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ (N : ℕ) {y : Amp} {d t β : ℝ}, X 2 y → 0 < d → weakNorm (newtonPoint y) ≤ d →
        ‖newtonPoint y‖ ≤ t → t ≤ r → 0 ≤ β → β ≤ t →
        let f := fun b => trialEinsteinDensity c N β (L.localize b (newtonPoint y))
        let B := C * t * d ^ 4
        Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧
          (∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
            ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2) ∧
          ∀ b, |f b| ≤ B / d * weakNorm (L.localize b (newtonPoint y)) := by
  obtain ⟨K, hK, hWindow⟩ := high_low_window
  obtain ⟨r, C, hr, hC, hDensity⟩ := high_density_weak c
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨r / K, (1 + K + K ^ 2) * C * K, div_pos hr hK₀, by positivity, ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ N y d t β hy hd hz hzt htr hβ hβt
  obtain ⟨q₁, q₂, hq₁, hq₂, hQ⟩ := hWindow L hℓ hθ hθ₁ hθR hθ' hθ'₁ hy
  let q (b : Space3) := L.localize b (newtonPoint y)
  let f := trialEinsteinDensity c N β
  have ht : 0 ≤ t := (norm_nonneg _).trans hzt
  have hLoc (b : Space3) : weakNorm (q b) ≤ d := (hQ b).2.1.trans hz
  have hStrong (b : Space3) : ‖q b‖ ≤ K * t :=
    (hQ b).1.trans (mul_le_mul_of_nonneg_left hzt hK₀.le)
  have htR : K * t ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hK₀).mp htr
  have hβT : β ≤ K * t := hβt.trans (le_mul_of_one_le_left ht hK)
  have hPhase (b : Space3) := hDensity N (q b) hβ hβT (hStrong b) htR (hLoc b)
  have hVal (b : Space3) : |f (q b)| ≤ (C * (K * t)) * d ^ 3 * weakNorm (q b) := by
    have h := (hDensity N (q b) hβ hβT (hStrong b) htR le_rfl).1
    rw [pow_succ] at h
    calc
      _ ≤ C * (K * t) * (weakNorm (q b) ^ 3 * weakNorm (q b)) := h
      _ ≤ C * (K * t) * (d ^ 3 * weakNorm (q b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (weakNorm_nonneg _) (hLoc b) 3) (weakNorm_nonneg _)) (by positivity)
      _ = _ := by ring
  have h₁ (b v : Space3) : weakNorm (q₁ b v) ≤ K * d * ℓ⁻¹ * ‖v‖ :=
    ((hQ b).2.2.1 v).trans (by gcongr)
  have h₂ (b v w : Space3) : weakNorm (q₂ b v w) ≤ K * d * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖ :=
    ((hQ b).2.2.2 v w).trans (by gcongr)
  have result := high_low_position hK hd (P := C * (K * t)) (by positivity) hℓ f
    (fun p => (trialEinsteinDensity_hasFDerivAt c N β p).differentiableAt)
    (fun p => (trialEinsteinDensity_fderiv_hasFDerivAt c N β p).differentiableAt)
    q q₁ q₂ hq₁ hq₂ hLoc h₁ h₂ hVal (fun b => (hPhase b).2.1) (fun b => (hPhase b).2.2)
  simpa only [q, f, mul_assoc] using result

end QG.Scalar.Fields

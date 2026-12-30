import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinLocal
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadThinIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterLow

/-! A test supported on a thin frequency set gains its square root volume
in both terms of the installed center derivative. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private centerPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakNorm weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The unit-energy hypothesis is on the incoming state alone. Both
the mass and the removal Grams use the same translated window. -/
theorem broad_thin_center : ∃ C > (0 : ℝ), ∀ {S : Set Space3},
    MeasurableSet S → volume S < ⊤ →
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {x : ↥freeSpace} {v : Amp}, weakNorm x ≤ 1 → X 2 v → (∀ k ∉ S, v k = 0) →
      ∀ {B : ℝ}, 0 ≤ B → ∀ (d : Space3 → ℝ) (g : Space3 → ↥freeSpace),
        Measurable d → (∀ b, |d b| ≤ B * weakNorm (L.localize b x) ∧ weakNorm (g b) ≤ B) →
        |∫ b, ‖L.wave b x‖ ^ 2 * trialWeakPhasePair (g b) (L.localize b (newtonPoint v)) +
          d b * centerPair (L.wave b) x (newtonPoint v)| ≤
            C * B * (ℓ * Real.sqrt ℓ) * Real.sqrt (volume.real S) * normAmp v := by
  obtain ⟨K,hK,hLoc⟩ := broad_thin_local
  obtain ⟨J,hJ,hWave⟩ := broad_thin_position
  obtain ⟨V,hV,hVolume⟩ := newton_localized_volume
  obtain ⟨_,_,hBump⟩ := newton_bump_bound
  refine ⟨2*K + 2*V*J,by positivity,?_⟩
  intro S hS hVol θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ x v hx hv hs B hB d g hd hg
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hG : Measurable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    (trialPositionBump_contDiff 0).continuous.measurable.comp (by fun_prop)
  obtain ⟨hD,hNorm⟩ := hVolume hℓ hB hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁)
    x (fun b => L.localize b x)
    (fun b => trialEinsteinInstalledLocalizer_eq L hG (fun _ => positionBump_abs_le_one _)
      (trialPositionBump_scaled_integrable ℓ hℓ₀) hθ hθ₁ hθR hθ' hθ'₁ b (hBump ℓ hℓ b) x)
    d hd (fun b => (hg b).1)
  let A := ℓ * Real.sqrt ℓ
  let P := Real.sqrt (volume.real S) * normAmp v
  have hA : 0 ≤ A := by unfold A; positivity
  have hn : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hP : 0 ≤ P := by unfold P; positivity
  have hN : ‖hD.toLp d‖ ≤ V*B*A :=
    hNorm.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hx) hA)
  have hW : ∀ᵐ b ∂volume, ‖L.wave b (newtonPoint v)‖ ≤ J*P := by
    filter_upwards [trialEinsteinTaperedPosition_ae L hθ (taper_abs hθ₁) hθR (newtonPoint v),
      hWave hS hVol hθ (taper_abs hθ₁) hv hs] with b hb hk
    rw [← hb]
    exact hk.trans_eq (mul_assoc _ _ _)
  let a (b : Space3) := trialWeakPhasePair (g b) (L.localize b (newtonPoint v))
  have ha (b : Space3) : |a b| ≤ 2 * (B * (K*A*P)) := by
    have h := hLoc hS hVol L hℓ hθ hθ₁ hθR hθ' hθ'₁ hv hs b
    refine (weakPair_abs _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact mul_le_mul (hg b).2 (h.trans_eq (mul_assoc _ _ _)) (norm_nonneg _) hB
  refine (broad_thin_integral L hθ (taper_abs hθ₁) hθR (by positivity) (by positivity)
    (by positivity) hx hW hD hN ha).trans_eq ?_
  unfold A P
  ring

end QG.Scalar.Dynamics.Radiation

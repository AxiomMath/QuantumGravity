import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenReachedBootstrap

/-! Ordinary cylindrical order 44 of the reached cutoff limit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- At the same cutoff limit, a signed rate and increment estimate below
the bootstrap caps yields ordinary order 44 with every positive scale
loss. All cutoff, time and component quantifiers are inside the common
large-scale threshold. -/
theorem eventually_carrierReached_ordinary_fortyFour_of_frozen_signed_bootstrap
    {C CE CH T ρ γ η : ℝ} (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH)
    (hρ : 0 < ρ) (hρT : ρ < T) (hγ : 0 ≤ γ) (hη : 44*γ < η) :
    ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, 0 ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
    let D := Icc (-ρ) ρ
    let I := Ioo (-T) T
    let μ := weakScale S
    let ε := S ^ (-γ)
    let cap := S^(1/100 : ℝ)
    ∀ (u : ℕ → ℝ → CylinderReducedState) (v : ℝ → CylinderReducedState)
      (B : ℕ → ℝ → Index → Index → CylinderL1) (H : ℕ → ℝ → ℝ),
    let E n t := Real.sqrt (carrierSymmetricEnergySq ε 22 n (B n t) (fun k => u n t (.inr k)))
    TendstoUniformlyOn u v atTop D →
    (∀ᶠ n in atTop,
      ContinuousOn (E n) I ∧ ContinuousOn (H n) I ∧
      (∀ t ∈ I, carrierReachedConfigurationHigh ε 22 n (u n t) ≤ H n t) ∧
      E n 0 < cap*μ ∧ H n 0 < cap*μ^2 ∧
      (∀ t ∈ D, (∀ k, cylinderCut n (u n t k) = u n t k) ∧
        (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2) ∧
      (∀ r : ℝ, 0 < r → r ≤ T →
        (∀ t ∈ Ioo (-r) r, E n t < cap*μ ∧ H n t < cap*μ^2) →
        ∀ t ∈ Ioo (-r) r,
          E n t ≤ CE*μ + C*∫ x in Ι 0 t, ((1+Q*μ^2)*E n x + Q*μ*H n x) ∧
          H n t ≤ CH*μ^2 + C*μ*∫ x in Ι 0 t, (E n x + H n x))) →
    (∀ t ∈ D, ∀ j : ReducedComponent,
      eLpNorm (cylinderWeightedMode 22 (fun l ξ => v t (.inl j) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (S^η*μ^2)) ∧
    (∀ t ∈ D, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode 22 (fun l ξ => v t (.inr k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (2*S^η*μ)) := by
  let β := η - 44*γ
  have hβ : 0 < β := sub_pos.mpr hη
  have hT : 0 ≤ T := (hρ.trans hρT).le
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_carrierReached_high_caps_of_frozen_signed_bootstrap hC hCE hCH hT hβ] with S hS hBoot
  intro Q hQ hQmax D I μ ε cap u v B H E hu hBounds
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hη' : 44*γ+β ≤ η := by dsimp [β]; linarith
  have hDI : D ⊆ I := fun _ ht => abs_lt.mp ((abs_le.mpr ht).trans_lt hρT)
  have hHigh : ∀ᶠ n in atTop, ∀ t ∈ D,
      (∀ k, cylinderCut n (u n t k) = u n t k) ∧
      (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2 ∧
      E n t ≤ S^β*μ ∧ carrierReachedConfigurationHigh ε 22 n (u n t) ≤ S^β*μ^2 := by
    filter_upwards [hBounds] with n hn
    obtain ⟨he,hH,hinc,he₀,hH₀,hRows,hSigned⟩ := hn
    have hBoth := hBoot Q hQ hQmax (E n) (H n) he hH
      (fun t ht => ⟨Real.sqrt_nonneg _, (norm_nonneg _).trans (hinc t ht)⟩)
      ⟨he₀,hH₀⟩ hSigned
    intro t ht
    obtain ⟨hcut,hrows⟩ := hRows t ht
    obtain ⟨heₜ,hHₜ⟩ := hBoth t (hDI ht)
    exact ⟨hcut,hrows,heₜ.le,(hinc t (hDI ht)).trans hHₜ.le⟩
  constructor
  · intro t ht j
    have hincr := carrierReachedHigherIncrement_bound_of_uniform hu ε 22
      (hHigh.mono fun _ hn t ht => ⟨fun j => (hn t ht).1 (.inl j),(hn t ht).2.2.2⟩) t ht j
    simpa only [mul_assoc] using cylinderOrdinaryFortyFour_le_of_rescaled
      hS hγ hη' (sq_nonneg μ) (v t (.inl j)) hincr
  · intro t ht k
    have hrate := carrierReachedHigherRate_bound_of_uniform hu ε 22 B
      (hHigh.mono fun _ hn t ht => ⟨fun k => (hn t ht).1 (.inr k),(hn t ht).2.1,
        (hn t ht).2.2.1⟩) t ht k
    rw [show 2*(S^β*μ) = S^β*(2*μ) by ring] at hrate
    have h := cylinderOrdinaryFortyFour_le_of_rescaled hS hγ hη'
      (show 0 ≤ 2*μ by positivity) (v t (.inr k)) hrate
    simpa only [show S^η*(2*μ) = 2*S^η*μ by ring] using h

end QG.Scalar.Geometry.AuxiliaryPrice

import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoupledSigned
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighBootstrap

open Filter Set QG.ScalarModel
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A fixed bootstrap cap on an already reached orbit yields every
positive scale loss once the coupled integral estimates hold below it. -/
theorem eventually_carrierReached_high_caps_of_frozen_signed_bootstrap
    {C CE CH T β : ℝ} (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH)
    (hT : 0 ≤ T) (hβ : 0 < β) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (E H : ℝ → ℝ), ContinuousOn E (Ioo (-T) T) → ContinuousOn H (Ioo (-T) T) →
      (∀ t ∈ Ioo (-T) T, 0 ≤ E t ∧ 0 ≤ H t) →
      (E 0 < cap*μ ∧ H 0 < cap*μ^2) →
      (∀ r : ℝ, 0 < r → r ≤ T →
        (∀ t ∈ Ioo (-r) r, E t < cap*μ ∧ H t < cap*μ^2) →
        ∀ t ∈ Ioo (-r) r,
          E t ≤ CE*μ + C*∫ x in Ι 0 t, ((1+Q*μ^2)*E x + Q*μ*H x) ∧
          H t ≤ CH*μ^2 + C*μ*∫ x in Ι 0 t, (E x + H x)) →
      ∀ t ∈ Ioo (-T) T, E t < S^β*μ ∧ H t < S^β*μ^2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_carrierSignedEnergy_strict_bootstrap_frozen hC hCE hCH hT
      (show (0 : ℝ) < 1/200 by norm_num),
    eventually_carrierSignedEnergy_strict_bootstrap_frozen hC hCE hCH hT hβ] with S hS hHalf hSharp
  intro Q hQ hQmax μ cap E H hE hH hNonneg hInit hSigned
  have hS₀ := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _)
    (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hCap : S^(1/200 : ℝ) < cap := Real.rpow_lt_rpow_of_exponent_lt hS (by norm_num)
  have hImprove (r : ℝ) (hr : 0 < r) (hrT : r < T)
      (hInside : ∀ t ∈ Ioo (-r) r, E t < cap*μ ∧ H t < cap*μ^2) :
      ∀ t ∈ Ioo (-r) r, E t ≤ S^(1/200 : ℝ)*μ ∧ H t ≤ S^(1/200 : ℝ)*μ^2 := by
    have hSub : Ioo (-r) r ⊆ Ioo (-T) T := fun _ ht =>
      abs_lt.mp ((abs_lt.mpr ht).trans hrT)
    have hI := hSigned r hr hrT.le hInside
    intro t ht
    obtain ⟨he,hh⟩ := hHalf Q hQ hQmax hrT.le E H (hE.mono hSub) (hH.mono hSub)
      (fun x hx => hNonneg x (hSub hx)) (fun x hx => (hI x hx).1) (fun x hx => (hI x hx).2) t ht
    exact ⟨he.le,hh.le⟩
  have hHold := carrierReached_caps_of_strict_improvement (mul_lt_mul_of_pos_right hCap hμ)
    (mul_lt_mul_of_pos_right hCap (sq_pos_of_pos hμ)) hE hH hInit hImprove
  intro t ht
  have hI := hSigned T ((abs_nonneg t).trans_lt (abs_lt.mpr ht)) le_rfl hHold
  exact hSharp Q hQ hQmax le_rfl E H hE hH hNonneg
    (fun x hx => (hI x hx).1) (fun x hx => (hI x hx).2) t ht

end QG.Scalar.Geometry.AuxiliaryPrice

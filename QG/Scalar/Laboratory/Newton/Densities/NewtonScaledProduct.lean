import QG.Scalar.Laboratory.Newton.Flow.NewtonCutProduct
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelDilation

/-! The energy cutoff product on dilated strong balls. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Positive dilations preserve the order-zero weak Hessian price of the
cutoff product. The other jet prices are uniform over the scale interval. -/
theorem newton_scaled_product (c : Constants) {T K : ℝ} (hT : 0 < T) (hK : 0 < K) :
    ∃ M > (0 : ℝ), ∀ {a : ℝ}, 0 < a → T * Real.sqrt a ≤ 1 →
      ∀ (S : ℝ) (k : ℕ) {D : ℝ}, 0 < D → ∃ B > (0 : ℝ),
        ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ S → ∀ {x : E} {f : E → ℝ},
          let t := T * Real.sqrt a
          let W := newtonPhaseDilation (zero_lt_one.trans_le hs)
          let F := fun z => newtonMassCut c a (strongFree z) * f z
          let H := fun z => s⁻¹ * F (W z)
          (∀ z, HasFDerivAt F (trialWeakPhasePair (newtonGradient F z)) z) →
          ‖W x‖ ≤ t →
          NewtonKernelJets 0 (W x) f (K * t ^ 7) (K * t ^ 6) (K * t ^ 5) →
          NewtonKernelJets k (W x) f D D D →
          (∃ A C, NewtonKernelJets 0 x H A C (M * Real.sqrt a)) ∧
            NewtonKernelJets k x H B B B := by
  obtain ⟨M, hM, hCut⟩ := newton_cut_product c hT hK
  refine ⟨M, hM, ?_⟩
  intro a ha hRadius S k D hD
  obtain ⟨P, hP, hProduct⟩ := hCut ha hRadius k hD
  obtain ⟨L0, _, hDil0⟩ := newton_kernel_dilation S 0
  obtain ⟨L, _, hDil⟩ := newton_kernel_dilation S k
  let B := max 1 L * P
  have hB : 0 < B := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hP
  have hHess : (if k = 0 then 1 else L) ≤ max 1 L := by
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨B, hB, ?_⟩
  intro s hs hS x f t W F H hp hx h0 hk
  obtain ⟨⟨A, C, hF0⟩, hFk⟩ := hProduct hx h0 hk
  refine ⟨⟨L0 * A, L0 * C, ?_⟩, ?_⟩
  · simpa only [ite_true, one_mul] using hDil0 hs hS hp hF0
  · have hPrice : L * P ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le
    exact (hDil hs hS hp hFk).mono hPrice hPrice (mul_le_mul_of_nonneg_right hHess hP.le)

end QG.Scalar.Laboratory

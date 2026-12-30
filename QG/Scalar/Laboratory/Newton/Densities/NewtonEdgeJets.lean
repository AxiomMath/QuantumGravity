import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgePrices
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramIncrements
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelSeries

/-! The three cost exponents of both actual localized kernels and
arbitrary strong derivatives with two unweighted test slots. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The degree and edge parameters are chosen after the strong
differentiation order and the derivative constant. The price for
the weak Hessian itself is proportional to t⁵ uniformly in all of them. -/
theorem newton_edge_mass_jets (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ k : ℕ, ∃ D > (0:ℝ),
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (N : ℕ) {t β : ℝ}, 0 ≤ β → β ≤ t → t ≤ r →
        ∀ x : ↥freeSpace, ‖x‖ ≤ t →
          let f := trialEinsteinCenterMass L c N β
          NewtonKernelJets 0 x f (K*t^7) (K*t^6) (K*t^5) ∧
          NewtonKernelJets k x f D D D := by
  obtain ⟨r,M,hr,hM,price⟩ := newton_edge_mass_price c
  obtain ⟨K,hK,jets⟩ := newton_kernel_series (lt_min hr zero_lt_one) (min_le_right _ _)
  refine ⟨min r 1 / 12,K*M,div_pos (lt_min hr zero_lt_one) (by norm_num),mul_pos hK hM,
    fun k => ?_⟩
  obtain ⟨D,hD,high⟩ := jets k
  refine ⟨D*M,mul_pos hD hM,?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L N t β hβ hβt ht x hx
  have h := newton_mass_increments c F j hj hq ℓ hℓ hℓ₁ β
  exact high (m := 5) h hM.le (hβ.trans hβt) ht (fun u htu hu n =>
    price F j hj hq ℓ hℓ hℓ₁ n hβ (hβt.trans htu) (hu.trans (min_le_left _ _))) N x hx

/-- The gradient of the reserve Gram and every fixed derivative
retain the full factor M. In particular M may tend to zero. -/
theorem newton_edge_gram_jets :
    ∃ K > (0:ℝ), ∀ k : ℕ, ∃ D > (0:ℝ), ∀ (c : Constants) (F : Profiles) (j : ℕ)
      (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ p, |w p| ≤ M),
      ∀ {t : ℝ}, t ≤ 1/12 → ∀ x : ↥freeSpace, ‖x‖ ≤ t →
        let f := newtonCenterGram L hw hwC
        NewtonKernelJets 0 x f (K*M*t^6) (K*M*t^5) (K*M*t^4) ∧
        NewtonKernelJets k x f (D*M) (D*M) (D*M) := by
  obtain ⟨B,hB,price⟩ := newton_edge_weighted_price
  obtain ⟨K,hK,jets⟩ := newton_kernel_series zero_lt_one le_rfl
  refine ⟨K*B,mul_pos hK hB,fun k => ?_⟩
  obtain ⟨D,hD,high⟩ := jets k
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro c F j hj q hq ℓ hℓ hℓ₁ L w M hw hwC t ht x hx
  have hM := (abs_nonneg _).trans (hwC 0)
  have h := newton_gram_increments c F j hj hq ℓ hℓ hℓ₁ hw hwC
  have ready := high (m := 4) h (mul_nonneg hB.le hM) ((norm_nonneg _).trans hx) ht
    (fun _ _ _ _ => price c F j hj hq ℓ hℓ hℓ₁ hw hwC) 0 x hx
  rw [← mul_assoc K B M,← mul_assoc D B M] at ready
  exact ready

end QG.Scalar.Laboratory

import QG.Scalar.Laboratory.Newton.Flow.NewtonCutKernel
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelProduct

/-! Jet prices for multiplying a small interaction by the energy cutoff. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- On the ball of radius `T√a`, the cutoff product has a weak Hessian
price proportional to `√a` and uniform prices at each fixed jet order. -/
theorem newton_cut_product (c : Constants) {T K : ℝ} (hT : 0 < T) (hK : 0 < K) :
    ∃ M > (0 : ℝ), ∀ {a : ℝ}, 0 < a → T * Real.sqrt a ≤ 1 →
      ∀ (k : ℕ) {D : ℝ}, 0 < D → ∃ B > (0 : ℝ),
        ∀ {x : E} {f : E → ℝ},
          let t := T * Real.sqrt a
          let F := fun z => newtonMassCut c a (strongFree z) * f z
          ‖x‖ ≤ t →
          NewtonKernelJets 0 x f (K * t ^ 7) (K * t ^ 6) (K * t ^ 5) →
          NewtonKernelJets k x f D D D →
          (∃ A C, NewtonKernelJets 0 x F A C (M * Real.sqrt a)) ∧
            NewtonKernelJets k x F B B B := by
  obtain ⟨U, hU, hCut⟩ := newton_cut_kernel c hT
  let M := U * K * (T ^ 5 + T ^ 7 + 2 * T ^ 6)
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro a ha hRadius k D hD
  obtain ⟨P, hP, hJets⟩ := hCut ha hRadius k
  let Q := (2 : ℝ) ^ k * P * D
  let B := 4 * Q
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro x f t F hx h0 hk
  let r := Real.sqrt a
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have ha_eq : a = r ^ 2 := (Real.sq_sqrt ha.le).symm
  have hHess : U / a ^ 2 * (K * t ^ 5) + K * t ^ 7 * (U / a ^ 3) +
      2 * (U / (Real.sqrt a) ^ 5) * (K * t ^ 6) = M * Real.sqrt a := by
    change U / a ^ 2 * (K * (T * r) ^ 5) + K * (T * r) ^ 7 * (U / a ^ 3) +
      2 * (U / r ^ 5) * (K * (T * r) ^ 6) = M * r
    dsimp only [M]
    rw [ha_eq]
    field_simp [hr]
  obtain ⟨hCut0, hCutk⟩ := hJets x hx
  refine ⟨⟨U / a ^ 2 * (K * t ^ 7),
    U / a ^ 2 * (K * t ^ 6) + (K * t ^ 7) * (U / (Real.sqrt a) ^ 5), ?_⟩, ?_⟩
  · simpa only [F, Function.comp_apply, pow_zero, one_mul, hHess] using hCut0.mul h0
  · have hValue : (2 : ℝ) ^ k * P * D = Q := rfl
    have hGradient : (2 : ℝ) ^ k * (P * D + D * P) = 2 * Q := by dsimp only [Q]; ring
    have hSecond : (2 : ℝ) ^ k * (P * D + D * P + 2 * P * D) = B := by
      dsimp only [B, Q]
      ring
    refine (hCutk.mul hk).mono ?_ ?_ hSecond.le
    · rw [hValue]
      dsimp only [B]
      linarith only [hQ.le]
    · rw [hGradient]
      dsimp only [B]
      linarith only [hQ.le]

end QG.Scalar.Laboratory

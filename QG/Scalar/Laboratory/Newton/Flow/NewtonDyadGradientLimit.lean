import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradient

/-! The limiting dyadic gradient depends continuously on the row parameters. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The dyadic gradient converges under simultaneous scalar and strong
phase convergence with fixed physical constants and cutoff scale. -/
theorem newton_dyad_gradient_limit (c : Constants) (a : ℝ)
    {s e R : ℕ → ℝ} {s₀ e₀ R₀ : ℝ} {x g : ℕ → ↥freeSpace} {x₀ g₀ : ↥freeSpace}
    (hs : Tendsto s atTop (𝓝 s₀)) (he : Tendsto e atTop (𝓝 e₀))
    (hR : Tendsto R atTop (𝓝 R₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => newtonDyadGradient c a (s n) (e n) (R n) (x n) (g n))
      atTop (𝓝 (newtonDyadGradient c a s₀ e₀ R₀ x₀ g₀)) := by
  have hU := hs.mul he
  have hSmooth := newton_mass_cut_smooth c a 1
  have hCut := (hSmooth.continuous.tendsto (s₀ * e₀)).comp hU
  have hDeriv := (hSmooth.continuous_deriv_one.tendsto (s₀ * e₀)).comp hU
  have hA := (hU.pow 2).mul hCut
  have hB := (hs.mul (((hU.const_mul 2).mul hCut).add ((hU.pow 2).mul hDeriv))).mul hR
  exact tendsto_const_nhds.smul ((hA.smul hg).add (hB.smul hx))

end QG.Scalar.Laboratory

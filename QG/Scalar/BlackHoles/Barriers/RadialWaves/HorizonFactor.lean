import QG.Scalar.BlackHoles.Barriers.RadialWaves.ModeCurrent

/-! A radial function regular across the horizon, in the phase
normalization of the canonical incoming solution. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH

namespace QG.Scalar.Barriers

structure HorizonFactor {s : Species} {l : ℕ} {k : ℝ} (u : Jost s l k) where
  value : ℝ → ℂ
  analytic : AnalyticOnNhd ℝ value (Set.Ioo 1.98 2.1)
  exterior : ∀ r > 2, u.χ (tortoise r) = cis (k * tortoise r) * value r

/-- The radial coefficient left after removing the Schwarzschild factor.
The scalar term includes the two-dimensional Laplacian of the radius. -/
def collarPotential (i : ModeIndex) (r : ℝ) : ℝ :=
  eTerm i.type i.degree (1-2/r) / r^2 + if i.type = .scalar then 2/r^3 else 0

end QG.Scalar.Barriers

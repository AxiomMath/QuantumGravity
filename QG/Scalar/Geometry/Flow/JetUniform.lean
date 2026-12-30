import QG.Scalar.Geometry.MassVariation.JetRadius
import QG.Scalar.Geometry.Dirichlet.WeakJets

/-! All physical gradient jets on a single order-two ball. -/

noncomputable section
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The ball for uniform bounds of the physical gradient jets does not
depend on the highest order requested. -/
theorem jet_uniform : ∃ r > 0, r ≤ G.radius ∧ ∀ N : ℕ, ∃ C > 0, ∀ y, inBall r y → ∀ n ≤ N,
    ‖iteratedFDeriv ℝ n (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C := by
  have ha : AnalyticAt ℝ (physicalRiesz ∘ G.load) (0 : Phase) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (Metric.mem_ball_self G.positive))
  obtain ⟨p, R, hp⟩ := ha
  obtain ⟨ρ, hρ, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ₀ : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have h (n : ℕ) : ∃ C > (0 : ℝ), ∀ x : Phase, ‖x‖ ≤ (ρ : ℝ) →
      ‖iteratedFDeriv ℝ n (physicalRiesz ∘ G.load) x‖ ≤ C :=
    iteratedFDeriv_bound_of_powerSeries hp hρR n
  choose C hC hb using h
  refine ⟨min G.radius (ρ : ℝ), lt_min G.positive hρ₀, min_le_left _ _, ?_⟩
  intro N
  let A := ∑ n ∈ Finset.range (N + 1), C n
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => (hC k).le
  refine ⟨A + 1, by linarith, ?_⟩
  intro y hy n hn
  have hyρ : ‖coordinates 2 y‖ ≤ (ρ : ℝ) :=
    (coordinates_norm_le_xNorm hy.1).trans (hy.2.le.trans (min_le_right _ _))
  have hsingle : C n ≤ A :=
    Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact (hb n (coordinates 2 y) hyρ).trans (hsingle.trans (le_add_of_nonneg_right zero_le_one))

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet

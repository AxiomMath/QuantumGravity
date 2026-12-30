import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRate
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

/-! The incident order-six radius pays the full signed reference duration. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Laboratory (newtonStrongCentre newton_centre_smooth)

set_option autoImplicit false

/-- Before registering the slab, choose its size and time caps so that one
eventual radius for the sheared entries pays the full factor `1+T`. -/
theorem orbit_reference_size (c : Constants) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ {r₀ cap horizon : ℝ}
      (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {u : Amp} {T : ℝ}, SmoothEnergy u → 0 < xNorm 6 u → xNorm 6 u ≤ D.e.small →
      0 ≤ T → T*xNorm 6 u ≤ 2*D.e.time →
    ∀ {y : ℕ → Amp}, (∀ n, SmoothEnergy (y n)) →
      Tendsto (fun n => xNorm 6 (y n - newtonStrongCentre c u)) atTop (𝓝 0) →
      ∃ d > (0 : ℝ), (1+T)*d ≤ γ ∧ ∀ᶠ n in atTop, xNorm 6 (y n) ≤ d := by
  obtain ⟨M, hM, r, hr, hRate⟩ := orbit_reference_rate c
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨min r (γ/(4*M)), lt_min hr (div_pos hγ (by positivity)),
    γ/(8*M), div_pos hγ (by positivity), ?_⟩
  intro r₀ cap horizon D hCap hHorizon u T hu huPos huSmall _hT hTime y hy hEntry
  have huCap := huSmall.trans (D.size_le.trans hCap)
  have hShear := hRate hu (huCap.trans (min_le_left _ _))
  let d := 2*M*xNorm 6 u
  have hd : 0 < d := by dsimp only [d]; positivity
  have hMargin : xNorm 6 (newtonStrongCentre c u) < d := by
    have hPositive := mul_pos hMpos huPos
    exact hShear.trans_lt (by dsimp only [d]; linarith only [hPositive])
  have hSizeCost : xNorm 6 u * (4*M) ≤ γ :=
    (le_div_iff₀ (by positivity : 0 < 4*M)).mp (huCap.trans (min_le_right _ _))
  have hTimeCost : D.e.time * (8*M) ≤ γ :=
    (le_div_iff₀ (by positivity : 0 < 8*M)).mp (D.time_le.trans hHorizon)
  have hDateCost := mul_le_mul_of_nonneg_right hTime (by positivity : 0 ≤ 4*M)
  have hBudget : (1+T)*d ≤ γ := by
    dsimp only [d]
    nlinarith only [hSizeCost, hTimeCost, hDateCost]
  have hNorm := orbit_norm_limit (fun n => hy n 6) (newton_centre_smooth c hu 6) hEntry
  exact ⟨d, hd, hBudget, hNorm.eventually_le_const hMargin⟩

end QG.Scalar.Dynamics.Einstein

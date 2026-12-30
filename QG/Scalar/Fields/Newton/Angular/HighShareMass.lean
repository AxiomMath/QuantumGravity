import QG.Scalar.Fields.Newton.Angular.HighShareFirst
import QG.Scalar.Fields.Newton.Angular.HighSharePullPoint
import QG.Scalar.Fields.Newton.Angular.HighShareWave
import QG.Scalar.Fields.Newton.Angular.HighShareAdjoint

/-! The normalized first variation of the measured Taylor mass at
a moving scale. The input tends to an arbitrary strong phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private NewtonFirstLimit.of_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

/-- Both occurrences of the free energy differentiate. -/
def highMassGradient (c : Constants) (x : E) : E :=
  (2 * strongFree x * highCubic c x) • x + strongFree x ^ 2 • highQuadratic c x

/-- The measured mass on the pulled window has degree seven.
The physical first variation converges in the weak phase norm. -/
theorem high_share_mass (c : Constants) {q K : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2) (hsℓ : ∀ n, s n ≤ ℓ n)
    (hjt : Tendsto j atTop atTop) (hWidth : Tendsto (fun n => ℓ n / s n) atTop atTop)
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {ρ β : ℕ → ℝ} {N : ℕ → ℕ}
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) (hβ : Tendsto (fun n => β n / ρ n) atTop (𝓝 0))
    (hβ₀ : ∀ᶠ n in atTop, 0 ≤ β n) :
    let Z n := highWindowOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n))) (zero_lt_one.trans_le (hs n))
    NewtonFirstLimit u
      (fun n z => ((ρ n)^7)⁻¹ * trialEinsteinCenterMass (Z n) c (N n) (β n) (ρ n • z))
      (strongFree x ^ 2 * highCubic c x) (highMassGradient c x) := by
  intro Z
  obtain ⟨P,C,hPull⟩ := high_share_pull_point c hq j hj ℓ s hs hsℓ hu N hρ ht hβ hβ₀
  let d n b := trialEinsteinDensity c (N n) (β n) ((Z n).localize b (ρ n • u n))
  have hDensity (b : Space3) : Tendsto (fun n => ((ρ n)^5)⁻¹ * d n b) atTop
      (𝓝 (strongFree x * highCubic c x)) := by
    have hLoc := (high_share_screen_limit c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu).2 b
    simp only [d,map_smul]
    exact high_share_density_limit c hρ ht hN hLoc hβ
  obtain ⟨hMass,hWave⟩ := high_share_wave c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu
    hρ (hPull.mono fun _ h => h.1) hDensity P
  have hLocal := high_share_adjoint c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu
    hρ ht hN hβ hβ₀ P (hPull.mono fun _ h => h.2.1.1) (hPull.mono fun _ h => h.2.1.2)
  let G n := ((ρ n)^6)⁻¹ • trialEinsteinCenterGradient (P n) c (N n) (β n) (ρ n • u n)
  apply NewtonFirstLimit.of_pair (G := G)
  · rw [pow_two,mul_assoc]
    exact hMass
  · have hSum : highMassGradient c x = (strongFree x * highCubic c x) • x +
        strongFree x • (strongFree x • highQuadratic c x + highCubic c x • x) := by
      simp only [highMassGradient,smul_add,smul_smul]
      module
    rw [hSum]
    simpa only [G,trialEinsteinCenterGradient,smul_add,map_add] using hWave.add hLocal
  · filter_upwards [hρ,hPull] with n hn h
    exact high_share_scale hn 6 h.2.2

/-- Undo the spatial dilation at the actual measurement. On the
incident shell sρ² → σ, its Jacobian leaves one power of ρ. -/
theorem high_share_dilated_mass (c : Constants) {q K : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2) (hsℓ : ∀ n, s n ≤ ℓ n)
    (hjt : Tendsto j atTop atTop) (hWidth : Tendsto (fun n => ℓ n / s n) atTop atTop)
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {ρ β : ℕ → ℝ} {N : ℕ → ℕ}
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) (hβ : Tendsto (fun n => β n / ρ n) atTop (𝓝 0))
    (hβ₀ : ∀ᶠ n in atTop, 0 ≤ β n)
    {σ : ℝ} (hσ : Tendsto (fun n => s n * (ρ n)^2) atTop (𝓝 σ)) :
    let Z n := newtonEdgeOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n)))
    NewtonFirstLimit u (fun n z => (ρ n)⁻¹ * trialEinsteinCenterMass (Z n) c (N n) (β n)
      (newtonPhaseDilation (zero_lt_one.trans_le (hs n)) (ρ n • z)))
      (σ^3 * (strongFree x ^ 2 * highCubic c x)) (σ^3 • highMassGradient c x) := by
  intro Z
  have h := high_share_mass c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu hρ ht hN hβ hβ₀
  apply high_share_congr (high_share_factor h (hσ.pow 3))
  filter_upwards [hρ] with n hn
  refine .of_forall fun z => ?_
  dsimp only [Z]
  rw [high_window_center_mass_dilation c trialProfiles _ (hj n) hq _ _ (hs n)]
  field_simp

end QG.Scalar.Fields

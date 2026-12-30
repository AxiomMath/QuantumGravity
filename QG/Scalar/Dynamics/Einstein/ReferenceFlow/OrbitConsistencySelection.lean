import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyEdge
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyPlateau
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencySteps
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyTwin

/-! A single mass-scale cap pays for both moving first differences
of the two-edge interaction, before selecting the physical trial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

/-- On the chosen trial one cofinal subsequence and one step sequence
work for every bounded family of test directions. -/
theorem orbit_consistency_selection (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ →
    ∀ {i : ℕ → ℕ} (hi : ∀ n, S.blocks.trialPower ≤ i n), Tendsto i atTop atTop →
      (∀ n, 1 ≤ ℓ (S.design.windows.stage (scale (i n)))) →
    ∀ {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) {R : ℝ},
      (∀ n, L n / scale (i n) ∈ Icc 1 R) →
    ∀ {s : ℝ} (hs : 0 < s), Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s) →
    ∀ {u : ℕ → E} {y : Amp}, X 2 y → 0 < normAmp y →
      xNorm 2 y < Real.sqrt (c.mass*S.blocks.a)/(4*(1+c.length^2)) →
      Tendsto u atTop (𝓝 (newtonPoint y)) →
      s * normAmp y ^ 2 ≤ 7/4 * (c.mass*S.blocks.a) →
      ‖newtonPhaseDilation hs (newtonPoint y)‖ < 4*Real.sqrt (c.mass*S.blocks.a) →
    ∀ {f : ℕ → E → ℝ}, (∀ n, OrbitRowReading S.design trial.stages (hl n) (hi n) (f n)) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ h : ℕ → ℝ,
      (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ {v : ℕ → E} {K : ℝ}, (∀ n, ‖v n‖ ≤ K) →
        Tendsto (fun n => (f (φ n) (u (φ n) + h n • v n) -
          newtonPhysicalRow S.design trial.stages (hl (φ n)) (i (φ n))
            (u (φ n) + h n • v n)) / h n) atTop (𝓝 0) := by
  obtain ⟨r₁,K₁,hr₁,hK₁,compare⟩ := orbit_consistency_edge c
  obtain ⟨r₂,K₂,hr₂,_,twin⟩ := orbit_consistency_twin c
  obtain ⟨a₀,ha₀,cap⟩ := newton_energy_cap c (lt_min hr₁ hr₂)
    (hK₁.trans_le (le_max_left K₁ K₂)) zero_lt_one
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha i hi hit hWidth L hl R hr s hs hRatio u y hy hp
    hSmall hu hUpper hBall f hf
  let t := 4*Real.sqrt (c.mass*S.blocks.a)
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr trial.bounds.scale_pos)
  obtain ⟨_,_,_,hR,hK,_⟩ := cap ⟨S.blocks.a_pos,ha⟩ trial.stages trial.controls
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (pow_nonneg ht.le 7)).trans hK
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (pow_nonneg ht.le 7)).trans hK
  have hb := orbit_trial_top trial
  let j n := S.design.windows.stage (scale (i n))
  have hj (n : ℕ) : trial.stages.first ≤ j n := (trial.stages.onset _ (hi n)).choose
  have hTop : Tendsto j atTop atTop := S.design.windows.unbounded.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hit)
  have hD := newton_phase_limit (fun n => zero_lt_one.trans_le (hr n).1) hs hRatio hu
  have pair (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :=
    twin S.design trial.stages ht (hR.trans (min_le_right _ _)) h₂ hb trial.width
      (j ∘ φ) (fun n => hj (φ n)) (hTop.comp hφ) (fun n => hWidth (φ n)) hBall (hD.comp hφ)
  refine orbit_consistency_steps S.design trial.stages hb hi hit hl hr hs hRatio hy hp hSmall hu
    hUpper hBall (f := f) hf ?_ (pair id tendsto_id).1 (fun φ hφ => (pair φ hφ).2)
  intro ε hε
  have edge := compare S.design trial.stages trial.controls trial.positive ht
    (hR.trans (min_le_left _ _)) h₁ hb trial.width ε hε
  filter_upwards [hTop.eventually edge] with n hn
  exact hn (hj n)

end QG.Scalar.Dynamics.Einstein

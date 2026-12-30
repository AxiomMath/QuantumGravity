import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

/-! One physical nonlinear Wick row for every Taylor polarization. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

local notation "r" => Fintype.card (TrialNegativeSlots ε)
local notation "s" => Fintype.card (TrialPositiveSlots ε)
local notation "K" => trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A

private theorem trialNonlinearRowSupport {R : ℝ}
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    {z : Shell (r+2) × Shell (s+2)} (hz : K c d e z.1 z.2 ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R := by
  have h := trialLocalizedNonlinearCoeff_support hg hθm hθ'm hθ hθ' hS
    ε A c d e z.1 z.2 hz
  exact ⟨fun i => hIn _ (h.1 i), fun i => hIn _ (h.2 i)⟩

/-- The actual nonlinear Cartesian row, with the phase of the active
incoming legs and the original inactive spectators. -/
def trialLocalizedNonlinearRow {D : Set Space3}
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    {C : ℝ} (hC : ∀ z : Shell (r+2) × Shell (s+2), ‖K c d e z.1 z.2‖ ≤ C)
    {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ]
    {E : S → ℝ} (hE : Measurable E) (t : ℝ) :
      Lp ℂ 2 (τ.prod (volume : Measure (Shell (s+2)))) →L[ℂ]
        Lp ℂ 2 (τ.prod (volume : Measure (Shell (r+2)))) :=
  spatialTrialSpectatorRow c τ (m := r+1) (n := s) hE hR
    (trialLocalizedNonlinearCoeff_continuous hg hθm hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp c d e).measurable hC
    (fun hz => trialNonlinearRowSupport hg hθm hθ'm hθ hθ' hS ε A hIn c d e hz) t

/-- A nonlinear signed Taylor term has an honest Cartesian Hilbert
row with both free ends, including all unchanged spectator momenta.
The bound is independent of the spectator space. -/
theorem exists_trialLocalizedNonlinearRow {D : Set Space3}
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) (c : Constants) (d : Spins (r+2)) (e : Spins (s+2))
    (ϑ : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ hC : ∀ z : Shell (r+2) × Shell (s+2), ‖K c d e z.1 z.2‖ ≤ C,
        ∀ {S : Type} [MeasurableSpace S] (τ : Measure S) [SFinite τ]
          {E : S → ℝ} (hE : Measurable E),
          let T := trialLocalizedNonlinearRow hg hθm hθ'm hθ hθ' hS ε A
            hgi hθc hD hSupp hR hIn c d e hC τ hE
          (∀ t, ‖T t‖ ≤ Real.sqrt (spatialTrialRowPrice (r+1) s R C)) ∧
            ∀ u, Tendsto (fun t => T t u) (cocompact ℝ) (𝓝 0) := by
  let kf (z : Shell (r+2) × Shell (s+2)) := K c d e z.1 z.2
  have hcont : Continuous kf := trialLocalizedNonlinearCoeff_continuous
    hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e
  let B : Set (Shell (r+2) × Shell (s+2)) := closedBall 0 R ×ˢ closedBall 0 R
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hcont.continuousOn
  let C := max M 0
  have hC (z : Shell (r+2) × Shell (s+2)) : ‖kf z‖ ≤ C := by
    by_cases hz : kf z = 0
    · simp [hz, C]
    · have hs := trialNonlinearRowSupport hg hθm hθ'm hθ hθ' hS ε A hIn c d e hz
      have hb : z ∈ B := by
        constructor
        · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
          exact hs.1
        · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
          exact hs.2
      exact (hM z hb).trans (le_max_left _ _)
  refine ⟨C, le_max_right _ _, hC, ?_⟩
  intro S _ τ _ E hE
  exact ⟨fun t => spatialTrialSpectatorRow_norm_le c τ hE hR _ _ _ t,
    spatialTrialSpectatorRow_tendsto c τ hE hR _ _ _ ϑ⟩

end QG.Scalar.Scattering

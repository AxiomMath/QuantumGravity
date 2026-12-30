import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialColumnHilbert
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

/-! Compact momentum coefficients obtained by evaluating the Taylor
forms on the actual screened Hilbert-space columns. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

abbrev TrialColumnSpace := Component → Lp ℂ 2 (volume : Measure Space3)

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

/-- The energy column used in all Taylor slots, including its
one-leg conversion from amplitude to energy coordinates. -/
def trialTaylorColumn (c : Constants) (d : Component) (k : Space3) : TrialColumnSpace :=
  fun a => (Real.sqrt (c.hbar * ‖k‖) : ℂ) •
    trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d k

theorem trialTaylorColumn_continuous (hgi : Integrable g) (hθc : Continuous θ)
    (c : Constants) (d : Component) :
    Continuous (trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d) := by
  refine continuous_pi fun a => ?_
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_const.mul continuous_norm))).smul
      (trialLocalizedLpColumn_continuous hg hθm hθ'm hθ hθ' hS hgi hθc a d)

theorem trialTaylorColumn_zero (c : Constants) (d : Component) {k : Space3} (hk : θ k = 0) :
    trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k = 0 := by
  funext a
  simp only [trialTaylorColumn, trialLocalizedLpColumn_zero hg hθm hθ'm hθ hθ' hS a d hk,
    smul_zero, Pi.zero_apply]

variable {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

/-- A coefficient before multiplying by the unlocalized Fourier
pair and the localized quadratic energy pair. -/
def trialLocalizedTaylorCoeff (c : Constants) (d : Spins n) (k : Shell n) : ℂ :=
  A (fun i => trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (d i) (k i))

theorem trialLocalizedTaylorCoeff_continuous (hgi : Integrable g) (hθc : Continuous θ)
    (c : Constants) (d : Spins n) :
    Continuous (trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c d) :=
  A.cont.comp (continuous_pi fun i =>
    (trialTaylorColumn_continuous hg hθm hθ'm hθ hθ' hS hgi hθc c (d i)).comp
      (continuous_apply i))

theorem trialLocalizedTaylorCoeff_support (c : Constants) (d : Spins n) (k : Shell n)
    (hz : trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c d k ≠ 0) :
    ∀ i, θ (k i) ≠ 0 := by
  intro i h
  apply hz
  exact A.map_coord_zero i (trialTaylorColumn_zero hg hθm hθ'm hθ hθ' hS c (d i) h)

theorem trialLocalizedTaylorCoeff_hasCompactSupport (c : Constants) (d : Spins n)
    {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) :
    HasCompactSupport (trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c d) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  exact fun i => hIn _ (trialLocalizedTaylorCoeff_support hg hθm hθ'm hθ hθ' hS A c d k hk i)

/-- The signed Taylor contribution has its phase in a single sum of
external momenta when evaluated on the physical annular columns. -/
theorem trialLocalizedTaylorCoeff_phase {ε : Fin n → Bool} (hA : ∀ i, TrialSlotEigen A i (ε i))
    (c : Constants) (d : Spins n) (k : Shell n) (b : Space3) :
    A (fun i => cis ⟪b,k i⟫_ℝ • trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (d i) (k i)) =
      cis ⟪b, ∑ i, if ε i then k i else -k i⟫_ℝ *
        trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c d k :=
  trialPolarized_phase hA b k _

end QG.Scalar.Scattering

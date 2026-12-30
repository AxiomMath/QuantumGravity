import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinAdjoint

/-! A measured spin kernel on the changed legs induces a bounded row
on every Fock occupation, with its physical adjoint and strong free limits. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private def trialUnchangedEnergy {s d : ℕ} (z : ((Shell d × Spins d) × Shell s) × Spins s) : ℝ :=
  (∑ j, ‖z.1.1.1 j‖) + ∑ j, ‖z.1.2 j‖

private theorem trialUnchangedEnergy_measurable (s d : ℕ) :
    Measurable (trialUnchangedEnergy (s := s) (d := d)) := by
  apply Measurable.add
  · exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp measurable_fst.fst.fst).norm
  · exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst.snd).norm

/-- Bound for the Cartesian spin row before the divided ladder factors. -/
def trialCartesianSpinPrice (m n : ℕ) (R C : ℝ) : ℝ :=
  Real.sqrt (Fintype.card (Spins (m+2))) *
    (Fintype.card (Spins (n+2)) * Real.sqrt (spatialTrialRowPrice (m+1) n R C))

theorem trialCartesianSpinPrice_nonneg (m n : ℕ) (R C : ℝ) :
    0 ≤ trialCartesianSpinPrice m n R C := by
  unfold trialCartesianSpinPrice
  positivity

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (c : Constants)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s
local notation "hE[" s "," d "]" => trialUnchangedEnergy_measurable s d
local notation "row[" s "," d "]" => spatialTrialActiveSpinRow c τ[s,d] hE[s,d] hR hmK hC hK

private def trialCartesianAnnularRow (t : ℝ) : TrialAnnularRowFamily V (m+2) (n+2) :=
  fun s d => trialAnnularChangedLegRow s d (m+2) (n+2) hV (row[s,d] t)

private theorem trialCartesianAnnularRow_bound (t : ℝ) (s d : ℕ) :
    ‖trialCartesianAnnularRow hV c hR hmK hC hK t s d‖ ≤ trialCartesianSpinPrice m n R C :=
  (trialAnnularChangedLegRow_norm_le s d (m+2) (n+2) hV (row[s,d] t)).trans
    (spatialTrialActiveSpinRow_norm_le c τ[s,d] hE[s,d] hR hmK hC hK t)

variable {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

/-- The exact all-occupation Wick sum of the changed Cartesian row. -/
def trialCartesianFockSeries (t : ℝ) : Op H :=
  trialAnnularSeries F hV (m+2) (n+2) hr hB (trialCartesianSpinPrice_nonneg m n R C)
    (trialCartesianAnnularRow hV c hR hmK hC hK t) (trialCartesianAnnularRow_bound hV c hR hmK hC hK t)

theorem trialCartesianFockSeries_norm_le (t : ℝ) :
    ‖trialCartesianFockSeries F hV c hR hmK hC hK hr hB t‖ ≤
      trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C) :=
  trialAnnularSeries_norm_le F hV (m+2) (n+2) hr hB _ _ _

theorem trialCartesianFockSeries_tendsto (ϑ : Cutoff) (v : H.E) :
    Tendsto (fun t => trialCartesianFockSeries F hV c hR hmK hC hK hr hB t v)
      (cocompact ℝ) (𝓝 0) := by
  apply trialAnnularSeries_tendsto F hV (m+2) (n+2) hr hB (trialCartesianSpinPrice_nonneg m n R C)
    (trialCartesianAnnularRow hV c hR hmK hC hK) (trialCartesianAnnularRow_bound hV c hR hmK hC hK) v
  intro s d u
  apply trialAnnularChangedLegRow_tendsto
  intro w
  exact spatialTrialActiveSpinRow_tendsto c τ[s,d] hE[s,d] hR hmK hC hK ϑ w

/-- The adjoint transposes the full spin matrix and reverses the
changed momentum lists before compression. -/
theorem trialCartesianFockSeries_adjoint
    (hmJ : ∀ d e, Measurable (trialReverseSpinKernel K d e))
    (hCJ : ∀ d e z, ‖trialReverseSpinKernel K d e z‖ ≤ C)
    (hJ : ∀ d e {z}, trialReverseSpinKernel K d e z ≠ 0 →
      (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R)) :
    (trialCartesianFockSeries F hV c hR hmK hC hK hr hB 0).adjoint =
      trialCartesianFockSeries F hV c hR hmJ hCJ hJ hr hB 0 := by
  apply trialAnnularSeries_adjoint F hV (m+2) (n+2) hr hB (trialCartesianSpinPrice_nonneg m n R C)
    (trialCartesianAnnularRow hV c hR hmK hC hK 0) (trialCartesianAnnularRow_bound hV c hR hmK hC hK 0)
  intro s d
  simp only [trialCartesianAnnularRow, trialAnnularChangedLegRow_adjoint]
  rw [spatialTrialActiveSpinRow_adjoint c τ[s,d] hE[s,d] hR hmK hC hK hmJ hCJ hJ]

end QG.Scalar.Scattering

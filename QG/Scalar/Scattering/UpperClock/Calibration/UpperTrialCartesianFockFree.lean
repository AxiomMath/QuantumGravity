import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinFree

/-! The unsigned phase in the measured row is the exact Fock free group.
This identifies Cartesian dispersion with strong decay of the assembled
zero-time Wick operator on the physical incoming free orbit. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private trialAnnularChangedLegMap compressRow
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

variable {c : Constants} (x : Realized c)
variable {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s
local notation "row" => trialCartesianAnnularRow hV c hR hmK hC hK

private theorem trialCartesianAnnularRow_input_free (s d : ℕ) (t : ℝ) (v : x.H.E) :
    row 0 s d (trialAnnularFockLabelledInput x.F hV (s+(n+2)) d (x.F.free t v)) =
      row t s d (trialAnnularFockLabelledInput x.F hV (s+(n+2)) d v) := by
  let A := trialAnnularChangedLegMap s d hV (n+2)
  let B := (trialAnnularChangedLegMap s d hV (m+2)).adjoint
  let I := trialAnnularFockLabelledInput x.F hV (s+(n+2)) d
  let T := spatialTrialActiveSpinRow c τ[s,d] (trialUnchangedEnergy_measurable s d) hR hmK hC hK
  have hphase := trialAnnularChangedLegInput_free_ae x hV s d (n+2) t v
  have h := spatialTrialActiveSpinRow_apply_free c τ[s,d] (trialUnchangedEnergy_measurable s d)
    hR hmK hC hK t (A (I v)) (A (I (x.F.free t v))) hphase
  change B (T 0 (A (I (x.F.free t v)))) = B (T t (A (I v)))
  exact congrArg B h

variable {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

theorem trialCartesianFockSeries_apply_free (t : ℝ) (v : x.H.E) :
    trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB 0 (x.F.free t v) =
      trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB t v := by
  have hsum := trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hB
    (trialCartesianSpinPrice_nonneg m n R C) (row t)
    (trialCartesianAnnularRow_bound hV c hR hmK hC hK t) v
  have hsum₀ := trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hB
    (trialCartesianSpinPrice_nonneg m n R C) (row 0)
    (trialCartesianAnnularRow_bound hV c hR hmK hC hK 0) (x.F.free t v)
  refine HasSum.unique hsum₀ (hsum.congr_fun fun z => ?_)
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz, trialAnnularFockSlice,
      smul_apply, ContinuousLinearMap.comp_apply,
      trialCartesianAnnularRow_input_free x hV hR hmK hC hK z.1 z.2 t v]
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply]

theorem trialCartesianFockSeries_decayOnFree (ϑ : Cutoff) (v : x.H.E) :
    Tendsto (fun t => trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB 0 (x.F.free t v))
      (cocompact ℝ) (𝓝 0) :=
  (trialCartesianFockSeries_tendsto x.F hV c hR hmK hC hK hr hB ϑ v).congr
    (fun t => (trialCartesianFockSeries_apply_free x hV hR hmK hC hK hr hB t v).symm)

end QG.Scalar.Scattering

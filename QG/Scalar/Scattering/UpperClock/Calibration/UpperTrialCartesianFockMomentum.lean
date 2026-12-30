import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegMomentum
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockWindow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardFockFree
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

/-! Spatial conservation for the occupation sum of the original guarded
and polarized Taylor rows, including their smooth count windows. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {B : Set Space3} (hB : MeasurableSet B)
local notation "Q" => x.F.charge.P (Prod.snd ⁻¹' B)

section Cartesian

variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

include hB in
/-- Each signed time-dependent Cartesian row preserves the physical
spatial-charge spectral measure after summing all counts. -/
theorem trialCartesianFockSeries_spatial (t : ℝ) :
    Commute (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL t) Q := by
  let T := trialCartesianAnnularRow hV c hR hmK hC hK t
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK t
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  change trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v) =
    Q (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT v)
  refine HasSum.unique (trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q v)) ?_
  apply ((trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT v).mapL Q).congr_fun
  intro z
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    exact DFunLike.congr_fun (trialAnnularCartesianSlice_spatial x hV hB hR hmK hC hK
      z.1 z.2 r (trialUnchangedEnergy_measurable z.1 z.2) t).eq v
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

variable (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hB hf in
theorem trialAnnularCountWindow_spatial :
    Commute (trialAnnularCountWindow x.F hV f r) Q := by
  ext v : 1
  apply wave_extensionality x.F
  intro j
  let W := trialAnnularCountWindow x.F hV f r
  filter_upwards [trialAnnularCountWindow_wave x.F hV f r hf j (Q v),
    trialAnnularCountWindow_wave x.F hV f r hf j v,
    x.F.particles _ (measurable_snd hB) j v, x.F.particles _ (measurable_snd hB) j (W v)]
    with z ha hb hc hd
  change x.F.wave j (W (Q v)) z = x.F.wave j (Q (W v)) z
  rw [ha, hd, hb, hc]
  split <;> simp

include hB hf in
theorem trialWindowedCartesianFockSeries_spatial (t : ℝ) :
    Commute (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f t) Q := by
  let hw := trialAnnularCountWindow_spatial x hV hB (r := r) f hf
  exact (hw.mul_left (trialCartesianFockSeries_spatial x hV hB hR hmK hC hK hr hL t)).mul_left hw

end Cartesian

section ExactRows

variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

include hB in
theorem trialGuardFockSeries_spatial (β t : ℝ) :
    Commute (trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL t) Q :=
  trialCartesianFockSeries_spatial x hV hB (m := 1) (n := 1) hR
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
    (guardEntries_support c β hIn) hr hL t

variable (hS : HasCompactSupport θ') {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)
    (hgi : Integrable g) (hθc : Continuous θ)
variable {C : ℝ}
variable (hC : ∀ d e z,
    ‖trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c d e z‖ ≤ C)

include hB in
theorem trialLocalizedNonlinearFockSeries_spatial (t : ℝ) :
    Commute (trialLocalizedNonlinearFockSeries x.F hV hg hθm hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp hR hIn c hC hr hL t) Q :=
  trialCartesianFockSeries_spatial x hV hB hR
    (fun d e => (trialNonlinearSpinKernel_continuous hg hθm hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp c d e).measurable)
    hC (trialNonlinearSpinKernel_support hg hθm hθ'm hθ hθ' hS ε A hIn c) hr hL t

end ExactRows

end QG.Scalar.Scattering

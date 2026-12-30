import QG.Scalar.Fields.Newton.Activation.ShortMiddleExpansion
import QG.Scalar.Fields.Newton.Activation.ShortExteriorExpansion
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule

/-! Reinsert both exteriors and the physical scale in the actual
signed Hamiltonian, on the near part below the upper mass threshold. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (Profiles scale trialProfiles)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Laboratory (newtonSignedValue)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A price for the complete normalized row, chosen before the design,
polynomials and compact reference set. Only the six raw jets enter. -/
theorem short_active_expansion (q : ℕ) (c : Constants) {a C₀ : ℝ} (ha : 0 < a) (hC : 0 < C₀)
    (b : ℕ → ℕ) (ℓ C : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ j, 1 ≤ B j) ∧ ∀ {σ : Comparison completedHilbert} {M : UpperMesh}
      (d : Design c M) {m : ℕ}
      {A : CellRegion.Data (RadialRegistration.before c σ) d.windows a m}
      (P : EinsteinStages A (fun j => (b j : ℝ)) ℓ C₀), P.controls →
      newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀ →
      ∀ {Q : Set Amp}, (∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) → IsCompact (ampLp '' Q) →
      ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a) / 4 →
        normAmp (toEnergy c f - p) ≤ ρ →
        normAmp (weightAmp (labelWeight (4*(q+2+4)+1)) f) ≤ L^(1/4:ℝ) →
        ∀ i : ℕ, m ≤ i → let j := d.windows.stage (scale i)
        max 3 (q+1) ≤ j → 1 ≤ ℓ j → L ≤ (j + 1 : ℝ) * scale i → scale i ≤ (j + 1 : ℝ) * L →
        normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ j + 1 →
        c.mass*a*scale i / 4 ≤ L * normAmp (toEnergy c f)^2 →
        L * normAmp (toEnergy c f)^2 ≤ 2 * (c.mass*a) * scale i →
        ShortRawStage q c a b ℓ j L (scale i) f (C j) →
        ShortJets q completedSectors c L f (L⁻¹ • P.rows d i)
          (fun z => newtonSignedValue d P z L i) (B j) := by
  choose E _ exterior using fun F => short_exterior_expansion q c F ha
  obtain ⟨B,_,middle⟩ := short_middle_expansion q c ha hC b ℓ C
  let K : ℝ := 5
  let D (F : Profiles) (j : ℕ) := K * (K * E F j * B j) * E F j
  let price (F : Profiles) (j : ℕ) := (j + 1 : ℝ) * D F j
  let selected := QG.Scalar.Dynamics.Einstein.selectedAperture c a (fun j => b j) ℓ C₀
  refine ⟨fun j => max 1 (max (price trialProfiles j) (price selected j)),
    fun _ => le_max_left _ _, ?_⟩
  intro σ M d m A P hp hs Q hQ hc
  obtain ⟨ρ,hρ,outer⟩ := exterior A.profiles d A.carrierStart hQ hc
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [outer, eventually_ge_atTop (1 : ℝ)] with L guard hL
  intro p hq f hf hw he hY close hTop i hi j hj hℓ hLo hHi hR hNear hUpper raw
  have hL₀ := zero_lt_one.trans_le hL
  have hPos : 0 < scale i := by unfold scale; positivity
  have hRatio : |scale i / L| ≤ (j + 1 : ℝ) := by
    rw [abs_of_pos (div_pos hPos hL₀)]
    exact (div_le_iff₀ hL₀).mpr hHi
  have left := guard p hq (amplitude_norm_of_X he).1 close hf hw hTop i hLo hR
    (by linarith only [hUpper, mul_nonneg hL₀.le (sq_nonneg (normAmp (toEnergy c f)))])
  have mid := middle d P hp hs i hi hj hℓ hL hLo hf hw he hY hR hNear hUpper raw
  let j' : {j : ℕ // P.first ≤ j} := ⟨j,(P.onset i hi).choose⟩
  let z := fun y => newtonGramValue d A y L i
  let t := fun y => newtonGramSoftValue (P.words j') y L (scale i)
    (newtonDyadWick d a (fun k => b k) ℓ y L i)
  have scalar : (fun y => newtonSignedValue d P y L i) =
      (scale i / L) • (z * t * z) := by
    funext y
    rw [newtonSignedValue, newtonDyadValue, dite_eq_left hi]
    change scale i / L * z y ^ 2 * t y = scale i / L * (z y * t y * z y)
    ring
  have row := (left.mul mid).mul left
  rw [scalar, EinsteinStages.rows, ite_eq_left hi, newton_gram_exterior A i _ (c.mass*a/16),
    smul_smul, mul_comm L⁻¹, ← div_eq_mul_inv]
  exact (row.smul (scale i / L)).mono
    ((mul_le_mul_of_nonneg_right hRatio row.nonneg).trans
      (((high_trial_schedule P).bound (fun F => price F j)).trans (le_max_right _ _)))

end QG.Scalar.Fields

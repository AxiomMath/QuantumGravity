import QG.Scalar.Fields.Newton.Activation.NewtonGuardSmooth
import QG.Scalar.Fields.Newton.Activation.ShortReadJets
import QG.Scalar.Fields.Newton.Activation.NewtonActivationValue
import QG.Scalar.Fields.Newton.Activation.NewtonTaperPrice
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! The signed expansion of the activation at the physical exterior taper. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A uniform signed expansion on dyads of the fixed stage, using the
seven actual readings and the physical localized taper. -/
theorem short_guard_expansion (c : Constants) (q : ℕ) (F : Profiles) (j : ℕ)
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (R : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {M : UpperMesh} (d : Design c M) (i : ℕ),
      d.windows.stage (scale i) = j → ∀ {L : ℝ}, 1 ≤ L → L ≤ A * scale i →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ R →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
      ShortJets q completedSectors c L f
        (newtonActivation completedSectors d F a i (trialOrderedExteriorTaper d.windows i)
          (trialOrderedExteriorTaper_measurable d.windows i))
        (fun z => newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) z L) C := by
  let Z := newtonTaperPrice j
  let κ := Z / c.mass
  let g := newtonGuardSymbol a (F.epsilon j)
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hZ : 1 ≤ Z := (newton_taper_price j).1
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hκ : 0 < κ := div_pos hZpos hMass
  obtain ⟨C, hC, expand⟩ := short_read_jets c q (g := g)
    (newtonGuardSymbol_smooth ha (F.epsilon j)) (K := A * κ) (mul_pos hA hκ)
    (R := 4 * a * Z) (by positivity) (B := 1) zero_le_one R
  refine ⟨C, hC, ?_⟩
  intro M d i hStage L hL hRange f hf hfW hEnergy hSize hNear
  let r := scale i
  let stage := d.windows.stage r
  let ζ := trialOrderedExteriorTaper d.windows i
  let w := newtonActivationLeg c F stage r ζ
  let Y := newtonActivation completedSectors d F a i ζ
    (trialOrderedExteriorTaper_measurable d.windows i)
  have hr : 0 < r := by unfold r scale; positivity
  have hScale : L / r * κ ≤ A * κ :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).2 hRange) hκ.le
  have hζ : ∀ v : ℝ, |(1 + v^2)^2 * ζ v^2| ≤ Z := by
    simpa only [ζ, trialOrderedExteriorTaper, hStage] using (newton_taper_price j).2
  have hw := newtonActivationLeg_measurable c F stage r
    (trialOrderedExteriorTaper_measurable d.windows i)
  have hW := abs_newtonActivationLeg_le c F stage r hZ hζ
  have hTwo := newtonActivationLeg_two_nonneg c F stage r ζ
  have hCentre : ‖fun t => newtonReading f L r (w t)‖ ≤ 4 * a * Z := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_
    rw [Real.norm_eq_abs]
    refine (newton_reading_bound hEnergy (zero_lt_one.trans_le hL) hr (hw t) (hW t)).trans ?_
    calc
      _ = L * normAmp (toEnergy c f)^2 / 4 * (4 * Z / (c.mass * r)) := by ring
      _ ≤ c.mass * a * r * (4 * Z / (c.mass * r)) :=
        mul_le_mul_of_nonneg_right hNear (by positivity)
      _ = _ := by field_simp
  have hEpsilon : F.epsilon stage = F.epsilon j := congrArg F.epsilon hStage
  have hWave (n : ℕ) (v : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave n (Y v) k =
        (g (newtonReadings r w k) : ℂ) • completedSectors.wave n v k := by
    filter_upwards [newtonActivation_wave completedSectors d F a i ζ
      (trialOrderedExteriorTaper_measurable d.windows i) n v] with k hk
    change completedSectors.wave n (Y v) k = _ at hk
    rw [hk, newtonActivationWeight_eq_symbol]
    change (newtonActivationSymbol a (F.epsilon stage) (newtonReadings r w k) : ℂ) • _ =
      (newtonGuardSymbol a (F.epsilon j) (newtonReadings r w k) : ℂ) • _
    rw [hEpsilon, newtonGuardSymbol_eq_activation ha _]
    exact div_nonneg (Finset.sum_nonneg fun l _ => hTwo (k l)) hr.le
  have hValue : (fun z => g (fun t => newtonReading z L r (w t))) =
      (fun z => newtonActivationValue d F a i ζ z L) := by
    funext z
    change newtonGuardSymbol a (F.epsilon j) (fun t => newtonReading z L r (w t)) =
      newtonActivationSymbol a (F.epsilon stage) (fun t => newtonReading z L r (w t))
    rw [hEpsilon, newtonGuardSymbol_eq_activation ha _ (newton_reading_nonneg z L hr hTwo)]
  have hJet := expand hL hr hκ.le hScale w hw hW hf hfW hSize hCentre Y
    (newtonActivation_norm completedSectors d F a i ζ (trialOrderedExteriorTaper_measurable d.windows i))
    (fun _ k => abs_newtonGuardSymbol_le a (F.epsilon j) (newtonReadings r w k)) hWave
  rw [hValue] at hJet
  exact hJet

end QG.Scalar.Fields

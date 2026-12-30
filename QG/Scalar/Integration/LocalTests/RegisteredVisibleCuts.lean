import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.RadialRegistration

/-! Cutoffs and subtraction support for the selected visible carrier. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private outerVisibleCarrierObservable outerVisibleCarrier_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "D" => outerVisibleCarrierProjection completedSectors

private theorem visible_wave (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    (n : ℕ) (v : completedHilbert.E) :
    ∀ᵐ k ∂volume, completedSectors.wave n (D c visible i stage v) k =
      if outerVisibleCarrier c visible i stage k then completedSectors.wave n v k else 0 := by
  let V := outerVisibleCarrierObservable c visible i stage
  filter_upwards [V.spectral_event completedSectors {1} (measurableSet_singleton 1) n v]
    with k hk
  exact hk.trans (by rw [outerVisibleCarrier_mem])

/-- The selected visible carrier commutes with every energy event. -/
theorem visible_energy_cut (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Commute (D c visible i stage) ((base c).F.energy.P A) := by
  rw [(base c).F.totalEnergy A hA]
  exact shell_commute completedSectors (outerVisibleCarrierObservable c visible i stage)
    (ShellObservable.charge c.hbar) (measurableSet_singleton 1) (measurable_fst hA)

/-- The selected visible carrier commutes with each finite number cutoff. -/
theorem visible_number_cut (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ) (n : ℕ) :
    Commute (D c visible i stage) ((base c).F.number.P (Iic (n : ℝ))) :=
  shell_commute completedSectors (outerVisibleCarrierObservable c visible i stage)
    ShellObservable.number (measurableSet_singleton 1) measurableSet_Iic

/-- The upper energy test of a visible carrier caps its output energy. -/
theorem visible_energy_cap (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    (v : completedHilbert.E) :
    boundedEnergy (base c) (c.mass * (10^5 * r i)) (D c visible i stage v) := by
  apply (boundedEnergy_iff (x := base c) _ _).mpr
  intro n
  filter_upwards [visible_wave c visible i stage n v] with k hk hAbove
  rw [reached_prefix_energy_eq] at hAbove
  have hOut : ¬ outerVisibleCarrier c visible i stage k := fun hi =>
    hAbove.not_ge (mul_le_mul_of_nonneg_left hi.2.1 (reached_prefix_mass_pos (c := c)).le)
  exact hk.trans (ite_eq_right hOut)

/-- The subtraction guard kills a visible carrier outside its dyad range,
including after any bounded energy multiplier. -/
theorem visible_guard_zero (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (h : ¬ (r j / 128 ≤ r i ∧ r i ≤ 16 * r j)) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (v : completedHilbert.E) :
    outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ))
      ((base c).F.energy.bounded f (D c visible i stage v)) = 0 := by
  let price : ℝ := (stage j : ℝ)^(-(3 / 4) : ℝ)
  let G := outerSubtractionObservable c visible (r j) price
  let w := D c visible i stage v
  let z := (base c).F.energy.bounded f w
  apply completedSectors.ext
  intro n
  filter_upwards [G.spectral_event completedSectors {1} (measurableSet_singleton 1) n z,
    fock_energy_bounded_wave (base c).F hf n w, visible_wave c visible i stage n v,
    wave_zero completedSectors n] with k hG hF hV hZero
  change completedSectors.wave n ((G.spectral completedSectors).P {1} z) k =
    completedSectors.wave n 0 k
  change completedSectors.wave n z k = f (freeTotal c.hbar k).1 • completedSectors.wave n w k at hF
  change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hZero
  change completedSectors.wave n w k =
    (if outerVisibleCarrier c visible i stage k then completedSectors.wave n v k else 0) at hV
  rw [hG, hF, hV, hZero]
  by_cases hi : outerVisibleCarrier c visible i stage k
  · have hNo : ¬ G.value n k ∈ ({1} : Set ℝ) := by
      intro hMem
      obtain ⟨l, hl, hlo, hhi⟩ := ((outerSubtraction_mem c visible (r j) price k).mp hMem).2.2
      have heq : l = i := (outerVisibleSelected_exists c visible k ⟨i, hi.1.1⟩).unique hl hi.1
      subst l
      exact h ⟨hlo, hhi⟩
    rw [ite_eq_right hNo]
  · rw [ite_eq_right hi, smul_zero, ite_self]


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries

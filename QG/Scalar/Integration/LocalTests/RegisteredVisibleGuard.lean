import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts

/-! The subtraction event on a meeting visible carrier. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private outerVisibleBand outerVisibleBand_measurable
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSmallSquare_measurable outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The square sum of frequencies at or below the subtraction cutoff. -/
def smallSquareObservable (c : Constants) (B : ℝ) : ShellObservable ℝ where
  value _ k := outerSmallSquare c B k
  measurable := outerSmallSquare_measurable c B
  perm _ π k := Equiv.sum_comp π fun i =>
    if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then frequency c (k i)^2 else 0

/-- On the selected visible carrier of a meeting dyad, the full subtraction
event is the strict small-square cut after any bounded Borel energy multiplier. -/
theorem visible_guard_square (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (h : r j / 128 ≤ r i ∧ r i ≤ 16 * r j) (price : ℝ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : completedHilbert.E)
    (hv : outerVisibleCarrierProjection completedSectors c visible i stage v = v) :
    let z := (base c).F.energy.bounded f v
    outerSubtractionProjection completedSectors c visible (r j) price z =
      ((smallSquareObservable c (r j)).spectral completedSectors).P (Ioi price) z := by
  intro z
  let G := outerSubtractionObservable c visible (r j) price
  let A := smallSquareObservable c (r j)
  apply completedSectors.ext
  intro n
  filter_upwards [G.spectral_event completedSectors {1} (measurableSet_singleton 1) n z,
    A.spectral_event completedSectors (Ioi price) measurableSet_Ioi n z,
    fock_energy_bounded_wave (base c).F hf n v, visible_wave c visible i stage n v]
    with k hG hA hF hV
  change completedSectors.wave n ((G.spectral completedSectors).P {1} z) k =
    completedSectors.wave n ((A.spectral completedSectors).P (Ioi price) z) k
  change completedSectors.wave n z k = f (freeTotal c.hbar k).1 • completedSectors.wave n v k at hF
  rw [hv] at hV
  rw [hG, hA]
  by_cases hi : outerVisibleCarrier c visible i stage k
  · let band := outerVisibleBand c i
    let slots := (Finset.univ : Finset (Fin n)).filter (fun l => k l ∈ band)
    have hSlots : (relativeEntry_countBandNumber band (outerVisibleBand_measurable c i)).value n k =
        (slots.card : ℝ) := by
      simp [slots, relativeEntry_countBandNumber, Finset.sum_boole]
    have hVisible : (5 : ℝ) ≤ (slots.card : ℝ) := hSlots ▸ hi.2.2.2
    have hCount : 5 ≤ n := by
      have hLower : 5 ≤ slots.card := by exact_mod_cast hVisible
      have hUpper : slots.card ≤ n := by simpa using slots.card_le_univ
      exact hLower.trans hUpper
    have hMem : G.value n k ∈ ({1} : Set ℝ) ↔ A.value n k ∈ Ioi price := by
      rw [outerSubtraction_mem]
      exact ⟨fun hg => hg.2.1, fun hp => ⟨hCount, hp, i, hi.1, h.1, h.2⟩⟩
    exact if_congr hMem rfl rfl
  · have hZero : completedSectors.wave n z k = 0 := by
      rw [hF, hV, ite_eq_right hi, smul_zero]
    simp only [hZero, ite_self]

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries

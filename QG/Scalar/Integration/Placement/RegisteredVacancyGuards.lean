import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
import QG.Scalar.Scattering.RadialRegistration

/-! The high binding vacancies miss the small-leg right guard of the
polarized outer subtraction. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.BindingRanges (Vacancy stripWindow)
open Scattering.RadialRegistration (base)
open private fitted_vacancy_wave from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Every leg in every occupied spin component has frequency above one. -/
def HighLegs (c : Constants) (v : completedHilbert.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, completedSectors.wave n v k σ ≠ 0 →
    ∀ l : Fin n, 1 < frequency c (k l)

variable {c : Constants} {v : completedHilbert.E}

theorem HighLegs.of_vacancy {i : ℕ} (hi : 10 ≤ i)
    (V : Vacancy (base c) (stripWindow i)) (hv : V.reads v) : HighLegs c v := by
  intro n
  filter_upwards [fitted_vacancy_wave V hv n] with k hk σ hσ l
  obtain ⟨_, hStrip, hLegs⟩ := hk σ hσ
  have hEnergy : 10 ≤ Body.energy c k :=
    (show (10 : ℝ) ≤ (i : ℝ) by exact_mod_cast hi).trans hStrip.1
  have hRatio := (lt_div_iff₀ (show 0 < Body.energy c k by linarith)).mp (hLegs l).2.1
  linarith only [hEnergy, hRatio]

theorem HighLegs.energyProjection (hv : HighLegs c v) {I : Set ℝ} (hI : MeasurableSet I) :
    HighLegs c ((base c).F.energy.P I v) := by
  intro n
  filter_upwards [hv n, energy_wave (base c) hI n v] with k hk hcut σ hσ
  apply hk σ
  intro hz
  apply hσ
  refine (congrFun hcut σ).trans ?_
  split
  · exact hz
  · rfl

theorem HighLegs.energyMultiplier (hv : HighLegs c v) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    HighLegs c ((base c).F.energy.bounded g v) := by
  intro n
  filter_upwards [hv n, fock_energy_bounded_wave (base c).F hg n v] with k hk hm σ hσ
  apply hk σ
  intro hz
  apply hσ
  refine (congrFun hm σ).trans ?_
  change g (freeTotal c.hbar k).1 • completedSectors.wave n v k σ = 0
  rw [hz, smul_zero]

theorem HighLegs.visibleProjection (hv : HighLegs c v) (first j : ℕ) (stage : ℕ → ℕ) :
    HighLegs c (outerVisibleCarrierProjection completedSectors c first j stage v) := by
  intro n
  let A := outerVisibleCarrierObservable c first j stage
  filter_upwards [hv n, A.spectral_event completedSectors {1}
    (measurableSet_singleton 1) n v] with k hk hcut σ hσ
  apply hk σ
  intro hz
  apply hσ
  change completedSectors.wave n ((A.spectral completedSectors).P {1} v) k σ = 0
  rw [hcut]
  split
  · exact hz
  · rfl

theorem outerSmallSquare_eq_zero_of_highLegs {n : ℕ} {k : Shell n} {B : ℝ}
    (hB : 1 ≤ B) (hk : ∀ l : Fin n, 1 < frequency c (k l)) :
    outerSmallSquare c B k = 0 := by
  have hroot : 1 ≤ Real.sqrt B := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
  have hcut : (Real.sqrt B)⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hroot)).2 hroot
  unfold outerSmallSquare
  exact Finset.sum_eq_zero fun l _ => ite_eq_right (not_le.mpr (hcut.trans_lt (hk l)))

theorem HighLegs.subtractionProjection_eq_zero (hv : HighLegs c v) (first : ℕ)
    {B price : ℝ} (hB : 1 ≤ B) (hPrice : 0 ≤ price) :
    outerSubtractionProjection completedSectors c first B price v = 0 := by
  let A := outerSubtractionObservable c first B price
  apply completedSectors.ext
  intro n
  filter_upwards [hv n, A.spectral_event completedSectors {1}
    (measurableSet_singleton 1) n v, wave_zero completedSectors n] with k hk hcut hzero
  change completedSectors.wave n ((A.spectral completedSectors).P {1} v) k =
    completedSectors.wave n 0 k
  rw [hcut, hzero]
  by_cases h : A.value n k ∈ ({1} : Set ℝ)
  · rw [ite_eq_left h]
    funext σ
    by_contra hσ
    have hSquare := ((outerSubtraction_mem c first B price k).mp h).2.1
    rw [outerSmallSquare_eq_zero_of_highLegs hB (hk σ hσ)] at hSquare
    exact (not_lt_of_ge hPrice) hSquare
  · exact ite_eq_right h

end QG.Scalar.Integration.RegisteredSplitting

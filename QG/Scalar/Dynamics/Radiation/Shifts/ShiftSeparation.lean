import QG.Scalar.Dynamics.Radiation.Shifts.ShiftEnclosed
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces

/-! A multiplier at large energy cannot be on the ordinary side of
a copy chain and simultaneously on any selected high row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private outside_mono from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep
open private returnRowPrice returnRowPrice_ge returnRow_energy
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellReturnEnergy

namespace ShiftRows

variable {c : Constants} {R : ShiftRows c}

private theorem seed_separated (hr : R.Enclosed) :
    ∃ d₀ ≥ (1 : ℝ), ∀ (v : completedHilbert.E) (i : ResponseRetainedRow),
      d₀ ≤ (2 : ℝ)^i.2.2 → Supported (base c) (R.col v i) (fun n k σ => ¬ R.low n k σ) := by
  obtain ⟨⟨K,hK,w,hw,hLow⟩,_⟩ := hr
  let θ : ℝ := 1/20000
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ < 1/10000 := by norm_num [θ]
  obtain ⟨D,hD,b,hb,hSeed⟩ := sharp_shift_shell_seed c R.hC hθ hθ'
  obtain ⟨a,_,hMiss⟩ := shiftLowTest_miss c (H := 0) hK hw R.hC hD le_rfl
    (show 0 < θ/10 by positivity) hθ hθ'
  refine ⟨max a b,hb.trans (le_max_right ..),?_⟩
  intro v i hd
  rw [hLow]
  apply hMiss R.R₀ R.hR R.patch R.top R.order v (R.col v i) i ((le_max_left ..).trans hd)
  · let d : ℝ := 2^i.2.2
    obtain ⟨hf,hg⟩ := hSeed R.R₀ R.patch R.top R.order v i ((le_max_right ..).trans hd)
    have hpart := responseRetained_band_partition (x := base c) completedSectors rfl
      R.C R.R₀ R.patch R.top R.order v i
    unfold col
    rw [← hpart.1]
    apply seed_add_support
    · intro n
      have hd₁ : 1 ≤ d := hb.trans ((le_max_right ..).trans hd)
      have hD₀ := zero_le_one.trans (R.hC.trans hD)
      have hBand : Icc (d^(-(49/200 : ℝ))/D) (D*d^(-(29/200 : ℝ))) ⊆
          Icc (d^(-(247/1000 : ℝ))/D) (D*d^(-(143/1000 : ℝ))) :=
        Icc_subset_Icc
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)) hD₀)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)) hD₀)
      filter_upwards [hf n] with k hk σ hσ
      exact Or.inl ⟨(hk σ hσ).1,(outside_mono c hBand k).trans (hk σ hσ).2⟩
    · intro n
      filter_upwards [hg n,hpart.2.2 n] with k hk hp σ hσ
      exact Or.inr ⟨hk σ hσ,(hp σ hσ).2.2.2⟩
  · exact fun _ _ _ h => h

theorem Enclosed.separation (hr : R.Enclosed) :
    ∃ D ≥ (1 : ℝ), ∀ v : completedHilbert.E,
      Supported (base c) v (fun n k σ => R.low n k σ →
        ∀ i, R.Selected i k σ → (freeTotal c.hbar k).1 ≤ D) := by
  obtain ⟨d₀,hd₀,hSep⟩ := seed_separated hr
  let M := c.mass * (returnRowPrice R.C * d₀)
  refine ⟨max 1 M,le_max_left ..,?_⟩
  intro v n
  let A := responseRetainedObservable c R.C R.R₀ R.patch
  have hEach (i : ResponseRetainedRow) : ∀ᵐ k ∂volume, ∀ σ,
      (base c).F.wave n v k σ ≠ 0 → R.low n k σ → R.Selected i k σ →
      (freeTotal c.hbar k).1 ≤ max 1 M := by
    by_cases hi : d₀ ≤ (2 : ℝ)^i.2.2
    · filter_upwards [hSep v i hi n,A.event completedSectors _
        (responseRetainedEvent_measurable R.top R.order i) v n] with k hk he σ hn hl hs
      exfalso
      apply hk σ _ hl
      change completedSectors.wave n ((A.spectral completedSectors).P
        (responseRetainedEvent R.top R.order i) v) k σ ≠ 0
      change A.value k σ ∈ responseRetainedEvent R.top R.order i at hs
      rw [he σ,ite_eq_left hs]
      exact hn
    · refine Eventually.of_forall fun k σ _ _ hs => ?_
      rw [shell_impulse_physical_energy]
      have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
      have hC := zero_le_one.trans (R.hC.trans (returnRowPrice_ge R.hC))
      exact (mul_le_mul_of_nonneg_left ((returnRow_energy R.hC R.hR (R.selected_test hs).2).2.trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hi) hC)) hm).trans (le_max_right ..)
  filter_upwards [ae_all_iff.mpr hEach] with k hk σ hn hl i
  exact hk i σ hn hl

end ShiftRows

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeCompact
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinaryLocalized
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots
import QG.ScalarModel.PilotSignals

/-! Ordinary complex waves on the four moving frequencies give both real trial slots. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set ScalarModel Boson Canonical
open ScalarModel.Stations (frequency)
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1000000

open private ordinary_slot_tail_half from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinaryLocalized

private theorem ordinary_carriers (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
      (N:ℝ)^2 ≤ κ i * frequency N i ∧ Real.sqrt (κ i * frequency N i) ≤ (N:ℝ)^2 := by
  have hBig : ∀ᶠ N : ℕ in atTop, ∀ i, κ i ≤ (N:ℝ) := eventually_all.mpr fun i =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hBig] with N hN i hi
  have hN₁ := (hκ i).trans (hN i)
  have hN₀ := zero_lt_one.trans_le hN₁
  rw [frequency, ite_eq_right (not_lt.mpr hi)]
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (hκ i))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  · apply (Real.sqrt_le_iff.mpr ⟨sq_nonneg _,?_⟩)
    calc
      _ ≤ (N:ℝ) * (N:ℝ)^(9/4:ℝ) := mul_le_mul_of_nonneg_right (hN i) (by positivity)
      _ = (N:ℝ)^(1+9/4:ℝ) := by rw [Real.rpow_add hN₀,Real.rpow_one]
      _ ≤ ((N:ℝ)^2)^2 := by
        rw [← pow_mul, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)

/-- Half the localization budget may be spent on the ordinary Fourier comparison. -/
theorem pilotGrazingOrdinaryHalf (c : Constants) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    (q : ℕ) (S : ℕ × ℕ → ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ v : Amp, Amplitude v →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ),
    (∀ s i j a, schwartzSeminormFamily ℝ Space3 ℂ a (H s i j) ≤ S a) →
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H s i j))) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^7 / 2 →
      PilotGrazingLocalized c (q+2) V N K y p v := by
  obtain ⟨U,hU,hBounds⟩ := pilotGrazingEnvelopeCompact S
  obtain ⟨W,hW,slots⟩ := pilotGrazingOrdinarySlots c hU
  obtain ⟨V,hV,localize⟩ := pilotGrazingOrdinaryLocalizedHalf c hW q
  refine ⟨V,hV,?_⟩
  filter_upwards [localize, ordinary_carriers κ hκ] with N hLocal hK
  intro i hi K y p hp hp' v hv H hH hOdd m hError
  obtain ⟨G,hG,hOdd',hSlots⟩ := slots q N K y p H (fun s i j => hBounds _ (hH s i j)) hOdd
  apply hLocal (hK i hi).1 (hK i hi).2 y p hp hp' v hv G hG hOdd'
  dsimp only at hSlots ⊢
  dsimp only [m] at hError
  rwa [← hSlots]

/-- The two waves share the same moving frequency before reflection.
All Schwartz bounds are fixed before the resolution and the prior member. -/
theorem pilotGrazingOrdinary (c : Constants) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    (q : ℕ) (S : ℕ × ℕ → ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ v : Amp, Amplitude v →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ),
    (∀ s i j a, schwartzSeminormFamily ℝ Space3 ℂ a (H s i j) ≤ S a) →
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H s i j))) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^8 →
      PilotGrazingLocalized c (q+2) V N K y p v := by
  obtain ⟨V, hV, hLocalize⟩ := pilotGrazingOrdinaryHalf c κ hκ q S
  refine ⟨V, hV, ?_⟩
  filter_upwards [hLocalize, eventually_ge_atTop (4 : ℕ)] with N hLocal hN
  intro i hi K y p hp hp' v hv H hH hOdd m hError
  apply hLocal i hi y p hp hp' v hv H hH hOdd
  refine hError.trans (le_trans ?_ (ordinary_slot_tail_half hN))
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end QG.Scalar.Measurements.Stations

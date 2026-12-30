import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotTail
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotPowers
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalizedFourier
import QG.Boson.AmpSpace

/-! Stationary localization from two ordinary real Fourier slots. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Boson
open scoped SchwartzMap

set_option autoImplicit false

private theorem ordinary_slot_tail_half {N : ℕ} (hN : 4 ≤ N) :
    2 * ((N:ℝ)⁻¹)^8 ≤ ((N:ℝ)⁻¹)^7 / 2 := by
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N:ℝ) := (by norm_num : (0:ℝ) < 4).trans_le hNreal
  have hInv : 4 * (N:ℝ)⁻¹ ≤ 1 := calc
    _ ≤ (N:ℝ) * (N:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hNreal (inv_nonneg.mpr hNpos.le)
    _ = _ := mul_inv_cancel₀ hNpos.ne'
  calc
    _ = (((N:ℝ)⁻¹)^7 / 2) * (4 * (N:ℝ)⁻¹) := by ring
    _ ≤ (((N:ℝ)⁻¹)^7 / 2) * 1 := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := mul_one _

/-- The cut half-powers absorb both slot tails within half the localization budget. -/
theorem pilotGrazingOrdinaryLocalizedHalf (c : Constants) {U : Set 𝓢(Space3, ℂ)}
    (hU : IsCompact U) (q : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ},
    (N:ℝ)^2 ≤ K → Real.sqrt K ≤ (N:ℝ)^2 →
    ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ (v : Amp), Amplitude v →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H s i j))) →
    let A := fun s => weightedAmp (pilotGrazingSlotSpectrum N q K y p (H s)) (fun k => Real.sqrt ‖k‖)
    let E := (Real.sqrt 2 : ℂ)⁻¹ • (A false + Complex.I • A true)
    normAmp (v-E) ≤ ((N:ℝ)⁻¹)^7 / 2 → PilotGrazingLocalized c (q+2) V N K y p v := by
  obtain ⟨χ, hχ, hRange, hOne, V, hV, hPowers⟩ := pilotGrazingSlotPowers hU
  refine ⟨V, hV, ?_⟩
  filter_upwards [pilotGrazingSlotTail hU q 8 χ hχ hRange hOne, eventually_ge_atTop (4 : ℕ)]
    with N hTail hN
  intro K hK hScale y p hp₁ hp₂ v hv H hH hOdd A E hError
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := (by norm_num : (1 : ℝ) ≤ 4).trans hNreal
  have hK₁ : 1 ≤ K := by
    have hSquare := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hN₁ 2
    simpa only [one_pow] using hSquare.trans hK
  have hKpos := zero_lt_one.trans_le hK₁
  let B (s : Bool) := weightedAmp (A s) (fun k => χ (K⁻¹ • k))
  have hSlots (s : Bool) :
      Amplitude (A s) ∧ Amplitude (B s) ∧ normAmp (A s - B s) ≤ ((N:ℝ)⁻¹)^8 :=
    hTail hK y p hp₁ hp₂ (H s) (hH s) (hOdd s)
  choose G hG hGOdd hCut using fun s =>
    hPowers q N hK₁ hScale y p s (H s) (hH s) (hOdd s)
  have hFalse : weightedAmp (pilotGrazingSlotSpectrum N (q+2) K y p (G false))
      (fun k => ‖k‖) = B false := hCut false
  have hTrue : pilotGrazingSlotSpectrum N (q+2) K y p (G true) = B true := hCut true
  let scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let combine (X : Bool → Amp) : Amp := scale • (X false + Complex.I • X true)
  have hCombine (X : Bool → Amp) (hX : ∀ s, Amplitude (X s)) :
      Amplitude (combine X) ∧
        ampLp (combine X) = scale • (ampLp (X false) + Complex.I • ampLp (X true)) := by
    have hTrueAmp := amplitude_smul Complex.I (hX true)
    have hSum := amplitude_add (hX false) hTrueAmp
    refine ⟨amplitude_smul scale hSum, ?_⟩
    dsimp only [combine]
    rw [ampLp_smul scale hSum, ampLp_add (hX false) hTrueAmp, ampLp_smul Complex.I (hX true)]
  have hA := hCombine A (fun s => (hSlots s).1)
  have hB := hCombine B (fun s => (hSlots s).2.1)
  have hNormScale : ‖scale‖ ≤ 1 := by
    change ‖(Real.sqrt 2 : ℂ)⁻¹‖ ≤ 1
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  let D (s : Bool) := ampLp (A s) - ampLp (B s)
  have hD (s : Bool) : ‖D s‖ ≤ ((N:ℝ)⁻¹)^8 := by
    change ‖ampLp (A s) - ampLp (B s)‖ ≤ _
    rw [← ampLp_sub (hSlots s).1 (hSlots s).2.1,
      ampLp_norm (amplitude_sub (hSlots s).1 (hSlots s).2.1)]
    exact (hSlots s).2.2
  have hDifference : ampLp E - ampLp (combine B) = scale • (D false + Complex.I • D true) := by
    change ampLp (combine A) - ampLp (combine B) = _
    rw [hA.2, hB.2, ← smul_sub, add_sub_add_comm, ← smul_sub]
  have hCutError : ‖ampLp E - ampLp (combine B)‖ ≤ 2 * ((N:ℝ)⁻¹)^8 := by
    rw [hDifference, norm_smul]
    calc
      _ ≤ ‖scale‖ * (‖D false‖ + ‖Complex.I • D true‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖scale‖ * (‖D false‖ + ‖D true‖) := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ 1 * (((N:ℝ)⁻¹)^8 + ((N:ℝ)⁻¹)^8) :=
        mul_le_mul hNormScale (add_le_add (hD false) (hD true))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = _ := by ring
  have hErrorLp : ‖ampLp v - ampLp E‖ ≤ ((N:ℝ)⁻¹)^7 / 2 := by
    have hE : Amplitude E := hA.1
    rw [← ampLp_sub hv hE, ampLp_norm (amplitude_sub hv hE)]
    exact hError
  apply pilotGrazingLocalizedFourier c (q+2) V N hKpos y p v G hG hGOdd
  change normAmp (v - scale • (weightedAmp (pilotGrazingSlotSpectrum N (q+2) K y p (G false))
    (fun k => ‖k‖) + Complex.I • pilotGrazingSlotSpectrum N (q+2) K y p (G true))) ≤ _
  rw [hFalse, hTrue]
  change normAmp (v - combine B) ≤ _
  rw [← ampLp_norm (amplitude_sub hv hB.1), ampLp_sub hv hB.1]
  calc
    _ ≤ ‖ampLp v - ampLp E‖ + ‖ampLp E - ampLp (combine B)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (ampLp v) (ampLp E) (ampLp (combine B))
    _ ≤ ((N:ℝ)⁻¹)^7 / 2 + ((N:ℝ)⁻¹)^7 / 2 :=
      add_le_add hErrorLp (hCutError.trans (ordinary_slot_tail_half hN))
    _ = _ := by ring

/-- The cut half-powers produce localized energy slots in a common compact family. -/
theorem pilotGrazingOrdinaryLocalized (c : Constants) {U : Set 𝓢(Space3, ℂ)}
    (hU : IsCompact U) (q : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ},
    (N:ℝ)^2 ≤ K → Real.sqrt K ≤ (N:ℝ)^2 →
    ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ (v : Amp), Amplitude v →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H s i j))) →
    let A := fun s => weightedAmp (pilotGrazingSlotSpectrum N q K y p (H s)) (fun k => Real.sqrt ‖k‖)
    let E := (Real.sqrt 2 : ℂ)⁻¹ • (A false + Complex.I • A true)
    normAmp (v-E) ≤ ((N:ℝ)⁻¹)^8 → PilotGrazingLocalized c (q+2) V N K y p v := by
  obtain ⟨V, hV, hLocalize⟩ := pilotGrazingOrdinaryLocalizedHalf c hU q
  refine ⟨V, hV, ?_⟩
  filter_upwards [hLocalize, eventually_ge_atTop (4 : ℕ)] with N hLocal hN
  intro K hK hScale y p hp₁ hp₂ v hv H hH hOdd A E hError
  apply hLocal hK hScale y p hp₁ hp₂ v hv H hH hOdd
  refine hError.trans (le_trans ?_ (ordinary_slot_tail_half hN))
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end QG.Scalar.Measurements.Stations

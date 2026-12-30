import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumScreen
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumTail
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectError

/-! The cutoff and screen preserve the energy approximation of the combined packet. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Filter MeasureTheory Set
open scoped SchwartzMap ComplexConjugate

set_option autoImplicit false

open private spectrumRepair_norm_add spectrumRepair_mate_memLp spectrumRepair_energy_add_mate
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair

theorem pilotGrazingCutBound (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (q d : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    let w := toEnergy c (m false + realMate (m true))
    let P := fun k => Geometry.radialMeshFibreProjection k (w k)
    ∀ v : Amp, Amplitude v → normAmp (v-P) ≤ normAmp (v-w) ∧
    ∃ G : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, G s i j ∈ V) ∧
      let n := fun s => pilotGrazingSpectrum N q K y p (G s)
      let u := n false + realMate (n true)
      (∀ s k, Screen k (n s k)) ∧ (∀ k, ‖k‖ < K/16 → u k = 0) ∧ Amplitude (toEnergy c u) ∧
      normAmp (v - toEnergy c u) ≤ normAmp (v-P) + 2*((N:ℝ)⁻¹)^d := by
  obtain ⟨χ, hχ, hχ₀, hχ₁, V, hV, hScreen⟩ := pilotGrazingSpectrumScreen_scaled c hU
  refine ⟨V, hV, ?_⟩
  filter_upwards [pilotGrazingSpectrumTail c hU q d χ hχ hχ₀ hχ₁,
    eventually_ge_atTop (4 : ℕ)] with N hTail hN
  intro K hK y p hp₁ hp₂ H hH m w P v hv
  have hN₄ : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hK₁₆ : 16 ≤ K := (show (16:ℝ) ≤ (N:ℝ)^2 by nlinarith).trans hK
  choose G hGV hG using fun s : Bool => hScreen hK₁₆ N q y p (H s) (hH s)
  let n (s : Bool) := pilotGrazingSpectrum N q K y p (G s)
  let A (s : Bool) := toEnergy c (m s)
  let B (s : Bool) := weightedAmp (A s) (fun k => χ (K⁻¹ • k))
  let E (s : Bool) := A s - B s
  let ε := ((N:ℝ)⁻¹)^d
  have hBounds (s : Bool) : (∀ a, MemLp (fun k => A s k a) 2 volume) ∧
      (∀ a, MemLp (fun k => B s k a) 2 volume) ∧ normAmp (E s) ≤ ε :=
    hTail hK y p hp₁ hp₂ (H s) (hH s)
  have hw : w = A false + realMate (A true) := spectrumRepair_energy_add_mate c _ _
  obtain ⟨hu, contract, compare⟩ := pilotGrazingProjectedCut c hv n B
    (fun s => (hBounds s).2.1) (fun s => (hG s).2.2) w (by
      rw [hw]
      exact fun a => ((hBounds false).1 a).add (spectrumRepair_mate_memLp ((hBounds true).1 a)))
  refine ⟨contract, ?_⟩
  have hZero (s : Bool) (k : Space3) (hk : ‖k‖ < K/16) : n s k = 0 := (hG s).2.1 k hk
  refine ⟨G, hGV, fun s => (hG s).1, ?_, hu, ?_⟩
  · intro k hk
    have hk' : ‖-k‖ < K/16 := by rwa [norm_neg]
    change n false k + realMate (n true) k = 0
    rw [hZero false k hk]
    funext a
    simp only [Pi.add_apply, Pi.zero_apply, realMate, hZero true (-k) hk', map_zero, add_zero]
  have hE (s : Bool) (a : Component) : MemLp (fun k => E s k a) 2 volume :=
    ((hBounds s).1 a).sub ((hBounds s).2.1 a)
  have hMate (a : Component) : MemLp (fun k => realMate (E true) k a) 2 volume :=
    spectrumRepair_mate_memLp (hE true a)
  have hMateNorm : normAmp (realMate (E true)) = normAmp (E true) := by
    rw [normAmp, mate_pair, Complex.conj_re, ← normAmp]
  have hDiff : w - (B false + realMate (B true)) = E false + realMate (E true) := by
    rw [hw]
    funext k a
    simp only [E, Pi.add_apply, Pi.sub_apply, realMate, map_sub]
    ring
  refine compare.trans ?_
  rw [hDiff]
  have hTails := spectrumRepair_norm_add (hE false) hMate
  rw [hMateNorm] at hTails
  change normAmp (v-P) + _ ≤ normAmp (v-P) + 2 * ε
  linarith only [hTails, (hBounds false).2.2, (hBounds true).2.2]

theorem pilotGrazingSharpCut (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (q d : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    let w := toEnergy c (m false + realMate (m true))
    let P := fun k => Geometry.radialMeshFibreProjection k (w k)
    ∀ v : Amp, Amplitude v → normAmp (v-P) ≤ normAmp (v-w) ∧
    (normAmp (v-P) ≤ ((N:ℝ)⁻¹)^d →
    ∃ G : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, G s i j ∈ V) ∧
      let n := fun s => pilotGrazingSpectrum N q K y p (G s)
      let u := n false + realMate (n true)
      (∀ s k, Screen k (n s k)) ∧ (∀ k, ‖k‖ < K/16 → u k = 0) ∧ Amplitude (toEnergy c u) ∧
      normAmp (v - toEnergy c u) ≤ 3*((N:ℝ)⁻¹)^d) := by
  obtain ⟨V, hV, hCut⟩ := pilotGrazingCutBound c hU q d
  refine ⟨V, hV, ?_⟩
  filter_upwards [hCut] with N hCutN
  intro K hK y p hp₁ hp₂ H hH m w P v hv
  obtain ⟨hContract, G, hG, hScreen, hOff, hu, hError⟩ := hCutN hK y p hp₁ hp₂ H hH v hv
  refine ⟨hContract, fun hNear => ⟨G, hG, hScreen, hOff, hu, ?_⟩⟩
  exact hError.trans (by linarith only [hNear])

theorem pilotGrazingCutError (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (q d : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    ∀ v : Amp, Amplitude v → normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^(d+1) →
    ∃ G : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, G s i j ∈ V) ∧
      let n := fun s => pilotGrazingSpectrum N q K y p (G s)
      let u := n false + realMate (n true)
      (∀ s k, Screen k (n s k)) ∧ (∀ k, ‖k‖ < 1 → u k = 0) ∧ Amplitude (toEnergy c u) ∧
      normAmp (v - toEnergy c u) ≤ ((N:ℝ)⁻¹)^d := by
  obtain ⟨V, hV, hCut⟩ := pilotGrazingSharpCut c hU q (d+1)
  refine ⟨V, hV, ?_⟩
  filter_upwards [hCut, eventually_ge_atTop (4 : ℕ)] with N hCutN hN
  intro K hK y p hp₁ hp₂ H hH m v hv hNear
  obtain ⟨contract, crop⟩ := hCutN hK y p hp₁ hp₂ H hH v hv
  obtain ⟨G, hG, hScreen, hZero, hu, hError⟩ := crop (contract.trans hNear)
  have hN₄ : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hK₁₆ : 16 ≤ K := (show (16:ℝ) ≤ (N:ℝ)^2 by nlinarith).trans hK
  have hRadius : (1 : ℝ) ≤ K/16 := (le_div_iff₀ (by norm_num)).2 (by simpa using hK₁₆)
  have hInverse : 3 * (N:ℝ)⁻¹ ≤ 1 := by
    calc
      _ ≤ (N:ℝ) * (N:ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [hN₄]) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hAbsorb : 3 * ((N:ℝ)⁻¹)^(d+1) ≤ ((N:ℝ)⁻¹)^d := by
    calc
      _ = ((N:ℝ)⁻¹)^d * (3 * (N:ℝ)⁻¹) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hInverse
  exact ⟨G, hG, hScreen, fun k hk => hZero k (hk.trans_le hRadius), hu, hError.trans hAbsorb⟩

end QG.Scalar.Measurements.Stations

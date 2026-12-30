import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots

/-! The exact spectrum of a normalized modulated Schwartz tensor. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

open private complexFourierCLM from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false

/-- The normalized tensor modulation has a grazing spectrum with uniformly bounded envelope seminorms. -/
theorem pilotGrazingModulatedSpectrum (S : ℕ × ℕ → ℝ) :
    ∃ U : ℕ × ℕ → ℝ, (∀ i, 0 ≤ U i) ∧
    ∀ (N : ℕ) (l : ℝ), 1 ≤ l → l ≤ (N:ℝ)^2 → ∀ y p : Space3,
    ∀ g : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j a, schwartzSeminormFamily ℝ Space3 ℂ a (g i j) ≤ S a) →
    ∃ f H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j a, schwartzSeminormFamily ℝ Space3 ℂ a (H i j) ≤ U a) ∧
      (∀ i j x, f i j x = ((l * Real.sqrt l : ℝ) : ℂ) * pilotGrazingModulate l y p (g i j) x) ∧
      ∀ k i j, faceFlatComplexFourier (f i j) k = pilotGrazingSpectrum N 4 (l^2) y p H k (tt i j) := by
  classical
  refine ⟨fun a => max 0 (S a), fun a => le_max_left _ _, ?_⟩
  intro N l hl hNl y p g hg
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hSqrt : Real.sqrt l ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, hNl⟩
  have hN : 1 ≤ (N : ℝ) := (Real.one_le_sqrt.mpr hl).trans hSqrt
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  let c := l * Real.sqrt l / (N : ℝ)^4
  have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hc₁ : c ≤ 1 := by
    refine (div_le_one (pow_pos hN₀ _)).mpr ?_
    calc
      l * Real.sqrt l ≤ (N : ℝ)^2 * N :=
        mul_le_mul hNl hSqrt (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ)^3 := by ring
      _ ≤ (N : ℝ)^4 := pow_le_pow_right₀ hN (by decide)
  let H (i j : Axis) : 𝓢(Space3, ℂ) := c • g i j
  let envelope (i j : Axis) (x : Fin 3 → ℝ) := g i j (WithLp.toLp 2 x)
  have hProfile (i j : Axis) (x : Space3) : g i j x = envelope i j (fun a => x a) := rfl
  choose f hf hFourier using fun i j =>
    pilotGrazingWave_fourier hl₀ y (l^2 • p) (envelope i j) (g i j) (hProfile i j)
  refine ⟨f, H, ?_, ?_, ?_⟩
  · intro i j a
    let v := schwartzSeminormFamily ℝ Space3 ℂ a
    change v (c • g i j) ≤ max 0 (S a)
    rw [map_smul_eq_mul, Real.norm_of_nonneg hc₀]
    exact (mul_le_of_le_one_left (apply_nonneg v _) hc₁).trans
      ((hg i j a).trans (le_max_right _ _))
  · intro i j x
    rw [hf i j x, pilotGrazingWave, pilotGrazingModulate, mul_assoc]
  have hSquare : (l * Real.sqrt l)^2 = l^3 := by
    rw [mul_pow, Real.sq_sqrt hl₀.le]
    ring
  have hB : l * Real.sqrt l ≠ 0 := (mul_pos hl₀ (Real.sqrt_pos.mpr hl₀)).ne'
  have hNormR : l⁻¹ ^ 3 * (N : ℝ)^4 * c = (l * Real.sqrt l)⁻¹ := by
    calc
      l⁻¹ ^ 3 * (N : ℝ)^4 * c = (l * Real.sqrt l) / l^3 := by
        dsimp only [c]
        field_simp [hl₀.ne', hN₀.ne']
      _ = (l * Real.sqrt l)⁻¹ := by
        rw [← hSquare]
        field_simp [hB]
  have hNorm : ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N : ℂ)^4 * (c : ℂ) =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hNormR
  have hLin (i j : Axis) (x : Space3) : faceFlatComplexFourier (H i j) x =
      (c : ℂ) * faceFlatComplexFourier (g i j) x := by
    change complexFourierCLM (c • g i j) x = (c : ℂ) * complexFourierCLM (g i j) x
    rw [map_smul, smul_apply, Complex.real_smul]
  intro k i j
  rw [hFourier i j k]
  simp only [pilotGrazingSpectrum, tt, Sum.elim_inl, Real.sqrt_sq hl₀.le, hLin]
  rw [← hNorm]
  ring

end QG.Scalar.Measurements.Stations

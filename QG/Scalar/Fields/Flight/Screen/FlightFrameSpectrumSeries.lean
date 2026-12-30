import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumOdd
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeCompact

noncomputable section

open Filter MeasureTheory
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private spectrumTensor spectrumTensor_apply spectrumTensor_fourier
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumOdd
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume in
theorem flight_frame_spectrum_series (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ U : Set 𝓢(Space3, ℂ), IsCompact U ∧
    ∀ {N : ℕ} {l : ℝ}, 1 ≤ l → l ≤ (N:ℝ)^2 →
    ∀ (y p : Space3) (Z : Matrix (Fin 3) (Fin 3) ℂ)
      (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
      (g : ℕ → Component → 𝓢(Space3, ℂ)) (f : Component → 𝓢(Space3, ℂ)),
    (∀ i ≤ n, q i sc = 0) →
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    (∀ a x, f a x = pilotGrazingSeries l y p Z q n a x) →
    ∃ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) ∧
      ∀ k a, faceFlatComplexFourier (f a) k = pilotGrazingSpectrum N 4 (l^2) y p H k a := by
  let S' (r : ℕ × ℕ) := ((n : ℝ) + 1) * S r
  obtain ⟨U,hU,hBox⟩ := pilotGrazingEnvelopeCompact S'
  refine ⟨U,hU,?_⟩
  intro N l hl hNl y p Z q g f hq hg hf
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hSqrt : Real.sqrt l ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,hNl⟩
  have hN : 1 ≤ (N : ℝ) := (Real.one_le_sqrt.mpr hl).trans hSqrt
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  let c := l * Real.sqrt l / (N : ℝ)^4
  have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hc₁ : c ≤ 1 := by
    apply (div_le_one (pow_pos hN₀ _)).mpr
    calc
      l * Real.sqrt l ≤ (N : ℝ)^2 * N := mul_le_mul hNl hSqrt (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ)^3 := by ring
      _ ≤ (N : ℝ)^4 := pow_le_pow_right₀ hN (by decide)
  let e (a : Component) : 𝓢(Space3, ℂ) :=
    ∑ i ∈ Finset.range (n+1), (l⁻¹)^i • g i a
  let H (i j : Axis) : 𝓢(Space3, ℂ) := c • e (tt i j)
  have hEnv (a : Component) (r : ℕ × ℕ) : schwartzSeminormFamily ℝ Space3 ℂ r (e a) ≤ S' r := by
    let v := schwartzSeminormFamily ℝ Space3 ℂ r
    change v (∑ i ∈ Finset.range (n+1), (l⁻¹)^i • g i a) ≤ _
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), v ((l⁻¹)^i • g i a) :=
        Finset.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) _ _
      _ ≤ ∑ _i ∈ Finset.range (n+1), S r := by
        apply Finset.sum_le_sum
        intro i hi
        have hCoeff : ‖(l⁻¹)^i‖ ≤ 1 := by
          rw [norm_pow,Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le)]
          exact pow_le_one₀ (inv_nonneg.mpr hl₀.le) (inv_le_one_of_one_le₀ hl)
        rw [map_smul_eq_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hCoeff).trans
          ((hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a).2 r)
      _ = _ := by simp [S']
  refine ⟨H,?_,?_⟩
  · intro i j
    apply hBox
    intro r
    dsimp only [H]
    rw [map_smul_eq_mul,Real.norm_of_nonneg hc₀]
    exact (mul_le_mul_of_nonneg_left (hEnv (tt i j) r) hc₀).trans
      (mul_le_of_le_one_left (mul_nonneg (by positivity) (hS r)) hc₁)
  have hSeries (a : Component) (x : Space3) : f a x =
      ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (x-y) * e a (l • (x-y)) := by
    rw [hf,pilotGrazingSeries]
    simp only [e,pilotGrazingWave,sum_apply,smul_apply,Complex.real_smul,Complex.ofReal_pow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a).1 (l • (x-y)),mul_left_comm]
  have hScaleR : (N : ℝ)^4 * c = l * Real.sqrt l := by
    dsimp only [c]
    rw [div_eq_mul_inv,mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hN₀.ne'),mul_one]
  have hScale : (N : ℂ)^4 * (c : ℂ) = ((l * Real.sqrt l : ℝ) : ℂ) := by
    exact_mod_cast hScaleR
  have hK : 0 < l^2 := pow_pos hl₀ _
  have hTensor (i j : Axis) :
      spectrumTensor N 4 (Real.sqrt_pos.mpr hK) y p H i j = f (tt i j) := by
    ext1 x
    rw [spectrumTensor_apply,Real.sqrt_sq hl₀.le,hSeries]
    simp only [pilotGrazingModulate,H,smul_apply,Complex.real_smul]
    calc
      _ = ((N : ℂ)^4 * (c : ℂ)) * grazingCarrierPhase (l^2 • p) (x-y) * e (tt i j) (l • (x-y)) := by
        ring
      _ = _ := by rw [hScale]
  intro k a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change faceFlatComplexFourier (f (tt i j)) k = pilotGrazingSpectrum N 4 (l^2) y p H k (tt i j)
    rw [← hTensor i j,← grazingComplexFourier_eq_faceFlat]
    exact spectrumTensor_fourier N 4 hK y p H i j k
  · change faceFlatComplexFourier (f sc) k = 0
    have hZero : f sc = 0 := by
      ext1 x
      rw [hf,pilotGrazingSeries,zero_apply]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      simp [pilotGrazingWave,pilotGrazingEval]
    rw [hZero,← grazingComplexFourier_eq_faceFlat,map_zero,zero_apply]

end QG.Scalar.Fields

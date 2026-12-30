import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Normalization of the direction of the opening displacement. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Geometry
open Fields (line_valid)
open QG.Scalar.Geometry (energyData_smul)
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)
open QG.Scalar.Laboratory (newton_energy_label)
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- A label close to a normalized opening ray admits a normalized amplitude
direction with controlled error and order-seventeen weight. -/
theorem opening_normalized_direction (c : Constants) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ {b : ℝ}, 0 < b → ∀ {u : Label}, freeEnergy u = 1 →
      ∀ {g : Amp}, Amplitude g → (∀ j, Amplitude (weightAmp (labelWeight j) g)) →
      normAmp (toEnergy c g - energyData c (b • u)) ≤ δ*b →
      let t := normAmp (toEnergy c g)
      b/2 ≤ t ∧ t ≤ 2*b ∧ ∃ f : Amp, t • f = g ∧ Amplitude f ∧
        (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧ Amplitude (toEnergy c f) ∧
        normAmp (toEnergy c f)^2 = 1 ∧ normAmp (toEnergy c f - energyData c u) ≤ η ∧
        normAmp (weightAmp (labelWeight 17) f) ≤ 2/b * normAmp (weightAmp (labelWeight 17) g) := by
  let δ := min (1/2 : ℝ) (η/4)
  refine ⟨δ, lt_min (by norm_num) (div_pos hη (by norm_num)), ?_⟩
  intro b hb u hu g hg hgW hClose t
  let e := toEnergy c g
  let p := energyData c u
  have he : Amplitude e := by
    have hx := (newton_energy_label c 0 hg (hgW 1)).1
    change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • toEnergy c g k) at hx
    simpa only [pow_zero, one_smul, e] using hx
  have hp : Amplitude p := energyData_amplitude c u
  have hpN : normAmp p = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ normAmp p from Real.sqrt_nonneg _) zero_le_one).mp
    change normAmp (energyData c u)^2 = 1^2
    rw [← freeEnergy_eq_normAmp_sq c, hu, one_pow]
  have hbN : normAmp (b • p) = b := by
    rw [normAmp_real_smul _ hp, abs_of_pos hb, hpN, mul_one]
  have hpB := line_valid hp b
  have hNear : normAmp (e - b • p) ≤ δ*b := by
    simpa only [e, p, energyData_smul] using hClose
  have hAbs : |t-b| ≤ δ*b := calc
    _ = |normAmp e - normAmp (b • p)| := by rw [hbN]
    _ ≤ normAmp (e - b • p) := by
      rw [← ampLp_norm he, ← ampLp_norm hpB,
        ← ampLp_norm (amplitude_sub he hpB), ampLp_sub he hpB]
      exact abs_norm_sub_norm_le _ _
    _ ≤ _ := hNear
  have hHalf : δ*b ≤ b/2 := by
    calc
      _ ≤ (1/2 : ℝ)*b := mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
      _ = _ := by ring
  have hLo : b/2 ≤ t := by linarith only [(abs_le.mp (hAbs.trans hHalf)).1]
  have hHi : t ≤ 2*b := by linarith only [(abs_le.mp (hAbs.trans hHalf)).2, hb]
  have ht : 0 < t := (half_pos hb).trans_le hLo
  have hInv : t⁻¹ ≤ 2/b := (inv_anti₀ (half_pos hb) hLo).trans_eq (inv_div b 2)
  let f := t⁻¹ • g
  have hScale : t • f = g := by
    dsimp only [f]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hf : Amplitude f := line_valid hg _
  have hfW (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) := by
    rw [show f = t⁻¹ • g from rfl, weightAmp_real_smul]
    exact line_valid (hgW j) _
  have hEnergy : toEnergy c f = t⁻¹ • e := by
    funext k
    simp only [f, e, toEnergy, weightedAmp, Pi.smul_apply]
    exact smul_comm _ _ _
  have hfE : Amplitude (toEnergy c f) := by
    rw [hEnergy]
    exact line_valid he _
  have hfN : normAmp (toEnergy c f)^2 = 1 := by
    rw [hEnergy, normAmp_real_smul _ he, abs_of_pos (inv_pos.mpr ht),
      show normAmp e = t from rfl, inv_mul_cancel₀ ht.ne', one_pow]
  have hDiff : normAmp (e - t • p) ≤ 2*(δ*b) := by
    have hSplit : e - t • p = (e - b • p) + (b - t) • p := by
      rw [sub_smul]
      abel
    rw [hSplit]
    refine (normAmp_add_le (amplitude_sub he hpB) (line_valid hp (b-t))).trans ?_
    rw [normAmp_real_smul _ hp, hpN, mul_one, abs_sub_comm b t, two_mul]
    exact add_le_add hNear hAbs
  have hError : toEnergy c f - p = t⁻¹ • (e - t • p) := by
    rw [hEnergy, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  refine ⟨hLo, hHi, f, hScale, hf, hfW, hfE, hfN, ?_, ?_⟩
  · change normAmp (toEnergy c f - p) ≤ _
    rw [hError, normAmp_real_smul _ (amplitude_sub he (line_valid hp t)),
      abs_of_pos (inv_pos.mpr ht)]
    calc
      _ ≤ (2/b) * (2*(δ*b)) :=
        mul_le_mul hInv hDiff (Real.sqrt_nonneg _) (by positivity)
      _ = 4*δ := by field_simp; ring
      _ ≤ η := by
        have hδ : δ ≤ η/4 := min_le_right _ _
        linarith only [hδ]
  · rw [show f = t⁻¹ • g from rfl, weightAmp_real_smul, normAmp_real_smul _ (hgW 17),
      abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_right hInv (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Einstein

import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin

/-! Energy cost for the original annular inverse and taper on both varied inputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule units)
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private annular_amplitude_of_energy taperedDilatedEnergy_energy_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4

private theorem signedLocal_annular_output_xNorm_le {s : Schedule} {j : ℕ}
    (S : Stage s j) {hi L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    (m : ℕ) {f : Amp} (hf : Amplitude f) (hOff : ∀ k, hi < ‖k‖ → f k = 0) :
    X m (taperedDilatedEnergy S L f) ∧
      xNorm m (taperedDilatedEnergy S L f) ≤
        2 * 4 ^ m * (Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi)) * normAmp f := by
  let K : Set Space3 := {k | ‖k‖ ≤ hi}
  let W₀ (k : Space3) := bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)
  let W := K.indicator W₀
  let D := Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi)
  have hW₀ : Measurable W₀ := by unfold W₀ bracket; fun_prop
  have hW : Measurable W := hW₀.indicator (measurableSet_le measurable_norm measurable_const)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hBound (k : Space3) : |W k| ≤ D * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · have hkb : ‖k‖ ≤ hi := hk
      have hW₀nonneg : 0 ≤ W₀ k := mul_nonneg
        (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
      rw [show W k = W₀ k from indicator_of_mem hk _, abs_of_nonneg hW₀nonneg]
      apply mul_le_mul
      · exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hkb 2) _)) m
      · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkb units.quantum.le)
      · exact Real.sqrt_nonneg _
      · positivity
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hD
  have hZero : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  have hf₀ : X 0 f := by simpa only [X, hZero] using hf
  have he : xWeight m (toEnergy units f) = weightedAmp f W := by
    funext k
    by_cases hk : k ∈ K
    · simp only [xWeight, toEnergy, weightedAmp, W, W₀, indicator_of_mem hk, smul_smul]
    · have hk' : hi < ‖k‖ := lt_of_not_ge hk
      simp only [xWeight, toEnergy, weightedAmp, W, indicator_of_notMem hk, hOff k hk', smul_zero]
  obtain ⟨hX, hN⟩ : X m (toEnergy units f) ∧
      xNorm m (toEnergy units f) ≤ D * normAmp f := by
    simpa only [X, xNorm, he, hZero] using weighted_amplitude_of_X hf₀ hW hBound
  obtain ⟨hT, hTN⟩ := taperedDilatedEnergy_energy_le S hL hX
  exact ⟨hT, hTN.trans ((mul_le_mul_of_nonneg_left hN (by positivity)).trans_eq (by ring))⟩

/-- The inverse shear and taper have the same price on two varied
amplitudes as on an entrance comparison. No cancellation of either shear
at the base point is needed. Only the actual inverse annulus has a lower edge. -/
theorem signedLocal_prepared_difference_le {s : Schedule} {j m : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hL : L ∈ Icc (1 / 4 : ℝ) 4) {v w : Amp}
    (hv : Amplitude v) (hw : Amplitude w)
    (hvE : X m (toEnergy units v)) (hwE : X m (toEnergy units w)) :
    let e := xNorm m (toEnergy units (v - w))
    let y (f : Amp) := dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) f)
    X m (y v - y w) ∧
      xNorm m (y v - y w) ≤
        (2 * 4 ^ m + regularEnergyPreparedFixedAnnulusRate D m *
          (xNorm m (toEnergy units v) + xNorm m (toEnergy units w))) * e := by
  intro e y
  let B := regularEnergyAnnularBand lo hi
  let M := (Real.sqrt (units.hbar * lo))⁻¹
  let H := 2 * 4 ^ m * (Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi))
  let C := (12 / units.hbar) * ‖D.form‖
  let T := taperedDilatedEnergy S L
  have hM : 0 ≤ M := by positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity [units.quantum]
  have hE : toEnergy units (v - w) = toEnergy units v - toEnergy units w := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
  have hVW : X m (toEnergy units (v - w)) := hE.symm ▸ x_sub hvE hwE
  obtain ⟨hvB, hvBN⟩ := annular_amplitude_of_energy (hi := hi) hlo hvE
  obtain ⟨hwB, hwBN⟩ := annular_amplitude_of_energy (hi := hi) hlo hwE
  have hMaskSub : B.indicator v - B.indicator w = B.indicator (v - w) := by
    funext k
    by_cases hk : k ∈ B <;> simp [hk, Pi.sub_apply]
  have hGap : normAmp (B.indicator v - B.indicator w) ≤ M * e := by
    rw [hMaskSub]
    exact (annular_amplitude_of_energy (hi := hi) hlo hVW).2
  have hSum : normAmp (B.indicator v) + normAmp (B.indicator w) ≤
      M * (xNorm m (toEnergy units v) + xNorm m (toEnergy units w)) := by
    rw [mul_add]
    exact add_le_add hvBN hwBN
  let f (z : Amp) := regularEnergyAnnularShift D z
  have hF : normAmp (f v - f w) ≤
      C * (M * (xNorm m (toEnergy units v) + xNorm m (toEnergy units w))) * (M * e) := by
    have hLip := regularEnergyPrepared_annularShift_lipschitz D hvB hwB
    rw [← regularEnergyAnnularShift_restrict D hv, ← regularEnergyAnnularShift_restrict D hw] at hLip
    exact hLip.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSum hC) hGap
      (by unfold normAmp; positivity)
      (mul_nonneg hC (mul_nonneg hM (add_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)))))
  have hFsupport : ∀ k, hi < ‖k‖ → (f v - f w) k = 0 := by
    intro k hk
    have hNot : ‖k‖ ∉ Icc lo hi := fun hh => hk.not_ge hh.2
    simp [f, regularEnergyAnnularShift_support D v k hNot, regularEnergyAnnularShift_support D w k hNot]
  obtain ⟨hTX, hTN⟩ := taperedDilatedEnergy_energy_le S hL hVW
  obtain ⟨hFX, hFN⟩ := signedLocal_annular_output_xNorm_le S hL m
    (amplitude_sub (regularEnergyAnnularShift_valid D v) (regularEnergyAnnularShift_valid D w)) hFsupport
  have hEq : y v - y w = T (v - w) - T (f v - f w) := by
    change T (v - f v) - T (w - f w) = _
    simp only [map_sub]
    abel
  rw [hEq]
  refine ⟨x_sub hTX hFX, ?_⟩
  rw [sub_eq_add_neg, ← neg_one_smul ℝ]
  refine (xNorm_add_le hTX (x_smul (-1 : ℝ) hFX)).trans ?_
  rw [xNorm_smul (-1 : ℝ) hFX, abs_neg, abs_one, one_mul]
  exact (add_le_add hTN (hFN.trans (mul_le_mul_of_nonneg_left hF hH))).trans_eq
    (by dsimp only [regularEnergyPreparedFixedAnnulusRate, H, C, M, e]; ring)

end QG.Scalar.Fields

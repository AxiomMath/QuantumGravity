import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarAmplitude
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarInfrared
import QG.Boson.LabelShift

/-! Rapid physical moments of the difference between the original and
compact Cauchy amplitudes. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels QG.Geometry
open scoped BigOperators Classical SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingCauchyInverse (sliceOfPotentials cutSlice cut_amplitude_error)
open PressureFillingDifferentialTT (reconstruct)
open PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators)

private theorem sliceOfPotentials_neg (q : Test) (Q : TensorTest) :
    sliceOfPotentials (-q) (fun i j => -Q i j) = -sliceOfPotentials q Q := by
  have hTest (i j : Axis) (v : Test) : transverseTest i j (-v) = -transverseTest i j v := by
    simp only [transverseTest, map_neg, smul_neg]
    abel
  have hBlock (a b : Axis) (v : Test) : transverseBlock a b (-v) = -transverseBlock a b v := by
    apply Subtype.ext
    funext i j
    simp only [transverseBlock_apply, hTest, Submodule.coe_neg, Pi.neg_apply, ← smul_neg]
    congr 1
    abel
  simp only [sliceOfPotentials, reconstruct, hBlock, Finset.sum_neg_distrib, Prod.neg_mk]

private theorem norm_cutAmplitudeError (ℏ : ℝ) (χ q p : Test) (Q P : TensorTest) (k : Space3) (i : Component) :
    ‖(amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) -
      amplitude ℏ (cutSlice χ q Q, cutSlice χ p P)) k i‖ =
      ‖amplitude ℏ
        (sliceOfPotentials (collarCutError χ q) (fun i j => collarCutError χ (Q i j)),
         sliceOfPotentials (collarCutError χ p) (fun i j => collarCutError χ (P i j))) k i‖ := by
  rw [cut_amplitude_error]
  have hLabel :
      (sliceOfPotentials (q - SchwartzMap.smulLeftCLM ℝ (⇑χ) q)
        (fun i j => Q i j - SchwartzMap.smulLeftCLM ℝ (⇑χ) (Q i j)),
       sliceOfPotentials (p - SchwartzMap.smulLeftCLM ℝ (⇑χ) p)
        (fun i j => P i j - SchwartzMap.smulLeftCLM ℝ (⇑χ) (P i j))) =
        -(sliceOfPotentials (collarCutError χ q) (fun i j => collarCutError χ (Q i j)),
          sliceOfPotentials (collarCutError χ p) (fun i j => collarCutError χ (P i j))) := by
    simp only [Prod.neg_mk, ← sliceOfPotentials_neg, collarCutError, neg_sub]
  rw [hLabel, amplitude_neg_label]
  exact norm_neg _

private theorem gatedCollarCauchyCutScalarMomentumMoment_tail {αGate βGate d b ρ R : ℝ}
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ)
    (hr : 0 < b + ρ) (hR : b + ρ < R) (m N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ {α β δ η : ℝ} (_W : FillingOperators b α β δ η αGate βGate d K) (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum αGate βGate d K a h) q p Q P →
          let χ := scaledCollarCutoff ha (collarBump hr hR)
          collarScalarMomentumMoment m (collarCutError χ p) ≤
            (K / a) ^ m * (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖))) ^ 2 := by
  cases m with
  | zero =>
    obtain ⟨C, hC, hTail⟩ := gatedCollarCauchyCutMomentumInfrared_tail hαGate hβGate hd hρ hr hR N
    refine ⟨C, hC, ?_⟩
    intro K a hK ha α β δ η W h hSupp ℏ z q p Q P hRead
    simpa only [pow_zero, one_mul, collarScalarMomentumMoment, collarScalarMomentumMomentDensity] using
      (hTail K a hK ha W h hSupp ℏ z q p Q P hRead).2
  | succ m =>
    obtain ⟨C, hC, hTail⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR m N
    refine ⟨C, hC, ?_⟩
    intro K a hK ha α β δ η W h hSupp ℏ z q p Q P hRead
    have hExponent : 2 * (1 / 2 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa only [Nat.succ_eq_add_one, collarScalarMomentumMoment_succ, hExponent, Real.rpow_natCast] using
      (hTail K a hK ha h hSupp ℏ z q p Q P hRead).momentumScalar.integral_le

/-- Uniform physical Fourier moments of the actual difference of the gated
Cauchy amplitude and the compact cutoff amplitude. The same real potentials
and cutoff serve at all orders. After the Cauchy normalization cancels,
the only physical scale factor is the m-th power of `K / a`. -/
theorem gatedCollarCauchyCompactAmplitudeMoment_tail {αGate βGate d b ρ R : ℝ}
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ)
    (hr : 0 < b + ρ) (hR : b + ρ < R) (m N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ {α β δ η : ℝ} (_W : FillingOperators b α β δ η αGate βGate d K) (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ), 0 < ℏ → ∀ (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum αGate βGate d K a h) q p Q P →
          let χ := scaledCollarCutoff ha (collarBump hr hR)
          let error := amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) -
            amplitude ℏ (cutSlice χ q Q, cutSlice χ p P)
          (∀ i : Component, Integrable (fun k => ‖k‖ ^ m * ‖error k i‖ ^ 2) volume) ∧
            (∑ i : Component, ∫ k, ‖k‖ ^ m * ‖error k i‖ ^ 2) ≤
              (K / a) ^ m * (C * (K ^ N)⁻¹ * (‖z‖ * ‖h‖)) ^ 2 := by
  obtain ⟨Cq, hCq, hPos⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR (m + 1) N
  obtain ⟨Cp, hCp, hMom⟩ := gatedCollarCauchyCutScalarMomentumMoment_tail hαGate hβGate hd hρ hr hR m N
  obtain ⟨CQ, hCQ, hPosTT⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR (m + 9) N
  obtain ⟨CP, hCP, hMomTT⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR (m + 7) N
  let D := Cq + Cp + CQ + CP
  refine ⟨Real.sqrt 40 * D, mul_nonneg (Real.sqrt_nonneg _) (by dsimp [D]; positivity), ?_⟩
  intro K a hK ha α β δ η W h hSupp ℏ hℏ z q p Q P hRead χ error
  let t := K / a
  let s := Real.sqrt (2 * ℏ)
  let size := ‖z‖ * ‖h‖
  let rate := (K ^ N)⁻¹
  let M := t ^ m * (D * rate * (s * size)) ^ (2 : ℕ)
  have ht : 0 < t := div_pos (zero_lt_one.trans_le hK) ha
  have hRate : 0 ≤ rate := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hK) _)
  have hSize : 0 ≤ s * size := by dsimp [s, size]; positivity
  have hCommon {B : ℝ} (hB : 0 ≤ B) (hBD : B ≤ D) : t ^ m * (B * rate * (s * size)) ^ (2 : ℕ) ≤ M :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hB hRate) hSize)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBD hRate) hSize) 2)
      (pow_nonneg ht.le _)
  have hq : collarFourierMoment (m + 1) (collarCutError χ q) ≤ M := by
    refine le_trans ?_ (hCommon hCq (by dsimp [D]; linarith))
    have hExp : 2 * (-1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
    simpa only [hExp, Real.rpow_natCast] using (hPos K a hK ha h hSupp ℏ z q p Q P hRead).positionScalar.integral_le
  have hp : collarScalarMomentumMoment m (collarCutError χ p) ≤ M :=
    (hMom K a hK ha W h hSupp ℏ z q p Q P hRead).trans (hCommon hCp (by dsimp [D]; linarith))
  have hQ (i j : Axis) : collarFourierMoment (m + 9) (collarCutError χ (Q i j)) ≤ M := by
    refine le_trans ?_ (hCommon hCQ (by dsimp [D]; linarith))
    have hExp : 2 * (-9 / 2 : ℝ) + ((m + 9 : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
    simpa only [hExp, Real.rpow_natCast] using
      ((hPosTT K a hK ha h hSupp ℏ z q p Q P hRead).positionTensor i j).integral_le
  have hP (i j : Axis) : collarFourierMoment (m + 7) (collarCutError χ (P i j)) ≤ M := by
    refine le_trans ?_ (hCommon hCP (by dsimp [D]; linarith))
    have hExp : 2 * (-7 / 2 : ℝ) + ((m + 7 : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
    simpa only [hExp, Real.rpow_natCast] using
      ((hMomTT K a hK ha h hSupp ℏ z q p Q P hRead).momentumTensor i j).integral_le
  have hSum : collarFourierMoment (m + 1) (collarCutError χ q) + collarScalarMomentumMoment m (collarCutError χ p) +
      (∑ i : Axis, ∑ j : Axis,
        (collarFourierMoment (m + 9) (collarCutError χ (Q i j)) +
          collarFourierMoment (m + 7) (collarCutError χ (P i j)))) ≤ 20 * M := by
    calc
      _ ≤ M + M + ∑ _i : Axis, ∑ _j : Axis, (M + M) :=
        add_le_add (add_le_add hq hp) (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => add_le_add (hQ i j) (hP i j))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hNorm (k : Space3) (i : Component) : ‖error k i‖ =
      ‖amplitude ℏ (sliceOfPotentials (collarCutError χ q) (fun i j => collarCutError χ (Q i j)),
        sliceOfPotentials (collarCutError χ p) (fun i j => collarCutError χ (P i j))) k i‖ :=
    norm_cutAmplitudeError ℏ χ q p Q P k i
  simp only [hNorm]
  have hAmplitude := collarCauchyAmplitude_fourierMoment_le hℏ m (collarCutError χ q) (collarCutError χ p)
    (fun i j => collarCutError χ (Q i j)) (fun i j => collarCutError χ (P i j))
  refine ⟨hAmplitude.1, hAmplitude.2.trans ((mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_)⟩
  have hs : s ^ (2 : ℕ) = 2 * ℏ := Real.sq_sqrt (by positivity)
  have hSq : (D * rate * (s * size)) ^ (2 : ℕ) = s ^ (2 : ℕ) * (D * rate * size) ^ (2 : ℕ) := by ring
  have hC : (Real.sqrt 40 * D * rate * size) ^ (2 : ℕ) = 40 * (D * rate * size) ^ (2 : ℕ) := by
    rw [show Real.sqrt 40 * D * rate * size = Real.sqrt 40 * (D * rate * size) by ring,
      mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (40 : ℝ))]
  change (2 / (2 * ℏ)) * (20 * (t ^ m * (D * rate * (s * size)) ^ 2)) =
    t ^ m * (Real.sqrt 40 * D * rate * size) ^ 2
  rw [hSq, hs, hC]
  field_simp [hℏ.ne']
  ring

end QG.Scalar.Binding

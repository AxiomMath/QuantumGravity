import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCompactMoments
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInverseAmplitude
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarInverseSquare

/-! Rapid inverse-energy decay of the actual compact Cauchy amplitude error. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped BigOperators Classical SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingCauchyInverse (sliceOfPotentials cutSlice)
open PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators)
open private norm_cutAmplitudeError from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCompactMoments

/-- The four exact Fourier profiles in a gated Cauchy read determine the
original physical amplitude at positive field parameter. -/
theorem gatedCollarCauchy_amplitude_eq {b α β δ η αGate βGate d K a ℏ : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate)
    (hd : 0 < d) (hℏ : 0 < ℏ) (W : FillingOperators b α β δ η αGate βGate d K)
    (h : ComponentSpace Component)
    (hSupp : ∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0)
    {z : ℂ} {q p : Test} {Q P : TensorTest}
    (hRead : CollarCauchyRead ℏ (z • gatedCollarMomentum αGate βGate d K a h) q p Q P) :
    amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) =
      z • gatedCollarMomentum αGate βGate d K a h := by
  obtain ⟨q', p', Q', P', hAmp, hRead'⟩ :=
    exists_gatedCollarCauchy hK ha hαGate hβGate hd hℏ W h hSupp z
  have unique {u v : Test} (hSame : ∀ k : Space3, transformSchwartz u k = transformSchwartz v k) :
      u = v := by
    apply transformSchwartz_injective
    ext k
    exact hSame k
  have hq : q = q' := unique fun k => (hRead.positionScalar k).trans (hRead'.positionScalar k).symm
  have hp : p = p' := unique fun k => (hRead.momentumScalar k).trans (hRead'.momentumScalar k).symm
  have hQ : Q = Q' :=
    funext fun i => funext fun j =>
      unique fun k => (hRead.positionTensor i j k).trans (hRead'.positionTensor i j k).symm
  have hP : P = P' :=
    funext fun i => funext fun j =>
      unique fun k => (hRead.momentumTensor i j k).trans (hRead'.momentumTensor i j k).symm
  simpa only [hq, hp, hQ, hP] using hAmp

/-- The physical amplitude of the same compact Cauchy cutoff has integrable
inverse-energy error in each component. Its summed squared error has the
physical factor `a / K` and arbitrary power decay in `K`, with the constant
uniform over the positive field parameter and the realized collar data. -/
theorem gatedCollarCauchyCompactAmplitudeInverseEnergy_tail {αGate βGate d b ρ R : ℝ}
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ)
    (hr : 0 < b + ρ) (hR : b + ρ < R) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ {α β δ η : ℝ} (W : FillingOperators b α β δ η αGate βGate d K) (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ), 0 < ℏ → ∀ (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum αGate βGate d K a h) q p Q P →
          let χ := scaledCollarCutoff ha (collarBump hr hR)
          let error := amplitude ℏ (cutSlice χ q Q, cutSlice χ p P) -
            z • gatedCollarMomentum αGate βGate d K a h
          (∀ i : Component, Integrable (fun k => ‖k‖⁻¹ * ‖error k i‖ ^ 2)) ∧
            (∑ i : Component, ∫ k, ‖k‖⁻¹ * ‖error k i‖ ^ 2) ≤
              (a / K) * (C * (K ^ N)⁻¹ * (‖z‖ * ‖h‖)) ^ 2 := by
  obtain ⟨Cq, hCq, hPos⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR 0 N
  obtain ⟨Cp, hCp, hMom⟩ := gatedCollarCauchyCutMomentumInverseSquare_tail hαGate hβGate hd hρ hr hR N
  obtain ⟨CQ, hCQ, hPosTT⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR 8 N
  obtain ⟨CP, hCP, hMomTT⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR 6 N
  let D := Cq + Cp + CQ + CP
  refine ⟨Real.sqrt 40 * D, mul_nonneg (Real.sqrt_nonneg _) (by dsimp [D]; positivity), ?_⟩
  intro K a hK ha α β δ η W h hSupp ℏ hℏ z q p Q P hRead χ error
  let t := a / K
  let s := Real.sqrt (2 * ℏ)
  let size := ‖z‖ * ‖h‖
  let rate := (K ^ N)⁻¹
  let M := t * (D * rate * (s * size)) ^ (2 : ℕ)
  have hKp := zero_lt_one.trans_le hK
  have ht : 0 < t := div_pos ha hKp
  have hRate : 0 ≤ rate := inv_nonneg.mpr (pow_nonneg hKp.le _)
  have hSize : 0 ≤ s * size := by dsimp [s, size]; positivity
  have hCommon {B : ℝ} (hB : 0 ≤ B) (hBD : B ≤ D) :
      t * (B * rate * (s * size)) ^ (2 : ℕ) ≤ M :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hB hRate) hSize)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBD hRate) hSize) 2) ht.le
  have hInv : (K / a) ^ (-1 : ℝ) = t := by rw [Real.rpow_neg_one, inv_div]
  have hq : collarFourierMoment 0 (collarCutError χ q) ≤ M := by
    refine le_trans ?_ (hCommon hCq (by dsimp [D]; linarith))
    have hExp : 2 * (-1 / 2 : ℝ) + ((0 : ℕ) : ℝ) = -1 := by norm_num
    simpa only [hExp, hInv] using
      (hPos K a hK ha h hSupp ℏ z q p Q P hRead).positionScalar.integral_le
  have hp : (∫ k, ‖k‖⁻¹ ^ 2 * ‖transformSchwartz (collarCutError χ p) k‖ ^ 2) ≤ M :=
    (hMom K a hK ha W h hSupp ℏ z q p Q P hRead).2.trans (hCommon hCp (by dsimp [D]; linarith))
  have hQ (i j : Axis) : collarFourierMoment 8 (collarCutError χ (Q i j)) ≤ M := by
    refine le_trans ?_ (hCommon hCQ (by dsimp [D]; linarith))
    have hExp : 2 * (-9 / 2 : ℝ) + ((8 : ℕ) : ℝ) = -1 := by norm_num
    simpa only [hExp, hInv] using
      ((hPosTT K a hK ha h hSupp ℏ z q p Q P hRead).positionTensor i j).integral_le
  have hP (i j : Axis) : collarFourierMoment 6 (collarCutError χ (P i j)) ≤ M := by
    refine le_trans ?_ (hCommon hCP (by dsimp [D]; linarith))
    have hExp : 2 * (-7 / 2 : ℝ) + ((6 : ℕ) : ℝ) = -1 := by norm_num
    simpa only [hExp, hInv] using
      ((hMomTT K a hK ha h hSupp ℏ z q p Q P hRead).momentumTensor i j).integral_le
  have hSum : collarFourierMoment 0 (collarCutError χ q) +
      (∫ k, ‖k‖⁻¹ ^ 2 * ‖transformSchwartz (collarCutError χ p) k‖ ^ 2) +
      (∑ i : Axis, ∑ j : Axis,
        (collarFourierMoment 8 (collarCutError χ (Q i j)) +
          collarFourierMoment 6 (collarCutError χ (P i j)))) ≤ 20 * M := by
    calc
      _ ≤ M + M + ∑ _i : Axis, ∑ _j : Axis, (M + M) :=
        add_le_add (add_le_add hq hp) (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => add_le_add (hQ i j) (hP i j))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hExact := gatedCollarCauchy_amplitude_eq hKp ha hαGate hβGate hd hℏ W h hSupp hRead
  have hNorm (k : Space3) (i : Component) : ‖error k i‖ =
      ‖amplitude ℏ (sliceOfPotentials (collarCutError χ q) (fun i j => collarCutError χ (Q i j)),
        sliceOfPotentials (collarCutError χ p) (fun i j => collarCutError χ (P i j))) k i‖ := by
    calc
      _ = ‖(amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) -
          amplitude ℏ (cutSlice χ q Q, cutSlice χ p P)) k i‖ := by
        dsimp only [error]
        rw [← hExact]
        exact norm_sub_rev _ _
      _ = _ := norm_cutAmplitudeError ℏ χ q p Q P k i
  simp only [hNorm]
  have hAmplitude := collarCauchyAmplitude_inverseEnergy_le hℏ (collarCutError χ q) (collarCutError χ p)
    (fun i j => collarCutError χ (Q i j)) (fun i j => collarCutError χ (P i j))
  refine ⟨hAmplitude.1, hAmplitude.2.trans ((mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_)⟩
  have hs : s ^ (2 : ℕ) = 2 * ℏ := Real.sq_sqrt (by positivity)
  have hSq : (D * rate * (s * size)) ^ (2 : ℕ) = s ^ (2 : ℕ) * (D * rate * size) ^ (2 : ℕ) := by ring
  have hC : (Real.sqrt 40 * D * rate * size) ^ (2 : ℕ) = 40 * (D * rate * size) ^ (2 : ℕ) := by
    rw [show Real.sqrt 40 * D * rate * size = Real.sqrt 40 * (D * rate * size) by ring,
      mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (40 : ℝ))]
  change (2 / (2 * ℏ)) * (20 * (t * (D * rate * (s * size)) ^ 2)) =
    t * (Real.sqrt 40 * D * rate * size) ^ 2
  rw [hSq, hs, hC]
  field_simp [hℏ.ne']
  ring

end QG.Scalar.Binding

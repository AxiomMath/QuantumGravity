import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredGram
import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

/-! Fourier transformation of the two literal modulations of a
rescaled compact tensor envelope, in radian momentum coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
open private fourierFactor scaleFrequency complexify from QG.Boson.Labels.Fourier
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private abbrev ComplexTest := 𝓢(Space3, ℂ)

def grazingCarrierPhase (ξ x : Space3) : ℂ := Complex.exp (Complex.I * ⟪ξ,x⟫_ℝ)

private theorem phase_norm (ξ x : Space3) : ‖grazingCarrierPhase ξ x‖ = 1 := by
  unfold grazingCarrierPhase
  exact Complex.norm_exp_I_mul_ofReal _

private theorem phase_circle (k ξ x : Space3) :
    grazingCarrierPhase (-k) x * grazingCarrierPhase ξ x = grazingCarrierPhase (ξ - k) x := by
  rw [grazingCarrierPhase, grazingCarrierPhase, ← Complex.exp_add, grazingCarrierPhase]
  congr 1
  rw [inner_neg_left, inner_sub_left]
  push_cast
  ring

/-- The two signs in the real compact profile are kept before taking the
negative half power. The phase of the translated cube has modulus one. -/
theorem grazingProfile_fourier_modulations (f : Test) (ePlus eMinus : ComplexTest)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d)
    (profile : ∀ x : Space3, (f (z + d • x) : ℂ) =
      ((d * Real.sqrt d)⁻¹ : ℝ) *
        (grazingCarrierPhase ξ (d • x) * ePlus x + grazingCarrierPhase (-ξ) (d • x) * eMinus x)) (k : Space3) :
    transformSchwartz f k =
      (d * Real.sqrt d : ℝ) * grazingCarrierPhase (-k) z *
        (faceFlatComplexFourier ePlus (d • (k - ξ)) + faceFlatComplexFourier eMinus (d • (k + ξ))) := by
  have hF : faceFlatComplexFourier (complexify f) = transformSchwartz f := rfl
  rw [← hF]
  rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply, faceFlatComplexFourier_apply]
  let G (y : Space3) : ℂ := grazingCarrierPhase (-k) y * (f y : ℂ)
  let P (x : Space3) : ℂ := grazingCarrierPhase (-(d • (k - ξ))) x * ePlus x
  let Q (x : Space3) : ℂ := grazingCarrierPhase (-(d • (k + ξ))) x * eMinus x
  have hPN (x : Space3) : ‖P x‖ = ‖ePlus x‖ := by dsimp [P]; rw [norm_mul, phase_norm, one_mul]
  have hQN (x : Space3) : ‖Q x‖ = ‖eMinus x‖ := by dsimp [Q]; rw [norm_mul, phase_norm, one_mul]
  have hP : Integrable P := by
    refine (ePlus.integrable.norm).mono' ?_ (.of_forall fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      dsimp [P, grazingCarrierPhase]
      fun_prop
    · rw [hPN]
  have hQ : Integrable Q := by
    refine (eMinus.integrable.norm).mono' ?_ (.of_forall fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      dsimp [Q, grazingCarrierPhase]
      fun_prop
    · rw [hQN]
  have hArg (ν x : Space3) : grazingCarrierPhase (ν - k) (d • x) = grazingCarrierPhase (-(d • (k - ν))) x := by
    unfold grazingCarrierPhase
    congr 2
    rw [inner_smul_right, inner_neg_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
    ring_nf
  have hShift (x : Space3) :
      G (z + d • x) = (grazingCarrierPhase (-k) z * (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ)) * (P x + Q x) := by
    have hAdd : grazingCarrierPhase (-k) (z + d • x) = grazingCarrierPhase (-k) z * grazingCarrierPhase (-k) (d • x) := by
      unfold grazingCarrierPhase
      rw [← Complex.exp_add, inner_add_right]
      push_cast
      ring_nf
    unfold G
    rw [hAdd, profile]
    have hξ := (phase_circle k ξ (d • x)).trans (hArg ξ x)
    have hξ' := (phase_circle k (-ξ) (d • x)).trans (hArg (-ξ) x)
    rw [sub_neg_eq_add] at hξ'
    dsimp only [P, Q]
    calc
      _ = (grazingCarrierPhase (-k) z * (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
          ((grazingCarrierPhase (-k) (d • x) * grazingCarrierPhase ξ (d • x)) * ePlus x +
            (grazingCarrierPhase (-k) (d • x) * grazingCarrierPhase (-ξ) (d • x)) * eMinus x) := by ring
      _ = _ := by rw [hξ, hξ']
  have hJac : (∫ y, G y) = (d ^ 3 : ℝ) • ∫ x, G (z + d • x) := by
    have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
      (fun y : Space3 => G (y + z)) d (hR := hd.le)
    rw [finrank_euclideanSpace_fin, integral_add_right_eq_self] at hScale
    simp_rw [add_comm _ z] at hScale
    rw [hScale, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hd.ne'), one_smul]
  have hNeg (a x : Space3) : Complex.exp (-Complex.I * ⟪a,x⟫_ℝ) = grazingCarrierPhase (-a) x := by
    rw [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]
  simp_rw [hNeg]
  change (fourierFactor : ℂ) * (∫ y, G y) =
    (d * Real.sqrt d : ℝ) * grazingCarrierPhase (-k) z *
      ((fourierFactor : ℂ) * (∫ x, P x) + (fourierFactor : ℂ) * ∫ x, Q x)
  rw [hJac]
  simp_rw [hShift]
  rw [integral_const_mul, integral_add hP hQ, Complex.real_smul]
  have hSq : (d * Real.sqrt d) ^ 2 = d ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hd.le]
    ring
  have hD : (d * Real.sqrt d) ≠ 0 := (mul_pos hd (Real.sqrt_pos.mpr hd)).ne'
  have hNorm : (d ^ 3 : ℝ) * (d * Real.sqrt d)⁻¹ = d * Real.sqrt d := by
    rw [← hSq, pow_two, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  calc
    _ = (((d ^ 3 : ℝ) : ℂ) * (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
        ((fourierFactor : ℂ) * grazingCarrierPhase (-k) z * ((∫ x, P x) + ∫ x, Q x)) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, hNorm]; ring

private def complexFourierCLM : ComplexTest →L[ℝ] ComplexTest :=
  fourierFactor •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ scaleFrequency) ∘L
      FourierTransform.fourierCLM ℝ ComplexTest)

private def fourierDecaySeminorm (m : ℕ) : Seminorm ℝ ComplexTest :=
  (Finset.Iic (m, 0)).sup (schwartzSeminormFamily ℝ Space3 ℂ)

private theorem fourierDecaySeminorm_continuous (m : ℕ) :
    Continuous (fourierDecaySeminorm m) := by
  unfold fourierDecaySeminorm
  induction Finset.Iic (m, 0) using Finset.induction_on with
  | empty => exact continuous_const
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    change Continuous (fun f : ComplexTest =>
      (schwartzSeminormFamily ℝ Space3 ℂ i ⊔ s.sup (schwartzSeminormFamily ℝ Space3 ℂ)) f)
    simp_rw [Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i).sup ih

/-- On each bounded rescaled Schwartz family, every fixed number of
Fourier decay powers has one common constant, including the explicit
`d⁻¹` from the crude third-order tensor envelope. -/
theorem grazingEnvelope_fourier_decay (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) (m : ℕ) :
    ∃ A ≥ 0, ∀ {d : ℝ}, 0 < d → ∀ f : ComplexTest,
      (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i f ≤ S i / d) → ∀ k,
      (1 + ‖k‖) ^ m * ‖faceFlatComplexFourier f k‖ ≤ A / d := by
  let p := (fourierDecaySeminorm m).comp complexFourierCLM.toLinearMap
  have hp : Continuous p := (fourierDecaySeminorm_continuous m).comp complexFourierCLM.continuous
  obtain ⟨I, D, _, hD⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space3 ℂ) p hp
  let B := ∑ i ∈ I, S i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hS i)
  refine ⟨2 ^ m * (D : ℝ) * B, by positivity, ?_⟩
  intro d hd f hf k
  have hSup : (I.sup (schwartzSeminormFamily ℝ Space3 ℂ)) f ≤ B / d := by
    apply Seminorm.finset_sup_apply_le (div_nonneg hB hd.le)
    intro i hi
    exact (hf i).trans (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hS i) hi) hd.le)
  have hFourier : fourierDecaySeminorm m (faceFlatComplexFourier f) ≤ (D : ℝ) * (B / d) :=
    (hD f).trans (mul_le_mul_of_nonneg_left hSup D.coe_nonneg)
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (m, 0)) (k := m) (n := 0) le_rfl le_rfl (faceFlatComplexFourier f) k
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hFourier (by positivity)).trans_eq (by ring))

/-- Deep infrared leakage of one uncorrected real tensor profile. Its
negative-frequency copy is included with a separate Schwartz envelope. -/
theorem grazingProfile_lowPointwise (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ A ≥ 0, ∀ {d K : ℝ}, 0 < d → 0 < K → ∀ (f : Test) (ePlus eMinus : ComplexTest) (z ξ : Space3),
      2 * η * K ≤ ‖ξ‖ →
      (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i ePlus ≤ S i / d) →
      (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i eMinus ≤ S i / d) →
      (∀ x : Space3, (f (z + d • x) : ℂ) =
        ((d * Real.sqrt d)⁻¹ : ℝ) *
          (grazingCarrierPhase ξ (d • x) * ePlus x + grazingCarrierPhase (-ξ) (d • x) * eMinus x)) →
      ∀ k : Space3, ‖k‖ < η * K →
        ‖transformSchwartz f k‖ ≤ A * Real.sqrt d / ((K * d)^3 * (K * d)^m) := by
  obtain ⟨B, hB, hDecay⟩ := grazingEnvelope_fourier_decay S hS (3 + m)
  refine ⟨2 * B / η ^ (3+m), by positivity, ?_⟩
  intro d K hd hK f ePlus eMinus z ξ hξ hp hm profile k hk
  let P := (K * d) ^ (3+m)
  have hP : 0 < P := pow_pos (mul_pos hK hd) _
  have hEst (x : Space3) (h : η * K ≤ ‖x‖) (e : ComplexTest)
      (he : ∀ i, schwartzSeminormFamily ℝ Space3 ℂ i e ≤ S i / d) :
      ‖faceFlatComplexFourier e (d • x)‖ ≤ B / (d * (η ^ (3+m) * P)) := by
    have hdX : η * (K * d) ≤ 1 + ‖d • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hd.le]
      linarith [mul_le_mul_of_nonneg_left h hd.le]
    have hRate := pow_le_pow_left₀ (mul_nonneg hη.le (mul_nonneg hK.le hd.le)) hdX (3 + m)
    rw [mul_pow] at hRate
    have hDecay' := hDecay hd e he (d • x)
    apply (le_div_iff₀ (by positivity : 0 < d * (η ^ (3+m) * P))).2
    have hPd : (η ^ (3 + m) * P) * ‖faceFlatComplexFourier e (d • x)‖ ≤ B / d :=
      (mul_le_mul_of_nonneg_right hRate (norm_nonneg _)).trans hDecay'
    have h := (le_div_iff₀ hd).mp hPd
    nlinarith only [h]
  have hdist (a : Space3) (ha : ‖a‖ = ‖ξ‖) : η * K ≤ ‖k - a‖ := by
    have h := norm_add_le (k - a) (-k)
    have hh : k - a + -k = -a := by abel
    rw [hh, norm_neg, norm_neg, ha] at h
    linarith
  have hplus := hEst (k - ξ) (hdist ξ rfl) ePlus hp
  have hminus : ‖faceFlatComplexFourier eMinus (d • (k + ξ))‖ ≤ B / (d * (η ^ (3+m) * P)) := by
    rw [← sub_neg_eq_add]
    exact hEst (k - -ξ) (hdist (-ξ) (norm_neg _)) eMinus hm
  rw [grazingProfile_fourier_modulations f ePlus eMinus z ξ hd profile, norm_mul, norm_mul, phase_norm,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ d * Real.sqrt d * (‖faceFlatComplexFourier ePlus (d • (k - ξ))‖ +
        ‖faceFlatComplexFourier eMinus (d • (k + ξ))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ d * Real.sqrt d * (B / (d * (η ^ (3+m) * P)) + B / (d * (η ^ (3+m) * P))) :=
      mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by positivity)
    _ = _ := by
      dsimp only [P]
      rw [pow_add]
      field_simp
      ring

/-- Uniform infrared control for Gram-normalized real tensor banks with
both modulations, with constants fixed before the frames and scales. -/
theorem grazingTensorInfrared_of_modulatedBank
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) {η C g : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hg : 0 < g) (m : ℕ) :
    ∃ R ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) (T : Fin E.n → TT) {L K d : ℝ},
      0 < L → 0 < K → 0 < d → d ≤ 1 → 1 ≤ K * d →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (E.n : ℝ) ≤ C ^ 2 * (K * d ^ 2) ^ 3 →
      (∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a)) →
      ∀ (correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ)),
      (∀ a, grazingTensorSlice E a = ∑ j, (correct a j) • ((T j, 0) : Slice)) →
      ∀ (z : Space3) (ξ : Fin E.n → Space3)
        (ePlus eMinus : Fin E.n → Axis → Axis → ComplexTest),
      (∀ j, 2 * η * K ≤ ‖ξ j‖) →
      (∀ j a b i, schwartzSeminormFamily ℝ Space3 ℂ i (ePlus j a b) ≤ S i / d) →
      (∀ j a b i, schwartzSeminormFamily ℝ Space3 ℂ i (eMinus j a b) ≤ S i / d) →
      (∀ j a b (y : Space3), ((T j).val a b (z + d • y) : ℂ) =
        ((d * Real.sqrt d)⁻¹ : ℝ) *
          (grazingCarrierPhase (ξ j) (d • y) * ePlus j a b y +
            grazingCarrierPhase (-ξ j) (d • y) * eMinus j a b y)) →
      GrazingTensorInfrared E K R := by
  obtain ⟨A, hA, hTail⟩ := grazingProfile_lowPointwise S hS hη m
  refine ⟨Real.sqrt (η⁻¹ + ((Fintype.card Component : ℝ) * grazingInfraredBallMass) *
    η ^ 2 * (A * C / g) ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro c x w E T L K d hL hK hd hd₁ hKd axes count lower correct installation
    z ξ ePlus eMinus carrier plus minus profile
  refine grazingTensorInfrared_uniform_of_rawGram (m := m) E T hL hK hd hd₁ hKd hη hA hC hg
    axes count ?_ lower correct installation
  intro j k hk i
  cases i with
  | inl ab =>
    obtain ⟨a, b⟩ := ab
    change ‖transform ((T j).val a b) k‖ ≤ _
    rw [← transformSchwartz_apply]
    exact hTail hd hK ((T j).val a b) (ePlus j a b) (eMinus j a b) z (ξ j)
      (carrier j) (plus j a b) (minus j a b) (profile j a b) k hk
  | inr u =>
    change ‖transform (0 : Test) k‖ ≤ _
    rw [← transformSchwartz_apply, map_zero, zero_apply, norm_zero]
    positivity

end QG.Scalar.Laboratory.NativePilotAdmission

import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointTensorGram
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis

/-! Exact ordinary and energy Fourier representations of the installed
frame, retaining its carrier and its two real slots. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet DifferenceProof
open private energyData_ae momentum_amplitude from QG.Scalar.Geometry.Flow.LabelHessianEnergy
open private momentumSlice_valid positionSlice_valid from QG.Boson.Labels
open private normAmp_add_bound normAmp_complex_smul normAmp_nonnegative norm_le_bracket
  weighted_norm_sq_le from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x}

private def amplitudeLinear (c : Constants) : Label →ₗ[ℝ] Amp where
  toFun := amplitude c.hbar
  map_add' := amplitude_add_label c.hbar
  map_smul' := amplitude_smul_label c.hbar

private def weightedAmpLinear (d : Space3 → ℝ) : Amp →ₗ[ℂ] Amp where
  toFun a := weightedAmp a d
  map_add' a b := by
    funext k i
    simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, Pi.add_apply, mul_add]
  map_smul' z a := by
    funext k i
    simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
    ring

private def grazingSynthesisLabel (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) : Label :=
  (Real.sqrt (c.hbar / K) • grazingTensorSlice E (fun j => v j false),
   Real.sqrt (c.hbar * K) • grazingTensorSlice E (fun j => v j true))

private theorem grazingLabel_eq_sum (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    grazingSynthesisLabel E K v =
      ∑ j, (v j false • (Real.sqrt (c.hbar / K) • (((E.tensor j, 0), 0) : Label)) +
        v j true • (Real.sqrt (c.hbar * K) • ((0, E.tensor j, 0) : Label))) := by
  apply Prod.ext
  · change _ = (LinearMap.fst ℝ Slice Slice) (∑ _j, _)
    simp only [map_sum, map_add, map_smul, LinearMap.fst_apply, smul_zero, add_zero,
      grazingSynthesisLabel, grazingTensorSlice, Finset.smul_sum, smul_comm (Real.sqrt (c.hbar / K))]
  · change _ = (LinearMap.snd ℝ Slice Slice) (∑ _j, _)
    simp only [map_sum, map_add, map_smul, LinearMap.snd_apply, smul_zero, zero_add,
      grazingSynthesisLabel, grazingTensorSlice, Finset.smul_sum, smul_comm (Real.sqrt (c.hbar * K))]

private theorem grazingSynthesis_amplitude (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    PilotSettings.synthesis (E.q K) (E.p K) v = amplitude c.hbar (grazingSynthesisLabel E K v) := by
  change _ = amplitudeLinear c (grazingSynthesisLabel E K v)
  rw [grazingLabel_eq_sum, map_sum]
  simp only [map_add, map_smul]
  rfl

private theorem grazingSynthesis_energy (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    grazingEnergySynthesis E K v = energyData c (grazingSynthesisLabel E K v) := by
  let D := (weightedAmpLinear (fun k => Real.sqrt (c.hbar * ‖k‖))).restrictScalars ℝ
  change _ = (D ∘ₗ amplitudeLinear c) (grazingSynthesisLabel E K v)
  rw [grazingLabel_eq_sum, map_sum]
  simp only [map_add, map_smul, grazingEnergySynthesis, PilotSettings.synthesis,
    grazingAxisEnergy, Bool.false_eq_true, ite_false, ite_true]
  rfl

private theorem coefficientWeighted (d : Space3 → ℝ) (s : Slice) (a : ℝ) :
    weightedSlice d (a • s) = (a : ℂ) • weightedAmp (fourierSlice s) d := by
  funext k i
  simp only [weightedSlice, fourierSlice_smul, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

theorem grazingSynthesis_fourier (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    let f := grazingTensorFourier E (fun j => v j false)
    let g := grazingTensorFourier E (fun j => v j true)
    PilotSettings.synthesis (E.q K) (E.p K) v =
      fieldScale c.hbar • (((Real.sqrt (c.hbar / K) : ℂ) • weightedAmp f positionWeight) +
        (Complex.I * (Real.sqrt (c.hbar * K) : ℂ)) • weightedAmp g momentumWeight) := by
  rw [grazingSynthesis_amplitude, amplitude_eq_weighted c.quantum]
  simp only [grazingSynthesisLabel, coefficientWeighted, smul_smul]
  rfl

theorem grazingEnergySynthesis_fourier (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    let f := grazingTensorFourier E (fun j => v j false)
    let g := grazingTensorFourier E (fun j => v j true)
    grazingEnergySynthesis E K v =ᵐ[volume]
      (Real.sqrt 2 : ℂ)⁻¹ • (((Real.sqrt (c.hbar / K) : ℂ) • weightedAmp f (fun k => ‖k‖)) +
        (Complex.I * (Real.sqrt (c.hbar * K) : ℂ)) • g) := by
  rw [grazingSynthesis_energy]
  simpa only [grazingSynthesisLabel, coefficientWeighted, fourierSlice_smul, grazingTensorFourier, ← Complex.coe_smul, smul_smul]
    using energyData_ae c (grazingSynthesisLabel E K v)

/-- Every finite combination of these smooth tensor labels belongs to each energy space.
Uniform synthesis bounds require a separate estimate. -/
theorem grazingTensorFourier_smooth (E : BumpFrame w) (a : Fin E.n → ℝ) :
    SmoothEnergy (grazingTensorFourier E a) := by
  let f := grazingTensorFourier E a
  let s := grazingTensorSlice E a
  let D := (Real.sqrt 2 : ℂ)⁻¹ * Complex.I
  have hD : D ≠ 0 := mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) Complex.I_ne_zero
  have h0 : weightedSlice (fun k => ‖k‖) (0 : Slice) = 0 := by
    funext k j
    simp [weightedSlice, fourierSlice_zero]
  have he : energyData c (0, s) =ᵐ[volume] D • f := by
    change energyData c (0, s) =ᵐ[volume] ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • fourierSlice s
    simpa only [h0, zero_add, smul_smul] using energyData_ae c ((0, s) : Label)
  intro m
  let B := weightedAmpLinear (fun k => bracket k ^ m)
  have hw : xWeight m (energyData c (0, s)) =ᵐ[volume] D • xWeight m f := by
    have hh : B (D • f) = D • B f := map_smul B D f
    change B (energyData c (0, s)) =ᵐ[volume] D • B f
    rw [← hh]
    filter_upwards [he] with k hk
    exact congrArg (fun a : Fibre => bracket k ^ m • a) hk
  have hA := amplitude_congr hw (CarrierLabels.smoothLabels c (0, s) m)
  have hBack := amplitude_smul D⁻¹ hA
  rwa [smul_smul, inv_mul_cancel₀ hD, one_smul] at hBack

/-- The missing high-frequency input for the literal installed tensors,
in the order-two inhomogeneous Fourier norm. -/
def GrazingTensorHigh (E : BumpFrame w) (K M : ℝ) : Prop :=
  ∀ a, xNorm 2 (grazingTensorFourier E a) ≤ (M ^ 2 * K ^ 2) * grazingSlotNorm a

/-- The missing infrared input, as one bound on the joint negative
half-power synthesis. In three dimensions its multiplier includes zero
using Lean's inverse with total domain. -/
def GrazingTensorInfrared (E : BumpFrame w) (K R : ℝ) : Prop :=
  ∀ a, Real.sqrt K * normAmp (weightedAmp (grazingTensorFourier E a) momentumWeight) ≤
    R * grazingSlotNorm a

private theorem grazingFourier_orderOne (E : BumpFrame w) {L K M : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hM : 0 ≤ M)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (high : GrazingTensorHigh E K M) (a : Fin E.n → ℝ) :
    X 1 (grazingTensorFourier E a) ∧
      xNorm 1 (grazingTensorFourier E a) ≤ (M * K) * grazingSlotNorm a := by
  let f := grazingTensorFourier E a
  have h₂ := grazingTensorFourier_smooth E a 2
  have h₁ := (lower_X (show 1 ≤ 2 by decide) h₂).1
  have hGram := grazingTensorFourier_norm E hL hK axes a
  have hA : Amplitude f := momentum_amplitude (grazingTensorSlice E a)
  have hi : xNorm 1 f ^ 2 ≤ normAmp f * xNorm 2 f := by
    simpa only [xNorm, xWeight, pow_one] using
      weighted_norm_sq_le hA (show Amplitude (weightedAmp f bracket) by
        simpa only [X, xWeight, pow_one] using h₁) h₂ (fun _ => rfl)
  refine ⟨h₁, le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (mul_nonneg hM hK.le) (Real.sqrt_nonneg _)) ?_⟩
  calc
    _ ≤ normAmp f * xNorm 2 f := hi
    _ ≤ grazingSlotNorm a * ((M ^ 2 * K ^ 2) * grazingSlotNorm a) :=
      mul_le_mul (hGram.le) (high a) (xNorm_nonneg _ _) (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem grazingRadial_orderZero {f : Amp} (hf : X 1 f) :
    Amplitude (weightedAmp f (fun k => ‖k‖)) ∧ normAmp (weightedAmp f (fun k => ‖k‖)) ≤ xNorm 1 f := by
  simpa only [one_mul] using weighted_amplitude_of_X hf (w := fun k => ‖k‖) (by fun_prop)
    (B := 1) (fun k => by simpa using norm_le_bracket k)

private theorem grazingRadial_orderOne {f : Amp} (hf : X 2 f) :
    X 1 (weightedAmp f (fun k => ‖k‖)) ∧ xNorm 1 (weightedAmp f (fun k => ‖k‖)) ≤ xNorm 2 f := by
  have he : xWeight 1 (weightedAmp f (fun k => ‖k‖)) =
      weightedAmp f (fun k => bracket k * ‖k‖) := by
    funext k
    simp only [xWeight, weightedAmp, pow_one, smul_smul]
  have h := weighted_amplitude_of_X hf (w := fun k => bracket k * ‖k‖) (by unfold bracket; fun_prop)
    (B := 1) (fun k => by
      rw [abs_of_nonneg (by unfold bracket; positivity), one_mul, pow_two]
      exact mul_le_mul_of_nonneg_left (norm_le_bracket k) (by unfold bracket; positivity))
  simpa only [X, xNorm, he, one_mul] using h

private theorem grazingXWeight_add_smul (m : ℕ) (α β γ : ℂ) (f g : Amp) :
    xWeight m (γ • (α • f + β • g)) = γ • (α • xWeight m f + β • xWeight m g) := by
  let D := weightedAmpLinear (fun k => bracket k ^ m)
  change D _ = _
  rw [map_smul, map_add, map_smul, map_smul]
  rfl

private theorem normTwoSlots {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (α β γ : ℂ) :
    normAmp (γ • (α • f + β • g)) ≤ ‖γ‖ * (‖α‖ * normAmp f + ‖β‖ * normAmp g) := by
  rw [normAmp_complex_smul (amplitude_add (amplitude_smul α hf) (amplitude_smul β hg)) γ]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← normAmp_complex_smul hf α, ← normAmp_complex_smul hg β]
  exact normAmp_add_bound (amplitude_smul α hf) (amplitude_smul β hg)

/-- Physical synthesis and the two energy estimates follow from the exact
unweighted Gram law and the two weighted joint tensor inputs. -/
theorem grazingSynthesis_of_tensorBounds (E : BumpFrame w) {L K M R : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (high : GrazingTensorHigh E K M) (infrared : GrazingTensorInfrared E K R)
    (v : Fin E.n → Bool → ℝ) :
    let V := ‖grazingQuadratureVector v‖
    let D := 2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar
    let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
    normAmp (PilotSettings.synthesis (E.q K) (E.p K) v) ≤ D * (Real.sqrt M + R) * V ∧
      normAmp (grazingEnergySynthesis E K v) ≤ (J * (M + 1)) * Real.sqrt K * V ∧
      xNorm 1 (grazingEnergySynthesis E K v) ≤ (J * (M ^ 2 + M)) * (K * Real.sqrt K) * V := by
  let q (j : Fin E.n) := v j false
  let p (j : Fin E.n) := v j true
  let f := grazingTensorFourier E q
  let g := grazingTensorFourier E p
  let V := ‖grazingQuadratureVector v‖
  let s := Real.sqrt K
  let h := Real.sqrt c.hbar
  let α := Real.sqrt (c.hbar / K)
  let β := Real.sqrt (c.hbar * K)
  have hs : 0 < s := Real.sqrt_pos.mpr hK
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hαs : α * s = h := by
    dsimp only [α, s, h]
    rw [Real.sqrt_div c.quantum.le, div_mul_cancel₀ _ hs.ne']
  have hβs : β = h * s := Real.sqrt_mul c.quantum.le _
  have hsK : s ^ 2 = K := Real.sq_sqrt hK.le
  have hq := grazingFourier_orderOne E hL hK hM axes high q
  have hp := grazingFourier_orderOne E hL hK hM axes high p
  have hQ : grazingSlotNorm q ≤ 2 * V := grazingSlotNorm_le_quadrature v false
  have hP : grazingSlotNorm p ≤ 2 * V := grazingSlotNorm_le_quadrature v true
  have hGramQ : normAmp f = grazingSlotNorm q := grazingTensorFourier_norm E hL hK axes q
  have hGramP : normAmp g = grazingSlotNorm p := grazingTensorFourier_norm E hL hK axes p
  have hRad := grazingRadial_orderZero hq.1
  have hRad' := grazingRadial_orderOne (grazingTensorFourier_smooth E q 2)
  have hPos : Amplitude (weightedAmp f positionWeight) :=
    positionSlice_valid (grazingTensorSlice E q)
  have hIR : Amplitude (weightedAmp g momentumWeight) :=
    momentumSlice_valid (grazingTensorSlice E p)
  have hPosBound : normAmp (weightedAmp f positionWeight) ≤ Real.sqrt M * s * grazingSlotNorm q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.le) (Real.sqrt_nonneg _))
    calc
      _ ≤ normAmp f * normAmp (weightedAmp f (fun k => ‖k‖)) :=
        weighted_norm_sq_le (momentum_amplitude _) hPos hRad.1
          (fun k => Real.sq_sqrt (norm_nonneg k))
      _ ≤ grazingSlotNorm q * ((M * K) * grazingSlotNorm q) :=
        mul_le_mul hGramQ.le (hRad.2.trans hq.2) (normAmp_nonnegative _) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, hsK, Real.sq_sqrt hM]; unfold grazingSlotNorm; ring
  have hαreal : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_of_nonneg hα]
  have hβcomplex : ‖Complex.I * (β : ℂ)‖ = β := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
  have physQ : α * normAmp (weightedAmp f positionWeight) ≤ h * Real.sqrt M * (2 * V) := by
    calc
      _ ≤ α * (Real.sqrt M * s * grazingSlotNorm q) := mul_le_mul_of_nonneg_left hPosBound hα
      _ = h * Real.sqrt M * grazingSlotNorm q := by rw [← hαs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (mul_nonneg hh (Real.sqrt_nonneg _))
  have physP : β * normAmp (weightedAmp g momentumWeight) ≤ h * R * (2 * V) := by
    calc
      _ = h * (s * normAmp (weightedAmp g momentumWeight)) := by rw [hβs, mul_assoc]
      _ ≤ h * (R * grazingSlotNorm p) := mul_le_mul_of_nonneg_left (infrared p) hh
      _ = h * R * grazingSlotNorm p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (mul_nonneg hh hR)
  have scaleQ : α * K = h * s := by rw [← hsK, ← hαs]; ring
  have scaleQ' : α * K ^ 2 = h * (K * s) := by rw [pow_two, ← mul_assoc, scaleQ]; ring
  have eQ₀ : α * normAmp (weightedAmp f (fun k => ‖k‖)) ≤ h * M * s * (2 * V) := by
    calc
      _ ≤ α * ((M * K) * grazingSlotNorm q) := mul_le_mul_of_nonneg_left (hRad.2.trans hq.2) hα
      _ = h * M * s * grazingSlotNorm q := by linear_combination (M * grazingSlotNorm q) * scaleQ
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (mul_nonneg (mul_nonneg hh hM) hs.le)
  have eP₀ : β * normAmp g ≤ h * s * (2 * V) := by
    rw [hβs, hGramP]
    exact mul_le_mul_of_nonneg_left hP (mul_nonneg hh hs.le)
  have eQ₁ : α * xNorm 1 (weightedAmp f (fun k => ‖k‖)) ≤ h * M ^ 2 * (K * s) * (2 * V) := by
    calc
      _ ≤ α * ((M ^ 2 * K ^ 2) * grazingSlotNorm q) :=
        mul_le_mul_of_nonneg_left (hRad'.2.trans (high q)) hα
      _ = h * M ^ 2 * (K * s) * grazingSlotNorm q := by linear_combination (M ^ 2 * grazingSlotNorm q) * scaleQ'
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  have eP₁ : β * xNorm 1 g ≤ h * M * (K * s) * (2 * V) := by
    calc
      _ ≤ β * ((M * K) * grazingSlotNorm p) := mul_le_mul_of_nonneg_left hp.2 hβ
      _ = h * M * (K * s) * grazingSlotNorm p := by rw [hβs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  let S := (Real.sqrt 2 : ℂ)⁻¹
  have hEnergy := grazingEnergySynthesis_fourier E K v
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [grazingSynthesis_fourier]
    change normAmp (fieldScale c.hbar • ((α : ℂ) • weightedAmp f positionWeight +
      (Complex.I * (β : ℂ)) • weightedAmp g momentumWeight)) ≤ _
    have hTwo := normTwoSlots hPos hIR (α : ℂ) (Complex.I * (β : ℂ)) (fieldScale c.hbar)
    rw [hαreal, hβcomplex] at hTwo
    exact hTwo.trans ((mul_le_mul_of_nonneg_left (add_le_add physQ physP) (norm_nonneg _)).trans_eq (by
      dsimp only [h, V]; ring))
  · rw [normCongr hEnergy]
    have hTwo := normTwoSlots hRad.1 (momentum_amplitude (grazingTensorSlice E p))
      (α : ℂ) (Complex.I * (β : ℂ)) S
    rw [hαreal, hβcomplex] at hTwo
    exact hTwo.trans ((mul_le_mul_of_nonneg_left (add_le_add eQ₀ eP₀) (norm_nonneg _)).trans_eq (by
      dsimp only [h, V, S, s]; ring))
  · unfold xNorm
    have he : xWeight 1 (grazingEnergySynthesis E K v) =ᵐ[volume]
        xWeight 1 (S • ((α : ℂ) • weightedAmp f (fun k => ‖k‖) + (Complex.I * (β : ℂ)) • g)) := by
      filter_upwards [hEnergy] with k hk
      exact congrArg (fun a : Fibre => bracket k ^ (1 : ℕ) • a) hk
    rw [normCongr he, grazingXWeight_add_smul]
    have hTwo := normTwoSlots hRad'.1 hp.1 (α : ℂ) (Complex.I * (β : ℂ)) S
    rw [hαreal, hβcomplex] at hTwo
    exact hTwo.trans ((mul_le_mul_of_nonneg_left (add_le_add eQ₁ eP₁) (norm_nonneg _)).trans_eq (by
      dsimp only [h, V, S, s]; ring))

end QG.Scalar.Laboratory.NativePilotAdmission

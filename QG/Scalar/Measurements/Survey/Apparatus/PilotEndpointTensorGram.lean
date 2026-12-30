import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian
import QG.Scalar.Geometry.Flow.LabelHessianEnergy

/-! The mixed pairing of the installed oscillator axes identifies the
unweighted Fourier Gram matrix of their underlying TT tensors. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
open private fourierSlice_pair momentum_amplitude from QG.Scalar.Geometry.Flow.LabelHessianEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x}

def grazingTensorSlice (E : BumpFrame w) (a : Fin E.n → ℝ) : Slice :=
  ∑ j, a j • ((E.tensor j, 0) : Slice)

def grazingTensorFourier (E : BumpFrame w) (a : Fin E.n → ℝ) : Amp :=
  fourierSlice (grazingTensorSlice E a)

def grazingSlotNorm {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  Real.sqrt (∑ j, (a j) ^ 2)

theorem grazingTensorGram (E : BumpFrame w) {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (i j : Fin E.n) :
    flat (E.tensor i, 0) (E.tensor j, 0) = if i = j then 1 else 0 := by
  classical
  let q : Label := ((E.tensor i, 0), 0)
  let p : Label := (0, E.tensor j, 0)
  have h := (E.frame.skew.2 i j).2.2
  rw [(axes i).1, (axes j).2, dilate_pair hL] at h
  have hprod : Real.sqrt (c.hbar / K) * Real.sqrt (c.hbar * K) = c.hbar := by
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le hK.le),
      show c.hbar / K * (c.hbar * K) = c.hbar ^ 2 by field_simp,
      Real.sqrt_sq c.quantum.le]
  have he : (pairAmp (E.q K i) (E.p K j)).im =
      c.hbar * (pairAmp (amplitude c.hbar q) (amplitude c.hbar p)).im := by
    change (pairAmp (Real.sqrt (c.hbar/K) • amplitude c.hbar q)
      (Real.sqrt (c.hbar*K) • amplitude c.hbar p)).im = _
    simp only [← Complex.coe_smul, pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [mul_comm (Real.sqrt (c.hbar * K)), hprod]
  rw [he] at h
  have hs := amplitude_sigma c.quantum q p
  rw [← mul_assoc, ← hs] at h
  by_cases hij : i = j <;> simpa [q, p, sigma, flat, TT, hij] using h

private def fourierSliceLinear : Slice →ₗ[ℝ] Amp where
  toFun := fourierSlice
  map_add' := fourierSlice_add
  map_smul' := fourierSlice_smul

private theorem ampLp_sum_real {ι : Type*} (s : Finset ι) (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i)) (a : ι → ℝ) :
    Amplitude (∑ j ∈ s, a j • f j) ∧
      ampLp (∑ j ∈ s, a j • f j) = ∑ j ∈ s, (a j : ℂ) • ampLp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_amplitude]
  | insert j s hj ih =>
    have hm : (a j • f j) = (a j : ℂ) • f j := by rw [Complex.coe_smul]
    have hjA : Amplitude (a j • f j) := hm.symm ▸ amplitude_smul (a j : ℂ) (hf j)
    simp only [Finset.sum_insert hj]
    exact ⟨amplitude_add hjA ih.1,
      by rw [ampLp_add hjA ih.1, ih.2, hm, ampLp_smul _ (hf j)]⟩

/-- The finite Fourier synthesis of the literal TT tensors is an isometry
in unweighted Lebesgue L² once the installed skew pairing is imposed. -/
theorem grazingTensorFourier_norm (E : BumpFrame w) {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (a : Fin E.n → ℝ) :
    normAmp (grazingTensorFourier E a) = grazingSlotNorm a := by
  classical
  let f (j : Fin E.n) := fourierSlice ((E.tensor j, 0) : Slice)
  have hf (j : Fin E.n) := momentum_amplitude ((E.tensor j, 0) : Slice)
  have he : grazingTensorFourier E a = ∑ j, a j • f j := by
    change fourierSliceLinear (grazingTensorSlice E a) = _
    simp only [grazingTensorSlice, map_sum, map_smul]
    rfl
  let v (j : Fin E.n) := ampLp (f j)
  have hGram (i j : Fin E.n) : ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
    rw [ampLp_inner (hf i) (hf j), fourierSlice_pair, grazingTensorGram E hL hK axes]
    split <;> simp
  obtain ⟨hValid, hAmp⟩ := ampLp_sum_real Finset.univ f hf a
  rw [he, ← ampLp_norm hValid, hAmp]
  have hON : Orthonormal ℂ v := orthonormal_iff_ite.mpr hGram
  let u := ∑ j, (a j : ℂ) • v j
  change ‖u‖ = grazingSlotNorm a
  have hn : ⟪u, u⟫_ℂ = ((∑ j, (a j) ^ 2 : ℝ) : ℂ) := by
    dsimp only [u]
    rw [hON.inner_sum]
    push_cast
    simp only [Complex.conj_ofReal, pow_two]
  have hr := congrArg Complex.re hn
  rw [inner_self_eq_norm_sq_to_K] at hr
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  rw [grazingSlotNorm, ← hr, Real.sqrt_sq (norm_nonneg _)]

theorem grazingSlotNorm_le_quadrature {ι : Type} [Fintype ι] (v : ι → Bool → ℝ) (s : Bool) :
    grazingSlotNorm (fun j => v j s) ≤ 2 * ‖grazingQuadratureVector v‖ := by
  have hSq : (grazingSlotNorm (fun j => v j s)) ^ 2 ≤ 2 * ‖grazingQuadratureVector v‖ ^ 2 := by
    rw [grazingSlotNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      grazingQuadratureVector_norm_sq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Finset.sum_le_sum fun j _ => by cases s <;> nlinarith [sq_nonneg (v j false), sq_nonneg (v j true)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  nlinarith only [hSq, sq_nonneg ‖grazingQuadratureVector v‖]

end QG.Scalar.Laboratory.NativePilotAdmission

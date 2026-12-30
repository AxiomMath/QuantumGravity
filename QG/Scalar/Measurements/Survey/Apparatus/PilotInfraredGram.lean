import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

/-! Real finite Gram correction preserves the deep infrared leakage.
A lattice count and three extra Fourier decay powers absorb summation
over the incident sites and both phases. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

def rawTensorFourier {n : ℕ} (T : Fin n → TT) (a : Fin n → ℝ) : Amp :=
  fourierSlice (∑ j, a j • ((T j, 0) : Slice))

private theorem rawTensorFourier_eq_sum {n : ℕ} (T : Fin n → TT) (a : Fin n → ℝ) :
    rawTensorFourier T a = ∑ j, a j • fourierSlice ((T j, 0) : Slice) := by
  let F : Slice →ₗ[ℝ] Amp := ⟨⟨fourierSlice, fourierSlice_add⟩, fourierSlice_smul⟩
  change F (∑ j, a j • ((T j, 0) : Slice)) = _
  simp only [map_sum, map_smul]
  rfl

private theorem rawTensorFourier_component_sq {n : ℕ} (T : Fin n → TT) (a : Fin n → ℝ)
    (k : Space3) (i : Component) {A : ℝ}
    (h : ∀ j, ‖fourierSlice (T j, 0) k i‖ ≤ A) :
    ‖rawTensorFourier T a k i‖ ^ 2 ≤ (n : ℝ) * A ^ 2 * grazingSlotNorm a ^ 2 := by
  let f (j : Fin n) := fourierSlice (T j, 0) k i
  have he : rawTensorFourier T a k i = ∑ j, (a j : ℂ) * f j := by
    rw [rawTensorFourier_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, f]
  have h₁ : ‖rawTensorFourier T a k i‖ ≤ ∑ j, |a j| * ‖f j‖ := by
    rw [he]
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun j => (a j : ℂ) * f j)
  have h₂ : (∑ j, |a j| * ‖f j‖) ^ 2 ≤ (∑ j, (a j)^2) * (∑ j, ‖f j‖^2) := by
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => |a j|) (fun j => ‖f j‖)
  have h₃ : (∑ j, ‖f j‖ ^ 2) ≤ (n : ℝ) * A ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, A ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (∑ j, |a j| * ‖f j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    _ ≤ (∑ j, (a j)^2) * (∑ j, ‖f j‖^2) := h₂
    _ ≤ (∑ j, (a j)^2) * ((n : ℝ) * A ^ 2) :=
      mul_le_mul_of_nonneg_left h₃ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by
      rw [grazingSlotNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      ring

theorem grazingRawTensorFourier_low {n m : ℕ} (T : Fin n → TT) {K d η A C : ℝ}
    (hK : 0 < K) (hd : 0 < d) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (count : (n : ℝ) ≤ C ^ 2 * (K * d ^ 2) ^ 3)
    (tails : ∀ j k, ‖k‖ < η * K → ∀ i,
      ‖fourierSlice (T j, 0) k i‖ ≤ A * Real.sqrt d / ((K * d) ^ 3 * (K * d) ^ m))
    (a : Fin n → ℝ) (k : Space3) (hk : ‖k‖ < η * K) (i : Component) :
    (K * Real.sqrt K) * ‖rawTensorFourier T a k i‖ ≤
      (A * C * Real.sqrt d / (K * d) ^ m) * grazingSlotNorm a := by
  let P := (K * d) ^ m
  let A₀ := A * Real.sqrt d / ((K * d) ^ 3 * P)
  have hP : 0 < P := pow_pos (mul_pos hK hd) _
  have hRaw := rawTensorFourier_component_sq T a k i (fun j => tails j k hk i)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hA hC) (Real.sqrt_nonneg _)) hP.le) (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow K (Real.sqrt K), Real.sq_sqrt hK.le]
  calc
    _ ≤ (K ^ 2 * K) * ((n : ℝ) * A₀ ^ 2 * grazingSlotNorm a ^ 2) :=
      mul_le_mul_of_nonneg_left hRaw (by positivity)
    _ ≤ (K ^ 2 * K) * ((C ^ 2 * (K * d ^ 2) ^ 3) * A₀ ^ 2 * grazingSlotNorm a ^ 2) := by
      gcongr
    _ = _ := by
      change _ = ((A * C * Real.sqrt d / P) * grazingSlotNorm a) ^ 2
      dsimp only [A₀]
      rw [mul_pow, div_pow, mul_pow A (Real.sqrt d), Real.sq_sqrt hd.le]
      field_simp
      rw [Real.sq_sqrt hd.le]
      ring

variable {c : Constants} {x : Realized c} {w : Field x}

/-- Transfer the quantitative raw low-frequency bound through the
actual finite Gram correction. A uniform lower Gram bound controls
every correcting coefficient vector in the original Euclidean norm. -/
theorem grazingTensorInfrared_of_rawGram (E : BumpFrame w) (T : Fin E.n → TT)
    {L K d η A C g : ℝ} {m : ℕ}
    (hL : 0 < L) (hK : 0 < K) (hd : 0 < d) (hη : 0 < η)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hg : 0 < g)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (count : (E.n : ℝ) ≤ C ^ 2 * (K * d ^ 2) ^ 3)
    (tails : ∀ j k, ‖k‖ < η * K → ∀ i,
      ‖fourierSlice (T j, 0) k i‖ ≤ A * Real.sqrt d / ((K * d) ^ 3 * (K * d) ^ m))
    (lower : ∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a))
    (correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ))
    (installation : ∀ a, grazingTensorSlice E a = ∑ j, (correct a j) • ((T j, 0) : Slice)) :
    GrazingTensorInfrared E K
      (Real.sqrt (η⁻¹ + ((Fintype.card Component : ℝ) * grazingInfraredBallMass) * η ^ 2 *
        (A * C * Real.sqrt d / ((K * d) ^ m * g)) ^ 2)) := by
  apply grazingInfrared_of_lowPointwise E hL hK hη axes
  intro a k hk i
  have he : grazingTensorFourier E a = rawTensorFourier T (correct a) := by
    rw [grazingTensorFourier, installation]
    rfl
  have ha : grazingSlotNorm (correct a) ≤ grazingSlotNorm a / g := by
    apply (le_div_iff₀ hg).2
    simpa only [mul_comm _ g, ← he, grazingTensorFourier_norm E hL hK axes] using lower (correct a)
  rw [he]
  exact (grazingRawTensorFourier_low T hK hd hA hC count tails (correct a) k hk i).trans
    ((mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring))

theorem grazingTensorInfrared_uniform_of_rawGram (E : BumpFrame w) (T : Fin E.n → TT)
    {L K d η A C g : ℝ} {m : ℕ}
    (hL : 0 < L) (hK : 0 < K) (hd : 0 < d) (hd₁ : d ≤ 1) (hKd : 1 ≤ K * d)
    (hη : 0 < η) (hA : 0 ≤ A) (hC : 0 ≤ C) (hg : 0 < g)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (count : (E.n : ℝ) ≤ C ^ 2 * (K * d ^ 2) ^ 3)
    (tails : ∀ j k, ‖k‖ < η * K → ∀ i,
      ‖fourierSlice (T j, 0) k i‖ ≤ A * Real.sqrt d / ((K * d) ^ 3 * (K * d) ^ m))
    (lower : ∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a))
    (correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ))
    (installation : ∀ a, grazingTensorSlice E a = ∑ j, (correct a j) • ((T j, 0) : Slice)) :
    GrazingTensorInfrared E K
      (Real.sqrt (η⁻¹ + ((Fintype.card Component : ℝ) * grazingInfraredBallMass) * η ^ 2 *
        (A * C / g) ^ 2)) := by
  have hB := grazingTensorInfrared_of_rawGram E T hL hK hd hη hA hC hg axes count tails
    lower correct installation
  intro a
  apply (hB a).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  have hP : 1 ≤ (K * d) ^ m := one_le_pow₀ hKd
  have hPow : A * C * Real.sqrt d / ((K * d) ^ m * g) ≤ A * C / g := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hg.le
    refine (div_le_self (by positivity) hP).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg hA hC) (by simpa using Real.sqrt_le_sqrt hd₁)
  gcongr
  exact mul_nonneg (mul_nonneg (by positivity) grazingInfraredBallMass_nonneg) (sq_nonneg η)

end QG.Scalar.Laboratory.NativePilotAdmission

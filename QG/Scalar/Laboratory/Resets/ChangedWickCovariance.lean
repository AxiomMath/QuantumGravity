import QG.Scalar.Laboratory.Resets.CubicPhaseCovariance
import QG.Boson.Gaussian.Polynomial

/-! Quadratic Wick derivatives centered relative to a changed Gaussian law. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private wick_mean_zero from QG.Boson.Gaussian.Polynomial

variable {n : ℕ}

def wickReadMap (R : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ a, R i a * x a

def wickCovariance (R : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ a, R i a * R j a

def wickPullback (R C : Fin n → Fin n → ℝ) (a d : Fin n) : ℝ :=
  ∑ i, ∑ j, C i j * (R i a * R j d)

def wickTrace (R C : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * (wickCovariance R i j - if i = j then 1 else 0)

theorem wickReadMap_measurable (R : Fin n → Fin n → ℝ) : Measurable (wickReadMap R) := by
  unfold wickReadMap
  fun_prop

private theorem four_sum_exchange {α β : Type*} [Fintype α] [Fintype β]
    {M : Type*} [AddCommMonoid M] (f : α → α → β → β → M) :
    (∑ i, ∑ j, ∑ a, ∑ d, f i j a d) = ∑ a, ∑ d, ∑ i, ∑ j, f i j a d := by
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ d, f i j a d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ d, f i j a d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => calc
      _ = ∑ i, ∑ d, ∑ j, f i j a d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm

theorem wickPullback_symmetric (R C : Fin n → Fin n → ℝ) (hC : ∀ i j, C i j = C j i) :
    ∀ a d, wickPullback R C a d = wickPullback R C d a := by
  intro a d
  unfold wickPullback
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hC i j]
  ring

/-- The polynomial still uses the original normal ordering. After changing
the Gaussian coordinates it has one centered slice and one trace term. -/
theorem wickQuad_changed_eq (R C : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    wickQuad C (wickReadMap R x) = wickQuad (wickPullback R C) x + wickTrace R C := by
  let z (a d : Fin n) : ℝ := x a * x d - if a = d then 1 else 0
  change _ = (∑ a, ∑ d, wickPullback R C a d * z a d) + _
  have hrow (i j : Fin n) : (∑ a, ∑ d, (R i a * R j d) * z a d) =
      wickReadMap R x i * wickReadMap R x j - wickCovariance R i j := by
    have hp (a d : Fin n) : (R i a * R j d) * z a d =
        (R i a * x a) * (R j d * x d) -
          (if a = d then R i a * R j d else 0) := by
      by_cases h : a = d <;> simp [z, h] <;> ring
    simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs (a : Fin n) : (∑ d : Fin n, if a = d then R i a * R j d else 0) = R i a * R j a := by
      rw [Fintype.sum_eq_single a]
      · simp
      · intro d hd
        simp [Ne.symm hd]
    simp only [hs, wickCovariance, wickReadMap, Finset.sum_mul]
  have hmain :
      (∑ a, ∑ d, wickPullback R C a d * z a d) =
        ∑ i, ∑ j, C i j * (wickReadMap R x i * wickReadMap R x j - wickCovariance R i j) := by
    simp only [wickPullback, Finset.sum_mul]
    rw [← four_sum_exchange]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = C i j * ∑ a, ∑ d, (R i a * R j d) * z a d := by
        simp only [mul_assoc, Finset.mul_sum]
      _ = _ := congrArg (C i j * ·) (hrow i j)
  rw [hmain]
  unfold wickTrace wickQuad
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem wickQuad_expectation_zero (C : Fin n → Fin n → ℝ) :
    (∫ x, wickQuad C x ∂gaussLaw 0) = 0 := by
  simpa only [wickLinear, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
    wick_mean_zero C (0 : Fin n → ℝ)

/-- The original Wick quadratic has mean equal to the covariance defect
contracted with its coefficient tensor, including for singular linear maps. -/
theorem wickQuad_changed_mean (R C : Fin n → Fin n → ℝ) :
    (∫ x, wickQuad C (wickReadMap R x) ∂gaussLaw 0) = wickTrace R C := by
  simp_rw [wickQuad_changed_eq]
  rw [integral_add ((wickQuad_mem _).integrable (by norm_num)) (integrable_const _),
    wickQuad_expectation_zero]
  simp

/-- The centered covariance and the deterministic trace appear as separate
terms in the mixed second moment under the changed law. -/
theorem wickQuad_changed_pair (R C D : Fin n → Fin n → ℝ) (hC : ∀ i j, C i j = C j i)
    (hD : ∀ i j, D i j = D j i) :
    (∫ x, wickQuad C (wickReadMap R x) * wickQuad D (wickReadMap R x) ∂gaussLaw 0) =
      (2 * ∑ a, ∑ d, wickPullback R C a d * wickPullback R D a d) +
        wickTrace R C * wickTrace R D := by
  let A := wickQuad (wickPullback R C)
  let B := wickQuad (wickPullback R D)
  let c := wickTrace R C
  let d := wickTrace R D
  have hA := wickQuad_mem (wickPullback R C)
  have hB := wickQuad_mem (wickPullback R D)
  have hAB : Integrable (fun x => A x * B x) (gaussLaw 0) := hA.integrable_mul hB
  have hAd : Integrable (fun x => A x * d) (gaussLaw 0) :=
    (hA.integrable (by norm_num)).mul_const _
  have hBc : Integrable (fun x => c * B x) (gaussLaw 0) :=
    (hB.integrable (by norm_num)).const_mul _
  simp_rw [wickQuad_changed_eq]
  change (∫ x, (A x + c) * (B x + d) ∂gaussLaw 0) = _
  simp_rw [add_mul, mul_add]
  have h₀ := integral_add (hAB.add hAd) (hBc.add (integrable_const (c * d)))
  have h₁ := integral_add hAB hAd
  have h₂ := integral_add hBc (integrable_const (c * d))
  simp only [Pi.add_apply] at h₀ h₁ h₂
  rw [h₀, h₁, h₂, integral_mul_const, integral_const_mul]
  change (∫ x, A x * B x ∂gaussLaw 0) +
    (∫ x, A x ∂gaussLaw 0) * d + (c * (∫ x, B x ∂gaussLaw 0) +
      ∫ _ : Fin n → ℝ, c * d ∂gaussLaw 0) = _
  simp only [A, B, wickQuad_expectation_zero, wickQuad_covariance _ _
    (wickPullback_symmetric R C hC) (wickPullback_symmetric R D hD), zero_mul, mul_zero, add_zero]
  simp [c, d]

end QG.Scalar.Laboratory

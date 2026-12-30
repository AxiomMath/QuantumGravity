import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWordSum
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicWordExpansion

/-! Squared prices for the literal quadratic, linear, and constant slices. -/

noncomputable section

open QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private firstKernel secondKernel thirdKernel from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMixedJetPower

variable {n r : ℕ}

private def coefficientSq (B : CoordinateCubic n) (i j k : Fin n) : ℝ≥0∞ :=
  ENNReal.ofReal ((B i j k)^2)

/-- Three copies of the same diagonal weight on the ordered coefficient array. -/
def oneDateCubicTensorSq (B : CoordinateCubic n) (v : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i, v i * ∑ j, v j * ∑ k, v k * coefficientSq B i j k

private theorem scaled_norm_sq (d t x : ℝ) :
    ‖(d * Complex.I * t : ℂ) * (x : ℂ)‖^2 = (d*t)^2 * x^2 := by
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    mul_pow, sq_abs]

private theorem jetFirstSq (B : CoordinateCubic n) (t : ℝ) (i : Fin n) :
    ENNReal.ofReal (((OneDateCubicJet.first i).price B t)^2) =
      ENNReal.ofReal ((3*t)^2) * ∑ j, ∑ k, coefficientSq B i j k := by
  have h : 0 ≤ wickKernelSq (firstKernel B t i) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [OneDateCubicJet.price, Real.sq_sqrt h]
  simp only [wickKernelSq, firstKernel, Fintype.sum_prod_type, ← Complex.ofReal_ofNat,
    scaled_norm_sq, ← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg _), coefficientSq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

private theorem jetSecondSq (B : CoordinateCubic n) (t : ℝ) (i j : Fin n) :
    ENNReal.ofReal (((OneDateCubicJet.second i j).price B t)^2) =
      ENNReal.ofReal ((6*t)^2) * ∑ k, coefficientSq B i j k := by
  have h : 0 ≤ oneDateLinearJetSq (secondKernel B t i j) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [OneDateCubicJet.price, Real.sq_sqrt h]
  simp only [oneDateLinearJetSq, secondKernel, ← Complex.ofReal_ofNat, scaled_norm_sq,
    ← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg _), coefficientSq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

private theorem jetThirdSq (B : CoordinateCubic n) (t : ℝ) (i j k : Fin n) :
    ENNReal.ofReal (((OneDateCubicJet.third i j k).price B t)^2) =
      ENNReal.ofReal ((6*t)^2) * coefficientSq B i j k := by
  simp only [OneDateCubicJet.price, thirdKernel, ← Complex.ofReal_ofNat, scaled_norm_sq,
    ENNReal.ofReal_mul (sq_nonneg _), coefficientSq]

theorem oneDateJet_depends (B : CoordinateCubic n) (t : ℝ) (J : OneDateCubicJet r) :
    OneDateDependsOn J.indices (fun a : Fin r → Fin n => ENNReal.ofReal (((J.relabel a).price B t)^2)) := by
  intro a b h
  cases J with
  | first i =>
    have hi := h i (by simp [OneDateCubicJet.indices])
    simp [OneDateCubicJet.relabel, hi]
  | second i j =>
    have hi := h i (by simp [OneDateCubicJet.indices])
    have hj := h j (by simp [OneDateCubicJet.indices])
    simp [OneDateCubicJet.relabel, hi, hj]
  | third i j k =>
    have hi := h i (by simp [OneDateCubicJet.indices])
    have hj := h j (by simp [OneDateCubicJet.indices])
    have hk := h k (by simp [OneDateCubicJet.indices])
    simp [OneDateCubicJet.relabel, hi, hj, hk]

/-- Each block of one, two, or three slots consumes the same cubic mass,
with the designated slot allowed to carry the full momentum weight. -/
theorem oneDateJet_sum_le (B : CoordinateCubic n) (t : ℝ) (J : OneDateCubicJet r)
    (hJ : J.indices.Nodup) (a : Fin r → Fin n) (W : Fin r → Fin n → ℝ≥0∞)
    (v : Fin n → ℝ≥0∞) (hv : ∀ i, 1 ≤ v i) (hW : ∀ p i, W p i ≤ v i) :
    oneDateWordSum W J.indices a (fun b => ENNReal.ofReal (((J.relabel b).price B t)^2)) ≤
      ENNReal.ofReal ((6*t)^2) * oneDateCubicTensorSq B v := by
  refine (oneDateWordSum_weight_mono J.indices a _ hW).trans ?_
  have hc : ENNReal.ofReal ((3*t)^2) ≤ ENNReal.ofReal ((6*t)^2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg t])
  cases J with
  | first i =>
    simp only [OneDateCubicJet.indices, OneDateCubicJet.relabel, oneDateWordSum,
      Function.update_self, jetFirstSq, oneDateCubicTensorSq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun p _ => ?_)))
    rw [mul_left_comm (v k)]
    refine mul_le_mul' hc (mul_le_mul' le_rfl ?_)
    simpa only [one_mul] using
      mul_le_mul' (hv l) (mul_le_mul' (hv p) (le_refl (coefficientSq B k l p)))
  | second i j =>
    have hij : i ≠ j := by simpa [OneDateCubicJet.indices] using hJ
    simp only [OneDateCubicJet.indices, OneDateCubicJet.relabel, oneDateWordSum,
      Function.update_self, Function.update_of_ne hij, jetSecondSq, oneDateCubicTensorSq,
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun p _ => ?_)))
    rw [mul_left_comm (v l), mul_left_comm (v k)]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    simpa only [one_mul] using mul_le_mul' (hv p) (le_refl (coefficientSq B k l p))
  | third i j k =>
    obtain ⟨hij, hik, hjk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      simpa [OneDateCubicJet.indices, and_assoc] using hJ
    simp only [OneDateCubicJet.indices, OneDateCubicJet.relabel, oneDateWordSum,
      Function.update_self, Function.update_of_ne hij, Function.update_of_ne hik,
      Function.update_of_ne hjk, jetThirdSq, oneDateCubicTensorSq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun p _ => ?_)))
    apply le_of_eq
    ac_rfl

end QG.Scalar.Laboratory

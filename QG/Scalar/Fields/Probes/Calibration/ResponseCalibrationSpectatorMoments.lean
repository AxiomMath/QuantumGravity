import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOccupationMoments
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

/-! Gaussian analysis on an unchanged spectator Hilbert factor. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open QG.ScalarModel QG.Boson QG.Recognition

section Spectators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coherent selection on the chosen modes passes the whole spectator
vector through each coefficient. -/
def responseCalibrationAnalysis (R : Finset (ι → ℕ)) (u : (ι → ℕ) → E) (z : ι → ℂ) : E :=
  ∑ a ∈ R, conj (responseCalibrationCoherentCoeff a z) • u a

/-- The radial moment on a finite occupation superposition, with arbitrary
spectator vectors and no orthogonality hypotheses on the spectators. -/
theorem responseCalibration_spectator_radial_moment
    (R : Finset (ι → ℕ)) (u : (ι → ℕ) → E) (l : ℕ) :
    let W (z : ι → ℂ) := responseCalibrationRadiusSq z ^ l *
      ‖responseCalibrationAnalysis R u z‖ ^ 2
    Integrable W ∧
      (∫ z, W z) = Real.pi ^ Fintype.card ι *
        ∑ a ∈ R, (((∑ i, a i) + Fintype.card ι).ascFactorial l : ℝ) * ‖u a‖ ^ 2 := by
  intro W
  let M (a b : ι → ℕ) (z : ι → ℂ) : ℂ := (responseCalibrationRadiusSq z ^ l : ℝ) *
    conj (responseCalibrationCoherentCoeff b z) * responseCalibrationCoherentCoeff a z
  have hEq : (fun z => (W z : ℂ)) =
      fun z => ∑ a ∈ R, ∑ b ∈ R, M a b z * ⟪u a, u b⟫_ℂ := by
    funext z
    dsimp only [W]
    rw [Complex.ofReal_mul, Complex.ofReal_pow ‖responseCalibrationAnalysis R u z‖ 2,
      ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
    simp only [responseCalibrationAnalysis]
    rw [sum_inner]
    simp_rw [inner_sum, Finset.mul_sum, M]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, mul_comm, mul_left_comm]
  have hM (a b : ι → ℕ) : Integrable (M a b) :=
    (responseCalibration_coherent_radial_moment b a l).1
  have hInt : Integrable (fun z => (W z : ℂ)) := by
    rw [hEq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hM a b).mul_const _
  refine ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hInt.re, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, hEq, integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ fun b _ => (hM a b).mul_const _)]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (fun b _ => (hM a b).mul_const _), Complex.ofReal_mul]
  dsimp only [M]
  simp_rw [integral_mul_const, (responseCalibration_coherent_radial_moment _ _ l).2, ite_mul,
    zero_mul, Finset.sum_ite_eq', ha, ite_true, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

/-- For the original annular count bound $n$, the selected occupation
is at most $n$. The squared divided coherent norm has this moment
uniformly on every spectator component of the finite superposition. -/
theorem responseCalibration_divided_spectator_bound
    (R : Finset (ι → ℕ)) (u : (ι → ℕ) → E) (l n : ℕ)
    (hR : ∀ a ∈ R, ∑ i, a i ≤ n) {s r : ℝ} (hs : 0 ≤ s) (_hr : 0 < r) :
    let W (z : ι → ℂ) := ((s / r ^ 2) * responseCalibrationRadiusSq z) ^ l *
      ‖responseCalibrationAnalysis R u z‖ ^ 2
    Integrable W ∧
      (∫ z, W z) ≤ Real.pi ^ Fintype.card ι *
        ((s / r ^ 2) * (n + Fintype.card ι + l : ℕ)) ^ l * ∑ a ∈ R, ‖u a‖ ^ 2 := by
  intro W
  have he : W = fun z => (s / r^2)^l *
      (responseCalibrationRadiusSq z ^ l * ‖responseCalibrationAnalysis R u z‖ ^ 2) := by
    funext z
    dsimp only [W]
    rw [mul_pow, mul_assoc]
  have h := responseCalibration_spectator_radial_moment R u l
  rw [he, integral_const_mul, h.2]
  refine ⟨h.1.const_mul _, ?_⟩
  have hPrice (a : ι → ℕ) (ha : a ∈ R) :
      (((∑ i, a i) + Fintype.card ι).ascFactorial l : ℝ) ≤ (n + Fintype.card ι + l : ℕ) ^ l := by
    exact_mod_cast (Nat.ascFactorial_le l (Nat.le_succ_of_le (Nat.add_le_add_right (hR a ha) _))).trans
      (Nat.ascFactorial_le_pow_add (n + Fintype.card ι) l)
  have hSum :
      (∑ a ∈ R, (((∑ i, a i) + Fintype.card ι).ascFactorial l : ℝ) * ‖u a‖ ^ 2) ≤
        (n + Fintype.card ι + l : ℕ) ^ l * ∑ a ∈ R, ‖u a‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_right (hPrice a ha) (sq_nonneg _)
  have hScale : 0 ≤ Real.pi ^ Fintype.card ι * (s / r^2)^l :=
    mul_nonneg (pow_nonneg Real.pi_pos.le _) (pow_nonneg (div_nonneg hs (sq_nonneg _)) _)
  convert mul_le_mul_of_nonneg_left hSum hScale using 1 <;> ring

end Spectators

end QG.Scalar.Fields

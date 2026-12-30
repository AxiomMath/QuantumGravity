import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicEnergyBound
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateDyadicCubicMass

/-! The original dyadic white basis supplies the coefficient price. -/

noncomputable section

open QG.ScalarModel QG.Oscillator QG.Boson QG.Recognition
open QG.Scalar.Evaporation.TerminalMarkedProjection QG.Scalar.Evaporation.TerminalPhaseGraph
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private coefficientSq from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateJetMass

private theorem tensorSq_eq {n : ℕ} (B : CoordinateCubic n) (a : Fin n → ℝ) :
    oneDateCubicTensorSq B (fun i => ENNReal.ofReal ((a i)^2)) =
      ENNReal.ofReal (∑ i, ∑ j, ∑ k, (a i * a j * a k * B i j k)^2) := by
  have h₁ (i j : Fin n) : 0 ≤ ∑ k, (a i * a j * a k * B i j k)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h₂ (i : Fin n) : 0 ≤ ∑ j, ∑ k, (a i * a j * a k * B i j k)^2 :=
    Finset.sum_nonneg (fun j _ => h₁ i j)
  simp only [oneDateCubicTensorSq, coefficientSq, Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => h₂ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => h₁ i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, mul_pow, mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (a i)^2 * (a j)^2 * (a k)^2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (a i)^2 * (a j)^2),
    ENNReal.ofReal_mul (sq_nonneg (a i)), mul_assoc, mul_assoc]

private theorem tensorSq_pad {n k : ℕ} (B : CoordinateCubic n) (w : Fin (n+k) → ℝ≥0∞) :
    oneDateCubicTensorSq (padCoordinateCubic k B) w =
      oneDateCubicTensorSq B (fun i => w (Fin.castAdd k i)) := by
  simp only [oneDateCubicTensorSq, coefficientSq, Fin.sum_univ_add, padCoordinateCubic_memory₁,
    padCoordinateCubic_memory₂, padCoordinateCubic_memory₃, padCoordinateCubic_field,
    zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]

/-- The lower dyadic additive one-particle weight, including the number cost. -/
def oneDateDyadicAdditiveWeight (band : ℕ → ℤ) (i : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ band i

/-- The finite prefix is bounded by the supplied physical three-leg tensor
norm, while the larger finite section keeps all spectator energy weights.
The auxiliary cap is chosen from the prefix and may be sent to infinity. -/
theorem oneDateDyadicSection_tensorSq_le (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (R : WhiteTensor) (p k m : ℕ) (K : ℝ≥0∞)
    (hK : ∀ (D : ℝ) (hD : 1 ≤ D),
      ENNReal.ofReal (‖map3 (whiteWickTruncatedWeight m hD)
        (whiteWickTruncatedWeight m hD) (whiteWickTruncatedWeight m hD) R‖^2) ≤ K) :
    oneDateCubicTensorSq (padCoordinateCubic k (fun i j l : Fin p => tensorCoeff R b i j l))
      (fun i : Fin (p+k) => ENNReal.ofReal (((oneDateDyadicAdditiveWeight band i)^m)^2)) ≤ K := by
  rw [tensorSq_pad]
  let a : Fin p → ℝ := fun i => (oneDateDyadicAdditiveWeight band i)^m
  change oneDateCubicTensorSq _ (fun i => ENNReal.ofReal ((a i)^2)) ≤ K
  rw [tensorSq_eq]
  let D := 1 + ∑ i : Fin p, a i
  have hNonneg (i : Fin p) : 0 ≤ a i := by dsimp [a, oneDateDyadicAdditiveWeight]; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hNonneg i))
  have hA (i : Fin p) : a i ≤ D :=
    (Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hEq (i : Fin p) : oneDateDyadicCubicWeight m D (band i) = a i :=
    min_eq_right (hA i)
  have h := oneDateDyadicCubicMass_le b band hs R p m m m hD hD hD
  dsimp only [Function.comp_apply] at h
  simp_rw [hEq] at h
  exact (ENNReal.ofReal_le_ofReal h).trans (hK D hD)

/-- On any nonempty section containing the phase prefix, the literal signed
phase obeys the integer additive-energy estimate with a dimension-independent
price. The section may contain arbitrarily many additional white modes. -/
theorem oneDateDyadicSection_additiveMoment_le (b : WhiteBasis) (band : ℕ → ℤ)
    (hs : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i))
    (R : WhiteTensor) (hR : CubicSymmetric (tensorCoeff R b)) (p k m : ℕ)
    (hDim : 0 < p+k) (hm : 0 < m) (t : ℝ) (f : SchwartzMap (Coord (p+k)) ℂ) (K : ℝ≥0∞)
    (hK : ∀ (D : ℝ) (hD : 1 ≤ D),
      ENNReal.ofReal (‖map3 (whiteWickTruncatedWeight m hD)
        (whiteWickTruncatedWeight m hD) (whiteWickTruncatedWeight m hD) R‖^2) ≤ K) :
    let w := fun i : Fin (p+k) => oneDateDyadicAdditiveWeight band i
    let B := padCoordinateCubic k (fun i j l : Fin p => tensorCoeff R b i j l)
    oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*m))
      (cubicPhaseSchwartz B t f) ≤ oneDateCubicEnergyPrice m t K *
      oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*(3*m+1))) f := by
  intro w B
  exact oneDateCubic_additiveMoment_le B
    (padCoordinateCubic_symmetric _ ⟨fun i j l => hR.1 i j l, fun i j l => hR.2 i j l⟩)
    t m hm w (fun i => le_add_of_nonneg_right (by positivity)) hDim f K
    (oneDateDyadicSection_tensorSq_le b band hs R p k m K hK)

end QG.Scalar.Laboratory

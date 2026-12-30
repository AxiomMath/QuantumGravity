import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFourierJets

/-! The Fourier symbol of the contracted linearized optical curvature. -/

noncomputable section
open Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix InnerProductSpace

namespace QG.Scalar.Laboratory

open private flightPhase from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

private def opticalSymbol (n k : Space3) : Mat3 :=
  (flightPhase k (-1,n)) • (1 : Mat3) -
    vecMulVec (fun i => k i) (fun i => n i)

private theorem opticalSymbol_eq (n : Space3) {k : Space3} (hk : k ≠ 0) :
    opticalSymbol n k = ‖k‖ • opticalPlaneMap n (‖k‖⁻¹ • k) := by
  have hρ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hPhase : flightPhase k (-1,n) = ‖k‖ * (1 + ((fun i => n i) ⬝ᵥ
      (fun i => (‖k‖⁻¹ • k) i))) := by
    change ⟪k,n⟫_ℝ - ‖k‖ * (-1) = _
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      PiLp.smul_apply, smul_eq_mul, mul_add, mul_one, Finset.mul_sum]
    have he (i : Axis) : ‖k‖ * (n i * (‖k‖⁻¹ * k i)) = n i * k i := by
      rw [mul_left_comm, ← mul_assoc ‖k‖, mul_inv_cancel₀ hρ, one_mul]
    simp_rw [he]
    have hsum : (∑ i : Axis, k i * n i) = ∑ i : Axis, n i * k i :=
      Finset.sum_congr rfl fun i _ => mul_comm (k i) (n i)
    rw [hsum, add_comm]
    ring
  unfold opticalSymbol opticalPlaneMap
  rw [smul_sub, smul_smul, hPhase]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, PiLp.smul_apply]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

/-- The two affine phase directions and the two transverse phase
directions combine as the product of the optical symbols. -/
theorem opticalSymbol_contraction_entry (n k : Space3) (Z : Mat3) (i l : Axis) :
    let ω := flightPhase k (-1,n)
    (opticalSymbol n k * Z * (opticalSymbol n k)ᵀ) i l =
      ω^2 * Z i l - ω * k i * (∑ a : Axis, n a * Z a l) -
        ω * k l * (∑ b : Axis, Z i b * n b) +
        k i * k l * (∑ a : Axis, ∑ b : Axis, n a * Z a b * n b) := by
  intro ω
  let V := vecMulVec (fun i : Axis => k i) (fun i : Axis => n i)
  have hL (a b : Axis) : (V * Z) a b = k a * ∑ j : Axis, n j * Z j b := by
    simp only [Matrix.mul_apply, V, vecMulVec_apply, Finset.mul_sum, mul_assoc]
  have hR (a b : Axis) : (Z * Vᵀ) a b = k b * ∑ j : Axis, Z a j * n j := by
    simp only [Matrix.mul_apply, transpose_apply, V, vecMulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBoth : (V * Z * Vᵀ) i l =
      k i * k l * (∑ a : Axis, ∑ b : Axis, n a * Z a b * n b) := by
    simp only [Matrix.mul_apply, transpose_apply, V, vecMulVec_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun b a => k i * n a * Z a b * (k l * n b))]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  change ((((ω • (1 : Mat3)) - V) * Z) * ((ω • (1 : Mat3)) - V)ᵀ) i l = _
  simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, Matrix.smul_mul,
    one_mul, Matrix.mul_smul, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hL, hR, hBoth]
  ring

/-- The affine optical Fourier curvature has identical polar and rotated
odd contractions at every nonzero momentum. -/
theorem polarQuadrupole_opticalSymbol_eq_odd (H : Harmonics) (j : Fin 5)
    {n k : Space3} (hn : ‖n‖ = 1) (hk : k ≠ 0) {Z : Mat3}
    (hZ : (fun i => k i) ᵥ* Z = 0) :
    let m := ‖k‖⁻¹ • k
    let A := opticalSymbol n k
    dot3 (tensorHarmonic H (polarQuadrupoleMode j) n) (A * Z * Aᵀ) =
      dot3 (tensorHarmonic H (oddQuadrupoleMode j) n) (A * (crossMatrix m * Z) * Aᵀ) := by
  intro m A
  have hm : ‖m‖ = 1 := by
    dsimp [m]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  have hTrans : (fun i => m i) ᵥ* Z = 0 := by
    change (‖k‖⁻¹ • (fun i => k i)) ᵥ* Z = 0
    rw [Matrix.smul_vecMul, hZ, smul_zero]
  have he := polarQuadrupole_opticalPlane_eq_odd H j hn hm hTrans
  dsimp only at he
  dsimp only [A]
  rw [opticalSymbol_eq n hk]
  change dot3 _ ((‖k‖ • opticalPlaneMap n m) * Z * (‖k‖ • opticalPlaneMap n m)ᵀ) =
    dot3 _ ((‖k‖ • opticalPlaneMap n m) * (crossMatrix m * Z) * (‖k‖ • opticalPlaneMap n m)ᵀ)
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hScale (s : ℝ) (B C : Mat3) : dot3 B (s • C) = s * dot3 B C := by
    simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  simpa only [hScale] using congrArg (fun x : ℝ => (‖k‖ * ‖k‖) * x) he


end QG.Scalar.Laboratory

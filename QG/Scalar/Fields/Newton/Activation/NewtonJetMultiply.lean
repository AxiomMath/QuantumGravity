import QG.Scalar.Fields.Newton.Activation.NewtonJetAlgebra
import QG.Scalar.Fields.Newton.Activation.NewtonJetProduct
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedPairForm

/-! Ordered multiplication on the displaced, signed Einstein row.
The mixed quadratic column retains the commutator of its two Stone factors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {H : Hilbert}

/-- Price of a product relative to the prices of the two normalized factors. -/
def newtonJetFactor (S : Sectors H) (c : Constants) : ℝ :=
  32 + (newton_ordered_pair_form S c 320).choose

theorem newtonJetFactor_ge (S : Sectors H) (c : Constants) : 32 ≤ newtonJetFactor S c :=
  le_add_of_nonneg_right (newton_ordered_pair_form S c 320).choose_spec.1

/-- Both factors act on the same displaced column. Their first variation is
the product rule, while the order of the Stone actions matters in the second. -/
theorem NewtonSignedJet.mul {S : Sectors H} {c : Constants}
    {L C B : ℝ} {f : Amp} {T Y : Op H} {t y : Amp → ℝ}
    (h : NewtonSignedJet S c L f T t C) (k : NewtonSignedJet S c L f Y y B)
    (hL : 1 ≤ L) :
    NewtonSignedJet S c L f (T * Y) (t * y) (newtonJetFactor S c * C * B) := by
  have hC := h.nonneg
  have hB := k.nonneg
  obtain ⟨D, U, Q, Z, bound, line, im⟩ := h
  obtain ⟨E, X, W, A, bound', line', im'⟩ := k
  let J := S.jointEnergy c.hbar 1
  let K := (newton_ordered_pair_form S c 320).choose
  obtain ⟨hK, pair⟩ := (newton_ordered_pair_form S c 320).choose_spec
  have hKB : 32 * C * B ≤ newtonJetFactor S c * C * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (newtonJetFactor_ge S c) hC) hB
  have h₁ := mul_le_mul_of_nonneg_right bound.scalar hB
  have h₂ := mul_le_mul_of_nonneg_right bound'.scalar hC
  have hCB : 0 ≤ C * B := mul_nonneg hC hB
  refine ⟨t f • E + y f • D, _, _, _,
    (bound.mul bound' (S.joint_nonnegative c.quantum zero_le_one) hL).mono hKB,
    (line.mul line').mono (le_trans ?_ hKB), ?_⟩
  · linarith only [h₁, h₂, hCB]
  intro v
  obtain ⟨P, hP⟩ := ordinaryStone_exists S line.valid
  obtain ⟨R, hR⟩ := ordinaryStone_exists S line'.valid
  have hz : Graph (J.power (((320 : ℕ) : ℝ) + (320 : ℕ))) v.val (movingCorePower J 640 v) := by
    simpa only [← Nat.cast_add] using movingCorePower_graph J (320+320) v
  have cross := pair line.valid line'.valid line.weighted line'.weighted hP hR U X
    (line.stone P hP) (line'.stone R hR) v (movingCorePower_graph J 320 v) hz
  have hPrice : K * normAmp (weightAmp (labelWeight (320+1)) D) *
      normAmp (weightAmp (labelWeight (320+1)) E) ≤ K * C * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left line.price hK) line'.price
      (Real.sqrt_nonneg _) (mul_nonneg hK hC)
  let m := ‖movingCorePower J 320 v‖^2
  have hm : 0 ≤ m := sq_nonneg _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    inner_add_right, inner_smul_right, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) cross).trans ?_)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |t f| * (B * m) + |y f| * (C * m) + K * C * B * m :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (im' v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (im v) (abs_nonneg _))) (mul_le_mul_of_nonneg_right hPrice hm)
    _ = (|t f| * B + |y f| * C + K * C * B) * m := by ring
    _ ≤ (32 + K) * C * B * m :=
      mul_le_mul_of_nonneg_right (by linarith only [h₁, h₂, hCB]) hm

end QG.Scalar.Fields

import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadHamiltonian
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileJet

/-! Imaginary form of the second ordered sandwich coefficient for two profiles. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The second ordered coefficient is controlled by the quadratic term, the two
mixed terms, and the four ordered products of the linear insertions. -/
theorem broad_second_form {H : Hilbert} {J E : Spectrum H} {p : ℕ}
    (χ ψ : ℝ → ℝ) (x z α w : ℝ) (A R B S T Q : Module.End ℂ (movingEnergyCore J))
    {M X Y V : ℝ} (hM : 1 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hV : 0 ≤ V)
    (hχ : |χ x| ≤ 1) (hψ : |ψ z| ≤ 1) (hdχ : |deriv χ x| ≤ M) (hdψ : |deriv ψ z| ≤ M)
    (heχ : |iteratedDeriv 2 χ x| ≤ M) (heψ : |iteratedDeriv 2 ψ z| ≤ M)
    (hA : BroadImaginary J E p A 0) (hB : BroadImaginary J E p B 0)
    (hRR : BroadImaginary J E p (R*R) X) (hRS : BroadImaginary J E p (R*S) X)
    (hSR : BroadImaginary J E p (S*R) X) (hSS : BroadImaginary J E p (S*S) X)
    (hRT : BroadImaginary J E p (R*T+T*R) Y) (hST : BroadImaginary J E p (S*T+T*S) Y)
    (hQ : BroadImaginary J E p Q V) :
    BroadImaginary J E p
      (newtonCubicSecond (χ x*ψ z) α (broadProfileFirst χ ψ x z R S)
        (broadProfileSecond χ ψ x z A R B S) ((w:ℂ) • T) Q)
      (V + 2*M*|w| * Y + |α| * (8*M^2*X)) := by
  let φ := χ x * ψ z
  let a := deriv χ x * ψ z
  let b := χ x * deriv ψ z
  let F := broadProfileFirst χ ψ x z R S
  let D := broadProfileSecond χ ψ x z A R B S
  let W := (w : ℂ) • T
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hφ : |φ| ≤ 1 := by
    simp only [φ, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hψ).trans hχ
  have ha : |a| ≤ M := by
    simp only [a, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hψ).trans hdχ
  have hb : |b| ≤ M := by
    simp only [b, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans hdψ
  have hF : F = (a:ℂ) • R + (b:ℂ) • S := by
    simp only [F, a, b, broadProfileFirst, newtonProfileConstantCoefficient,
      newtonProfileLinearCoefficient, smul_mul_smul_comm, one_mul, mul_one, Complex.ofReal_mul]
    exact add_comm _ _
  have hMixed : BroadImaginary J E p (F*W+W*F) (2*M*|w| * Y) := by
    have hExpand : F*W+W*F = ((a*w : ℝ) : ℂ) • (R*T+T*R) +
        ((b*w : ℝ) : ℂ) • (S*T+T*S) := by
      rw [hF]
      simp only [W, add_mul, mul_add, smul_mul_smul_comm, smul_add, ← Complex.ofReal_mul,
        mul_comm w a, mul_comm w b]
      abel
    rw [hExpand]
    have hCost {v : ℝ} (hv : |v| ≤ M) : |v*w| * Y ≤ M*|w| * Y := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) hY
    exact ((hRT.smul (a*w)).add (hST.smul (b*w))).mono
      ((add_le_add (hCost ha) (hCost hb)).trans_eq (by ring))
  have hSquare : BroadImaginary J E p (F*F) (4*M^2*X) := by
    have hExpand : F*F =
        (((a*a : ℝ) : ℂ) • (R*R) + ((a*b : ℝ) : ℂ) • (R*S)) +
          (((b*a : ℝ) : ℂ) • (S*R) + ((b*b : ℝ) : ℂ) • (S*S)) := by
      rw [hF]
      simp only [add_mul, mul_add, smul_mul_smul_comm, ← Complex.ofReal_mul]
      abel
    rw [hExpand]
    have hCost {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) : |u*v| * X ≤ M^2*X := by
      rw [abs_mul, pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hu hv (abs_nonneg _) hM₀) hX
    exact (((hRR.smul (a*a)).add (hRS.smul (a*b))).add
      ((hSR.smul (b*a)).add (hSS.smul (b*b)))).mono
      ((add_le_add (add_le_add (hCost ha ha) (hCost ha hb))
        (add_le_add (hCost hb ha) (hCost hb hb))).trans_eq (by ring))
  have hQuadratic (γ : ℝ → ℝ) (r : ℝ) {U V₁ : Module.End ℂ (movingEnergyCore J)}
      (hU : BroadImaginary J E p U 0) (hVV : BroadImaginary J E p (V₁*V₁) X)
      (he : |iteratedDeriv 2 γ r| ≤ M) :
      BroadImaginary J E p (newtonProfileQuadraticCoefficient γ r U V₁) ((M/2)*X) := by
    unfold newtonProfileQuadraticCoefficient
    refine ((hU.smul _).add (hVV.smul _)).mono ?_
    rw [mul_zero, zero_add, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by norm_num)) hX
  have hD : BroadImaginary J E p D (2*M^2*X) := by
    unfold D broadProfileSecond newtonProfileConstantCoefficient newtonProfileLinearCoefficient
    rw [smul_mul_assoc, one_mul, smul_mul_smul_comm, mul_smul_comm, mul_one, ← Complex.ofReal_mul]
    have hLeft := (hQuadratic ψ z hB hSS heψ).smul (χ x)
    have hMiddle := hRS.smul (deriv χ x * deriv ψ z)
    have hRight := (hQuadratic χ x hA hRR heχ).smul (ψ z)
    have hCross : |deriv χ x * deriv ψ z| ≤ M^2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul hdχ hdψ (abs_nonneg _) hM₀
    have hSquareM : M ≤ M^2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
    refine ((hLeft.add hMiddle).add hRight).mono ?_
    calc
      _ ≤ (M/2)*X + M^2*X + (M/2)*X :=
        add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) hχ)
          (mul_le_mul_of_nonneg_right hCross hX)) (mul_le_of_le_one_left (by positivity) hψ)
      _ = M*X + M^2*X := by ring
      _ ≤ M^2*X + M^2*X := add_le_add (mul_le_mul_of_nonneg_right hSquareM hX) le_rfl
      _ = 2*M^2*X := by ring
  have hQForm : BroadImaginary J E p (((φ^2 : ℝ) : ℂ) • Q) V := by
    refine (hQ.smul _).mono (mul_le_of_le_one_left hV ?_)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hφ
  have hMixedForm : BroadImaginary J E p ((φ:ℂ) • (F*W+W*F)) (2*M*|w| * Y) :=
    (hMixed.smul _).mono (mul_le_of_le_one_left (by positivity) hφ)
  have hSum : BroadImaginary J E p (F*F + ((2*φ : ℝ) : ℂ) • D) (8*M^2*X) := by
    refine (hSquare.add (hD.smul _)).mono ?_
    have hTwo : |2*φ| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (by norm_num) hφ
    calc
      _ ≤ 4*M^2*X + 2*(2*M^2*X) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hTwo (by positivity))
      _ = _ := by ring
  exact (hQForm.add hMixedForm).add (hSum.smul α)

end QG.Scalar.Dynamics.Radiation

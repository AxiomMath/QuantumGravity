import QG.Scalar.Fields.Newton.Spin.HighBall
import QG.Scalar.Fields.Newton.Readings.NewtonReadWords

/-! A common incident radius pays for all ordered reading words and layers. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {J G : Spectrum H} {d b : ℕ}

/-- Each factor in an ordered word spends one ball order and multiplies
the size bound by the same price. -/
theorem high_read_word (T : Fin d → Module.End ℂ (movingEnergyCore J))
    {R P : ℝ} (_hR : 1 ≤ R) (_hP : 0 ≤ P)
    (hT : ∀ j m, m < b → ∀ {D : ℝ} (v : movingEnergyCore J),
      HighBall G (m+1) R D v.val → HighBall G m R (P*D) (T j v).val)
    {m i : ℕ} (hi : m+i ≤ b) (a : Fin i → Fin d) (v : movingEnergyCore J) {D : ℝ}
    (hv : HighBall G (m+i) R D v.val) :
    HighBall G m R (P^i*D) (newtonReadWord T a v).val := by
  induction i generalizing m with
  | zero => simpa [newtonReadWord] using hv
  | succ i ih =>
    let tail (j : Fin i) := a j.succ
    have hm : m < b := by omega
    have hIndex : m + (i+1) = (m+1) + i := by omega
    rw [hIndex] at hi hv
    have hTail := ih hi tail hv
    have h := hT (a 0) m hm (newtonReadWord T tail v) hTail
    simpa only [newtonReadWord, List.ofFn_succ, List.prod_cons, Module.End.mul_apply,
      pow_succ', mul_assoc, tail] using h

/-- Summing the Taylor words uses the derivative norm for each of the
`d^i` coefficients and retains the same ball radius. -/
theorem high_read_layer (T : Fin d → Module.End ℂ (movingEnergyCore J))
    {R P : ℝ} (hR : 1 ≤ R) (hP : 0 ≤ P)
    (hT : ∀ j m, m < b → ∀ {D : ℝ} (v : movingEnergyCore J),
      HighBall G (m+1) R D v.val → HighBall G m R (P*D) (T j v).val)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) {m i : ℕ} (hi : m+i ≤ b)
    (v : movingEnergyCore J) {D : ℝ} (hv : HighBall G (m+i) R D v.val) :
    HighBall G m R ((d:ℝ)^i * (‖iteratedFDeriv ℝ i g x‖ * (P^i*D)))
      (newtonReadLayer g x T i v).val := by
  let K := ‖iteratedFDeriv ℝ i g x‖
  have hD : 0 ≤ D := (norm_nonneg _).trans hv.norm
  have hTerm (a : Fin i → Fin d) : HighBall G m R (K*(P^i*D))
      ((newtonReadCoefficient g x i a : ℂ) • (newtonReadWord T a v).val) := by
    refine ((high_read_word T hR hP hT hi a v hv).smul (newtonReadCoefficient g x i a : ℂ)).mono
      (zero_le_one.trans hR) (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hP _) hD))
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_newtonReadCoefficient_le g x i a
  have hSum := HighBall.sum Finset.univ (fun a _ => hTerm a)
  change HighBall G m R ((d:ℝ)^i * (K*(P^i*D))) (newtonReadLayer g x T i v).val
  rw [show (d:ℝ)^i * (K*(P^i*D)) = ∑ _ : Fin i → Fin d, K*(P^i*D) by simp,
    newtonReadLayer, LinearMap.sum_apply, Submodule.coe_sum]
  simpa only [LinearMap.smul_apply, Submodule.coe_smul] using hSum

end QG.Scalar.Fields

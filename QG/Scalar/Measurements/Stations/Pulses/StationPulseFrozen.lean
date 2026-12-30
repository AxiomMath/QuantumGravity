import QG.ScalarModel.Shares
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The frozen pulse on the two eigenspaces of the exchange involution. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- The positive eigenspace carries the conjugate phase, while the negative
eigenspace is fixed. The resulting unitary solves the frozen evolution. -/
theorem stationPulseFrozen {H : Hilbert} (F : Unitary H H) (hF : ∀ v, F (F v) = v)
    (h : ℝ → ℝ) (f : ℝ → ℂ) (hn : ∀ t, f t * conj (f t) = 1)
    (hd : ∀ t, HasDerivAt f (2*Complex.I*(h t:ℂ)*f t) t) :
    ∃ R : ℝ → Unitary H H,
      (∀ t v, R t v = conj (f t) • ((2:ℂ)⁻¹ • (v+F v)) + (2:ℂ)⁻¹ • (v-F v)) ∧
      (∀ t v, (R t).symm v = f t • ((2:ℂ)⁻¹ • (v+F v)) + (2:ℂ)⁻¹ • (v-F v)) ∧
      ∀ t v, HasDerivAt (fun s => R s v)
        ((-Complex.I*(h t:ℂ)) • (R t v + F (R t v))) t := by
  let P : Op H := (2 : ℂ)⁻¹ • (1 + unitaryOp F)
  let Q : Op H := (2 : ℂ)⁻¹ • (1 - unitaryOp F)
  have hP (v : H.E) : P v = (2 : ℂ)⁻¹ • (v + F v) := rfl
  have hQ (v : H.E) : Q v = (2 : ℂ)⁻¹ • (v - F v) := rfl
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  have hPlus (v : H.E) : F (P v) = P v := by
    rw [hP, map_smul, map_add, hF, add_comm (F v) v]
  have hMinus (v : H.E) : F (Q v) = -Q v := by
    rw [hQ, map_smul, map_sub, hF, ← smul_neg, neg_sub]
  have hSum (v : H.E) : P v + Q v = v := by
    rw [hP, hQ, ← smul_add, show v + F v + (v - F v) = (2 : ℂ) • v by
      rw [two_smul]
      abel, inv_smul_smul₀ hTwo]
  have hPP (v : H.E) : P (P v) = P v := by
    rw [hP (P v), hPlus, ← two_smul ℂ (P v), inv_smul_smul₀ hTwo]
  have hPQ (v : H.E) : P (Q v) = 0 := by
    rw [hP, hMinus, add_neg_cancel, smul_zero]
  have hQP (v : H.E) : Q (P v) = 0 := by
    rw [hQ, hPlus, sub_self, smul_zero]
  have hQQ (v : H.E) : Q (Q v) = Q v := by
    rw [hQ (Q v), hMinus, sub_neg_eq_add, ← two_smul ℂ (Q v), inv_smul_smul₀ hTwo]
  have hOrth (v w : H.E) : ⟪P v, Q w⟫_ℂ = 0 := by
    have hh := F.inner_map_map (P v) (Q w)
    rw [hPlus, hMinus, inner_neg_right] at hh
    exact neg_eq_self.mp hh
  have hOrth' (v w : H.E) : ⟪Q v, P w⟫_ℂ = 0 := by
    rw [← inner_conj_symm (Q v) (P w), hOrth, map_zero]
  let S (z : ℂ) : Op H := z • P + Q
  have hS (z : ℂ) (v : H.E) : S z v = z • P v + Q v := rfl
  have hComp (z w : ℂ) (v : H.E) : S z (S w v) = (z*w) • P v + Q v := by
    simp only [hS, map_add, map_smul, hPP, hPQ, hQP, hQQ, smul_zero, add_zero,
      zero_add, smul_smul]
  have hInner (t : ℝ) (v w : H.E) :
      ⟪S (conj (f t)) v, S (conj (f t)) w⟫_ℂ = ⟪v, w⟫_ℂ := by
    calc
      _ = ⟪P v, P w⟫_ℂ + ⟪Q v, Q w⟫_ℂ := by
        simp only [hS, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_conj, hOrth, hOrth', mul_zero, zero_add, add_zero, ← mul_assoc]
        rw [mul_comm (conj (f t)) (f t), hn, one_mul]
      _ = ⟪P v + Q v, P w + Q w⟫_ℂ := by
        simp only [inner_add_left, inner_add_right, hOrth, hOrth', zero_add, add_zero]
      _ = _ := by rw [hSum, hSum]
  let R (t : ℝ) : Unitary H H :=
    ({ (S (conj (f t))).toLinearMap with
      invFun := S (f t)
      left_inv := fun v => by
        change S (f t) (S (conj (f t)) v) = v
        rw [hComp, hn, one_smul, hSum]
      right_inv := fun v => by
        change S (conj (f t)) (S (f t) v) = v
        rw [hComp, mul_comm (conj (f t)) (f t), hn, one_smul, hSum] } :
      H.E ≃ₗ[ℂ] H.E).isometryOfInner (hInner t)
  refine ⟨R, fun _ _ => rfl, fun _ _ => rfl, fun t v => ?_⟩
  have hEven : R t v + F (R t v) = (2 : ℂ) • (conj (f t) • P v) := by
    change S (conj (f t)) v + F (S (conj (f t)) v) = _
    rw [hS, map_add, map_smul, hPlus, hMinus, two_smul]
    abel
  have hConj : HasDerivAt (fun s => conj (f s)) (conj (2*Complex.I*(h t:ℂ)*f t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd t)
  have hRate : conj (2*Complex.I*(h t:ℂ)*f t) =
      (-Complex.I*(h t:ℂ)) * (2 * conj (f t)) := by
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hEven]
  change HasDerivAt (fun s => conj (f s) • P v + Q v) _ t
  simpa only [hRate, smul_smul] using (hConj.smul_const (P v)).add_const (Q v)

end QG.Scalar.Measurements.Stations

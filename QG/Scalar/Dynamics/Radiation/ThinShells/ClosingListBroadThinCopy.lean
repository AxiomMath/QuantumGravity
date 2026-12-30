import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn

/-! A uniform first-derivative bound for the scalar soft copy. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open Fields

set_option autoImplicit false

theorem broad_thin_copy {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ {bias gamma beta a : ℝ},
      |bias| ≤ B → |gamma| ≤ B → |beta| ≤ B → |a| ≤ 1 →
    ∀ {m w u v : ℝ → ℝ} {dm dw du dv P : ℝ},
      HasDerivAt m dm 0 → HasDerivAt w dw 0 → HasDerivAt u du 0 → HasDerivAt v dv 0 →
      |m 0| ≤ B → w 0 ∈ Icc (0:ℝ) 1 → |u 0| ≤ B → |v 0| ≤ B →
      |dm| ≤ P → |dw| ≤ P → |du| ≤ P → |dv| ≤ P →
      ∃ z : ℝ, HasDerivAt (fun s => newtonCopyValue bias gamma beta (m s) (w s) a (u s) (v s)) z 0 ∧
        |z| ≤ C * P := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨6 * B ^ 2 + 5 * B + 2, by positivity, ?_⟩
  intro bias gamma beta a hBias hGamma hBeta ha m w u v dm dw du dv P
    hm hw hu hv hM hW hU hV hdm hdw hdu hdv
  have hP : 0 ≤ P := (abs_nonneg dm).trans hdm
  have hGateValue : |w 0| ≤ 1 := by
    rw [abs_of_nonneg hW.1]
    exact hW.2
  have hCutValue : |1 - w 0| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hW.2)]
    exact sub_le_self _ hW.1
  have hSub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hSq {q : ℝ} (hq : |q| ≤ 1) : |q ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hq
  have hAffine {x y z K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) (hz : |z| ≤ K) :
      |bias * x - beta * y - a ^ 2 * z| ≤ (2 * B + 1) * K := by
    calc
      _ ≤ (|bias * x| + |beta * y|) + |a ^ 2 * z| :=
        (hSub _ _).trans (add_le_add (hSub _ _) le_rfl)
      _ ≤ B * K + B * K + 1 * K := by
        simp only [abs_mul]
        exact add_le_add
          (add_le_add (mul_le_mul hBias hx (abs_nonneg _) hB₀)
            (mul_le_mul hBeta hy (abs_nonneg _) hB₀))
          (mul_le_mul (hSq ha) hz (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hProduct {q dq x dx X Y : ℝ} (hq : |q| ≤ 1) (hdq : |dq| ≤ P)
      (hx : |x| ≤ X) (hdx : |dx| ≤ Y) :
      |(2 * q * dq) * x + q ^ 2 * dx| ≤ (2 * P) * X + Y := by
    have hSlope : |2 * q * dq| ≤ 2 * P := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hdq
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 * q * dq) x, abs_mul (q ^ 2) dx]
    exact add_le_add (mul_le_mul hSlope hx (abs_nonneg _) (by positivity))
      ((mul_le_mul (hSq hq) hdx (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  let R (s : ℝ) := bias * m s - beta * u s - a ^ 2 * v s
  let dR := bias * dm - beta * du - a ^ 2 * dv
  let dCut := (2 * (1 - w 0) * (-dw)) * m 0 + (1 - w 0) ^ 2 * dm
  let dGate := (2 * w 0 * dw) * R 0 + (w 0) ^ 2 * dR
  have hR : HasDerivAt R dR 0 :=
    ((hm.const_mul bias).sub (hu.const_mul beta)).sub (hv.const_mul (a ^ 2))
  have hComplementSq : HasDerivAt (fun s => (1 - w s) ^ 2) (2 * (1 - w 0) * (-dw)) 0 := by
    simpa only [Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one] using (hw.const_sub 1).fun_pow 2
  have hGateSq : HasDerivAt (fun s => w s ^ 2) (2 * w 0 * dw) 0 := by
    simpa only [Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one] using hw.fun_pow 2
  have hCut : HasDerivAt (fun s => (1 - w s) ^ 2 * m s) dCut 0 := hComplementSq.mul hm
  have hGate : HasDerivAt (fun s => w s ^ 2 * R s) dGate 0 := hGateSq.mul hR
  refine ⟨dm - gamma * dCut + dGate, ?_, ?_⟩
  · unfold newtonCopyValue
    exact (hm.fun_sub (hCut.const_mul gamma)).fun_add hGate
  · have hCutBound : |dCut| ≤ (2 * P) * B + P :=
      hProduct hCutValue (by simpa only [abs_neg] using hdw) hM hdm
    have hDampingBound : |gamma * dCut| ≤ B * ((2 * P) * B + P) := by
      rw [abs_mul]
      exact mul_le_mul hGamma hCutBound (abs_nonneg _) hB₀
    have hGateBound : |dGate| ≤ (2 * P) * ((2 * B + 1) * B) + (2 * B + 1) * P :=
      hProduct hGateValue hdw (hAffine hM hU hV) (hAffine hdm hdu hdv)
    exact ((abs_add_le _ _).trans
      (add_le_add ((hSub _ _).trans (add_le_add hdm hDampingBound)) hGateBound)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation

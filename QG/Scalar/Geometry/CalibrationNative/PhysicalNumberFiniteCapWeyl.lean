import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

/-! A polynomial graph price for displacing an ordinary finite count input. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.PhysicalNumberFiniteCapWeyl
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open PhysicalNumberWindow
open private number_nonnegative dampSymbol dampSymbol_bb damp_norm undoSymbol undoSymbol_bb damp_undo
  from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert} {hbar : ℝ}

private theorem damp_graph (F : Fock H hbar) {ε : ℝ} (hε : 0 < ε) (m : ℕ) (v : H.E) :
    F.number.graphBound m (damp F (Real.exp (-ε)) v)
      (ε⁻¹ ^ m * m.factorial * Real.exp ε * ‖v‖) := by
  let q := Real.exp (-ε)
  have hq := Real.exp_pos (-ε)
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε.le)
  let B := ε⁻¹ ^ m * m.factorial * Real.exp ε
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g := powerSymbol m
  let d := dampSymbol q
  have hg : Measurable g := powerMeas m
  have hd : IsBoundedBorel d := dampSymbol_bb hq hq₁
  have hbase : Graph (F.number.mult d) v (damp F q v) := graphBounded F.number hd v
  have hLe : ∀ᵐ x ∂F.number.law v, ‖(g * d) x‖ ≤ B * ‖(1 : ℝ → ℂ) x‖ := by
    filter_upwards [positiveAE (number_nonnegative F) v] with x hx
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 : 0 ≤ ε * (1+x) := mul_nonneg hε.le h1
    simp only [g, d, q, Pi.mul_apply, norm_mul, powerSymbol, dampSymbol, max_eq_left hx,
      Complex.norm_real, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg h1 _),
      Real.rpow_def_of_pos hq, Real.log_exp, Real.norm_of_nonneg (Real.exp_nonneg _),
      Pi.one_apply, norm_one, mul_one]
    change (1 + x)^m * Real.exp ((-ε) * x) ≤ B
    have hFact : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hp := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp (ε * (1 + x)) h2 m)
    calc
      _ = ε⁻¹ ^ m * ((ε * (1 + x))^m * Real.exp ((-ε) * x)) := by
        rw [mul_pow, ← mul_assoc (ε⁻¹ ^ m), ← mul_assoc (ε⁻¹ ^ m), ← mul_pow,
          inv_mul_cancel₀ hε.ne', one_pow, one_mul]
      _ ≤ ε⁻¹ ^ m * ((Real.exp (ε * (1 + x)) * m.factorial) * Real.exp ((-ε) * x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) (by positivity)
      _ = B := by
        rw [mul_right_comm (Real.exp (ε * (1 + x))), ← Real.exp_add,
          show ε * (1 + x) + -ε * x = ε by ring]
        simp only [B]
        ring
  obtain ⟨w, hw, hW⟩ := graphOfDomination (hg.mul hd.1) (bbOne (X := ℝ)).1
    (graphOne F.number v) hB hLe
  exact ⟨w, (graphProduct hd.1 hg hbase).mpr hw, hW⟩

/-- The actual displaced count cap has a fixed-order graph norm bounded
polynomially in the cap and the coherent occupation of the centre. -/
theorem displacement_finite_count_graph (F : Fock H hbar) {f : Amp}
    (hf : Amplitude f) {K : ℝ} (hK : 0 ≤ K) (m : ℕ) (v : H.E) :
    F.number.graphBound m (F.D f (F.number.P (Iic K) v))
      (Real.exp 4 * m.factorial * (2 * (1 + K + (normAmp f)^2))^m * ‖v‖) := by
  let μ := (normAmp f)^2
  let H₀ := 2 * (1 + K + μ)
  let ε := H₀⁻¹
  let a := Real.exp ε
  let q := Real.exp (-2*ε)
  have hμ : 0 ≤ μ := sq_nonneg _
  have hH : 0 < H₀ := by dsimp [H₀]; positivity
  have hε : 0 < ε := inv_pos.mpr hH
  have hε₁ : 2 * ε ≤ 1 := by
    change 2 * H₀⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ hH, one_mul]
    dsimp [H₀]
    linarith
  have h2K : 2 * ε * K ≤ 1 := by
    change 2 * H₀⁻¹ * K ≤ 1
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hH, one_mul]
    dsimp [H₀]
    linarith
  have h2μ : 2 * ε * μ ≤ 1 := by
    change 2 * H₀⁻¹ * μ ≤ 1
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hH, one_mul]
    dsimp [H₀]
    linarith
  have ha : 1 ≤ a := Real.one_le_exp hε.le
  have haq : a * q = a⁻¹ := by
    simp only [a, q, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have haq₁ : a * q ≤ 1 := by rw [haq]; exact inv_le_one_of_one_le₀ ha
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hqEq : q = a⁻¹ ^ 2 := by
    simp only [q, a, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  have hα : a + a⁻¹ + (a*q)*(-1) = a := by rw [haq]; ring
  have hβ : -1 + (a*q)*(a + a⁻¹) = q := by
    rw [haq, hqEq]
    have hCancel : a⁻¹ * a = 1 := inv_mul_cancel₀ ((Real.exp_pos ε).ne')
    rw [mul_add, hCancel]
    ring
  let κ := ((a + a⁻¹)^2 + (-1 : ℝ)^2 + 2*(a*q)*(a + a⁻¹)*(-1) - 1)/2
  have hκ : κ = (Real.exp (2*ε) - Real.exp (-(2*ε))) / 2 := by
    dsimp only [κ]
    rw [haq]
    have h₁ : a ^ 2 = Real.exp (2*ε) := by dsimp only [a]; rw [← Real.exp_nat_mul]; norm_num
    have h₂ : a⁻¹ ^ 2 = Real.exp (-(2*ε)) := by rw [← hqEq]; change Real.exp (-2*ε) = _; congr 1; ring
    rw [← h₁, ← h₂]
    ring
  have hκB : κ ≤ 4*ε := by
    have hPos : |2*ε| ≤ 1 := by rwa [abs_of_nonneg (by positivity)]
    have hNeg : |-(2*ε)| ≤ 1 := by rwa [abs_neg]
    have h₁ := (le_abs_self _).trans (Real.abs_exp_sub_one_le hPos)
    have h₂ := (neg_le_abs _).trans (Real.abs_exp_sub_one_le hNeg)
    rw [abs_of_nonneg (by positivity)] at h₁
    rw [abs_neg, abs_of_nonneg (by positivity)] at h₂
    rw [hκ]
    linarith
  have hκμ : κ * μ ≤ 2 := by
    have hs := mul_le_mul_of_nonneg_right hκB hμ
    linarith
  let w := F.number.bounded (undoSymbol q K) v
  have hW : ‖w‖ ≤ Real.exp 1 * ‖v‖ := by
    have hB := undoSymbol_bb hq hq₁ hK
    have hNorm := boundedNorm F.number hB.1 (by positivity) hB.2
    have hqPrice : q⁻¹ ^ K ≤ Real.exp 1 := by
      dsimp only [q]
      rw [← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      apply Real.exp_le_exp.mpr
      linarith
    exact (F.number.bounded (undoSymbol q K)).le_of_opNorm_le (hNorm.trans hqPrice) _
  have hDU := damp_undo F hq hq₁ hK v
  have hD := damp_displacement F hf ha hq haq₁ hα hβ w
  let z := F.D ((↑(a + a⁻¹) : ℂ) • f) (damp F (a*q) (F.D ((↑(-1 : ℝ) : ℂ) • f) w))
  have hD' : F.D f (F.number.P (Iic K) v) = (Real.exp (κ * μ) : ℂ) • damp F a⁻¹ z := by
    change damp F q w = F.number.P (Iic K) v at hDU
    rw [← hDU]
    exact hD
  have hZ : ‖z‖ ≤ ‖w‖ := by
    change ‖F.D _ (damp F (a*q) (F.D _ w))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ((damp F (a*q)).le_of_opNorm_le (damp_norm F (mul_pos (Real.exp_pos _) hq) haq₁) _).trans_eq
      (by rw [one_mul, LinearIsometryEquiv.norm_map])
  have hInv : a⁻¹ = Real.exp (-ε) := (Real.exp_neg _).symm
  obtain ⟨u, hu, hU⟩ := damp_graph F hε m z
  have hu' : Graph (F.number.mult (powerSymbol m)) (damp F a⁻¹ z) u := by rwa [hInv]
  refine ⟨(Real.exp (κ * μ) : ℂ) • u, ?_, ?_⟩
  · rw [hD']
    exact graphMem.mpr ((F.number.power m).graph.smul_mem _ (graphMem.mp hu'))
  have hOut : ‖u‖ ≤ H₀^m * m.factorial * Real.exp 1 * (Real.exp 1 * ‖v‖) := by
    refine hU.trans ?_
    rw [show ε⁻¹ = H₀ by simp [ε]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by positivity)) (hZ.trans hW) (norm_nonneg _) (by positivity)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp 2 * (H₀^m * m.factorial * Real.exp 1 * (Real.exp 1 * ‖v‖)) :=
      mul_le_mul (Real.exp_le_exp.mpr hκμ) hOut (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by
      rw [show Real.exp 4 = Real.exp 2 * Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num]
      dsimp only [H₀, μ]
      ring

end QG.Scalar.Geometry.PhysicalNumberFiniteCapWeyl

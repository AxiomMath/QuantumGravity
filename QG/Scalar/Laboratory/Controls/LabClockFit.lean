import QG.Scalar.Laboratory.Dials.LabCircle
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedDuhamel
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel

/-! Signed physical clock fits from the original energy graph. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab

private theorem clock_mass_units (c : Constants) : c.length / c.hbar * c.mass = 1 := by
  have hm : c.length * c.mass = c.hbar := by
    unfold Constants.length Constants.mass
    rw [← Real.sqrt_mul (mul_nonneg c.gravity.le c.quantum.le)]
    convert Real.sqrt_sq c.quantum.le using 1
    field_simp [c.gravity.ne']
  rw [div_mul_eq_mul_div, hm, div_self c.quantum.ne']

/-- A uniform true-energy graph fit on one invariant projected clock band
already pays the full signed wait in the frozen clock fit. -/
theorem labClockFit_of_graph {c : Constants} (x : Realized c) (j : ℕ)
    {P A : Op x.H} (hP : IsSelfAdjoint P) (hPP : P * P = P) (hA : IsSelfAdjoint A)
    (hG : ∀ v, ∃ y, Graph x.D.energy.operator (x.J (P v)) y ∧
      ‖x.J.symm y - c.mass • compressed j P A (P v)‖ ≤
        c.mass * Real.exp (-physicalS j) * ‖P v‖) :
    clockFit x j P A := by
  let K := compressed j P A
  let b := Real.exp (-physicalS j)
  have hK : IsSelfAdjoint K := by
    change star K = K
    simp only [K, compressed, star_add, star_mul, star_smul, star_trivial, star_one,
      hP.star_eq, hA.star_eq, mul_assoc]
  have hKP (v : x.H.E) : (-K) (P v) = P ((-K) v) := by
    have e (v : x.H.E) : P (P v) = P v := DFunLike.congr_fun hPP v
    simp only [K, compressed, neg_apply, add_apply, smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, map_neg, map_add, map_real_smul P P.continuous, e]
  intro v
  refine ⟨hG v, fun t => ?_⟩
  let u (s : ℝ) := faceClippedUnitary (-K) hK.neg s (P v)
  have hPu (s : ℝ) : P (u s) = u s := by
    change P (faceClippedUnitary (-K) hK.neg s (P v)) = _
    rw [← faceClippedUnitary_intertwines (-K) (-K) hK.neg hK.neg P hKP,
      show P (P v) = P v from DFunLike.congr_fun hPP v]
  choose a ha hcost using fun s : ℝ => hG (u s)
  let p (s : ℝ) := x.J (u s)
  let p' (s : ℝ) := (-Complex.I) • x.J (K (u s))
  have hp (s : ℝ) : HasDerivAt p (p' s) s := by
    have h := faceClippedUnitary_deriv (-K) hK.neg (P v) s
    have h' := (x.J.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt p (x.J (Complex.I • (-K) (u s))) s at h'
    change HasDerivAt p ((-Complex.I) • x.J (K (u s))) s
    simpa only [neg_apply, smul_neg, map_neg, map_smul, neg_smul] using h'
  have hGraph (s : ℝ) : Graph x.D.energy.operator (p s) (a s) := by
    simpa only [p, hPu] using ha s
  have hcost' (s : ℝ) :
      ‖x.J.symm (a s) - c.mass • K (u s)‖ ≤ c.mass * b * ‖u s‖ := by
    simpa only [hPu, b, K] using hcost s
  have hRate : 0 ≤ c.length / c.hbar := div_nonneg (Real.sqrt_nonneg _) c.quantum.le
  have hResidual (s : ℝ) : ‖p' s + (Complex.I * (c.length / c.hbar : ℝ)) • a s‖ ≤ b * ‖P v‖ := by
    rw [← x.J.symm.norm_map, map_add,
      show x.J.symm ((Complex.I * (c.length / c.hbar : ℝ)) • a s) =
        (Complex.I * (c.length / c.hbar : ℝ)) • x.J.symm (a s) from map_smul ..]
    have he : x.J.symm (p' s) + (Complex.I * (c.length / c.hbar : ℝ)) • x.J.symm (a s) =
        (Complex.I * (c.length / c.hbar : ℝ)) • (x.J.symm (a s) - c.mass • K (u s)) := by
      change x.J.symm ((-Complex.I) • x.J (K (u s))) + _ = _
      rw [map_smul, x.J.symm_apply_apply, smul_sub, ← Complex.coe_smul, smul_smul,
        mul_assoc, ← Complex.ofReal_mul, clock_mass_units, Complex.ofReal_one,
        mul_one, neg_smul, sub_eq_add_neg, add_comm]
    rw [he, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hRate]
    calc
      c.length / c.hbar * ‖x.J.symm (a s) - c.mass • K (u s)‖ ≤
          c.length / c.hbar * (c.mass * b * ‖u s‖) :=
        mul_le_mul_of_nonneg_left (hcost' s) hRate
      _ = b * ‖P v‖ := by
        rw [show ‖u s‖ = ‖P v‖ from (faceClippedUnitary (-K) hK.neg s).norm_map _,
          ← mul_assoc, ← mul_assoc, clock_mass_units, one_mul]
  have hCmp := Fields.marked_wait_residual_bound x c.length 0 t
    (fun s _ => hp s) (fun s _ => hGraph s) (fun s _ => hResidual s)
  have hZero : p 0 = x.J (P v) := by
    simp [p, u, faceClippedUnitary_apply, faceClippedEvolution]
  have hExp : u t = NormedSpace.exp ((-Complex.I * t) • K) (P v) := by
    simp only [u, faceClippedUnitary_apply, faceClippedEvolution, smul_neg, ← neg_smul]
    congr 2
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    ring
  rw [sub_zero, hZero, ← x.J.symm.norm_map, map_sub] at hCmp
  change ‖x.J.symm (x.J (u t)) - _‖ ≤ _ at hCmp
  rw [x.J.symm_apply_apply, hExp, norm_sub_rev, ← mul_assoc] at hCmp
  exact hCmp

end QG.Scalar.Laboratory

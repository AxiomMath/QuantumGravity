import QG.Scalar.Scattering.LateTime.Angles.LateConeArea
import QG.Scalar.Scattering.Shifts.HardShiftChart

/-! The angular gap controls both nominal soft denominators. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift
open private lateConeCap lateConeCap_le from QG.Scalar.Scattering.LateTime.Angles.LateConeArea

def lateSpatialCone (k : Shell 3) : ℝ :=
  1 - ⟪direction k, unitDirection (rest (total k) (nullVec (k 2))).2⟫_ℝ ^ 2

private theorem lateSpatialCone_recompose (q : Space3) : ‖q‖ • unitDirection q = q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]

/-- Both emitters retain the same quadratic angular gap from the marked
direction, with the laboratory cone gap providing the scale. -/
theorem late_spatial_cone (k : Shell 3) (hk : massShell k) (hn : ‖direction k‖ = 1)
    (i : Fin 2) :
    (energy k - ‖(total k).2‖) / 4 * lateSpatialCone k ≤
      (nominal k i).1 - ⟪(nominal k i).2,unitDirection (k 2)⟫_ℝ := by
  let P := total k
  let m := invariantMass P
  let q := k 2
  let w := rest P (nullVec q)
  let a := ⟪direction k, unitDirection w.2⟫_ℝ
  have hP : ‖P.2‖ < P.1 := future_total_of_massShell hk
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (hk.1 2)
  have hRev : ‖-P.2‖ < P.1 := by simpa only [norm_neg] using hP
  have hwNorm : w.1 = ‖w.2‖ := boostTo_null_energy (P.1,-P.2) hRev q
  have hw₀ : 0 ≤ w.1 := by rw [hwNorm]; exact norm_nonneg _
  have hwEnergy : (P.1 - ‖P.2‖) * ‖q‖ ≤ m * w.1 := by
    have hMass : invariantMass (P.1,-P.2) = m := by simp [m, invariantMass, minkowski]
    have hw : w.1 = (P.1*‖q‖ - ⟪P.2,q⟫_ℝ) / m := by
      change (P.1*‖q‖ + ⟪-P.2,q⟫_ℝ) / invariantMass (P.1,-P.2) = _
      rw [hMass, inner_neg_left, sub_eq_add_neg]
    calc
      _ ≤ P.1*‖q‖ - ⟪P.2,q⟫_ℝ := by linarith only [real_inner_le_norm P.2 q]
      _ = _ := by rw [hw, ← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']
  have hAbs : |a| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    (by simpa only [hn, one_mul] using norm_unitDirection_le_one w.2)
  have hGap : 0 ≤ 1-a^2 := by
    apply sub_nonneg.mpr
    rw [← sq_abs a]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg a) hAbs 2
  have hRestProj : ⟪direction k,w.2⟫_ℝ = w.1*a := by
    have h := congrArg (fun x : Space3 => ⟪direction k,x⟫_ℝ) (lateSpatialCone_recompose w.2)
    change ⟪direction k, ‖w.2‖ • unitDirection w.2⟫_ℝ = _ at h
    rw [← hwNorm, real_inner_smul_right] at h
    exact h.symm
  have hRestBound : m*w.1*(1-a^2)/4 ≤ -minkowski (restLeg P (direction k) i) w := by
    have hnonneg := mul_nonneg (half_pos hm).le hw₀
    fin_cases i
    · change m*w.1*(1-a^2)/4 ≤ -(-(m/2)*w.1 + ⟪(m/2) • direction k,w.2⟫_ℝ)
      rw [real_inner_smul_left, hRestProj]
      have h : (1-a^2)/2 ≤ 1-a := by nlinarith only [sq_nonneg (1-a)]
      nlinarith only [mul_le_mul_of_nonneg_left h hnonneg]
    · change m*w.1*(1-a^2)/4 ≤ -(-(m/2)*w.1 + ⟪(-m/2) • direction k,w.2⟫_ℝ)
      rw [real_inner_smul_left, hRestProj]
      have h : (1-a^2)/2 ≤ 1+a := by nlinarith only [sq_nonneg (1+a)]
      nlinarith only [mul_le_mul_of_nonneg_left h hnonneg]
  have hInvariant : minkowski (nominal k i) (nullVec q) =
      minkowski (restLeg P (direction k) i) w := by
    have him := boostTo_preserves_minkowski P hP (restLeg P (direction k) i) w
    rw [show boostTo P w = nullVec q from boostTo_rest P hP _] at him
    exact him
  have hLab : -minkowski (nominal k i) (nullVec q) =
      ‖q‖ * ((nominal k i).1 - ⟪(nominal k i).2,unitDirection q⟫_ℝ) := by
    have h := congrArg (fun x : Space3 => ⟪(nominal k i).2,x⟫_ℝ) (lateSpatialCone_recompose q)
    change ⟪(nominal k i).2, ‖q‖ • unitDirection q⟫_ℝ = _ at h
    rw [real_inner_smul_right] at h
    simp only [minkowski, nullVec]
    rw [← h]
    ring
  apply le_of_mul_le_mul_left _ hq
  change ‖q‖ * ((P.1-‖P.2‖)/4*(1-a^2)) ≤
    ‖q‖ * ((nominal k i).1 - ⟪(nominal k i).2,unitDirection q⟫_ℝ)
  calc
    _ = ((P.1-‖P.2‖)*‖q‖)*(1-a^2)/4 := by ring
    _ ≤ m*w.1*(1-a^2)/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hwEnergy hGap) (by norm_num)
    _ ≤ _ := hRestBound
    _ = -minkowski (nominal k i) (nullVec q) := by rw [hInvariant]
    _ = _ := hLab

/-- At fixed total and marked momentum, the discarded angular set is
bounded in the physical rest-sphere measure. -/
theorem late_spatial_cone_area {P : Four} {q : Space3} (hP : P ∈ futureCone)
    (hq : P - nullVec q ∈ futureCone) {η : ℝ} (hη : 0 < η) :
    phaseTwo {u : Angle | lateSpatialCone (hardShiftTriple P q u) < 2*η} ≤
      ENNReal.ofReal (144*η) * phaseTwo univ := by
  have hSet : {u : Angle | lateSpatialCone (hardShiftTriple P q u) < 2*η} =
      lateConeCap η (rest P (nullVec q)).2 := by
    ext u
    have hLast : hardShiftTriple P q u 2 = q := Fin.snoc_last _ _
    simp only [mem_ofPred_eq, lateSpatialCone, lateConeCap, hardShiftTriple_direction hP hq,
      hardShiftTriple_total hP hq, hLast]
  rw [hSet]
  exact lateConeCap_le hη _

end QG.Scalar.Scattering

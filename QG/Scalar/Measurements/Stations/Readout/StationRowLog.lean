import QG.Scalar.Measurements.Stations.Pulses.StationPulseLog
import QG.Scalar.Measurements.Stations.Readout.StationRowSolve

/-! A dimension-independent logarithm estimate for the relative sharp map. -/

noncomputable section

open MeasureTheory Set NormedSpace
open scoped Classical Matrix Matrix.Norms.L2Operator Interval

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags

open private pulseResolvent pulsePrimitive pulseResolvent_unit pulsePrimitive_exp
  pulsePrimitive_commute pulseAdjoint pulseAdjoint_one pulseAdjoint_mul pulseAdjoint_primitive
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseLog
open private stationHilbertSchmidt_nonneg
  from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
open private stationRowSolve_hs_sub
  from QG.Scalar.Measurements.Stations.Readout.StationRowSolve

set_option autoImplicit false

private abbrev RowMatrix (α : Type) := Matrix (AxisIndex α) (AxisIndex α) ℝ

variable {α : Type} [Fintype α]

private theorem rowLog_inverse_bound (Y : RowMatrix α) (hY : ‖Y‖ ≤ 1/4) :
    ‖Ring.inverse (1 - Y)‖ ≤ 2 := by
  have hlt : ‖Y‖ < 1 := hY.trans_lt (by norm_num)
  rw [NormedRing.inverse_one_sub _ hlt]
  change ‖∑' n : ℕ, Y ^ n‖ ≤ 2
  have hRecip : (1 - ‖Y‖)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  have hOne : ‖(1 : RowMatrix α)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  exact (tsum_geometric_le_of_norm_lt_one _ hlt).trans (by linarith)

private theorem rowLog_primitive_bounds (X : RowMatrix α) (hX : ‖X‖ ≤ 1/4) :
    ‖pulsePrimitive X 1‖ ≤ 2 * ‖X‖ ∧
      stationHilbertSchmidt (pulsePrimitive X 1) ≤ 2 * stationHilbertSchmidt X := by
  let R (t : ℝ) := Ring.inverse (1 - t • X)
  have hInt : IntervalIntegrable R volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hLine : ContinuousAt (fun u : ℝ => 1 - u • X) t := by fun_prop
    have hInv := (differentiableAt_inverse (𝕜 := ℝ)
      (pulseResolvent_unit hX (show t ∈ Ioo (-2 : ℝ) 2 from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩))).continuousAt
    exact (hInv.comp (f := fun u : ℝ => 1 - u • X) hLine).continuousWithinAt
  have hBound : ‖∫ t in (0 : ℝ)..1, R t‖ ≤ 2 := by
    suffices h : ∀ t ∈ Ι (0 : ℝ) 1, ‖R t‖ ≤ 2 by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    apply rowLog_inverse_bound
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg X) ht.2).trans hX
  have hFactor : pulsePrimitive X 1 = X * (∫ t in (0 : ℝ)..1, R t) :=
    (ContinuousLinearMap.mul ℝ (RowMatrix α) X).intervalIntegral_comp_comm hInt
  rw [hFactor]
  constructor
  · exact (norm_mul_le _ _).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hBound (norm_nonneg X))
  · calc
      stationHilbertSchmidt (X * (∫ t in (0 : ℝ)..1, R t)) ≤
          stationHilbertSchmidt X * ‖∫ t in (0 : ℝ)..1, R t‖ :=
        (stationRowIdeal X (∫ t in (0 : ℝ)..1, R t)).2
      _ ≤ stationHilbertSchmidt X * 2 :=
        mul_le_mul_of_nonneg_left hBound (stationHilbertSchmidt_nonneg X)
      _ = 2 * stationHilbertSchmidt X := mul_comm _ _

private theorem rowLog_cayley
    (V : RowMatrix α) (hv : symplecticAdjoint V * V = 1) (hn : ‖V - 1‖ ≤ 1/8) :
    ∃ X : RowMatrix α, pulseAdjoint X = -X ∧ V * (1 - X) = 1 + X ∧
      ‖X‖ ≤ ‖V - 1‖ ∧ stationHilbertSchmidt X ≤ stationHilbertSchmidt (V - 1) := by
  let H : RowMatrix α := (1/2 : ℝ) • (V - 1)
  let B : RowMatrix α := 1 + H
  let X := Ring.inverse B * H
  have hV : pulseAdjoint V * V = 1 := hv
  have hH : ‖H‖ = (1/2 : ℝ) * ‖V - 1‖ := by simp [H, norm_smul]
  have hSmall : ‖-H‖ ≤ 1/4 := by rw [norm_neg, hH]; linarith
  have hBase : B = 1 - (-H) := by simp [B]
  have hu : IsUnit B := hBase ▸ (Units.oneSub (-H) (hSmall.trans_lt (by norm_num))).isUnit
  have hInv : ‖Ring.inverse B‖ ≤ 2 := hBase ▸ rowLog_inverse_bound (-H) hSmall
  have hBX : B * X = H := by
    dsimp only [X]
    rw [← mul_assoc, Ring.mul_inverse_cancel B hu, one_mul]
  have hXB : X * B = H := by
    have hComm : Commute H B := (Commute.one_right H).add_right (Commute.refl H)
    dsimp only [X]
    rw [mul_assoc, hComm.eq, ← mul_assoc, Ring.inverse_mul_cancel B hu, one_mul]
  have hAdjH : pulseAdjoint H * V = -H := by
    simp only [H, map_smul, map_sub, pulseAdjoint_one, smul_mul_assoc, sub_mul, hV, one_mul]
    rw [← smul_neg, neg_sub]
  have hAdjB : pulseAdjoint B * V = B := by
    rw [show pulseAdjoint B = 1 + pulseAdjoint H by simp [B, pulseAdjoint_one],
      add_mul, one_mul, hAdjH]
    change V + -((1/2 : ℝ) • (V - 1)) = 1 + (1/2 : ℝ) • (V - 1)
    module
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · have h : pulseAdjoint X * B = -H := by
      rw [← hAdjB, ← mul_assoc, ← pulseAdjoint_mul, hBX, hAdjH]
    have hNeg : (-X) * B = -H := by rw [neg_mul, hXB]
    exact ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).mpr h).trans
      (((Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).mpr hNeg).symm)
  · have hDouble : B + B = V + 1 := by
      change (1 + (1/2 : ℝ) • (V - 1)) + (1 + (1/2 : ℝ) • (V - 1)) = V + 1
      module
    have hTwice : (V + 1) * X = V - 1 := by
      rw [← hDouble, add_mul, hBX]
      change (1/2 : ℝ) • (V - 1) + (1/2 : ℝ) • (V - 1) = V - 1
      rw [← add_smul]
      norm_num
    rw [add_mul, one_mul] at hTwice
    rw [mul_sub, mul_one]
    calc
      V - V * X = V - (V * X + X) + X := by abel
      _ = 1 + X := by rw [hTwice]; abel
  · calc
      ‖X‖ ≤ ‖Ring.inverse B‖ * ‖H‖ := norm_mul_le _ _
      _ ≤ 2 * ‖H‖ := mul_le_mul_of_nonneg_right hInv (norm_nonneg H)
      _ = ‖V - 1‖ := by rw [hH]; ring
  · have hHS : stationHilbertSchmidt H = (1/2 : ℝ) * stationHilbertSchmidt (V - 1) := by
      open scoped Matrix.Norms.Frobenius in
      simp [H, stationHilbertSchmidt, norm_smul]
    calc
      stationHilbertSchmidt X ≤ ‖Ring.inverse B‖ * stationHilbertSchmidt H :=
        (stationRowIdeal _ _).1
      _ ≤ 2 * stationHilbertSchmidt H :=
        mul_le_mul_of_nonneg_right hInv (stationHilbertSchmidt_nonneg H)
      _ = stationHilbertSchmidt (V - 1) := by rw [hHS]; ring

/-- The near-identity relative sharp map has a Hamiltonian logarithm with
dimension-independent operator and Hilbert–Schmidt norm bounds. -/
theorem stationRowLog {α : Type} [Fintype α] (V : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hv : symplecticAdjoint V * V = 1) (hn : ‖V-1‖ ≤ 1/8) :
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ NormedSpace.exp L = V ∧
      ‖L‖ ≤ 4*‖V-1‖ ∧ stationHilbertSchmidt L ≤ 4*stationHilbertSchmidt (V-1) := by
  let : NormedAlgebra ℚ (RowMatrix α) := NormedAlgebra.restrictScalars ℚ ℝ _
  obtain ⟨X, hAdj, hCayley, hOp, hHS⟩ := rowLog_cayley V hv hn
  have hX : ‖X‖ ≤ 1/4 := hOp.trans (hn.trans (by norm_num))
  have hNeg : ‖-X‖ ≤ 1/4 := by simpa using hX
  have hTime : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  let P := pulsePrimitive X 1
  let Q := pulsePrimitive (-X) 1
  have hP : pulseAdjoint P = Q := pulseAdjoint_primitive X hX hAdj
  have hQ : pulseAdjoint Q = P := by
    simpa only [neg_neg] using pulseAdjoint_primitive (-X) hNeg (by rw [map_neg, hAdj])
  refine ⟨P - Q, ?_, ?_, ?_, ?_⟩
  · change pulseAdjoint (P - Q) = _
    rw [map_sub, hP, hQ, neg_sub]
  · have hXP : Commute X P := pulsePrimitive_commute (Commute.refl X) hX hTime
    have hPQ : Commute P Q := pulsePrimitive_commute hXP.symm.neg_right hNeg hTime
    have hExpP : NormedSpace.exp P * (1 - X) = 1 := pulsePrimitive_exp hX
    have hExpQ : NormedSpace.exp Q * (1 + X) = 1 := by
      simpa only [sub_neg_eq_add] using pulsePrimitive_exp hNeg
    have hExpNeg : NormedSpace.exp (-Q) = 1 + X := calc
      _ = NormedSpace.exp (-Q) * (NormedSpace.exp Q * (1 + X)) := by rw [hExpQ, mul_one]
      _ = _ := by
        rw [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl Q).neg_left,
          neg_add_cancel, NormedSpace.exp_zero, one_mul]
    have hOne : IsUnit (1 - X) := (Units.oneSub X (hX.trans_lt (by norm_num))).isUnit
    have hComm : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by noncomm_ring
    have hProd : NormedSpace.exp (P - Q) * (1 - X) = 1 + X := by
      rw [sub_eq_add_neg P Q, NormedSpace.exp_add_of_commute hPQ.neg_right,
        hExpNeg, mul_assoc, hComm, ← mul_assoc, hExpP, one_mul]
    exact ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ hOne).mpr hProd).trans
      (((Ring.eq_mul_inverse_iff_mul_eq _ _ _ hOne).mpr hCayley).symm)
  · have hp := (rowLog_primitive_bounds X hX).1
    have hq := (rowLog_primitive_bounds (-X) hNeg).1
    rw [norm_neg] at hq
    exact (norm_sub_le P Q).trans (by linarith)
  · have hp := (rowLog_primitive_bounds X hX).2
    have hq := (rowLog_primitive_bounds (-X) hNeg).2
    have hnHS : stationHilbertSchmidt (-X) = stationHilbertSchmidt X := by
      open scoped Matrix.Norms.Frobenius in
      simp [stationHilbertSchmidt]
    rw [hnHS] at hq
    exact (stationRowSolve_hs_sub P Q).trans (by linarith)

end QG.Scalar.Measurements.Stations

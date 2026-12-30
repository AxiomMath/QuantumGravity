import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationDyadicSum
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationNormalizer

/-! The physical square cap pays every retained annulus of the calibration. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition

/-- A dyadic ring between the specified exponents is included in the
original half-open retained band after unit dilation. -/
theorem responseCalibration_physicalAnnulus_subset_retained {j stage : ℕ} {e : ℤ}
    (hl : -(responseCalibrationWidth stage : ℤ) ≤ e)
    (hh : e < (responseCalibrationWidth stage : ℤ)) :
    responseCalibrationPhysicalAnnulus ((2 : ℝ)^e) j ⊆
      (fun k : Space3 => r j • k) ⁻¹' responseCalibrationRetainedBand stage := by
  intro k hk
  change (2 : ℝ)^e ≤ ‖r j • k‖ ∧ ‖r j • k‖ < 2 * (2 : ℝ)^e at hk
  change ((2 : ℝ)^responseCalibrationWidth stage)⁻¹ ≤ ‖r j • k‖ ∧
    ‖r j • k‖ < (2 : ℝ)^responseCalibrationWidth stage
  have hBase : (1 : ℝ) ≤ 2 := by norm_num
  have h₀ := zpow_le_zpow_right₀ hBase hl
  have h₁ := zpow_le_zpow_right₀ hBase (show e+1 ≤ (responseCalibrationWidth stage : ℤ) by omega)
  rw [zpow_neg, zpow_natCast] at h₀
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, mul_comm] at h₁
  exact ⟨h₀.trans hk.1, hk.2.trans_le h₁⟩

/-- On the square cap of the very same `Lᵣ`, each retained annulus
obeys `√s xₛ ≤ D/ħ`. No assumption on total occupation is used. -/
theorem responseCalibration_cappedAnnulusAmplitude_le (c : Constants) (j stage n : ℕ)
    (k : Shell n) {D : ℝ} (hD : 0 ≤ D) {s : ℝ} (hs : 0 ≤ s)
    (hRetain : responseCalibrationPhysicalAnnulus s j ⊆
      (fun p : Space3 => r j • p) ⁻¹' responseCalibrationRetainedBand stage)
    (hCap : ((responseCalibrationReadings c (r j) stage).value n k).2.2 ≤ D^2) :
    Real.sqrt s * responseCalibrationAnnularAmplitude k s j ≤ D / c.hbar := by
  classical
  let A := responseCalibrationPhysicalAnnulus s j
  let B := (fun p : Space3 => r j • p) ⁻¹' responseCalibrationRetainedBand stage
  let N := (relativeEntry_countBandNumber A
    (responseCalibration_physicalAnnulus_measurable s j)).value n k
  let x := responseCalibrationAnnularAmplitude k s j
  have hr : 0 < r j := by unfold r; positivity
  have hSq : r j * x^2 = s / r j * N := responseCalibration_annularAmplitude_sq k hs j
  have hx : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) hr.le
  have hAnn : (c.hbar * (s / r j))^2 * N ≤ D^2 := by
    refine le_trans ?_ hCap
    change (c.hbar * (s / r j))^2 * (∑ i : Fin n, if k i ∈ A then (1 : ℝ) else 0) ≤
      ∑ i : Fin n, if k i ∈ B then (c.hbar * ‖k i‖)^2 else 0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : k i ∈ A
    · rw [ite_eq_left hi, ite_eq_left (hRetain hi), mul_one]
      have hi' : s ≤ ‖r j • k i‖ := hi.1
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm] at hi'
      have hLo := (div_le_iff₀ hr).mpr hi'
      exact pow_le_pow_left₀ (mul_nonneg c.quantum.le (div_nonneg hs hr.le))
        (mul_le_mul_of_nonneg_left hLo c.quantum.le) 2
    · rw [ite_eq_right hi, mul_zero]
      split
      · exact sq_nonneg _
      · exact le_rfl
  have hScale : (c.hbar * (Real.sqrt s * x))^2 = (c.hbar * (s / r j))^2 * N := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs]
    have he : x^2 = s / (r j)^2 * N := by
      apply (mul_left_cancel₀ hr.ne')
      rw [hSq]
      field_simp
    rw [he]
    ring
  have hBound : c.hbar * (Real.sqrt s * x) ≤ D :=
    le_of_sq_le_sq (hScale ▸ hAnn) hD
  exact (le_div_iff₀ c.quantum).mpr (by simpa only [mul_comm c.hbar] using hBound)

/-- The retained unit-frequency rings, including the low edge and
excluding the high edge. -/
def responseCalibrationRetainedRings (stage : ℕ) : Finset ℤ :=
  Finset.Ico (-(responseCalibrationWidth stage : ℤ)) (responseCalibrationWidth stage : ℤ)

private theorem calibration_unitMoment_index {stage : ℕ} {p : Space3}
    (hp : p ∈ responseCalibrationRetainedBand stage) :
    ⌊Real.logb 2 ‖p‖⌋ ∈ responseCalibrationRetainedRings stage := by
  let d := responseCalibrationWidth stage
  have hBase : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < ‖p‖ := (inv_pos.mpr (pow_pos (by norm_num) d)).trans_le hp.1
  apply Finset.mem_Ico.mpr
  constructor
  · apply Int.le_floor.mpr
    apply (Real.le_logb_iff_rpow_le hBase hpos).mpr
    rw [Int.cast_neg, Int.cast_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact hp.1
  · apply Int.floor_lt.mpr
    apply (Real.logb_lt_iff_lt_rpow hBase hpos).mpr
    rw [Int.cast_natCast, Real.rpow_natCast]
    exact hp.2

private theorem calibration_unitMoment_mem {j : ℕ} {k : Space3} (hp : 0 < ‖r j • k‖) :
    k ∈ responseCalibrationPhysicalAnnulus ((2 : ℝ)^⌊Real.logb 2 ‖r j • k‖⌋) j :=
  responseCalibration_dyadicRadius_bounds hp

private theorem calibration_physicalRings_disjoint (j : ℕ) :
    Pairwise (fun e f : ℤ => Disjoint (responseCalibrationPhysicalAnnulus ((2 : ℝ)^e) j)
      (responseCalibrationPhysicalAnnulus ((2 : ℝ)^f) j)) := by
  have hOrder {e f : ℤ} (h : e < f) :
      Disjoint (responseCalibrationPhysicalAnnulus ((2 : ℝ)^e) j)
        (responseCalibrationPhysicalAnnulus ((2 : ℝ)^f) j) := by
    refine Set.disjoint_left.mpr fun k he hf => ?_
    have h₁ : 2 * (2 : ℝ)^e ≤ (2 : ℝ)^f := by
      calc
        2 * (2 : ℝ)^e = (2 : ℝ)^(1+e) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact he.2.not_ge (h₁.trans hf.1)
  intro e f h
  rcases lt_or_gt_of_ne h with h | h
  · exact hOrder h
  · exact (hOrder h).symm

set_option maxHeartbeats 600000 in
/-- Reassemble the retained count mass from the literal dyadic counts.
The annular representation has exactly one term for each retained
particle and keeps the original radius divisor. -/
theorem responseCalibration_countMass_eq_rings (j stage n : ℕ) (k : Shell n) :
    responseCalibrationCountMass (r j) stage k =
      ∑ e ∈ responseCalibrationRetainedRings stage,
        calibrationAnnulusWeight e * responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) j ^ 2 := by
  classical
  have hr : 0 < r j := by unfold r; positivity
  have hRow (e : ℤ) : calibrationAnnulusWeight e *
      responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) j ^ 2 =
      ∑ i : Fin n, if k i ∈ responseCalibrationPhysicalAnnulus ((2 : ℝ)^e) j
        then min 1 ((2 : ℝ)^e) / (r j)^2 else 0 := by
    let s := (2 : ℝ)^e
    let A := responseCalibrationPhysicalAnnulus s j
    let N := (relativeEntry_countBandNumber A
      (responseCalibration_physicalAnnulus_measurable s j)).value n k
    have hs : 0 < s := by dsimp [s]; positivity
    have hX : responseCalibrationAnnularAmplitude k s j ^ 2 = s / (r j)^2 * N := by
      apply mul_left_cancel₀ hr.ne'
      rw [responseCalibration_annularAmplitude_sq k hs.le j]
      change s / r j * N = _
      field_simp
    have hw : calibrationAnnulusWeight e * s = min 1 s := by
      change min 1 s⁻¹ * s = min 1 s
      calc
        min 1 s⁻¹ * s = s * min 1 s⁻¹ := mul_comm _ _
        _ = min s 1 := by rw [mul_min_of_nonneg _ _ hs.le, mul_one, mul_inv_cancel₀ hs.ne']
        _ = min 1 s := min_comm _ _
    change _ = ∑ i : Fin n, if k i ∈ A then min 1 s / (r j)^2 else 0
    rw [hX, ← mul_assoc, ← mul_div_assoc, hw]
    change _ * (∑ i : Fin n, if k i ∈ A then (1 : ℝ) else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : k i ∈ A <;> simp [hi]
  simp_rw [hRow]
  rw [Finset.sum_comm]
  unfold responseCalibrationCountMass
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : r j • k i ∈ responseCalibrationRetainedBand stage
  · let e := ⌊Real.logb 2 ‖r j • k i‖⌋
    have he : e ∈ responseCalibrationRetainedRings stage := calibration_unitMoment_index hi
    have hpos : 0 < ‖r j • k i‖ :=
      (inv_pos.mpr (by positivity : 0 < (2 : ℝ)^responseCalibrationWidth stage)).trans_le hi.1
    have hA : k i ∈ responseCalibrationPhysicalAnnulus ((2 : ℝ)^e) j :=
      calibration_unitMoment_mem hpos
    rw [Finset.sum_eq_single_of_mem e he (fun l _ hle => ite_eq_right (fun hl =>
      Set.disjoint_left.mp (calibration_physicalRings_disjoint j hle) hl hA)),
      ite_eq_left hA, ite_eq_left hi]
    rfl
  · rw [ite_eq_right hi]
    symm
    refine Finset.sum_eq_zero fun e he => ite_eq_right (fun h => hi ?_)
    change e ∈ Finset.Ico (-(responseCalibrationWidth stage : ℤ))
      (responseCalibrationWidth stage : ℤ) at he
    exact responseCalibration_physicalAnnulus_subset_retained
      (j := j) (stage := stage) (e := e) (Finset.mem_Ico.mp he).1 (Finset.mem_Ico.mp he).2 h

end QG.Scalar.Fields

import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeries

/-! Occupation weights for the original shell contacts. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private countRowCost from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBlock

/-- The two outer annihilation bounds cost one power of the occupation.
The middle cut contributes a separate square root of its cap. -/
theorem relativeEntry_wickShellSeriesCost_le (m cap : ℕ) (Mf Mh : ℝ) :
    relativeEntry_wickShellSeriesCost m cap Mf Mh ≤
      Real.sqrt ((cap : ℝ) + 1) * ((m : ℝ) + 2) *
        ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|) := by
  let P : ℝ := (2 * Real.pi)^3
  let D : ℝ := (Fintype.card (Spins 1) : ℝ) * P
  have hP : 0 < P := by dsimp [P]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hRow (n : ℕ) (M : ℝ) :
      countRowCost n M = Real.sqrt D * |M| * Real.sqrt ((n : ℝ) + 1) := by
    unfold countRowCost
    rw [← mul_assoc (Fintype.card (Spins 1) : ℝ)]
    change Real.sqrt (D * M^2 * ((n : ℝ) + 1)) = _
    rw [Real.sqrt_mul (by positivity : 0 ≤ D * M^2), Real.sqrt_mul hD, Real.sqrt_sq_eq_abs]
  have hm : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 2) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold relativeEntry_wickShellSeriesCost
  rw [hRow, hRow, Nat.cast_add, Nat.cast_one, add_assoc]
  norm_num only [one_add_one_eq_two]
  change P⁻¹ * (Real.sqrt ((cap : ℝ) + 1) *
    (Real.sqrt D * |Mf| * Real.sqrt ((m : ℝ) + 2)) *
    (Real.sqrt D * |Mh| * Real.sqrt ((m : ℝ) + 1))) ≤ _
  calc
    _ ≤ P⁻¹ * (Real.sqrt ((cap : ℝ) + 1) *
      (Real.sqrt D * |Mf| * Real.sqrt ((m : ℝ) + 2)) *
      (Real.sqrt D * |Mh| * Real.sqrt ((m : ℝ) + 2))) := by gcongr
    _ = _ := by
      calc
        _ = Real.sqrt ((cap : ℝ) + 1) * (Real.sqrt ((m : ℝ) + 2))^2 *
            (P⁻¹ * (Real.sqrt D)^2 * |Mf| * |Mh|) := by ring
        _ = _ := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hD]
          have hDP : P⁻¹ * D = (Fintype.card (Spins 1) : ℝ) := by
            dsimp [D]
            rw [mul_comm _ P, ← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul]
          rw [hDP]

/-- A common summable per-mode majorant controls each block after multiplying
by its explicit occupation weight. The bound holds for every finite
partial sum and for the full tail, with the same mode-dependent cost. -/
theorem relativeEntry_wickShellSeries_tail {H : Hilbert} {ι : Type*}
    (B : ι → Op H) (c : ι → ℂ) (p : ι → ℝ)
    (hp : Summable p) (W : ℝ)
    (hB : ∀ i, ‖c i‖ * ‖B i‖ ≤ W * p i) (s : Finset ι) :
    let row (i : ι) := c i • B i + (c i • B i).adjoint
    ‖(∑' i, row i) - ∑ i ∈ s, row i‖ ≤ 2 * W * (∑' i : {i // i ∉ s}, p i) := by
  classical
  intro row
  have hRow (i : ι) : ‖row i‖ ≤ (2 * W) * p i := by
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, norm_smul, ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB i) (by norm_num)
  have hSumNorm : Summable fun i => ‖row i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRow (hp.mul_left _)
  have hSum := hSumNorm.of_norm
  rw [← hSum.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  have hpSub : Summable fun i : {i // i ∉ s} => p i := hp.subtype _
  calc
    _ ≤ ∑' i : {i // i ∉ s}, ‖row i‖ := norm_tsum_le_tsum_norm (hSumNorm.subtype _)
    _ ≤ ∑' i : {i // i ∉ s}, (2 * W) * p i :=
      (hSumNorm.subtype _).tsum_le_tsum (fun i => hRow i) (hpSub.mul_left _)
    _ = _ := tsum_mul_left

open private wickShellSeriesAverage wickShellSeriesAverage_apply from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeries

/-- Applying the two ordered averages adds the square of the averaging
weight's L¹ norm to the same occupation-weighted tail bound. -/
theorem relativeEntry_wickShellSeries_orderedTail {H : Hilbert} {ι : Type*}
    (E Sq : Spectrum H) (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (B : ι → Op H) (c : ι → ℂ) (p : ι → ℝ) (hp : Summable p) (W : ℝ)
    (hB : ∀ i, ‖c i‖ * ‖B i‖ ≤ W * p i) (s : Finset ι) :
    let row (i : ι) := c i • B i + (c i • B i).adjoint
    let average := fun T => relativeEntry_countOrderedAverages E Sq wE wSq T hψ
    ‖average (∑' i, row i) - ∑ i ∈ s, average (row i)‖ ≤
      (∫ t, ‖ψ t‖)^2 * (2 * W * (∑' i : {i // i ∉ s}, p i)) := by
  intro row average
  let A := (wickShellSeriesAverage Sq wSq hψ).comp (wickShellSeriesAverage E wE hψ)
  have hA (T : Op H) : A T = average T := by
    change wickShellSeriesAverage Sq wSq hψ (wickShellSeriesAverage E wE hψ T) = _
    rw [wickShellSeriesAverage_apply, wickShellSeriesAverage_apply]
    rfl
  simp_rw [← hA]
  rw [← map_sum, ← map_sub, hA]
  exact (relativeEntry_countOrderedAverages_norm E Sq wE wSq _ hψ).trans
    (mul_le_mul_of_nonneg_left (relativeEntry_wickShellSeries_tail B c p hp W hB s)
      (sq_nonneg _))

end QG.Scalar.Fields

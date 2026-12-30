import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOriginalSector
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Physical contraction of a finite restriction of the five-leg Hilbert tensor. -/

noncomputable section
open scoped BigOperators Classical ENNReal InnerProductSpace
open MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

private theorem tensor_pair_le {I K E : Type*} [Fintype I] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : I → K → ℂ) (u : I → E) (v : K → E) :
    ‖∑ j, ∑ i, c i j * ⟪v j, u i⟫_ℂ‖ ≤
      Real.sqrt (∑ j, ∑ i, ‖c i j‖^2) *
        (Real.sqrt (∑ i, ‖u i‖^2) * Real.sqrt (∑ j, ‖v j‖^2)) := by
  classical
  let a (w : K × I) := ‖c w.2 w.1‖
  let b (w : K × I) := ‖u w.2‖ * ‖v w.1‖
  rw [← Fintype.sum_prod_type' (fun j i => c i j * ⟪v j, u i⟫_ℂ)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ w, a w * b w := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _)) (norm_nonneg _)
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ a b).trans_eq (by
      have hA : (∑ w, a w ^ 2) = ∑ j, ∑ i, ‖c i j‖^2 := Fintype.sum_prod_type _
      have hB : (∑ w, b w ^ 2) = (∑ i, ‖u i‖^2) * ∑ j, ‖v j‖^2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [b, mul_pow, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      rw [hA, hB, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)])

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)
  {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

/-- An ordered Hilbert tensor coefficient contracted with the actual divided
creator-left words. The creation and removal use the same middle total count. -/
def responseCalibrationWickTensorWord {k l : ℕ} (P : Fin k → J) (Q : Fin l → J)
    (m : ℕ) (r : ℝ) (c : ResponseCalibrationModeChoices dim P → ResponseCalibrationModeChoices dim Q → ℂ) : Op H :=
  ∑ b, ∑ a, c a b • (responseCalibrationCreateWord dim S e he ρ m r
    (responseCalibrationAssignedWord dim Q b)).comp
    (responseCalibrationCreateWord dim S e he ρ m r (responseCalibrationAssignedWord dim P a)).adjoint

variable (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))
  (hs : ∀ j (i : Fin (dim j)), ∀ᵐ p ∂volume, p ∉ band j → e (ρ ⟨j, i⟩) p = 0)
  (hd : ∀ j k, j ≠ k → Disjoint (band j) (band k))

include ho hs hd in
/-- The physical Wick tensor pairing costs its coefficient Hilbert norm
times the original annular endpoint count factors. The bound is uniform
in the number of finite modes and keeps arbitrary complementary spectators. -/
theorem responseCalibration_original_wick_tensor_le {k l : ℕ} (P : Fin k → J) (Q : Fin l → J)
    (m : ℕ) (r : ℝ) (c : ResponseCalibrationModeChoices dim P → ResponseCalibrationModeChoices dim Q → ℂ)
    (n n' : J → ℕ) (x y : H.E)
    (hmx : countNumberSector S (m + k) x = x) (hmy : countNumberSector S (m + l) y = y)
    (hnx : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x)
    (hny : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n' j : ℝ)} y = y) :
    ‖⟪y, responseCalibrationWickTensorWord dim S e he ρ P Q m r c x⟫_ℂ‖ ≤
      Real.sqrt (∑ b, ∑ a, ‖c a b‖^2) *
        ((Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖) *
          (Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2) * ‖y‖)) := by
  let U (a : ResponseCalibrationModeChoices dim P) :=
    (responseCalibrationCreateWord dim S e he ρ m r (responseCalibrationAssignedWord dim P a)).adjoint x
  let V (b : ResponseCalibrationModeChoices dim Q) :=
    (responseCalibrationCreateWord dim S e he ρ m r (responseCalibrationAssignedWord dim Q b)).adjoint y
  have hEq : ⟪y, responseCalibrationWickTensorWord dim S e he ρ P Q m r c x⟫_ℂ =
      ∑ b, ∑ a, c a b * ⟪V b, U a⟫_ℂ := by
    simp only [responseCalibrationWickTensorWord, sum_apply, inner_sum, smul_apply,
      ContinuousLinearMap.comp_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_left, V, U]
  have hx := responseCalibration_original_removal_array_le dim S e he ho ρ band hb hs hd P m r n x hmx hnx
  have hy := responseCalibration_original_removal_array_le dim S e he ho ρ band hb hs hd Q m r n' y hmy hny
  have hx' : Real.sqrt (∑ a, ‖U a‖^2) ≤ Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖ := by
    refine (Real.sqrt_le_sqrt hx).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hy' : Real.sqrt (∑ b, ‖V b‖^2) ≤ Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2) * ‖y‖ := by
    refine (Real.sqrt_le_sqrt hy).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [hEq]
  exact (tensor_pair_le c U V).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hx' hy' (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _))

/-- Restricting the measured coefficient error to any injective finite list
cannot increase its square sum. The five divisors in the measured symbol are
removed from its coefficients because the physical word supplies them. -/
theorem responseCalibration_five_remainder_tensor_le {I K L : Type*} [Fintype K] [Fintype L]
    (i : L × K ↪ I) (r : ℝ) (hr : 0 ≤ r) (f : I → ℂ) (ε : ℝ)
    (h : (∑' j, ENNReal.ofReal ((r^5 * ‖f j‖)^2)) ≤ ENNReal.ofReal (ε^2)) :
    (∑ b, ∑ a, ‖((r^5 : ℝ) : ℂ) * f (i (b,a))‖^2) ≤ ε^2 := by
  rw [← Fintype.sum_prod_type' (fun b a => ‖((r^5 : ℝ) : ℂ) * f (i (b,a))‖^2)]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr _)]
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have ht := (ENNReal.tsum_comp_le_tsum_of_injective i.injective
    (fun j => ENNReal.ofReal ((r^5 * ‖f j‖)^2))).trans h
  simpa only [Function.comp_apply, tsum_fintype] using ht

include ho hs hd in
/-- A finite restriction of the checked quintic Hilbert tensor remainder
acts between the original exact count sectors with the prescribed error
times the normalized endpoint count prices. The formula describes the
actual divided-word contraction for the measured error coefficients. -/
theorem responseCalibration_five_original_remainder_le {k l : ℕ} (P : Fin k → J) (Q : Fin l → J)
    (hdeg : k + l = 5) (m : ℕ) (r : ℝ) (hr : 0 < r)
    {I : Type*} (i : ResponseCalibrationModeChoices dim Q × ResponseCalibrationModeChoices dim P ↪ I)
    (f : I → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : (∑' j, ENNReal.ofReal ((r^5 * ‖f j‖)^2)) ≤ ENNReal.ofReal (ε^2))
    (n n' : J → ℕ) (x y : H.E)
    (hmx : countNumberSector S (m + k) x = x) (hmy : countNumberSector S (m + l) y = y)
    (hnx : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x)
    (hny : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n' j : ℝ)} y = y) :
    let c a b := ((r^(k+l) : ℝ) : ℂ) * f (i (b,a))
    ‖⟪y, responseCalibrationWickTensorWord dim S e he ρ P Q m r c x⟫_ℂ‖ ≤
      ε * ((Real.sqrt (∏ a, (n (P a) : ℝ) / r^2) * ‖x‖) *
        (Real.sqrt (∏ b, (n' (Q b) : ℝ) / r^2) * ‖y‖)) := by
  intro c
  have hC : (∑ b, ∑ a, ‖c a b‖^2) ≤ ε^2 := by
    dsimp only [c]
    rw [hdeg]
    exact responseCalibration_five_remainder_tensor_le i r hr.le f ε h
  have hC' := (Real.sqrt_le_sqrt hC).trans_eq (Real.sqrt_sq hε)
  exact (responseCalibration_original_wick_tensor_le dim S e he ho ρ band hb hs hd
    P Q m r c n n' x y hmx hmy hnx hny).trans (mul_le_mul_of_nonneg_right hC' (by positivity))

end QG.Scalar.Fields

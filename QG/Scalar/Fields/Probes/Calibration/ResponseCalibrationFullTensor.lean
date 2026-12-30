import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationIndexedRemoval
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTensorContraction

/-! Absolute convergence of the physical contraction over the whole mode list. -/

noncomputable section
open scoped BigOperators Classical ENNReal InnerProductSpace
open MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

private theorem full_tensor_pair_le {A B E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : B × A → ℂ) (u : A → E) (v : B → E) (ε X Y : ℝ) (hε : 0 ≤ ε)
    (hc : (∑' i, ENNReal.ofReal (‖c i‖^2)) ≤ ENNReal.ofReal (ε^2))
    (hu : Summable fun a => ‖u a‖^2) (hv : Summable fun b => ‖v b‖^2)
    (hX : (∑' a, ‖u a‖^2) ≤ X) (hY : (∑' b, ‖v b‖^2) ≤ Y) :
    let F (i : B × A) := c i * ⟪v i.1, u i.2⟫_ℂ
    (Summable fun i => ‖F i‖) ∧ ‖∑' i, F i‖ ≤ ε * (Real.sqrt X * Real.sqrt Y) := by
  classical
  intro F
  let a (w : B × A) := ‖c w‖
  let b (w : B × A) := ‖v w.1‖ * ‖u w.2‖
  have hu₀ : 0 ≤ ∑' j, ‖u j‖^2 := tsum_nonneg fun _ => sq_nonneg _
  have hv₀ : 0 ≤ ∑' j, ‖v j‖^2 := tsum_nonneg fun _ => sq_nonneg _
  have hV := hv.mul_of_nonneg hu (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hP : ∀ R : Finset (B × A), (∑ w ∈ R, ‖F w‖) ≤ ε * (Real.sqrt X * Real.sqrt Y) := by
    intro R
    have hC : (∑ w ∈ R, a w ^ 2) ≤ ε^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact (ENNReal.sum_le_tsum R).trans hc
    have hB : (∑ w ∈ R, b w ^ 2) ≤ X * Y := by
      simp only [b, mul_pow]
      refine (hV.sum_le_tsum R (fun i _ => by positivity)).trans ?_
      rw [← hv.tsum_mul_tsum hu hV]
      exact mul_comm Y X ▸ mul_le_mul hY hX hu₀ (hv₀.trans hY)
    calc
      _ ≤ ∑ w ∈ R, a w * b w := by
        apply Finset.sum_le_sum
        intro w _
        rw [show F w = c w * ⟪v w.1, u w.2⟫_ℂ from rfl, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt R a b).trans (by
        have hA := (Real.sqrt_le_sqrt hC).trans_eq (Real.sqrt_sq hε)
        have hB' := (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_mul (hu₀.trans hX) Y)
        exact mul_le_mul hA hB' (Real.sqrt_nonneg _) hε)
  have hN := summable_of_sum_le (fun (w : B × A) => norm_nonneg (F w)) hP
  exact ⟨hN, (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_of_sum_le hP)⟩

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*}
  {H : Hilbert} (S : Sectors H) (e : ∀ j, I j → Amp) (he : ∀ j a, Amplitude (e j a))
  (ho : ∀ a b : Σ j, I j, pairAmp (e a.1 a.2) (e b.1 b.2) = if a = b then 1 else 0)
  (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))
  (hs : ∀ j (a : I j), ∀ᵐ p ∂volume, p ∉ band j → e j a p = 0)
  (hd : ∀ j k, j ≠ k → Disjoint (band j) (band k))

/-- One creator-left matrix element with the literal indexed divided words. -/
def responseCalibrationIndexedWickTerm {k l : ℕ} (P : Fin k → J) (Q : Fin l → J)
    (m : ℕ) (r : ℝ) (c : (∀ i, I (Q i)) × (∀ i, I (P i)) → ℂ) (x y : H.E)
    (w : (∀ i, I (Q i)) × (∀ i, I (P i))) : ℂ :=
  let U := (responseCalibrationIndexedCreateWord S e he m r
    (List.ofFn fun i => ⟨P i, w.2 i⟩)).adjoint x
  let V := (responseCalibrationIndexedCreateWord S e he m r
    (List.ofFn fun i => ⟨Q i, w.1 i⟩)).adjoint y
  c w * ⟪V, U⟫_ℂ

include ho hs hd in
/-- The difference of the measured quintic tensors contracts absolutely
between the original exact endpoint sectors with the same dimension-free
count price as each finite restriction. -/
theorem responseCalibration_full_five_remainder_le {k l : ℕ} (P : Fin k → J) (Q : Fin l → J)
    (hdeg : k + l = 5) (m : ℕ) (r : ℝ) (hr : 0 < r)
    (f : (∀ i, I (Q i)) × (∀ i, I (P i)) → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : (∑' j, ENNReal.ofReal ((r^5 * ‖f j‖)^2)) ≤ ENNReal.ofReal (ε^2))
    (n n' : J → ℕ) (x y : H.E)
    (hmx : countNumberSector S (m+k) x = x) (hmy : countNumberSector S (m+l) y = y)
    (hnx : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x)
    (hny : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n' j : ℝ)} y = y) :
    let F := responseCalibrationIndexedWickTerm S e he P Q m r
      (fun w => ((r^(k+l) : ℝ) : ℂ) * f w) x y
    (Summable fun w => ‖F w‖) ∧ ‖∑' w, F w‖ ≤
      ε * ((Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖) *
        (Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2) * ‖y‖)) := by
  intro F
  let U (a : ∀ i, I (P i)) := (responseCalibrationIndexedCreateWord S e he m r
    (List.ofFn fun i => ⟨P i, a i⟩)).adjoint x
  let V (b : ∀ i, I (Q i)) := (responseCalibrationIndexedCreateWord S e he m r
    (List.ofFn fun i => ⟨Q i, b i⟩)).adjoint y
  have hx := responseCalibration_indexed_removal_array_le S e he ho band hb hs hd P m r n x hmx hnx
  have hy := responseCalibration_indexed_removal_array_le S e he ho band hb hs hd Q m r n' y hmy hny
  let c (w : (∀ i, I (Q i)) × (∀ i, I (P i))) := ((r^(k+l) : ℝ) : ℂ) * f w
  have hC : (∑' w, ENNReal.ofReal (‖c w‖^2)) ≤ ENNReal.ofReal (ε^2) := by
    simpa only [c, hdeg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr.le _)] using h
  have hF := full_tensor_pair_le c U V ε _ _ hε hC hx.1 hy.1 hx.2 hy.2
  simpa only [F, responseCalibrationIndexedWickTerm, c, U, V,
    Real.sqrt_mul (by positivity : 0 ≤ ∏ i, (n (P i) : ℝ) / r^2),
    Real.sqrt_mul (by positivity : 0 ≤ ∏ i, (n' (Q i) : ℝ) / r^2),
    Real.sqrt_sq (norm_nonneg _)] using hF

end QG.Scalar.Fields

import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoherentEstimate
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOriginalSector
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPhysicalMultiplicity

/-! The finite coherent main term and its Wick correction on the original sectors. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private flatten_inj from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOneSlot
open private calibrationMonomial from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoherentLadder

variable {J A : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)
  {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)
  (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))
  (hs : ∀ j (i : Fin (dim j)), ∀ᵐ p ∂volume, p ∉ band j → e (ρ ⟨j, i⟩) p = 0)
  (hd : ∀ j k, j ≠ k → Disjoint (band j) (band k))

include ho hs hd

set_option maxHeartbeats 1400000 in
/-- A finite projected quintic on the original exact sectors has the coherent
symbol price with the annular occupations enlarged only by their finite ranks
and slot multiplicities. The error is the divided Wick correction. -/
theorem responseCalibration_finite_wick_le {k l : ℕ} (hdeg : k + l = 5)
    (m : ℕ) {r M C : ℝ} (hr : 0 < r) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (B : Finset A) (coef : A → ℂ)
    (P : A → Fin k → Σ j, Fin (dim j)) (Q : A → Fin l → Σ j, Fin (dim j))
    (s : J → ℝ) (hS : ∀ j, 0 ≤ s j) (slot : Fin 5 → J)
    (nx ny : J → ℕ) (hscale : ∀ j, (nx j + 5 : ℕ) ≤ (M*r)^2) (x y : H.E)
    (hx : countNumberSector S (m+k) x = x) (hy : countNumberSector S (m+l) y = y)
    (hnx : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(nx j : ℝ)} x = x)
    (hny : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(ny j : ℝ)} y = y) :
    let p (a : A) := List.ofFn (P a)
    let q (a : A) := List.ofFn (Q a)
    let F (z : ∀ j, Fin (dim j) → ℂ) := ∑ a ∈ B, coef a *
      responseCalibrationDividedMonomial (fun j => Fin (dim j))
        (responseCalibrationWordCount dim (p a)) (responseCalibrationWordCount dim (q a)) r z
    let T (a : A) := (responseCalibrationCreateWord dim S e he ρ m r (q a)).comp
      (responseCalibrationCreateWord dim S e he ρ m r (p a)).adjoint
    (∀ z, ‖F z‖ ≤ C * ∏ i : Fin 5, Real.sqrt (s (slot i)) *
      Real.sqrt (responseCalibrationRadiusSq (z (slot i))) / r) →
    let L (j : J) := (Finset.univ.filter (fun i => slot i = j)).card
    ‖⟪y, (∑ a ∈ B, coef a • T a) x⟫_ℂ‖ ≤
      (C * Real.sqrt (∏ j, ((s j / r^2) * (nx j + dim j + L j : ℕ))^L j) +
        (∑ a ∈ B, ‖coef a‖) * (6 * M^5 / r^2)) * (‖x‖ * ‖y‖) := by
  classical
  intro p q F T hF L
  obtain ⟨R, u, hu, hRu, hnu, htu⟩ := responseCalibration_original_sector_expansion
    dim S e he ho ρ band hb hs hd (m+k) nx x hx hnx
  obtain ⟨U, v, hv, hUv, _, htv⟩ := responseCalibration_original_sector_expansion
    dim S e he ho ρ band hb hs hd (m+l) ny y hy hny
  let I (j : J) := Fin (dim j)
  let V := (relativeEntry_wickOccupationColumns S e he ho).V
  let AWord (a : A) := (responseCalibrationCreateWord dim S e he ρ (m+l) r (p a)).adjoint.comp
    (responseCalibrationCreateWord dim S e he ρ (m+k) r (q a))
  let Fₐ (a : A) (z : ∀ j, I j → ℂ) := responseCalibrationDividedMonomial I
    (responseCalibrationWordCount dim (p a)) (responseCalibrationWordCount dim (q a)) r z
  let G (z : ∀ j, I j → ℂ) := ⟪responseCalibrationJointAnalysis I U v z,
    responseCalibrationJointAnalysis I R u z⟫_ℂ
  let πd := ∏ j, Real.pi ^ dim j
  have hπ : 0 < πd := Finset.prod_pos fun j _ => pow_pos Real.pi_pos _
  have hG (a : A) : Integrable (fun z => Fₐ a z * G z) ∧
      (∫ z, Fₐ a z * G z) = (πd : ℂ) * ⟪y, AWord a x⟫_ℂ := by
    have h := responseCalibration_antiWord_span dim S e he ho ρ (m+k) (m+l)
      r (p a) (q a) R U u v hRu hUv htu htv
    simp only [hu, hv, ← Complex.ofReal_pow, ← Complex.ofReal_prod] at h
    exact h
  have hInt : (∫ z, F z * G z) = (πd : ℂ) * ⟪y, (∑ a ∈ B, coef a • AWord a) x⟫_ℂ := by
    simp only [F, Finset.sum_mul, mul_assoc, sum_apply, inner_sum, smul_apply, inner_smul_right]
    rw [integral_finsetSum _ (fun a _ => (hG a).1.const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, (hG a).2]
    ring
  have hMeas (a : A) : Measurable (Fₐ a) := by
    unfold Fₐ responseCalibrationDividedMonomial calibrationMonomial
    fun_prop
  have hMF : Measurable F := Finset.measurable_sum _ fun a _ => (hMeas a).const_mul _
  have hOrth : OrthogonalFamily ℂ (fun _ : ∀ j, Occupation (dim j) =>
      (relativeEntry_wickOccupationColumns S e he ho).rem.E)
      (fun a => V (responseCalibrationFlatten dim ρ a)) :=
    fun _ _ h => (relativeEntry_wickOccupationColumns S e he ho).orthogonal _ _ (fun e => h (flatten_inj dim ρ e))
  have hNx : ‖x‖^2 = ∑ a ∈ R, ‖u a‖^2 := hu ▸ hOrth.norm_sum u R
  have hNy : ‖y‖^2 = ∑ b ∈ U, ‖v b‖^2 := hv ▸ hOrth.norm_sum v U
  have hMain := responseCalibration_five_coherent_matrix_le I R U u v slot nx hnu s hS r C hC F hMF hF
  dsimp only [I] at hMain
  simp only [Fintype.card_fin] at hMain
  change ‖∫ z, F z * G z‖ ≤ πd * C *
    Real.sqrt (∏ j, ((s j / r^2) * (nx j + dim j + L j : ℕ))^L j) *
    Real.sqrt (∑ a ∈ R, ‖u a‖^2) * Real.sqrt (∑ b ∈ U, ‖v b‖^2) at hMain
  rw [hInt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le, ← hNx, ← hNy,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hMain
  have hMain' : ‖⟪y, (∑ a ∈ B, coef a • AWord a) x⟫_ℂ‖ ≤
      C * Real.sqrt (∏ j, ((s j / r^2) * (nx j + dim j + L j : ℕ))^L j) * (‖x‖ * ‖y‖) :=
    le_of_mul_le_mul_left (hMain.trans_eq (by ring)) hπ
  have hErr (a : A) : ‖⟪y, (AWord a - T a) x⟫_ℂ‖ ≤ 6 * M^5 / r^2 * (‖x‖ * ‖y‖) := by
    have hk : (p a).length = k := List.length_ofFn
    have hl : (q a).length = l := List.length_ofFn
    have h := responseCalibration_five_physical_order_multiplicity_le dim S e he ho ρ
      m r M hr hM (p a) (q a) (by rw [hk, hl, hdeg]) R U u v nx hnu hscale
      (by simpa only [hk] using hRu) (by simpa only [hl] using hUv)
      (by simpa only [hk] using htu) (by simpa only [hl] using htv)
    simp only [hu, hv, hk, hl] at h
    refine h.trans ?_
    have hdegree : (∑ j, ∑ i, (responseCalibrationWordCount dim (p a) j i +
        responseCalibrationWordCount dim (q a) j i)) = 5 :=
      (responseCalibration_word_degree dim _ _).trans (by rw [hk, hl, hdeg])
    have hPaired := responseCalibration_five_paired_slots_le_six I _ _ hdegree
    have hCoefficient : (responseCalibrationPairedSlots I (responseCalibrationWordCount dim (p a))
        (responseCalibrationWordCount dim (q a)) : ℝ) ≤ 6 := by
      exact_mod_cast hPaired
    rw [mul_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCoefficient
        (pow_nonneg (zero_le_one.trans hM) _)) (sq_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let K := ∑ a ∈ B, coef a • AWord a
  let E := ∑ a ∈ B, coef a • (T a - AWord a)
  have hK : (∑ a ∈ B, coef a • T a) = K + E := by
    simp only [K, E, smul_sub, Finset.sum_sub_distrib]
    abel
  have hError : ‖⟪y, E x⟫_ℂ‖ ≤
      (∑ a ∈ B, ‖coef a‖) * (6 * M^5 / r^2) * (‖x‖ * ‖y‖) := by
    simp only [E, sum_apply, inner_sum, smul_apply, inner_smul_right]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    rw [norm_mul, show T a - AWord a = -(AWord a - T a) by abel,
      neg_apply, inner_neg_right, norm_neg]
    exact mul_le_mul_of_nonneg_left (hErr a) (norm_nonneg _)
  rw [hK, add_apply, inner_add_right, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hMain' hError)

end QG.Scalar.Fields

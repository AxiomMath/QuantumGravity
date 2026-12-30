import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationWickWord
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMultiplicityMatrix

/-! Physical quintic Wick-order correction at the original occupation cuts. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private flatten_inj from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOneSlot

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)
  {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

/-- Two original physical divided words of degree five differ by the
contraction price on the original occupied endpoint, allowing arbitrary
repeated modes. Each word keeps its original intermediate total sectors. -/
theorem responseCalibration_five_physical_order_multiplicity_le
    (m : ℕ) (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M) (P Q : List (Σ j, Fin (dim j)))
    (hdeg : P.length + Q.length = 5)
    (R T : Finset (∀ k, Occupation (dim k)))
    (u v : (∀ k, Occupation (dim k)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (n : J → ℕ) (hn : ∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j) (hscale : ∀ j, (n j + 5 : ℕ) ≤ (M*r)^2)
    (ha : ∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m + P.length)
    (hb : ∀ b ∈ T, level (responseCalibrationFlatten dim ρ b) ≤ m + Q.length)
    (hu : ∀ a ∈ R, countNumberSector S (m + P.length)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a))
    (hv : ∀ b ∈ T, countNumberSector S (m + Q.length)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b)) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let x := ∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a)
    let y := ∑ b ∈ T, V (responseCalibrationFlatten dim ρ b) (v b)
    let AW := (responseCalibrationCreateWord dim S e he ρ (m + Q.length) r P).adjoint.comp
      (responseCalibrationCreateWord dim S e he ρ (m + P.length) r Q)
    let W := (responseCalibrationCreateWord dim S e he ρ m r Q).comp
      (responseCalibrationCreateWord dim S e he ρ m r P).adjoint
    ‖⟪y, (AW - W) x⟫_ℂ‖ ≤
      (M^5 * responseCalibrationPairedSlots (fun j => Fin (dim j))
        (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) / r^2) * (‖x‖ * ‖y‖) := by
  intro V x y AW W
  let p := responseCalibrationWordCount dim P
  let q := responseCalibrationWordCount dim Q
  let πd := ∏ k, (Real.pi : ℂ) ^ dim k
  have hGA := (responseCalibration_antiWord_span dim S e he ho ρ (m + P.length) (m + Q.length)
    r P Q R T u v ha hb hu hv).2
  have hGM := (responseCalibration_joint_divided_matrix (fun j => Fin (dim j)) R T u v p q r).2
  simp only [Fintype.card_fin] at hGM
  have hπ : πd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hA : (∑ b ∈ T, ∑ a ∈ R, responseCalibrationDividedEntry (fun j => Fin (dim j)) a b p q r *
        ⟪v b, u a⟫_ℂ) = ⟪y, AW x⟫_ℂ :=
    mul_left_cancel₀ hπ (hGM.symm.trans hGA)
  have hW : (∑ b ∈ T, ∑ a ∈ R, responseCalibrationWickEntry (fun j => Fin (dim j)) a b p q r *
        ⟪v b, u a⟫_ℂ) = ⟪y, W x⟫_ℂ :=
    responseCalibration_wickWord_span dim S e he ho ρ m r P Q R T u v ha hu
  have hOrth : OrthogonalFamily ℂ (fun _ : ∀ j, Occupation (dim j) =>
      (relativeEntry_wickOccupationColumns S e he ho).rem.E)
      (fun a => V (responseCalibrationFlatten dim ρ a)) :=
    fun _ _ h => (relativeEntry_wickOccupationColumns S e he ho).orthogonal _ _ (fun e => h (flatten_inj dim ρ e))
  have hx : ‖x‖^2 = ∑ a ∈ R, ‖u a‖^2 := hOrth.norm_sum u R
  have hy : ‖y‖^2 = ∑ b ∈ T, ‖v b‖^2 := hOrth.norm_sum v T
  have h := responseCalibration_five_order_multiplicity_matrix_le (fun j => Fin (dim j)) R T u v p q n hn
    ((responseCalibration_word_degree dim P Q).trans hdeg) r M hr hM hscale
  rw [← hx, ← hy, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  rw [sub_apply, inner_sub_right, ← hA, ← hW, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  exact h

end QG.Scalar.Fields

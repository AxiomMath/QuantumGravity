import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedFive
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredRemainder

/-! Apply the divided Hilbert tensor tail to the original Wick occupations. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private translated_joint_pair from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredRemainder

/-- The output coefficient and its restriction to a common translated list
on each input annulus. Basis indices and occupation labels are unchanged. -/
def responseCalibrationFiveTailOfOutput (c : Constants) (g : Space3 → ℝ) (b : Space3)
    (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool) (output : (Fin 5 → Amp) → ℂ)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (T : ∀ a, Finset (I a)) (a : ∀ i, I (responseCalibrationFiveScales t s i)) : ℂ :=
  let v := responseCalibrationFiveScales t s
  let f i := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
  let fp i := if a i ∈ T (v i) then f i else 0
  output (responseCalibrationDividedFiveColumns c g b r t s mark f) -
    output (responseCalibrationDividedFiveColumns c g b r t s mark fp)

/-- The finite-span error for any polarized output with a common column
bound has an absolutely convergent physical contraction. Both endpoint
annular count factors retain the original ordered occupations. -/
theorem responseCalibration_five_apply_tail_of_output (c : Constants)
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    (t : ℝ) (s : Fin 3 → ℝ) (hv : ∀ i, 0 < responseCalibrationFiveScales t s i)
    (mark : Fin 5 → Option Bool) (D : ℝ)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (ho : ∀ a, Orthonormal ℂ (e a)) (δ : ℝ) (hδ : 0 < δ)
    {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) (hdeg : k + l = 5) {H : Hilbert} (S : Sectors H) :
    let J := ResponseCalibrationFiveAnnuli t s
    let v := responseCalibrationFiveAnnulus t s
    let B (a : J) := responseCalibrationBand a.val
    let hB (a : J) : MeasurableSet (B a) := measurableSet_Ico.preimage measurable_norm
    let P (i : Fin k) := v (ω (.inr i))
    let Q (i : Fin l) := v (ω (.inl i))
    (∀ a b : J, a ≠ b → Disjoint (B a) (B b)) →
    ∃ T : ∀ a, Finset (I a), ∀ (output : (Fin 5 → Amp) → ℂ),
      (∀ y, (∀ i, Amplitude (y i)) → ‖output y‖ ≤ D * ∏ i, normAmp (y i)) →
      ∀ (b : Space3) (r : ℝ), 0 < r →
      ∀ (m : ℕ) (n n' : J → ℕ) (x y : H.E),
      countNumberSector S (m+k) x = x → countNumberSector S (m+l) y = y →
      (∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P {(n a : ℝ)} x = x) →
      (∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P {(n' a : ℝ)} y = y) →
      let f (a : J) (i : I a.val) := responseCalibrationTranslate (-b) (frameRep (e a.val i))
      let hf (a : J) (i : I a.val) :=
        responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e a.val i))
      let E := responseCalibrationFiveSlotEquiv (t := t) (s := s) (I := I) ω
      let F := responseCalibrationFiveTailOfOutput c g b r t s mark output e T
      let C := responseCalibrationIndexedWickTerm S f hf P Q m r
        (fun w => ((r^(k+l) : ℝ) : ℂ) * F (E w)) x y
      (Summable fun w => ‖C w‖) ∧ ‖∑' w, C w‖ ≤
        δ * ((Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖) *
          (Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2) * ‖y‖)) := by
  classical
  intro J v B hB P Q hd
  let decJ : DecidableEq J := Classical.decEq J
  obtain ⟨T, hT⟩ := responseCalibration_five_uniform_tensor_approx_of_output c hg hG hgi t s hv mark D e ho
    (ε := ENNReal.ofReal (δ^2)) (ENNReal.ofReal_pos.mpr (pow_pos hδ _))
  refine ⟨T, fun output hOut b r hr m n n' x y hx hy hnx hny => ?_⟩
  intro f hf E F C
  have hF : (∑' w, ENNReal.ofReal ((r^5 * ‖F (E w)‖)^2)) ≤ ENNReal.ofReal (δ^2) := by
    calc
      _ = ∑' a, ENNReal.ofReal ((r^5 * ‖F a‖)^2) :=
        E.tsum_eq (fun a => ENNReal.ofReal ((r^5 * ‖F a‖)^2))
      _ ≤ _ := (hT output hOut b r hr).le
  have hfo := translated_joint_pair B hd (fun a => e a.val) (fun a => ho a.val) b
  have hfs (a : J) (i : I a.val) : ∀ᵐ p ∂volume, p ∉ B a → f a i p = 0 :=
    responseCalibration_translate_support (-b) (e a.val i)
  exact @responseCalibration_full_five_remainder_le J inferInstance decJ (fun a => I a.val)
    H S f hf hfo B hB hfs hd k l P Q hdeg m r hr (fun w => F (E w)) δ hδ.le hF n n' x y hx hy hnx hny

end QG.Scalar.Fields

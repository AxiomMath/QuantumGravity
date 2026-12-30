import QG.Scalar.Measurements.Area.Exterior.Budget

/-! A fixed radial correction and its estimate on the moment kernels. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Measurements.Area.Exterior

open private slotKernel_norm slotKernel_continuous slotTaylor_separate slotResidual_measurable
  from QG.Scalar.Measurements.Area.Exterior.Line
open private interiorPiece interiorPiece_integrable from QG.Scalar.Measurements.Area.Exterior.Cutoff
open private correctionScale from QG.Scalar.Measurements.Area.Exterior.Spectrum
open private expTerm from QG.Scalar.Measurements.Area.Traces.ScalarPhase

private theorem slotKernel_mul_integrable (odd : Bool) (x : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun p => f p * slotKernel odd x p) (Ioi 0) := by
  have hC : Continuous (fun p : ℝ => slotKernel odd x p) :=
    (slotKernel_continuous odd).comp (continuous_const.prodMk continuous_id)
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hC.aestronglyMeasurable)
  exact ae_of_all _ fun p => by
    change ‖f p * slotKernel odd x p‖ ≤ ‖f p‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (slotKernel_norm odd x p) (norm_nonneg _)).trans_eq (mul_one _)

private theorem slotTaylor_mul_integrable (odd : Bool) (n : ℕ) (x : ℝ) {f : ℝ → ℝ}
    (hf : ∀ m < n, IntegrableOn (fun p : ℝ => p^m*f p) (Ioi 0)) :
    IntegrableOn (fun p => f p * slotTaylor odd n x p) (Ioi 0) := by
  have hPoint (p : ℝ) : f p * slotTaylor odd n x p = ∑ m ∈ Finset.range n,
      (slotProjection odd (expTerm Complex.I m)*x^m)*(p^m*f p) := by
    rw [slotTaylor_separate, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp_rw [hPoint]
  exact integrable_finsetSum _ fun m hm => (hf m (Finset.mem_range.mp hm)).const_mul _

/-- If the input moments vanish, every Taylor subtraction through those
moments leaves exactly the same compact correction. -/
theorem slotResidual_eq_zeroOrder (odd : Bool) (n : ℕ) {f : ℝ → ℝ}
    (hfI : IntegrableOn f (Ioi 0))
    (hfMom : ∀ m < n, IntegrableOn (fun p : ℝ => p^m*f p) (Ioi 0))
    (hfZero : ∀ m < n, (∫ p in Ioi (0 : ℝ), p^m*f p) = 0) :
    slotResidual odd n f = slotResidual odd 0 f := by
  funext x
  unfold slotResidual
  have hEq (p : ℝ) : f p * slotTaylor odd n x p = ∑ m ∈ Finset.range n,
      (slotProjection odd (expTerm Complex.I m)*x^m)*(p^m*f p) := by
    rw [slotTaylor_separate, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hZero (p : ℝ) : slotTaylor odd 0 x p = 0 := by simp [slotTaylor]
  simp only [hZero, sub_zero]
  simp_rw [mul_sub]
  rw [integral_sub (slotKernel_mul_integrable odd x hfI) (slotTaylor_mul_integrable odd n x hfMom)]
  rw [sub_eq_self]
  simp_rw [hEq]
  rw [integral_finsetSum _ fun m hm => (hfMom m (Finset.mem_range.mp hm)).const_mul _]
  apply Finset.sum_eq_zero
  intro m hm
  rw [integral_const_mul, hfZero m (Finset.mem_range.mp hm), mul_zero]

/-- The corrected real white coefficient in physical radial measure `dp`.
Order zero leaves the input sine or cosine packet unmodified. A fixed
positive order is used on scalar degrees above the infrared mask order. -/
def correctedPacket (R : ℝ) (odd : Bool) (n : ℕ) (q : ℝ → ℝ) (p : ℝ) : ℝ :=
  q p - lineCorrection odd (compactCorrection R (slotResidual odd n fun p => Real.sqrt p*q p)) p

/-- The original amplitude and its compact correction have identical pairings
against the real Fourier slot of every admissible measured offset. -/
theorem correctedPacket_exact (R : ℝ) (hR : 0 ≤ R) (odd : Bool) (n : ℕ)
    {q g : ℝ → ℝ} (hq : Measurable q) (hqI : IntegrableOn (fun p => Real.sqrt p*q p) (Ioi 0))
    (hqM : ∀ m < n, IntegrableOn (fun p : ℝ => p^m*(Real.sqrt p*q p)) (Ioi 0))
    (hqW : IntegrableOn (fun p : ℝ => ‖Real.sqrt p*q p‖*(p^n*Real.exp (R*p))) (Ioi 0))
    (hg : Integrable g) (hgL : MemLp g 2 volume) (hgS : ∀ x ∉ Icc (-R) R, g x = 0)
    (hgM : ∀ m < n, Integrable (fun x : ℝ => x^m*g x))
    (hgZ : ∀ m < n, (∫ x : ℝ, x^m*g x) = 0) :
    (∫ p in Ioi (0 : ℝ), correctedPacket R odd n q p *
      (Real.sqrt p * fourierSlot odd g p)) = 0 := by
  have h := lineCorrection_exact (odd := odd) (f := fun p => Real.sqrt p*q p) hR (Real.continuous_sqrt.measurable.mul hq) hqI hqM hqW hg hgL hgS hgM hgZ
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p _
  unfold correctedPacket
  ring

/-- The same fixed order-zero correction gains the factorial budget at
any order where the input moments vanish. A fixed positive order gains
its own remainder estimate without imposing momentum moment conditions. -/
theorem correctedPacket_weighted_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (odd : Bool) (n r : ℕ) (q : ℝ → ℝ), Measurable q →
      IntegrableOn (fun p => Real.sqrt p*q p) (Ioi 0) →
      IntegrableOn (fun p : ℝ => ‖Real.sqrt p*q p‖*(p^r*Real.exp (R*p))) (Ioi 0) →
      (n = r ∨ (n = 0 ∧ ∀ m < r,
        IntegrableOn (fun p : ℝ => p^m*(Real.sqrt p*q p)) (Ioi 0) ∧
        (∫ p in Ioi (0 : ℝ), p^m*(Real.sqrt p*q p)) = 0)) →
      let G (p : ℝ) := (1+p)*(correctedPacket R odd n q p - q p)^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*(R^r/(r.factorial : ℝ)*
          (∫ p in Ioi (0 : ℝ), ‖Real.sqrt p*q p‖*(p^r*Real.exp (R*p))))^2 := by
  obtain ⟨C,hC,hB⟩ := slotResidual_correction_weighted_bound R hR
  refine ⟨C,hC,?_⟩
  intro odd n r q hq hI hW hn
  have hRemainder : slotResidual odd n (fun p => Real.sqrt p*q p) =
      slotResidual odd r (fun p => Real.sqrt p*q p) := by
    rcases hn with rfl | ⟨rfl, hm⟩
    · rfl
    · exact (slotResidual_eq_zeroOrder odd r hI (fun m hm' => (hm m hm').1)
        (fun m hm' => (hm m hm').2)).symm
  have hP (p : ℝ) : (correctedPacket R odd n q p-q p)^2 =
      lineCorrection odd (compactCorrection R (slotResidual odd r fun p => Real.sqrt p*q p)) p^2 := by
    rw [correctedPacket, hRemainder]
    ring
  simpa only [hP] using hB odd r (fun p => Real.sqrt p*q p) (Real.continuous_sqrt.measurable.mul hq) hW

end QG.Scalar.Measurements.Area.Exterior

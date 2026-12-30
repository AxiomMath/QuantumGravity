import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredIndices
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiniteLeading

/-! The coherent symbol of the retained physical coefficients. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private modeMeasure from QG.Boson.Removal.Modes
open private coordinateProbe from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateFive
open private pairSlot fiveOutput from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS
open private orientedFiveColumn from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedFive
open private cubicValue_smul from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel

private theorem measured_amplitude_sum {ι : Type*} (R : Finset ι) (f : ι → Amp)
    (h : ∀ i ∈ R, Amplitude (f i)) : Amplitude (∑ i ∈ R, f i) := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert a R ha ih =>
    rw [Finset.sum_insert ha]
    exact amplitude_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private def measuredScalar (out : Bool) (z : ℂ) : ℂ := if out then conj z else z

private theorem measured_probe_sum {I : Fin 5 → Type*} [∀ i, Fintype (I i)]
    (out : Fin 5 → Bool) (e : ∀ i, I i → Amp) (z : ∀ i, I i → ℂ)
    (q : Fin 5 → Space3 × Component) (i : Fin 5) :
    coordinateProbe out (fun i => ∑ a, z i a • e i a) q i =
      ∑ a, measuredScalar (out i) (z i a) *
        (if out i then conj (e i a (q i).1 (q i).2) else e i a (q i).1 (q i).2) := by
  cases h : out i <;> simp [coordinateProbe, h, measuredScalar, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul]

/-- Taking coherent combinations of the retained basis modes gives exactly
the finite Wick symbol. Absolute integrability comes from the same five
incident columns used in the full Cartesian identification. -/
theorem responseCalibration_orientedFive_finite_symbol
    (c : Constants) (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1) {g : Space3 → ℝ} (hg : Measurable g)
    (b : Space3) {r t : ℝ} (hr : r ≠ 0) (ht : 0 < t) (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i)
    (out : Fin 5 → Bool) (hout : out 0 = true) (hin : out 1 = false) (mark : Fin 5 → Option Bool)
    {I : Fin 5 → Type*} [∀ i, Fintype (I i)]
    (e : ∀ i, I i → Amp) (he : ∀ i a, Amplitude (e i a)) (z : ∀ i, I i → ℂ) :
    responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark (fun i => ∑ a, z i a • e i a) =
      ∑ a : ∀ i, I i, responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark (fun i => e i (a i)) *
        ∏ i, measuredScalar (out i) (z i (a i)) := by
  let K (q : Fin 5 → Space3 × Component) := responseCalibrationOrientedFiveOutput c j ρ μ s out
    (fun i => responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
      (pairSlot i) (mark i) b (q i).2 (q i).1)
  let m := Measure.pi (fun _ : Fin 5 => modeMeasure)
  let f (i : Fin 5) := ∑ a, z i a • e i a
  have hAmp (i : Fin 5) : Amplitude (f i) :=
    measured_amplitude_sum Finset.univ _ fun a _ => amplitude_smul _ (he i a)
  have hBase (a : ∀ i, I i) := responseCalibration_fiveCoordinate_eq_value c j hρ hμ hρ₁ hμ₁ hg hr ht
    s hs out hout hin mark b (fun i => e i (a i)) (fun i => he i (a i))
  have hF := responseCalibration_fiveCoordinate_eq_value c j hρ hμ hρ₁ hμ₁ hg hr ht
    s hs out hout hin mark b f hAmp
  rw [← hF.2]
  let B (a : ∀ i, I i) (q : Fin 5 → Space3 × Component) :=
    K q * ∏ i, coordinateProbe out (fun i => e i (a i)) q i
  let Z (a : ∀ i, I i) := ∏ i, measuredScalar (out i) (z i (a i))
  have hExp (q : Fin 5 → Space3 × Component) :
      K q * (∏ i, coordinateProbe out f q i) = ∑ a, B a q * Z a := by
    simp_rw [show ∀ i, coordinateProbe out f q i = _ from measured_probe_sum out e z q]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [B, Z, coordinateProbe]
    rw [Finset.prod_mul_distrib]
    ring
  change (∫ q, K q * (∏ i, coordinateProbe out f q i) ∂m) = _
  simp_rw [hExp]
  rw [integral_finsetSum _ (fun a _ => (show Integrable (B a) m from (hBase a).1).mul_const (Z a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_const, show (∫ q, B a q ∂m) = _ from (hBase a).2]

/-- The actual coefficient multiplying the divided Wick words is independent
of the nonzero divisor. The five powers are spent exactly at the five legs. -/
theorem responseCalibration_orientedFive_divisor_cancel
    (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (b : Space3) {r : ℝ} (hr : r ≠ 0)
    (t : ℝ) (s : Fin 3 → ℝ) (out : Fin 5 → Bool) (mark : Fin 5 → Option Bool) (f : Fin 5 → Amp) :
    responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark f * (r : ℂ)^5 =
      responseCalibrationOrientedFiveValue c j ρ μ g b 1 t s out mark f := by
  simp only [responseCalibrationOrientedFiveValue, responseCalibrationOrientedFiveOutput, fiveOutput,
    orientedFiveColumn, responseCalibrationDividedFiveColumns,
    show pairSlot 0 = true from rfl, show pairSlot 1 = true from rfl,
    show pairSlot 2 = false from rfl, show pairSlot 3 = false from rfl,
    show pairSlot 4 = false from rfl, Bool.false_eq_true, ite_true, ite_false]
  generalize h : responseCalibrationDividedLeg c g = A
  have hA (a : ℝ) (o : Option Bool) (p : Bool) (f : Amp) :
      A a r o p b f = ((r⁻¹ : ℝ) : ℂ) • A a 1 o p b f := by
    rw [← h]
    exact responseCalibration_dividedLeg_scale c g a r o p b f
  simp only [hA, pair_smul_left, pair_smul_right,
    responseCalibration_commutingBranch_smul, cubicValue_smul, Complex.ofReal_inv,
    map_inv₀, Complex.conj_ofReal, ite_self]
  have hNonzero : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp

end QG.Scalar.Fields

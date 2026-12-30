import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

/-! The bounded diagonal ordered slack data on the original Fock space. -/

noncomputable section
open MeasureTheory Set QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private trialSoftSymbol trialSoftSymbol_borel trialSoftSymbol_bound softLambda
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements

private theorem trialOrderedRead_borel {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) : IsBoundedBorel (trialSoftSymbol B ∘ f) :=
  ⟨(trialSoftSymbol_borel hB).1.comp hf, B, fun z => trialSoftSymbol_bound hB (f z)⟩

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (q r h : ℝ)

/-- A bounded real function of the joint selected measurements. The
same physical sector realization supplies every one of these operators. -/
def trialOrderedRead (f : ℝ × ℝ × ℝ → ℝ) (B : ℝ) : Op x.H :=
  ((trialOrderedMeasurement (c := c) F j q r h).spectral (realizedSectors x)).bounded
    (trialSoftSymbol B ∘ f)

variable {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)

include hf hB in
theorem trialOrderedRead_wave (bound : ∀ n (k : Shell n),
    |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B) (n : ℕ) (v : x.H.E) :
    x.F.wave n (trialOrderedRead x F j q r h f B v) =ᵐ[volume] fun k =>
      (f ((trialOrderedMeasurement (c := c) F j q r h).value n k) : ℂ) • x.F.wave n v k := by
  filter_upwards [(trialOrderedMeasurement (c := c) F j q r h).spectral_bounded
    (realizedSectors x) (trialOrderedRead_borel hf hB) n v] with k hk
  change x.F.wave n (trialOrderedRead x F j q r h f B v) k = _ at hk
  rw [hk]
  have h := abs_le.mp (bound n k)
  simp only [Function.comp_apply, trialSoftSymbol, min_eq_left h.2, max_eq_right h.1]
  rfl

include hf hB in
theorem trialOrderedRead_selfAdjoint :
    IsSelfAdjoint (trialOrderedRead x F j q r h f B) := by
  change (trialOrderedRead x F j q r h f B).adjoint = _
  rw [trialOrderedRead, boundedAdj _ (trialOrderedRead_borel hf hB)]
  congr 1
  funext y
  exact Complex.conj_ofReal _

include hf hB in
theorem trialOrderedRead_norm :
    ‖trialOrderedRead x F j q r h f B‖ ≤ B :=
  boundedNorm _ (trialOrderedRead_borel hf hB) hB (fun z => trialSoftSymbol_bound hB (f z))

include hf hB in
theorem trialOrderedRead_charge (bound : ∀ n (k : Shell n),
    |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B)
    (V : Set Four) (hV : MeasurableSet V) :
    Commute (trialOrderedRead x F j q r h f B) (x.F.charge.P V) := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  let T := trialOrderedRead x F j q r h f B
  let P := x.F.charge.P V
  filter_upwards [trialOrderedRead_wave x F j q r h hf hB bound n (P v),
    trialOrderedRead_wave x F j q r h hf hB bound n v,
    x.F.particles V hV n (T v), x.F.particles V hV n v] with k hTP hT hPT hP
  change x.F.wave n (T (P v)) k = x.F.wave n (P (T v)) k
  rw [hTP,hPT,hP,hT]
  split_ifs <;> simp

include hf hB in
theorem trialOrderedRead_free (bound : ∀ n (k : Shell n),
    |f ((trialOrderedMeasurement (c := c) F j q r h).value n k)| ≤ B) (t : ℝ) :
    Commute (trialOrderedRead x F j q r h f B) (x.F.free t : Op x.H) := by
  apply QG.Scalar.Fields.bounded_commutes_of_events x.F.energy
  · intro V hV
    rw [x.F.totalEnergy _ hV]
    exact trialOrderedRead_charge x F j q r h hf hB bound _ (measurable_fst hV)
  · exact forwardBB c.hbar t

private theorem trialOrderedAngle_measurable (a : ℝ) : Measurable (trialOrderedMeasuredAngle a) := by
  unfold trialOrderedMeasuredAngle
  exact (Real.smoothTransition.continuous.measurable.comp (by fun_prop)).const_mul _

theorem trialOrderedSineSymbol_measurable (a : ℝ) : Measurable (trialOrderedSineSymbol a) :=
  Real.measurable_sin.comp (trialOrderedAngle_measurable a)

theorem trialOrderedCosineSymbol_measurable (a : ℝ) : Measurable (trialOrderedCosineSymbol a) :=
  Real.measurable_cos.comp (trialOrderedAngle_measurable a)

theorem trialOrderedDefectSymbol_measurable (a h : ℝ) : Measurable (trialOrderedDefectSymbol a h) :=
  Real.smoothTransition.continuous.measurable.comp (by
    fun_prop)

theorem trialOrderedSubtractionSymbol_measurable (a : ℝ) : Measurable (trialOrderedSubtractionSymbol a) :=
  Real.smoothTransition.continuous.measurable.comp (by
    fun_prop)

theorem trialOrderedLengthSymbol_measurable (a h : ℝ) : Measurable (trialOrderedLengthSymbol a h) := by
  unfold trialOrderedLengthSymbol
  fun_prop

/-- The two trigonometric readings have the exact same physical angle
on all occupations, and their squared operators sum to the identity. -/
theorem trialOrderedTrig_identity (a : ℝ) :
    trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1 ^ 2 +
      trialOrderedRead x F j q r h (trialOrderedCosineSymbol a) 1 ^ 2 = 1 := by
  let J := trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1
  let K := trialOrderedRead x F j q r h (trialOrderedCosineSymbol a) 1
  have hJ := trialOrderedRead_wave x F j q r h (trialOrderedSineSymbol_measurable a) zero_le_one
    (fun _ z => Real.abs_sin_le_one (trialOrderedMeasuredAngle a ((trialOrderedMeasurement (c := c) F j q r h).value _ z)))
  have hK := trialOrderedRead_wave x F j q r h (trialOrderedCosineSymbol_measurable a) zero_le_one
    (fun _ z => Real.abs_cos_le_one (trialOrderedMeasuredAngle a ((trialOrderedMeasurement (c := c) F j q r h).value _ z)))
  ext v : 1
  apply wave_extensionality x.F
  intro n
  filter_upwards [hJ n (J v), hJ n v, hK n (K v), hK n v, (realizedSectors x).wave_add n (J (J v)) (K (K v))]
    with k hJJ hJv hKK hKv hAdd
  change x.F.wave n (J (J v) + K (K v)) k = x.F.wave n v k
  change x.F.wave n (J (J v) + K (K v)) k = x.F.wave n (J (J v)) k + x.F.wave n (K (K v)) k at hAdd
  change x.F.wave n (J (J v)) k = _ at hJJ
  change x.F.wave n (K (K v)) k = _ at hKK
  rw [hAdd,hJJ,hKK,hJv,hKv,smul_smul,smul_smul,← add_smul]
  rw [← pow_two, ← pow_two, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    trialOrderedSineSymbol, trialOrderedCosineSymbol, Real.sin_sq_add_cos_sq, Complex.ofReal_one,
    one_smul]

end QG.Scalar.Scattering

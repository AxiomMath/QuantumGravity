import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountMass
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Physical count slices as Hilbert vectors on the original active and
inactive Cartesian product, with the exact count-event norm. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialAnnularSpinAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

/-- Exact labelled annular product measure before any momentum chart. -/
def trialAnnularMeasure (V : Set Space3) (p q : ℕ) : Measure (Shell p × Shell q) :=
  (volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q))

private def trialAnnularVector {p q : ℕ} (w : Sector (p+q)) (z : Shell p × Shell q) :
    EuclideanSpace ℂ (Spins p × Spins q) :=
  WithLp.toLp 2 (trialAnnularRestrict w z)

private theorem trialAnnularVector_memLp {V : Set Space3} {p q : ℕ}
    {w : Sector (p+q)} (hw : SymmetricSector w) :
    MemLp (trialAnnularVector w) 2 (trialAnnularMeasure V p q) := by
  apply (EuclideanSpace.equiv (Spins p × Spins q) ℂ).symm.toContinuousLinearMap.comp_memLp'
  apply MemLp.of_eval
  intro i
  unfold trialAnnularRestrict
  have h := ((hw.1 (Fin.append i.1 i.2)).comp_measurePreserving
    (fin_append_volume_preserving (V := Space3) p q)).const_mul
      (Real.sqrt ((p+q).choose p : ℝ) : ℂ)
  exact h.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)

/-- Restrict to the active-first pattern with its Bose factor and keep
the full two spin lists in the coefficient fibre. -/
def trialAnnularInput {V : Set Space3} {p q : ℕ} {w : Sector (p+q)} (hw : SymmetricSector w) :
    Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q) :=
  (trialAnnularVector_memLp hw).toLp _

theorem trialAnnularInput_ae_eq {V : Set Space3} {p q : ℕ} {w : Sector (p+q)}
    (hw : SymmetricSector w) (i : Spins p × Spins q) :
    (fun z => trialAnnularInput (V := V) hw z i) =ᵐ[trialAnnularMeasure V p q]
      fun z => trialAnnularRestrict w z i :=
  (trialAnnularVector_memLp (V := V) hw).coeFn_toLp.mono fun _ h => congrArg (· i) h

private theorem trialAnnularInput_norm_sq_integral {V : Set Space3} {p q : ℕ}
    {w : Sector (p+q)} (hw : SymmetricSector w) :
    ‖trialAnnularInput (V := V) hw‖ ^ 2 =
      ∫ z, ‖trialAnnularVector w z‖ ^ 2 ∂trialAnnularMeasure V p q := by
  let u := trialAnnularInput (V := V) hw
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have h' : (∫ z, ((‖u z‖ ^ 2 : ℝ) : ℂ) ∂trialAnnularMeasure V p q) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hi
  rw [integral_complex_ofReal] at h'
  refine (Complex.ofReal_injective h').symm.trans (integral_congr_ae ?_)
  filter_upwards [(trialAnnularVector_memLp (V := V) hw).coeFn_toLp] with z hz
  exact congrArg (fun v => ‖v‖ ^ 2) hz

private theorem trialAnnularVector_density {p q : ℕ} (w : Sector (p+q)) (z : Shell p × Shell q) :
    ENNReal.ofReal (‖trialAnnularVector w z‖ ^ 2) =
      trialSectorDensity
        (fun k i => (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * w k i) (Fin.append z.1 z.2) := by
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  unfold trialSectorDensity
  rw [← (trialAnnularSpinAppend p q).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- The squared Hilbert norm of the labelled input is the mass of the
entire active-count event in the given symmetric sector. -/
theorem trialAnnularInput_norm_sq {V : Set Space3} (hV : MeasurableSet V) {p q : ℕ}
    {w : Sector (p+q)} (hw : SymmetricSector w) :
    ‖trialAnnularInput (V := V) hw‖ ^ 2 =
      (Boson.sectorMass w).real (trialActiveCountEvent V (p+q) p) := by
  rw [trialAnnularInput_norm_sq_integral hw, measureReal_def, Boson.sectorMass,
    withDensity_apply _ (trialActiveCountEvent_measurable hV (p+q) p),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      ((trialAnnularVector_memLp (V := V) hw).aestronglyMeasurable.norm.pow 2)]
  apply congrArg ENNReal.toReal
  simp_rw [trialAnnularVector_density]
  rw [trialAnnularMeasure, ← trialAnnularAppend_sector_norm hV hw]
  apply lintegral_congr
  intro z
  unfold trialSectorDensity
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end QG.Scalar.Scattering

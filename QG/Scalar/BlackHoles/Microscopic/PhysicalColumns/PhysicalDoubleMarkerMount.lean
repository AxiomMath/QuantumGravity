import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSecondaryMarker
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMountedFillingParity

/-! Mount the secondary triple before the literal flat shifted primary and the common cut. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

open BodyPlacement (Supported nearestScale markerBand RotationSinglet)
open BandFockProduct (InRegion SplitTest join join_support)
open PhysicalFillingGeometry (scale markerWindow)
open PhysicalFillingLevelReads (Input)
open PhysicalFillingCentreCut (cut cut_supported)
open PhysicalNormalizedFilling (join_singlet cut_singlet marker_singlet)
open PhysicalSecondaryMarker (Triple)
open PhysicalLocalizedFillingPrice (momentumBudget windowWidth)
open PhysicalCopyTrueMarker (dilation referenceRadius referenceScale)
open PhysicalFillingJoinReads (Fill Marker)
open PhysicalMountedFillingParity (phase_of_support flat_marker_sign centre_cut_sign)
open private joinOn from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMarkerLaw
open private scalar_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingCutGraph
open private splitSum splitReads from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingJoinReads
open private band_full band_empty from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads
open private sum_parts band_statistics from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads
open private markerWindow_open from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGeometry
open private frequency_continuous from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private coherent_product_action sign_coherentInverse from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedBodyActions
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

variable {c : Constants} {x : Realized c} {b : BH.Radius} {p : Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

/-- The actual physical frequency region of the second triple. -/
def secondaryRegion (c : Constants) (m : ℝ) : Set Space3 :=
  {k | Body.secondMarker (nearestScale m) (frequency c k)}

def primaryRegion (c : Constants) (q : ℕ) : Set Space3 :=
  {k | frequency c k ∈ markerWindow q}

theorem secondary_measurable : MeasurableSet (secondaryRegion c m) := by
  unfold secondaryRegion Body.secondMarker
  exact measurableSet_le ((frequency_continuous c).sub continuous_const).abs.measurable
    measurable_const

/-- Numerical inputs for exactly the old quarter-width cut. -/
structure Room (A : Input x p m τ rate count ext bound) : Prop where
  guard : referenceRadius A.q τ ≤ (20 * referenceScale A.q ^ (3/4:ℝ))⁻¹
  τ_le : τ ≤ 1/8
  separate : ∀ h, Body.secondMarker (nearestScale m) h → Body.marker (nearestScale m) true h = 0
  budget : windowWidth m τ + (nearestScale m)^(-1 + 4*τ/5:ℝ) ≤ momentumBudget A.q τ

variable (A : Input x p m τ rate count ext bound) (R : Room A)
  (S : Triple x (nearestScale m) τ)

theorem fill_outside (u : A.shell.coefficients) :
    InRegion x (secondaryRegion c m)ᶜ (A.shell.install u) := by
  intro n
  refine (A.shell.support u n).mono fun k hk σ hn i hi => ?_
  change Body.secondMarker (nearestScale m) (frequency c (k i)) at hi
  have hSec : frequency c (k i) ∈ markerBand (scale A.q) :=
    Or.inr (by rwa [A.scale_eq])
  have hf := (hk σ hn).2.1 i
  rw [← A.scale_eq] at hf
  exact (A.bands.separates _ hSec).not_ge hf.1

theorem secondary_inside : InRegion x (secondaryRegion c m) S.vector :=
  fun n => (S.supported n).mono fun _ hk σ hσ i => ((hk σ hσ).2.1 i).1

def residual (u : A.shell.coefficients) : x.H.E :=
  join secondary_measurable (fill_outside A u) (secondary_inside S)

def SecondaryRead (c : Constants) (m τ : ℝ) (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  n = 3 ∧ (∀ i, Body.secondMarker (nearestScale m) (frequency c (k i)) ∧ σ i = sc) ∧
    ‖Body.momentum c k‖ ≤ (nearestScale m)^(-1 + 4*τ/5:ℝ)

def PrimaryRead (c : Constants) (q : ℕ) (τ : ℝ) (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  n = 3 ∧ (∀ i, frequency c (k i) ∈ markerWindow q ∧ σ i = sc) ∧
    ‖Body.momentum c k‖ ≤ (scale q)^(-1+τ:ℝ)

def FillingRead (c : Constants) (p : Body.Calibration b) (m τ : ℝ) (degree n : ℕ) (k : Shell n) : Prop :=
  n = degree ∧ (∀ j, frequency c (k j) ∈ Body.filling (nearestScale m)) ∧
  |Body.energy c k - PhysicalLargeFilling.target p m| < windowWidth m τ ∧
    ‖Body.momentum c k‖ < windowWidth m τ

theorem residual_support (u : A.shell.coefficients) :
    Supported x (residual A S u) (SplitTest
      (fun n k _ => FillingRead c p m τ A.shell.degree n k) (SecondaryRead c m τ)) :=
  join_support secondary_measurable (fill_outside A u) (secondary_inside S) (A.shell.support u)
    S.supported

theorem residual_norm (u : A.shell.coefficients) : ‖residual A S u‖ = ‖u‖ := by
  rw [residual, PhysicalMaskedFillingProduct.join_norm, S.norm_eq, A.shell.install.norm_map, mul_one]

include R in
theorem residual_momentum (u : A.shell.coefficients) :
    Supported x (residual A S u) (fun _ k _ => ‖Body.momentum c k‖ ≤ momentumBudget A.q τ) := by
  intro n
  refine (residual_support A S u n).mono fun k hk σ hn => ?_
  obtain ⟨l, j, e, hF, hS⟩ := hk σ hn
  have hP := congrArg (c.length • ·) (splitSum e k)
  change Body.momentum c k = _ at hP
  rw [smul_add] at hP
  change Body.momentum c k = Body.momentum c (k ∘ e ∘ Sum.inl) +
    Body.momentum c (k ∘ e ∘ Sum.inr) at hP
  rw [hP]
  exact (norm_add_le _ _).trans ((add_le_add hF.2.2.2.le hS.2.2).trans R.budget)

include R in
theorem primary_supported : Supported x A.marker (PrimaryRead c A.q τ) := by
  intro n
  by_cases hn : n = 3
  · subst n
    filter_upwards [A.marker_wave] with k hk σ hσ
    obtain ⟨hs, hP, hF⟩ := FlatMarkerPhysical.coefficient_support c A.bands.pos R.τ_le
      (le_refl (1:ℝ)) R.guard (by rwa [← hk])
    exact ⟨rfl, fun i => ⟨hF i, congrFun hs i⟩, by simpa only [one_mul, Body.momentum] using hP.le⟩
  · filter_upwards [A.marker_off n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

include R in
theorem primary_inside : InRegion x (primaryRegion c A.q) A.marker :=
  fun n => (primary_supported A R n).mono fun _ hk σ hσ i => ((hk σ hσ).2.1 i).1

include R in
theorem residual_outside (u : A.shell.coefficients) :
    InRegion x (primaryRegion c A.q)ᶜ (residual A S u) := by
  intro n
  refine (residual_support A S u n).mono fun k hk σ hσ i hi => ?_
  obtain ⟨l, j, e, hF, hS⟩ := hk σ hσ
  obtain ⟨t | t, rfl⟩ := e.surjective i
  · have hh := (PhysicalFillingGeometry.markerWindow_subset A.q) hi
    have hf := hF.2.1 t
    rw [← A.scale_eq] at hf
    exact (A.bands.separates _ hh).not_ge hf.1
  · have hs := (hS.2.1 t).1
    have hP : Body.marker (scale A.q) true (frequency c (k (e (.inr t)))) ≠ 0 := hi
    rw [A.scale_eq] at hP
    exact hP (R.separate _ hs)

private theorem primary_measurable_pos : MeasurableSet (primaryRegion c A.q) :=
  (markerWindow_open A.bands.pos).measurableSet.preimage
    (frequency_continuous c).measurable

def marked (u : A.shell.coefficients) : x.H.E :=
  join (primary_measurable_pos A) (residual_outside A R S u) (primary_inside A R)

def markedSupport (c : Constants) (p : Body.Calibration b) (m τ : ℝ) (q degree : ℕ) :
    ∀ n, Shell n → Spins n → Prop :=
  SplitTest (SplitTest (fun n k _ => FillingRead c p m τ degree n k)
    (SecondaryRead c m τ)) (PrimaryRead c q τ)

theorem marked_support (u : A.shell.coefficients) :
    Supported x (marked A R S u) (markedSupport c p m τ A.q A.shell.degree) :=
  join_support (primary_measurable_pos A) (residual_outside A R S u) (primary_inside A R)
    (residual_support A S u) (primary_supported A R)

theorem marked_norm (hMarker : ‖A.marker‖ = 1) (u : A.shell.coefficients) : ‖marked A R S u‖ = ‖u‖ := by
  rw [marked, PhysicalMaskedFillingProduct.join_norm, residual_norm, hMarker, mul_one]

/-- The normalized two-marker wave has the same cut and the same factor eight. -/
def column (u : A.shell.coefficients) : x.H.E :=
  (8 : ℂ) • cut x (momentumBudget A.q τ) (marked A R S u)

theorem column_norm (u : A.shell.coefficients) : ‖column A R S u‖ = ‖u‖ := by
  unfold column marked
  rw [PhysicalFillingMarkerLaw.normalized_join A.bands.pos τ R.guard (primary_measurable_pos A)
    (residual_outside A R S u) (primary_inside A R) A.marker_wave A.marker_off
    (residual_momentum A R S u), residual_norm]

theorem quarter_pos : 0 < momentumBudget A.q τ := by
  have hD := PhysicalCopyTrueMarker.dilation_pos A.bands.pos
  have hq : 0 < (A.q : ℝ) := Nat.cast_pos.mpr A.bands.pos
  have hρ : 0 < referenceRadius A.q τ := by unfold referenceRadius referenceScale; positivity
  exact div_pos (mul_pos hD hρ) (by norm_num)

theorem column_support (u : A.shell.coefficients) :
    Supported x (column A R S u) (fun n k σ =>
      markedSupport c p m τ A.q A.shell.degree n k σ ∧
        ‖Body.momentum c k‖ < momentumBudget A.q τ) :=
  scalar_support x (cut_supported x (quarter_pos A) (marked_support A R S u)) 8

/-- The uncut Bose product preserves the six-marker occupied degree and
the whole-energy cap used for integrable Cartesian position coefficients. -/
theorem residual_energy (u : A.shell.coefficients) :
    Supported x (residual A S u) (fun n k _ => n = A.shell.degree + 3 ∧
      Body.energy c k ≤ PhysicalLargeFilling.target p m + windowWidth m τ +
        3 * ((nearestScale m)^(-3/5:ℝ) + (nearestScale m)^(-3/5:ℝ)/30)) := by
  have hf : Supported x (A.shell.install u) (fun n k _ => n = A.shell.degree ∧
      Body.energy c k ≤ PhysicalLargeFilling.target p m + windowWidth m τ) :=
    fun n => (A.shell.support u n).mono fun _ hk σ hσ =>
      ⟨(hk σ hσ).1, by linarith [lt_of_abs_lt (hk σ hσ).2.2.1]⟩
  exact PhysicalMaskedFillingProduct.join_energy_support secondary_measurable
    (fill_outside A u) (secondary_inside S) hf S.energy_supported

theorem marked_energy (u : A.shell.coefficients) :
    Supported x (marked A R S u) (fun n k _ => n = A.shell.degree + 3 + 3 ∧
      Body.energy c k ≤ PhysicalLargeFilling.target p m + windowWidth m τ +
        3 * ((nearestScale m)^(-3/5:ℝ) + (nearestScale m)^(-3/5:ℝ)/30) +
        3 * (scale A.q)^(-2/5:ℝ)) := by
  have hPrim := PhysicalMaskedFillingMarker.marker_energy x A.bands R.τ_le
    A.marker_wave A.marker_off R.guard
  exact PhysicalMaskedFillingProduct.join_energy_support (primary_measurable_pos A)
    (residual_outside A R S u) (primary_inside A R) (residual_energy A S u) hPrim

theorem cut_energy (u : A.shell.coefficients) :
    Supported x (cut x (momentumBudget A.q τ) (marked A R S u))
      (fun n k _ => n = A.shell.degree + 3 + 3 ∧
       Body.energy c k ≤ PhysicalLargeFilling.target p m + windowWidth m τ +
        3 * ((nearestScale m)^(-3/5:ℝ) + (nearestScale m)^(-3/5:ℝ)/30) +
        3 * (scale A.q)^(-2/5:ℝ)) :=
  fun n => (cut_supported x (quarter_pos A) (marked_energy A R S u) n).mono fun _ hk σ hs =>
    (hk σ hs).1

end QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

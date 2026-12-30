import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier

/-! Pointwise meaning of the Cartesian realization of the annular restriction. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel
open private spectatorChart spectatorChart_preserving spectatorChartEquiv
  annularSpectator_restrict annularSpectatorRestriction annularSpectatorRestriction_preserving
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier

variable {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ)

local notation "μ" => Measure.prod (trialAnnularSpectators V q) (volume : Measure (Shell p))
local notation "A" => Prod.snd ⁻¹' trialLegSet V p
local notation "ν" => Measure.prod (trialAnnularSpectators V q) (volume.restrict (trialLegSet V p))

private theorem annularSpectatorRestriction_ae
    (u : Lp (EuclideanSpace ℂ (Spins p)) 2 ν) :
    (annularSpectatorRestriction V p q u : _ → _) =ᵐ[Measure.restrict μ A] u :=
  Lp.coeFn_compMeasurePreserving u (annularSpectatorRestriction_preserving V p q)

/-- In the Cartesian coordinates the original inactive spin is retained,
and a tuple outside the active annulus has zero amplitude. -/
theorem trialAnnularCarrier_ae_eq
    (u : Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q)) :
    ∀ᵐ z ∂μ, ∀ d : Spins p,
      trialAnnularCarrier hV p q u z d =
        Set.indicator A (fun y => u (y.2,y.1.1) (d,y.1.2)) z := by
  let f := trialSpinFlattenEquiv (trialAnnularMeasure V p q) u
  let w := spectatorChartEquiv V p q f
  let r := annularSpectatorRestriction V p q w
  have hA : MeasurableSet (A : Set ((Shell q × Spins q) × Shell p)) := measurable_snd (trialLegSet_measurable hV p)
  have hr := annularSpectatorRestriction_ae p q w
  have hw : (w : _ → _) =ᵐ[ν] fun z => f (spectatorChart p q z) :=
    Lp.coeFn_compMeasurePreserving f (spectatorChart_preserving V p q)
  have hf := (spectatorChart_preserving V p q).quasiMeasurePreserving.ae
    (trialSpinFlattenEquiv_ae_eq (trialAnnularMeasure V p q) u)
  have hu : ∀ᵐ z ∂ν, ∀ d, w z d = u (z.2,z.1.1) (d,z.1.2) := by
    filter_upwards [hw, hf] with z h₁ h₂ d
    rw [h₁]
    exact congrArg (fun v : EuclideanSpace ℂ (Spins p) => v d) h₂
  have hfilter : ae (Measure.restrict μ A) = ae ν :=
    congrArg ae (annularSpectator_restrict V p q)
  have hr' : ∀ᵐ z ∂ν, r z = w z :=
    hfilter ▸ hr
  have hru' : ∀ᵐ z ∂ν, ∀ d, r z d = u (z.2,z.1.1) (d,z.1.2) := by
    filter_upwards [hr', hu] with z hz hzu d
    exact congrArg (fun w : EuclideanSpace ℂ (Spins p) => w d) hz |>.trans (hzu d)
  have hru : ∀ᵐ z ∂(Measure.restrict μ A), ∀ d, r z d = u (z.2,z.1.1) (d,z.1.2) :=
    hfilter.symm ▸ hru'
  filter_upwards [trialLpZeroExtension_ae_eq hA r, (ae_restrict_iff' hA).mp hru]
    with z hz hzu d
  change trialLpZeroExtension hA r z d = _
  rw [hz]
  by_cases h : z ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact hzu h d
  · simp only [indicator_of_notMem h, PiLp.zero_apply]

end QG.Scalar.Scattering

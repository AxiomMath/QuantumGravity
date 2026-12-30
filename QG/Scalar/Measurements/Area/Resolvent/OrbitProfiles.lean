import QG.Scalar.Measurements.Area.Resolvent.Transfer
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv

/-! The signed logit frequency labels and the corresponding line profiles. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Area.Resolvent

open private fockLogitPhase from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private measure_ac_volume volume_ac from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private test_radius from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
open private physicalEquiv_apply from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitPhysicalTomita
open private areaOrbit_support areaMonopoleLogitShift_support
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

/-- The compact real test translated with the modular time convention. -/
def shiftLogitTest (q : AreaMonopoleLogitTest) (r : ℝ) : AreaMonopoleLogitTest :=
  ⟨areaMonopoleLogitShift q.1 r,
    by
      obtain ⟨_, hR⟩ := test_radius q
      exact areaOrbit_support (areaMonopoleLogitShift_support hR r),
    q.2.2.comp (contDiff_id.add contDiff_const)⟩

/-- The scalar real displacement represented by the compact logit test. -/
def scalarLogitTestLabel (B : FlatInverse e H I) (t : ℝ) (q : AreaMonopoleLogitTest) :
    areaMonopolePhysicalLogitRealSpan B t :=
  ⟨areaMonopolePhysicalLogitTest B t q, subset_closure (Submodule.subset_span (mem_range_self q))⟩

/-- The scalar orbit from `scalarOrbitLabels`, read in the completed logit space. -/
def scalarOrbitFrequency (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    Option (Bool × ℝ) → Lp ℂ 2 (areaMonopoleLogitMeasure c)
  | none => (areaMonopoleLogitPhysicalEquiv B t).symm (u : AreaMonopoleOneBody B t)
  | some (false, r) => (areaMonopoleLogitPhysicalEquiv B t).symm (areaMonopoleFockRealOrbit B t u r)
  | some (true, r) => (areaMonopoleLogitPhysicalEquiv B t).symm
      (areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u r))

/-- Frequency multiplier for the displacement and the two signed orbits. -/
def scalarOrbitMultiplier : Option (Bool × ℝ) → ℝ → ℂ
  | none => fun _ => 1
  | some (false, r) => fockLogitPhase r
  | some (true, r) => fun p => (areaMonopoleLogitHalf p : ℂ) * fockLogitPhase r p

/-- The affine line profile for the displacement, interior orbit, or exterior orbit. -/
def chiralOrbitTimeProfile (I : Band) (q : ℝ → ℝ) : Option (Bool × ℝ) → ℝ → ℝ
  | none => areaInteriorLogitProfile I.A I.B q
  | some (false, r) => areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift q r)
  | some (true, r) => areaReflectedLogitProfile I.A I.B (areaMonopoleLogitShift q r)

/-- Positive physical frequency representative of the corresponding line profile. -/
def chiralOrbitFrequencyProfile (c : Constants) (I : Band) (q : ℝ → ℝ)
    (i : Option (Bool × ℝ)) (p : ℝ) : ℂ :=
  (Real.sqrt (2*p/c.hbar) : ℂ) * transform1 (chiralOrbitTimeProfile I q i) p

/-- Both signed orbits act by their declared multipliers, on the original
logit-frequency Lebesgue measure. -/
theorem scalarOrbitFrequency_ae (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (i : Option (Bool × ℝ)) :
    (scalarOrbitFrequency B t u i : ℝ → ℂ) =ᵐ[volume]
      fun p => scalarOrbitMultiplier i p * scalarOrbitFrequency B t u none p := by
  cases i with
  | none => exact ae_of_all _ fun p => (one_mul _).symm
  | some br =>
    rcases br with ⟨b, r⟩
    cases b
    · exact areaMonopoleFockRealOrbit_ae B t u r
    · exact areaMonopoleFockComplementOrbit_ae B t u r

@[simp] theorem scalarOrbitFrequency_test_none (B : FlatInverse e H I) (t : ℝ)
    (q : AreaMonopoleLogitTest) :
    scalarOrbitFrequency B t (scalarLogitTestLabel B t q) none = areaMonopoleLogitTestFrequency c q :=
  (LinearIsometryEquiv.symm_apply_eq _).mpr (physicalEquiv_apply B t q).symm

/-- The interior translated label is the Fourier transform of the translated
test in the logit space. -/
theorem scalarOrbitFrequency_test_interior (B : FlatInverse e H I) (t : ℝ)
    (q : AreaMonopoleLogitTest) (r : ℝ) :
    scalarOrbitFrequency B t (scalarLogitTestLabel B t q) (some (false, r)) =
      areaMonopoleLogitTestFrequency c (shiftLogitTest q r) := by
  apply Lp.ext
  apply (measure_ac_volume c).ae_eq
  have hq : Integrable q.1 := q.2.2.continuous.integrable_of_hasCompactSupport q.2.1
  filter_upwards [scalarOrbitFrequency_ae B t (scalarLogitTestLabel B t q) (some (false, r)),
    (volume_ac c).ae_eq (areaMonopoleLogitTestFrequency_ae c q),
    (volume_ac c).ae_eq (areaMonopoleLogitTestFrequency_ae c (shiftLogitTest q r))] with p h hp hpr
  rw [h, scalarOrbitFrequency_test_none, hp, hpr]
  exact (areaMonopoleLogitShift_fourier hq r p).symm

end QG.Scalar.Measurements.Area.Resolvent

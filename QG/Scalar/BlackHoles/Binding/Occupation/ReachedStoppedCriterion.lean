import QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedColumns

/-! Exact stopped comparison on the successful part of the full reached analysis. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open scoped Classical InnerProductSpace
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn QG.Canonical.ReachedInverse

namespace QG.Scalar.Binding.ReachedStoppedCriterion

open ReachedAppliedAssembly (StoppedOnSuccess VacancyIntertwiner)
open private successfulProjection successfulProjection_eq successful_read vacancyPull reached prior
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B} {R : ℝ}
  [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]
  {i l : Bool} {ε : ℝ}

private abbrev H := ReachedPressureEvents.hilbert a R

/-- The full reached analysis followed by the successful label projection,
whose labels already select both vacancy flags. -/
def successfulAnalysis (S : OnInputs a) (i l : Bool) (ε : ℝ) :
    x.H.E →L[ℂ] (H (a := a) (R := R)).E :=
  (successfulProjection (a := a) (R := R) i l ε).comp (reached S).toContinuousLinearMap

private theorem analysis_read (S : OnInputs a) (v : x.H.E) :
    ReachedPositiveAnalysis.read a R (successfulAnalysis (R := R) S i l ε v)
      =ᵐ[sectionMeasure a R] fun p =>
        fibreTest a (labelAt (Body.mark l * R^3) p)
          (ReachedPressureEvents.successfulEvent (B := B) R i ε)
          (coefficient a R false (x.J v) p) := by
  change ReachedPositiveAnalysis.read a R (successfulProjection (a := a) (R := R) i l ε (reached S v))
    =ᵐ[sectionMeasure a R] _
  filter_upwards [ReachedPressureEvents.labelResolution_labels a R (Body.mark l * R^3)
    _ (ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε) (reached S v),
    ReachedPositiveAnalysis.completeRead a R
      (ReachedPositiveAnalysis.ReleasedSections.ofCommonMeasure a R S) v] with p hp hv
  exact hp.trans (congrArg (fibreTest a _ _) hv)

open QG.Scalar.Microscopic.ProtectedColumns renaming relative → stoppedRelative

/-- The coefficient criterion is equivalent to equality on the whole successful
carrier, with the stopped analysis obtained by precomposition. -/
theorem stoppedOnSuccess_iff_analysis (S : OnInputs a) :
    StoppedOnSuccess (a := a) (R := R) i l ε ↔
      successfulAnalysis (R := R) S i l ε = (successfulAnalysis (R := R) S i l ε).comp (unitaryOp (stoppedRelative f)) := by
  have hStopped (v : x.H.E) :
      ReachedPositiveAnalysis.read a R (successfulAnalysis (R := R) S i l ε (stoppedRelative f v))
        =ᵐ[sectionMeasure a R] fun p =>
          fibreTest a (labelAt (Body.mark l * R^3) p)
            (ReachedPressureEvents.successfulEvent (B := B) R i ε)
            (coefficient a R false (f.stopped v) p) := by
    simpa only [stoppedRelative, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using analysis_read (i := i) (l := l) (ε := ε) S (stoppedRelative f v)
  constructor
  · intro h
    ext v
    apply successfulProjection_eq
    exact Lp.ext ((analysis_read S v).trans ((h v).trans (hStopped v).symm))
  · intro h v
    have hv := DFunLike.congr_fun h v
    change successfulAnalysis (R := R) S i l ε v = successfulAnalysis (R := R) S i l ε (stoppedRelative f v) at hv
    have hRead : ReachedPositiveAnalysis.read a R (successfulAnalysis (R := R) S i l ε v)
        =ᵐ[sectionMeasure a R]
        ReachedPositiveAnalysis.read a R (successfulAnalysis (R := R) S i l ε (stoppedRelative f v)) := by
      rw [hv]
    exact (analysis_read S v).symm.trans (hRead.trans (hStopped v))

private theorem adjoint_unitary {H : Hilbert} (U : Unitary H H) :
    (unitaryOp U).adjoint = unitaryOp U.symm := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  change ⟪U.symm v, u⟫_ℂ = ⟪v, U u⟫_ℂ
  rw [← U.inner_map_map (U.symm v) u, U.apply_symm_apply]

private theorem analysis_eq_iff_adjoint_fixed {H L : Hilbert} (K : Between H L) (W : Unitary H H) :
    K = K.comp (unitaryOp W) ↔ ∀ z, W (K.adjoint z) = K.adjoint z := by
  constructor
  · intro h z
    have hAdj := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, adjoint_unitary] at hAdj
    have hz : K.adjoint z = W.symm (K.adjoint z) := DFunLike.congr_fun hAdj z
    simpa only [W.apply_symm_apply] using congrArg (fun u => W u) hz
  · intro h
    have hAdj : K.adjoint = (unitaryOp W.symm).comp K.adjoint := by
      ext z
      change K.adjoint z = W.symm (K.adjoint z)
      simpa only [W.symm_apply_apply] using congrArg (fun u => W.symm u) (h z)
    simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_unitary, LinearIsometryEquiv.symm_symm] using
      congrArg ContinuousLinearMap.adjoint hAdj

/-- Exact stopped comparison holds if and only if the relative unitary fixes
every vector in the adjoint range of the successful analysis. -/
theorem stoppedOnSuccess_iff_adjoint_range (S : OnInputs a) :
    StoppedOnSuccess (a := a) (R := R) i l ε ↔
      ∀ z, stoppedRelative f ((successfulAnalysis (R := R) S i l ε).adjoint z) =
        (successfulAnalysis (R := R) S i l ε).adjoint z :=
  (stoppedOnSuccess_iff_analysis (R := R) S).trans (analysis_eq_iff_adjoint_fixed _ _)

/-- The physical complement and incident-vacuum test before the successful
projection gives the same analysis under the vacancy intertwining law. -/
theorem successfulAnalysis_eq_physical (S : OnInputs a) {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (hVac : VacancyIntertwiner split l) :
    successfulAnalysis (R := R) S i l ε =
      (successfulProjection (a := a) (R := R) i l ε).comp
        ((split.left.pull (a.read.vac - outer x.o x.o)).comp (reached S).toContinuousLinearMap) := by
  ext v
  apply successfulProjection_eq
  apply Lp.ext
  change ReachedPositiveAnalysis.read a R (successfulProjection (a := a) (R := R) i l ε (reached S v)) =ᵐ[sectionMeasure a R]
    ReachedPositiveAnalysis.read a R (successfulProjection (a := a) (R := R) i l ε (vacancyPull split (reached S v)))
  exact (ReachedPressureEvents.labelResolution_labels a R (Body.mark l * R^3) _
    (ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε) (reached S v)).trans
    (successful_read (i := i) (ε := ε) split hVac (reached S v)).symm

/-- Under the physical vacancy identification, the coefficient criterion
is exactly the equality of the two auxiliary operators in the pressure order. -/
theorem stoppedOnSuccess_iff_physical (S : OnInputs a) {aux : Hilbert}
    (split : Split x.H aux (H (a := a) (R := R))) (hVac : VacancyIntertwiner split l) :
    StoppedOnSuccess (a := a) (R := R) i l ε ↔
      (successfulProjection (a := a) (R := R) i l ε).comp
          ((vacancyPull split).comp (reached S).toContinuousLinearMap) =
        (successfulProjection (a := a) (R := R) i l ε).comp
          ((vacancyPull split).comp (prior S).toContinuousLinearMap) := by
  rw [stoppedOnSuccess_iff_analysis (R := R) S, successfulAnalysis_eq_physical S split hVac]
  rfl

set_option maxHeartbeats 800000 in
/-- The adjoint applies the successful projection first, then returns through
the adjoint of the full reached embedding. -/
theorem successfulAnalysis_adjoint (S : OnInputs a) :
    (successfulAnalysis (R := R) S i l ε).adjoint =
      (reached S).toContinuousLinearMap.adjoint.comp (successfulProjection (a := a) (R := R) i l ε) := by
  have hP : IsSelfAdjoint (successfulProjection (a := a) (R := R) i l ε) :=
    (ReachedPressureEvents.labelResolution a R (Body.mark l * R^3)).symm _
      (ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε)
  rw [successfulAnalysis, ContinuousLinearMap.adjoint_comp, hP.adjoint_eq]

/-- An exceptional operator suffices if it kills every successful return and
its kernel is pointwise fixed by the relative unitary. -/
theorem stoppedOnSuccess_of_exceptional_kernel (S : OnInputs a) (E : Op x.H)
    (hSupport : E.comp (successfulAnalysis (R := R) S i l ε).adjoint = 0)
    (hFix : ∀ v, E v = 0 → stoppedRelative f v = v) :
    StoppedOnSuccess (a := a) (R := R) i l ε := by
  apply (stoppedOnSuccess_iff_adjoint_range (R := R) S).mpr
  intro z
  exact hFix _ (DFunLike.congr_fun hSupport z)

open QG.Scalar.Microscopic
open QG.Scalar.Microscopic.PhysicalClockFactor (Q image PlacementInputs)
open QG.Scalar.Microscopic.ProtectedColumns (tail tested_return_fixed)

/-- The exact physical support sufficient for the stopped comparison.
The old vector must carry zero angle on every dyad. The remaining vector
must belong to the complement of the clock and both emission banks. -/
theorem stoppedOnSuccess_of_return_support (S : OnInputs a)
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : QG.Canonical.BH.IdleLaw.Table B}
    {Src : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs Src}
    (A : PhysicalClockFactor.Inputs E f) (P : PlacementInputs A M T)
    (hSupport : ∀ z, ∃ old rest : x.H.E,
      (successfulAnalysis (R := R) S i l ε).adjoint z = old + rest ∧
      P.oldImage.image old = old ∧ (∀ j, tail A T j (f.occupied old) = 0) ∧
      (∀ j, Q A j (f.occupied rest) = 0 ∧ (image A j).adjoint (f.occupied rest) = 0) ∧
      (∀ k j, E.source.level k j rest = 0) ∧
      (∀ k j, (RadialEmissionBank.physicalLevels Src true).level k j rest = 0)) :
    StoppedOnSuccess (a := a) (R := R) i l ε := by
  apply (stoppedOnSuccess_iff_adjoint_range (R := R) S).mpr
  rw [successfulAnalysis_adjoint (R := R) S] at hSupport ⊢
  intro z
  exact (tested_return_fixed A P (successfulProjection (a := a) (R := R) i l ε)
    (reached (R := R) S).toContinuousLinearMap.adjoint hSupport z).1

private theorem source_rest_zero {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : QG.Canonical.BH.IdleLaw.Table B}
    {Src : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs Src}
    (A : PhysicalClockFactor.Inputs E f) (P : PlacementInputs A M T) (v : x.H.E) (j : ℕ) :
    Q A j (f.occupied (v - P.oldImage.image v)) = 0 := by
  have hs := (P.oldImage.original (f.occupied v)).mapL (Q A j)
  rw [f.occupied.symm_apply_apply] at hs
  have hsum : HasSum (fun k => Q A j (Q A k (f.occupied v))) (Q A j (Q A j (f.occupied v))) := by
    apply hasSum_single j
    intro k hk
    simpa only [mul_apply_eq_comp, zero_apply] using
      DFunLike.congr_fun (A.apart hk.symm) (f.occupied v)
  have hp := DFunLike.congr_fun (A.defect j).sourceProjection.isIdempotentElem (f.occupied v)
  have he := hs.unique hsum
  change Q A j (Q A j (f.occupied v)) = Q A j (f.occupied v) at hp
  rw [map_sub, map_sub, he, hp, sub_self]

/-- Choose the old return by the installed old-image projection. Its
complement has no clock source component by the strong dyad sum. -/
theorem stoppedOnSuccess_of_projected_return_support (S : OnInputs a)
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : QG.Canonical.BH.IdleLaw.Table B}
    {Src : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs Src}
    (A : PhysicalClockFactor.Inputs E f) (P : PlacementInputs A M T)
    (hSupport : ∀ z,
      let v := (successfulAnalysis (R := R) S i l ε).adjoint z
      let old := P.oldImage.image v
      let rest := v - old
      (∀ j, tail A T j (f.occupied old) = 0) ∧
      (∀ j, (image A j).adjoint (f.occupied rest) = 0) ∧
      (∀ k j, E.source.level k j rest = 0) ∧
      (∀ k j, (RadialEmissionBank.physicalLevels Src true).level k j rest = 0)) :
    StoppedOnSuccess (a := a) (R := R) i l ε := by
  refine stoppedOnSuccess_of_return_support S A P fun z => ?_
  let v := (successfulAnalysis (R := R) S i l ε).adjoint z
  let old := P.oldImage.image v
  let rest := v - old
  obtain ⟨hTail, hImage, hSource, hTarget⟩ := hSupport z
  have hOld : P.oldImage.image old = old := DFunLike.congr_fun P.oldImage.projection.2 v
  have hSplit : v = old + rest := by
    change v = old + (v - old)
    abel
  exact ⟨old, rest, hSplit, hOld, hTail,
    fun j => ⟨source_rest_zero A P v j, hImage j⟩, hSource, hTarget⟩

/-- An exact spectral support certificate for the old return. Outside the
excluded settings, the physical age is separated from opening. -/
theorem activation_tail_zero_of_supported_age
    {T : QG.Canonical.BH.IdleLaw.Table B}
    {Src : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs Src}
    (A : PhysicalClockFactor.Inputs E f) (j : ℕ) (v : x.H.E)
    {bad : Set PhysicalClockFactor.Label} (hBad : MeasurableSet bad)
    {δ : ℝ} (hR : 1 ≤ R) (hδ : 2 ≤ δ * R^2)
    (hAge : ∀ y ∉ bad, r y.1.1 ≤ 4*R ∧ y.2 + δ*R^3 < QG.ScalarModel.BH.IdleLaw.opens y.1)
    (hSupport : (A.resolution j).P bad (Q A j v) = 0) :
    tail A T j v = 0 := by
  have h := ProtectedColumns.dyad_tail_le_of_margin A T j hBad hR hδ hAge v
  rw [hSupport, norm_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

end QG.Scalar.Binding.ReachedStoppedCriterion

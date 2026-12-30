import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredLimit

/-! Continuity and measurability of the mixed crossing before the time integral. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel BoundedFibreKernel

set_option maxHeartbeats 1400000

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

namespace BoundedFibreKernel
open private columnPairApply from QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnPairing

private theorem continuous_measuredColumnPair :
    Continuous (fun z : ExitColumn × AngularL2 => columnPair angularPhase z.1 z.2) := by
  let L : ExitColumn →ₗ[ℂ] AngularL2 →ₗ[ℂ] RestHilbert.E :=
    LinearMap.mk₂ ℂ (columnPair angularPhase)
      (fun f g h => (columnPairApply angularPhase h).map_add f g)
      (fun a f h => (columnPairApply angularPhase h).map_smul a f)
      (fun f g h => (columnSynthesis angularPhase f).map_add g h)
      (fun a f g => (columnSynthesis angularPhase f).map_smul a g)
  let K := L.mkContinuous₂ 1 fun f g => by
    change ‖columnPair angularPhase f g‖ ≤ 1 * ‖f‖ * ‖g‖
    rw [one_mul, mul_comm]
    exact norm_columnPair_le angularPhase f g
  exact (K.continuous.comp continuous_fst).clm_apply continuous_snd

end BoundedFibreKernel

private theorem continuous_measuredUnitaryApply {X : Type*} [TopologicalSpace X]
    (T : X → Unitary RestHilbert RestHilbert) (hT : ∀ w, Continuous (fun q => T q w)) :
    Continuous (fun q : X × RestHilbert.E => T q.1 q.2) := by
  simpa only [univ_prod_univ, continuousOn_univ] using
    continuousOn_prod_of_continuousOn_lipschitzOnWith'
      (fun q : X × RestHilbert.E => T q.1 q.2) (s := univ) (t := univ) 1
      (fun q _ => (T q).isometry.lipschitzWith.lipschitzOnWith)
      (fun w _ => (hT w).continuousOn)

section
variable (A : CollisionData) (c : Constants) (α : Adjustment)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))

private def mixedMeasuredEndpoint (u : Angular) (hu : Continuous u) (P : futureCone) (t : ℝ) :
    RestHilbert.E :=
  columnPair angularPhase
    (fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn) P t)
    (mixedChartSpinLp u hu P)

/-- The mixed crossing pairing at two signed endpoint times, extended by zero
off the future cone. -/
def fixedTotalMeasuredCrossing {u v : Angular} (hu : Continuous u) (hv : Continuous v)
    (s : ℝ × ℝ) (P : Four) : ℂ := by
  classical
  exact if hP : P ∈ futureCone then
    ⟪mixedMeasuredEndpoint A c α v hv ⟨P,hP⟩ (s.2-1),
      fixedTotalCrossingMiddle P hP (G ⟨P,hP⟩) s
        (mixedMeasuredEndpoint A c α u hu ⟨P,hP⟩ s.1)⟫_ℂ
  else 0

theorem fixedTotalMeasuredCrossing_of_mem {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) (s : ℝ × ℝ) (P : futureCone) :
    fixedTotalMeasuredCrossing A c α G hu hv s P =
      ⟪columnPair angularPhase
        (fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn) P (s.2-1))
        (mixedChartSpinLp v hv P), fixedTotalCrossingMiddle P P.property (G P) s
          (columnPair angularPhase
            (fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn) P s.1)
            (mixedChartSpinLp u hu P))⟫_ℂ := by
  simp only [fixedTotalMeasuredCrossing, dite_eq_left P.property, mixedMeasuredEndpoint]

variable (hG : ∀ (s : ℝ) (w : RestHilbert.E),
    Continuous (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s w))
    (hColumn : Continuous (fixedTotalPhysicalMixedColumnLp A c))

include hColumn in
private theorem continuous_mixedMeasuredEndpoint (u : Angular) (hu : Continuous u) :
    Continuous (fun q : futureCone × ℝ => mixedMeasuredEndpoint A c α u hu q.1 q.2) := by
  have hDressed : Continuous (fun q : futureCone × ℝ =>
      fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn) q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    exact continuousAt_fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn)
      q.1 q.2 hColumn.continuousAt
  exact continuous_measuredColumnPair.comp
    (hDressed.prodMk ((continuous_mixedChartSpinLp u hu).comp continuous_fst))

include hG hColumn in
/-- For a fixed time pair the crossing depends continuously on the future total. -/
theorem continuousOn_fixedTotalMeasuredCrossing {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) (s : ℝ × ℝ) :
    ContinuousOn (fixedTotalMeasuredCrossing A c α G hu hv s) futureCone := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let T (P : futureCone) := (fixedTotalRestGroup P P.property (G P)).U (s.2-s.1)
  have hU := (continuous_mixedMeasuredEndpoint A c α hColumn u hu).comp
    (continuous_id.prodMk (continuous_const (y := s.1)))
  have hV := (continuous_mixedMeasuredEndpoint A c α hColumn v hv).comp
    (continuous_id.prodMk (continuous_const (y := s.2-1)))
  have hM := (continuous_measuredUnitaryApply T (hG (s.2-s.1))).comp
    (continuous_id.prodMk hU)
  exact (hV.inner hM).congr fun P => (fixedTotalMeasuredCrossing_of_mem A c α G hu hv s P).symm

private theorem continuous_fixedTotalMeasuredCrossing_times {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) (P : Four) :
    Continuous (fun s : ℝ × ℝ => fixedTotalMeasuredCrossing A c α G hu hv s P) := by
  by_cases hP : P ∈ futureCone
  · let Q : futureCone := ⟨P,hP⟩
    have hE (f : Angular) (hf : Continuous f) :
        Continuous (fun t : ℝ => mixedMeasuredEndpoint A c α f hf Q t) :=
      continuous_measuredColumnPair.comp
        ((continuous_fixedTotalDressedPhysicalMixedColumn_time A c α.β ((α.smooth 0).continuousOn) Q).prodMk
          (continuous_const (y := mixedChartSpinLp f hf Q)))
    have hT : Continuous (fun s : ℝ × ℝ => (s.2-s.1, mixedMeasuredEndpoint A c α u hu Q s.1)) :=
      (continuous_snd.sub continuous_fst).prodMk ((hE u hu).comp continuous_fst)
    have hM := (fixedTotalRestGroup P hP (G Q)).continuous_joint.comp hT
    exact (((hE v hv).comp (continuous_snd.sub continuous_const)).inner hM).congr
      fun s => (fixedTotalMeasuredCrossing_of_mem A c α G hu hv s Q).symm
  · simpa only [fixedTotalMeasuredCrossing, dite_eq_right hP] using
      (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℂ)))

include hG hColumn in
private theorem measurable_fixedTotalMeasuredCrossing_total {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) (s : ℝ × ℝ) :
    Measurable (fixedTotalMeasuredCrossing A c α G hu hv s) := by
  classical
  let f : Four → ℂ := fixedTotalMeasuredCrossing A c α G hu hv s
  have hf : ContinuousOn f futureCone :=
    continuousOn_fixedTotalMeasuredCrossing A c α G hG hColumn hu hv s
  have hm : Measurable (futureCone.piecewise f (fun _ => (0 : ℂ))) :=
    hf.measurable_piecewise continuousOn_const isOpen_futureCone.measurableSet
  have he : futureCone.piecewise f (fun _ => (0 : ℂ)) = f := by
    funext P
    by_cases hP : P ∈ futureCone
    · exact piecewise_eq_of_mem _ _ _ hP
    · rw [piecewise_eq_of_notMem _ _ _ hP]
      change 0 = fixedTotalMeasuredCrossing A c α G hu hv s P
      rw [fixedTotalMeasuredCrossing, dite_eq_right hP]
  change Measurable f
  exact (congrArg (fun g : Four → ℂ => Measurable g) he).mp hm

private theorem measurable_crossing_uncurry {f : (ℝ × ℝ) → Four → ℂ}
    (hcont : ∀ P : Four, Continuous (fun s : ℝ × ℝ => f s P))
    (hmeas : ∀ s : ℝ × ℝ, Measurable (f s)) :
    Measurable (fun z : Four × (ℝ × ℝ) => f z.2 z.1) := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable (u := f) hcont hmeas
  change Measurable ((Function.uncurry f) ∘
    (Prod.swap : Four × (ℝ × ℝ) → (ℝ × ℝ) × Four))
  exact hm.comp measurable_swap

include hG hColumn in
private theorem measurable_fixedTotalMeasuredCrossing {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) :
    Measurable (fun z : Four × (ℝ × ℝ) => fixedTotalMeasuredCrossing A c α G hu hv z.2 z.1) :=
  measurable_crossing_uncurry (f := fixedTotalMeasuredCrossing A c α G hu hv)
    (continuous_fixedTotalMeasuredCrossing_times A c α G hu hv)
    (measurable_fixedTotalMeasuredCrossing_total A c α G hG hColumn hu hv)

end

end QG.Scalar.Scattering

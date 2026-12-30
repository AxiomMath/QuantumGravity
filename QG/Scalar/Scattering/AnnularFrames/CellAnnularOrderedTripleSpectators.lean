import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationSplit
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleMeasure

/-! Disintegration into an ordered triple chart and the momenta of all other slots. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

private abbrev OrderedTripleSpectatorCoordinates (b : Bool) (n : ℕ) :=
  Shell n × OrderedTripleCoordinates b

private def activeTripleWeight (n : ℕ) (P : Four) (k : Shell n) : ℝ≥0∞ :=
  futureCone.indicator (restFibreWeight 1) (P - total k)

private theorem measurable_residualTotal (n : ℕ) (P : Four) :
    Measurable (fun k : Shell n => P - total k) := by
  unfold total nullVec
  fun_prop

private theorem measurable_activeTripleWeight (n : ℕ) (P : Four) : Measurable (activeTripleWeight n P) :=
  ((measurable_restFibreWeight 1).indicator isOpen_futureCone.measurableSet).comp
    (measurable_residualTotal n P)

/-- The spectator momenta retain their invariant null-leg measure, with the
active coarea factor for the timelike residual total. -/
def orderedTripleSpectatorMeasure (b : Bool) (n : ℕ) (P : Four) :
    Measure (OrderedTripleSpectatorCoordinates b n) :=
  ((spectatorMomentumMeasure n).withDensity (activeTripleWeight n P)).prod (orderedTripleMeasure b)

instance (b : Bool) (n : ℕ) (P : Four) : SFinite (orderedTripleSpectatorMeasure b n P) := by
  unfold orderedTripleSpectatorMeasure
  infer_instance

private def orderedTripleResidualCoordinates (b : Bool) (n : ℕ) (P : Four)
    (z : OrderedTripleSpectatorCoordinates b n) : Four × OrderedTripleCoordinates b :=
  (P - total z.1, z.2)

/-- Reconstruct the active triple while preserving every spectator momentum. -/
def orderedTripleSpectatorMap (b : Bool) (n : ℕ) (P : Four)
    (z : OrderedTripleSpectatorCoordinates b n) : Shell n × Shell 3 :=
  (z.1, ((fun w : Four × OrderedTripleCoordinates b => orderedTripleAt b w.1 w.2) ∘
    orderedTripleResidualCoordinates b n P) z)

theorem measurable_orderedTripleSpectatorMap (b : Bool) (n : ℕ) (P : Four) :
    Measurable (orderedTripleSpectatorMap b n P) := by
  have hk : Measurable (Prod.fst : OrderedTripleSpectatorCoordinates b n → Shell n) := measurable_fst
  have hz : Measurable (Prod.snd : OrderedTripleSpectatorCoordinates b n → OrderedTripleCoordinates b) :=
    measurable_snd
  have h : Measurable (orderedTripleResidualCoordinates b n P) :=
    ((measurable_residualTotal n P).comp hk).prodMk hz
  have ha := (measurable_orderedTripleAt b).comp h
  exact hk.prodMk ha

/-- The marked triple belongs to the requested cut in its own rest coordinates. -/
def orderedTripleSplitCut (b : Bool) (n : ℕ) : Set (Shell n × Shell 3) :=
  Prod.snd ⁻¹' orderedTriplePhysicalCut b

theorem measurableSet_orderedTripleSplitCut (b : Bool) (n : ℕ) :
    MeasurableSet (orderedTripleSplitCut b n) :=
  (measurableSet_orderedTriplePhysicalCut b).preimage measurable_snd

/-- In one ordered occupation, the ordered triple chart with spectator momenta
pushes forward to the original fixed-total measure restricted to its active cut. -/
theorem orderedTripleSpectatorMap_measurePreserving (b : Bool) (n : ℕ) (P : Four) :
    MeasurePreserving (orderedTripleSpectatorMap b n P) (orderedTripleSpectatorMeasure b n P)
      ((occupationSplitMeasure 1 n P).restrict (orderedTripleSplitCut b n)) := by
  let S := orderedTripleSplitCut b n
  have hS := measurableSet_orderedTripleSplitCut b n
  refine ⟨measurable_orderedTripleSpectatorMap b n P, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have hG : Measurable (fun z => F (orderedTripleSpectatorMap b n P z)) :=
    hF.comp (measurable_orderedTripleSpectatorMap b n P)
  rw [lintegral_map hF (measurable_orderedTripleSpectatorMap b n P),
    orderedTripleSpectatorMeasure, lintegral_prod _ hG.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_activeTripleWeight n P) hG.lintegral_prod_right',
    ← lintegral_indicator hS, lintegral_occupationSplitMeasure 1 n P (hF.indicator hS)]
  refine lintegral_congr fun k => ?_
  let Q := P - total k
  have hFk : Measurable (fun q : Shell 3 => F (k, q)) := hF.comp measurable_prodMk_left
  change futureCone.indicator (restFibreWeight 1) Q * _ =
    ∫⁻ q, S.indicator F (k, q) ∂occupationFibreMeasure 1 Q
  by_cases hQ : Q ∈ futureCone
  · rw [indicator_of_mem hQ]
    have h := (orderedTripleAt_measurePreserving b Q hQ).lintegral_comp hFk
    rw [lintegral_smul_measure, smul_eq_mul] at h
    rw [← lintegral_indicator (measurableSet_orderedTriplePhysicalCut b)] at h
    exact h
  · rw [indicator_of_notMem hQ, zero_mul]
    symm
    have hFk' : Measurable (fun q : Shell 3 => S.indicator F (k, q)) :=
      (hF.indicator hS).comp measurable_prodMk_left
    exact (lintegral_occupationFibreMeasure 1 Q hFk').trans
      (occupationFibreIntegral_eq_zero_outside 1 hQ _)

end QG.Scalar.Scattering.AnnularFrame

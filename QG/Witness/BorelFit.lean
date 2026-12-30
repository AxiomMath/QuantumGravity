import QG.Witness.ShapeSelection
import QG.Witness.ShapeGround

/-! Preserve the mixed limits across a change of placement that
agrees asymptotically on a countable total family. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition Cutoffs QG.Approximation

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar}
    {X : FiniteValues r} {Z : Values C.H} {V U : Placement r C}

theorem placedLimit.transfer (h : placedLimit r C U X Z) (hz : Runs C.D Z) {f : ℕ → Label}
    (hf : Total (C.D.displaced ∘ f))
    (hV : ∀ g s j, Tendsto (fun i => V (site i) (siteProbe r X (site i) (f j)))
      (Setting.removal g s r.series.threshold) (𝓝 (C.D.displaced (f j)))) :
    placedLimit r C V X Z := by
  have hs := h.scalar hz
  intro g s n w K hK
  apply compactUniform hK (hz.regular n w K hK)
  intro z hz'
  apply tendstoOnMovingTotal hf (v := fun p j => V (site p.1) (siteProbe r X (site p.1) (f j)))
  · exact fun j => (hV g s j).comp tendsto_fst
  · simp only [LinearIsometryEquiv.norm_map]
    exact moving (hs.norms g s n w K hK) (hz.regular n w K hK).norm hz'
  intro j
  simp only [LinearIsometryEquiv.inner_map_map]
  exact moving (hs.pairings g s (f j) n w K hK)
    (continuousOn_const.inner (hz.regular n w K hK)) hz'

variable {P : WeightedAxes} {L : Bands} {t : Counts → Demand} {m : ℕ → ℕ}

structure BorelFit (b : TestedSeries c P L t m) (C : Continuum c.hbar) (Z : Values C.H) where
  place : SiteMap C.H
  registration : BorelPlacement place
  limit : placedLimit b.data.regulator C place b.visits.values Z

theorem borelFit (b : TestedSeries c P L t m) (hz : Runs C.D Z)
    {U : Placement b.data.regulator C} (h : placedLimit b.data.regulator C U b.visits.values Z) :
    Nonempty (BorelFit b C Z) := by
  obtain ⟨f,hf⟩ := totalLabels b.data.regulator C
  obtain ⟨V,⟨hV⟩,hv⟩ := registerShapes (V := U) b.series.threshold
    (fun a j => siteProbe b.data.regulator b.visits.values a (f j)) (C.D.displaced ∘ f)
    (fun A _ _ j => measuredProbe b A (f j)) (fun g s j => h.probes hz g s (f j))
  exact ⟨V,hV,h.transfer hz hf hv⟩

theorem BorelFit.ground {b : TestedSeries c P L t m} (p : BorelFit b C Z)
    (A : Counts) {g s : ℕ} {Y : Type} [MeasurableSpace Y]
    {θ : Y → Box g s} {w : Y → Wall} {d : Y → Option ℕ}
    (hθ : Measurable θ) (hw : Measurable w) (hd : ∀ n, MeasurableSet {y | d y = n}) :
    StronglyMeasurable fun y => p.place (A.box (θ y))
      (bottomVacuum b A (θ y) ((d y).map (·,w y))).2 :=
  p.registration.forward A hθ (measuredGround b A hθ hw hd).snd

end QG.Witness

import QG.Cutoffs.PaddedData
import QG.Cutoffs.PatternTests

/-! Transfer the finite list errors to the prescribed targets
and retain the same bound when passing to infinite degree. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants} {p : Plan c} {C : Continuum c.hbar} {Z : Values C.H}

theorem Runs.fromPatterns_eq {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {X : Values H}
    {v : H.E} (h : Runs D X v) :
    fromPatterns (H := H) (fun n w => X n (w.map mark)) = X := by
  funext n w z
  exact h.slots w z

/-- A cost certificate for the prescribed continuum can use its ordinary patterns before
expanding any derivatives. -/
def PaddedData.patternStages {q : Approximation.Degrees} {r : Approximation.References p}
    (D : PaddedData p q r) {U : Placement D.direct.regulator C} (hz : Runs C.D Z)
    (m : ℕ → ℕ) (L : ∀ n, Pattern n → ℕ → Set (Sample n))
    (nested : ∀ n w, Monotone (L n w))
    (cover : ∀ n w z, ∃ k, L n w k ∈ 𝓝 z)
    (cost : ∀ n w (a : Site), let j := eligible m a.g a.s
      0 < j → m j ≤ min a.g a.s → InBox a j → ∀ z ∈ L n w j, ∃ ε P,
        StageCosts q (Approximation.countIndex a.g a.s) ε (j : ℝ)⁻¹ P
          (fun t => U a (D.visits.values a t n (w.map mark) z)) (Z n (w.map mark) z)) :
    StageTests D.direct.regulator C U D.visits.values Z := by
  have h := D.direct.patternCosts (U := U) (Z := fun n w => Z n (w.map mark))
    D.stages.threshold m L nested cover cost
  rw [hz.fromPatterns_eq] at h
  exact h

variable {n : ℕ} {K : Set (Sample n)} {r : Regulator c} {U : Placement r C}
    {X : FiniteValues r} {Y : LimitValues r}

/-- A finite subcover gives one stage for the whole compact set. For
each site in that stage the very same majorant holds at infinity. -/
theorem StageTests.sameBound (T : StageTests r C U X Z) (h : ∀ a, AtSite r X a (Y a))
    (w : Mixed n) (hK : IsCompact K) :
    ∃ j, ∀ z ∈ K, ∀ a : Site, j ≤ T.stage a.g a.s → InBox a (T.stage a.g a.s) →
      let δ := (T.stage a.g a.s : ℝ)⁻¹
      (∀ d, Even d → r.series.threshold a.g a.s ≤ d → ∀ t,
        dist (U a (X a (d,t) n w z)) (Z n w z) ≤ δ) ∧
      dist (U a (Y a n w z)) (Z n w z) ≤ δ := by
  have hc : ∃ j, ∀ z ∈ K, ∀ a : Site, j ≤ T.stage a.g a.s → InBox a (T.stage a.g a.s) →
      ∀ d, Even d → r.series.threshold a.g a.s ≤ d → ∀ t,
        dist (U a (X a (d,t) n w z)) (Z n w z) ≤ (T.stage a.g a.s : ℝ)⁻¹ := by
    refine hK.induction_on ⟨0,fun _ hz => hz.elim⟩ ?_ ?_ ?_
    · rintro B B' hB ⟨j,hj⟩
      exact ⟨j,fun z hz => hj z (hB hz)⟩
    · rintro B B' ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨max i j,fun z hz a ha => ?_⟩
      rcases hz with hz|hz
      · exact hi z hz a (le_of_max_le_left ha)
      · exact hj z hz a (le_of_max_le_right ha)
    · intro z _
      obtain ⟨k,hk⟩ := T.test n w z
      exact ⟨_,nhdsWithin_le_nhds hk,k,fun _ hy => hy⟩
  obtain ⟨j,hj⟩ := hc
  refine ⟨j,fun z hz a ha hb => ⟨hj z hz a ha hb,?_⟩⟩
  let _ := degreeNonempty a r.series
  have ht : Tendsto (fun m => X a m n w z) (degreeTail a r.series) (𝓝 (Y a n w z)) :=
    ((h a).2 n w K hK).tendsto_at hz
  refine le_of_tendsto ((((U a).continuous.tendsto _).comp ht).dist tendsto_const_nhds) ?_
  exact degreeEventually.mpr ⟨0,fun d _ => hj z hz a ha hb d⟩

end QG.Cutoffs

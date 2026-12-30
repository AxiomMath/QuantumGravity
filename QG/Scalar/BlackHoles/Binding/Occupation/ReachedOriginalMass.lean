import QG.Scalar.BlackHoles.Binding.Occupation.ReachedOriginalAdvance

/-! The successful terminal mass is preserved by the original age translation. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding blockVector
open QG.Canonical.BH (blockVector)
open QG.Canonical.BH.IdleLaw (originalProjection)
open QG.Canonical.ClockEntry (originalJoined)
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn (ReleaseIndex atAge)
open scoped Classical

namespace QG.Scalar.Binding.ReachedOriginalMass

open private ageShift_measurePreserving from QG.Scalar.BlackHoles.Binding.Occupation.ReachedOriginalAdvance
open private successful_fibre_active from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

private theorem commonSection (S : OnInputs a) (R : ℝ) (j : ℕ) :
    sectionMeasure a R = sectionMeasure a (r j) :=
  congrArg (fun μ : Measure Front.Fine => μ.prod (volume : Measure (ℝ × Space3)))
    (S.commonMeasure R j)

private theorem originalChart_read (S : OnInputs a) (R t : ℝ) (v : x.H.E) :
    (S.chart R t).pre (S.terminal.decode R t v) =ᵐ[sectionMeasure a R] fun p =>
      if hj : B.clock.s.floor ≤ p.1.1.1 then
        (a.released.completed p.1.1.1 hj).positive true
          (originalProjection B p.1.1.1 (blockVector B.clock p.1.1.1 v)) p
      else 0 := by
  have hCut : ∀ᵐ p ∂sectionMeasure a R, ∀ j (hj : B.clock.s.floor ≤ j),
      (a.released.completed j hj).positive true (originalProjection B j (blockVector B.clock j v)) p =
        if p.2.1 ∈ aboveDelay B.clock.s j then
          (a.released.completed j hj).positive true (originalJoined B.clock j (blockVector B.clock j v)) p
        else 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : B.clock.s.floor ≤ j
    · have h := ReachedPositiveAnalysis.positive_cut a j hj (originalJoined B.clock j (blockVector B.clock j v))
      filter_upwards [h.filter_mono (le_of_eq (congrArg ae (commonSection S R j)))] with p hp _
      exact hp
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [(S.chart R t).resolution v, hCut] with p hp hcut
  by_cases hf : B.clock.s.floor ≤ p.1.1.1
  · simp only [hf, dite_true] at hp ⊢
    exact hp.trans (hcut _ hf).symm
  · simpa only [hf, dite_false] using hp

private theorem event_mass_eq_read_norm_sq (S : OnInputs a) (R t : ℝ) (D : Set Tag)
    (hD : MeasurableSet D) (v : x.H.E) :
    (B.Y.μ t v).real D =
      ‖(S.chart R t).pre
        (S.terminal.labels.P D (S.terminal.original (S.terminal.decode R t v)))‖ ^ 2 := by
  let T := S.terminal
  let y := T.decode R t v
  let z := T.labels.P D (T.original y)
  have hz : T.original z = z := by
    have hc := DFunLike.congr_fun (T.compatible D hD).eq (T.original y)
    change T.original (T.labels.P D (T.original y)) = T.labels.P D (T.original (T.original y)) at hc
    rw [show T.original (T.original y) = T.original y from DFunLike.congr_fun T.originalProjection.2 y] at hc
    exact hc
  change (B.Y.μ t v).real D = ‖(S.chart R t).pre z‖ ^ 2
  rw [(S.chart R t).full, hz, T.weights R t v]
  exact T.labels.mass (T.original y) D hD

/-- The successful terminal law has the same mass at two dates when the
original coefficients on every active dyad are related by age translation. -/
theorem successful_mass_advance (S : OnInputs a) (R t t' : ℝ) (i : Bool) (ε : ℝ) (u v : x.H.E)
    (hMove : ∀ j (hj : B.clock.s.floor ≤ j), active R j →
      (a.released.completed j hj).positive true (originalProjection B j (blockVector B.clock j v))
        =ᵐ[sectionMeasure a (r j)] fun p =>
          (a.released.completed j hj).positive true (originalProjection B j (blockVector B.clock j u))
            (p.1, p.2.1 - (t' - t), p.2.2)) :
    (B.Y.μ t' v).real (ReachedPressureEvents.successfulEvent (B := B) R i ε) =
      (B.Y.μ t u).real (ReachedPressureEvents.successfulEvent (B := B) R i ε) := by
  let D := ReachedPressureEvents.successfulEvent (B := B) R i ε
  have hD : MeasurableSet D := ReachedPressureEvents.successfulEvent_measurable R i ε
  let y := S.terminal.decode R t u
  let y' := S.terminal.decode R t' v
  let z := S.terminal.labels.P D (S.terminal.original y)
  let z' := S.terminal.labels.P D (S.terminal.original y')
  let g : ReleaseIndex → ReleaseIndex := fun p => (p.1, p.2.1 - (t' - t), p.2.2)
  have hg : MeasurePreserving g (sectionMeasure a R) (sectionMeasure a R) :=
    ageShift_measurePreserving (a.released.placement R).labelMeasure (t' - t)
  have hDyad : ∀ᵐ p ∂sectionMeasure a R, ∀ j (hj : B.clock.s.floor ≤ j), active R j →
      (a.released.completed j hj).positive true (originalProjection B j (blockVector B.clock j v)) p =
        (a.released.completed j hj).positive true (originalProjection B j (blockVector B.clock j u)) (g p) := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : B.clock.s.floor ≤ j
    · by_cases ha : active R j
      · filter_upwards [(hMove j hj ha).filter_mono (le_of_eq (congrArg ae (commonSection S R j)))] with p hp _ _
        exact hp
      · exact ae_of_all _ fun _ _ h => (ha h).elim
    · exact ae_of_all _ fun _ h _ => (hj h).elim
  have hRead : (S.chart R t').pre z' = Lp.compMeasurePreserving g hg ((S.chart R t).pre z) := by
    apply Lp.ext
    filter_upwards [(S.chart R t').flags D hD y', hg.quasiMeasurePreserving.ae ((S.chart R t).flags D hD y),
      originalChart_read S R t' v, hg.quasiMeasurePreserving.ae (originalChart_read S R t u),
      Lp.coeFn_compMeasurePreserving ((S.chart R t).pre z) hg, hDyad]
      with p hFlag' hFlag hOriginal' hOriginal hComp hMoveAt
    change (S.chart R t).pre z (g p) = fibreTest a (labelAt t (g p)) D ((S.chart R t).pre y (g p)) at hFlag
    change (Lp.compMeasurePreserving g hg ((S.chart R t).pre z)) p = (S.chart R t).pre z (g p) at hComp
    rw [hComp, hFlag', hFlag]
    have hLabel : labelAt t' p = labelAt t (g p) := by
      have ht : t' - p.2.1 = t - (p.2.1 - (t' - t)) := by ring
      simp only [g, labelAt, atAge, ht]
    rw [← hLabel]
    by_cases ha : active R p.1.1.1
    · by_cases hf : B.clock.s.floor ≤ p.1.1.1
      · simp only [g, hf, dite_true] at hOriginal hOriginal'
        rw [hOriginal', hOriginal]
        exact congrArg (fibreTest a (labelAt t' p) D) (hMoveAt _ hf ha)
      · simp only [g, hf, dite_false] at hOriginal hOriginal'
        rw [hOriginal', hOriginal]
    · have hZero (w : x.H.E) : fibreTest a (labelAt t' p) D w = 0 := by
        change ¬ active R (labelAt t' p).1 at ha
        symm
        simpa only [ha, ite_false, map_zero] using
          (successful_fibre_active (a := a) (R := R) (i := i) (ε := ε) (labelAt t' p) w)
      simp only [hZero]
  change (B.Y.μ t' v).real D = (B.Y.μ t u).real D
  rw [event_mass_eq_read_norm_sq S R t' D hD v, event_mass_eq_read_norm_sq S R t D hD u]
  change ‖(S.chart R t').pre z'‖ ^ 2 = ‖(S.chart R t).pre z‖ ^ 2
  rw [hRead, Lp.norm_compMeasurePreserving]

end QG.Scalar.Binding.ReachedOriginalMass

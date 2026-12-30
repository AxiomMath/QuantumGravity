import QG.Scalar.Fields.Energy.Traces.FittedEnergy
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! Radial invariance of the corrected energy row in the canonical compression. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition
open Scattering (RadialMotion)
open Scattering.FittedRoundedSymmetry (bounded_real_commutes)
open private chiBB from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private clipBB from QG.Scalar.Fields.Energy.Traces.FittedEnergy

set_option autoImplicit false

private theorem realMultiplier_motion {c : Constants} {x : Realized c} (M : RadialMotion)
    (A : Spectrum x.H) (hA : ∀ E, MeasurableSet E → Function.Commute (A.P E) (M.act x))
    {f : ℝ → ℝ} (hf : IsBoundedBorel (fun t => (f t : ℂ))) :
    Function.Commute (A.bounded (fun t => (f t : ℂ))) (M.act x) := by
  have hEvents (E : Set ℝ) (hE : MeasurableSet E) :
      Function.Commute (A.P E) (M.realAction x) := by
    intro u
    simpa only [M.realAction_apply x] using hA E hE u
  intro u
  simpa only [M.realAction_apply x] using bounded_real_commutes (M.realAction x) A hEvents hf u

/-- Radial motion preserves each active corrected row when it preserves
the fitted spectral events and commutes with the correction operator. -/
theorem lineCorrected_motion {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
    {g : Guard.Cut x s J} (W : Canonical.BH.Windows g) (M : RadialMotion) (j : ℕ)
    (hj : s.floor ≤ j)
    (fit : ∀ E, MeasurableSet E → Function.Commute ((W.fit j).P E) (M.act x))
    (corr : Function.Commute (W.correction j) (M.act x)) (v : x.H.E) :
    Canonical.BH.corrected W j (M.act x v) = Canonical.BH.corrected W j v := by
  have hEnergy (E : Set ℝ) (hE : MeasurableSet E) :
      Function.Commute (x.F.energy.P E) (M.act x) :=
    M.energy_commute hE
  have hNarrow : Function.Commute (freeWindow x (s.χ j)) (M.act x) := by
    unfold freeWindow
    exact realMultiplier_motion M x.F.energy hEnergy (chiBB c s j)
  have hWide : Function.Commute (freeWindow x (fun t => W.ξ (t / r j))) (M.act x) := by
    unfold freeWindow
    exact realMultiplier_motion M x.F.energy hEnergy (Fields.wideWindow_borel W j)
  have hFit : Function.Commute ((W.fit j).bounded (fun t => (W.clip j t : ℂ))) (M.act x) :=
    realMultiplier_motion M (W.fit j) fit (clipBB W hj)
  have hEv (A : Op x.H) (hA : Function.Commute A (M.act x)) (u : x.H.E) :
      (ev (M.act x u) A).re = (ev u A).re := by
    simp only [ev, hA u, M.inner_act]
    cases M with
    | mate => exact Complex.conj_re _
    | sign | spatial | rotate => rfl
  unfold Canonical.BH.corrected
  dsimp only
  rw [hNarrow v, hWide v, hEv _ hFit, hEv _ corr]

end QG.Scalar.Integration.RegisteredClockBlocks

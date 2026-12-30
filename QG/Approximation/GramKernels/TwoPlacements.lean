import QG.Approximation.GramKernels.CalibratedLists
import QG.Approximation.Regulators.MatchedBlocks

/-! One interpolation choice before both placements. Each fit fixes the full site maps and its own geometric series before either removal. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson

open QG.Witness

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Cutoffs.Values C.H}
    {F : TestLists} {m : ℕ → ℕ}

theorem Selected.wait_error (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m)
    (hz : Cutoffs.Runs C.D Z) {a : Site} (hj : 0 < eligibleAt S.m (counts a))
    (ha : Cutoffs.InBox a (eligibleAt S.m (counts a))) {l : Level}
    (hl : Cutoffs.allowedAt b.series.threshold a l) {z : Label} {t : ℝ}
    (ht : Cutoffs.waitSample z t ∈
      F.bounded c.hbar 1 [.heat 0,.disp 0] (eligibleAt S.m (counts a))) :
    let D := (b.data.regulator.law a l).dyn
    dist (S.placement b a (D.S.act (.wait t) (D.displaced z)))
      (C.D.S.act (.wait t) (C.D.displaced z)) ≤ (eligibleAt S.m (counts a) : ℝ)⁻¹ := by
  have e := Cutoffs.placedWord S b hj ha hl ht
  rw [((Cutoffs.testedData b).runsAt hl).calibrated z t,hz.calibrated z t] at e
  exact e

theorem Selected.displaced_wait (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m)
    (hz : Cutoffs.Runs C.D Z) (g s : ℕ) :
    Cutoffs.WaitLimits (Cutoffs.levelArray b.data.regulator g s) C
      (fun i => S.placement b (site i.setting)) := by
  let I := Cutoffs.testedData b
  have h := I.jointLimit (C := C) (U := S.placement b) ((S.stages b).uniform g s)
  exact h.waits (F := Cutoffs.levelArray b.data.regulator g s)
    (fun i => I.levelRuns i) hz.calibrated

theorem two_preparations (c : Constants) :
    ∃ P, Interpolates P c ∧ Prepares c P (Boson.values c) (free_matrices c).choose.samples ∧
      ∀ {J : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) J),
        Prepares c P (prescribedActions h.onCut).values (prescribed_matrices h).choose.samples := by
  obtain ⟨P,hp⟩ := interpolating_axes c
  exact ⟨P,hp,free_prepares c P,fun {_} h => prescribed_prepares h P⟩

theorem both_placements (hp : Interpolates P c) (floor : ℕ → ℕ) :
    ∃ b : ChosenBlocks c, b.axes = P ∧ b.Matches (Boson.continuum c) (Boson.values c) ∧
      ∀ {J : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) J),
        ∃ b' : ChosenBlocks c, b'.axes = P ∧
          b'.Matches (h.onCut.continuum (Boson.cutPowerCore c)) (prescribedActions h.onCut).values := by
  obtain ⟨_,b,hb⟩ := (free_prepares c P).matched (C := Boson.continuum c) hp floor
  refine ⟨b.chosen,rfl,hb,fun {J} h => ?_⟩
  let D := h.onCut.continuum (Boson.cutPowerCore c)
  obtain ⟨_,b',hb'⟩ := (prescribed_prepares h P).matched (C := D) hp floor
  exact ⟨b'.chosen,rfl,hb'⟩

end QG.Approximation

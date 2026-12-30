import QG.Scalar.BlackHoles.Microscopic.Residence.CommonStationarySelection
import QG.Scalar.BlackHoles.Microscopic.Residence.RoundedSurvivalSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled

/-! Select the first-zero and strict survivor tests on the same
installed mixer as the original scalar, clock and supplementary tests. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ENNReal Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open StationaryFirstZeroTrace StationaryFirstZeroSelection

variable {c : Constants} {s : IdleLaw.Setting} {F : Barrier} {d : Mesh s}
  {frame : Measure ScalarModel.Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert}
  {κ : Type*} {ι : Type} [Fintype κ] [Fintype ι] [Nonempty ι]

private abbrev LevelTuples (d : Mesh s) (levels : Finset ℕ) :=
  MixerTuple (fun j : levels => dimension d j.val)

/-- The same gate passes both literal first-hit tests, every original
scalar and clock test, and the supplied supplemental tests. The two
first-hit Haar bounds are charged individually on the unchanged menu.
The selected walk carries the given two-output exterior completion. -/
theorem exists_stationaryWalk_with_firstHit (x : Realized c) (H : Harmonics)
    (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)
    (hRadiates : ∀ m, main d m ∨ lowRange d m →
      ∃ i, ordinaryVacuumResidual A F m i < 1)
    {initial : ℕ} (root : UpperLevel (d := d) initial)
    (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (N : ℕ) (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val)))
    (tape : RecordTape.Tape) (grid : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint tape grid → LevelTuples d levels → ℝ)
    (scalarInner scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint tape grid → ℝ)
    (herror : ∀ j p, Continuous (error j p))
    (clock : QG.Scalar.Evaporation.GridPoint tape grid → QG.Scalar.Evaporation.ClockTests (LevelTuples d levels) frame fibre)
    (clockInner clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint tape grid → ℝ)
    (hclockCont : ∀ j p, Continuous ((clock p).loss j))
    (hscalarSlack : ∀ j p, scalarInner j p < scalarOuter j p)
    (hclockSlack : ∀ j p, clockInner j p < clockOuter j p)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hr' : r ≠ ∞) (b k : ℕ)
    (hmesh : ∀ w ∈ grid.widths tape, (w : ℝ≥0∞) ≤ r ^ b)
    (hscalar : ∀ j p, mixerTupleHaar (fun q : levels => dimension d q.val)
      {U | scalarInner j p < error j p U} ≤ QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + grid.order)) k)
    (hclockPos : ∀ j p, 0 < clockInner j p)
    (hclock : ∀ j p,
      (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂mixerTupleHaar (fun q : levels => dimension d q.val)) ≤
        ENNReal.ofReal ((clockInner j p) ^ 2) * QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + grid.order)) k)
    (extra : κ → LevelTuples d levels → ℝ) (extraInner extraOuter : κ → ℝ)
    (hextraCont : ∀ a, Continuous (extra a)) (hextraSlack : ∀ a, extraInner a < extraOuter a)
    (budget : κ → ℝ≥0∞)
    (hextra : ∀ a, mixerTupleHaar (fun q : levels => dimension d q.val)
      {U | extraInner a < extra a U} ≤ budget a)
    {firstInner firstOuter survivalInner survivalOuter : ℝ}
    (hfirstSlack : firstInner < firstOuter) (hsurvivalSlack : survivalInner < survivalOuter)
    {firstBudget survivalBudget : ℝ≥0∞}
    (hfirst : mixerTupleHaar (fun q : levels => dimension d q.val)
      {U | firstInner < logicalMenuError x H A root (F := F) G E levels hlevels rows U} ≤ firstBudget)
    (hsurvival : mixerTupleHaar (fun q : levels => dimension d q.val)
      {U | survivalInner < survivalMenuError A root (F := F) G E N levels hlevels rows U} ≤ survivalBudget)
    (hroom : (∑ a, budget a) + (firstBudget + survivalBudget) < 1 - (r ^ (k + 2))⁻¹) :
    ∃ (G' : StationaryContactData d) (Y : Walk x H (stationaryGatesWithExterior (F := F) G' A E)),
      let U (j : levels) : LevelMixer (dimension d j.val) := ⟨G'.mix j.val, G'.unitary j.val⟩
      U ∈ strictVisitMenu tape grid error scalarOuter clock clockOuter ∧
        (∀ a, extra a U < extraOuter a) ∧
        logicalMenuError x H A root (F := F) G E levels hlevels rows U < firstOuter ∧
        survivalMenuError A root (F := F) G E N levels hlevels rows U < survivalOuter ∧
        (∀ m > 0, Tendsto (fun n : ℕ =>
          ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0)) ∧
        Y.K = visitHilbert d x.H := by
  let first := logicalMenuError x H A root (F := F) G E levels hlevels rows
  let survival := survivalMenuError A root (F := F) G E N levels hlevels rows
  let tests : κ ⊕ Bool → LevelTuples d levels → ℝ := Sum.elim extra (fun a => if a then first else survival)
  let inner : κ ⊕ Bool → ℝ := Sum.elim extraInner (fun a => if a then firstInner else survivalInner)
  let outer : κ ⊕ Bool → ℝ := Sum.elim extraOuter (fun a => if a then firstOuter else survivalOuter)
  let costs : κ ⊕ Bool → ℝ≥0∞ := Sum.elim budget (fun a => if a then firstBudget else survivalBudget)
  have hCont (a : κ ⊕ Bool) : Continuous (tests a) := by
    cases a with
    | inl a => exact hextraCont a
    | inr a =>
      cases a
      · exact survivalMenuError_continuous A root G E N levels hlevels rows
      · exact logicalMenuError_continuous x H A root G E levels hlevels hsep rows
  have hSlack (a : κ ⊕ Bool) : inner a < outer a := by
    cases a with
    | inl a => exact hextraSlack a
    | inr a => cases a; exact hsurvivalSlack; exact hfirstSlack
  have hMeasure (a : κ ⊕ Bool) :
      mixerTupleHaar (fun q : levels => dimension d q.val) {U | inner a < tests a U} ≤ costs a := by
    cases a with
    | inl a => exact hextra a
    | inr a => cases a; exact hsurvival; exact hfirst
  have hCosts : (∑ a, costs a) < 1 - (r ^ (k + 2))⁻¹ := by
    simpa [Fintype.sum_sum_type, costs, add_comm firstBudget survivalBudget] using hroom
  obtain ⟨hopen, hnonempty⟩ := strictVisitMenu_with_extra tape grid error scalarInner scalarOuter herror
    clock clockInner clockOuter hclockCont hscalarSlack hclockSlack r hr hr' b k hmesh hscalar hclockPos hclock
    tests inner outer hCont hSlack costs hMeasure hCosts
  obtain ⟨G', hG', hdecay⟩ := stationary_mix_of_open G A hRadiates levels _ hopen hnonempty
  exact ⟨G', StationaryExterior.walk G' A E hdecay, hG'.1,
    fun a => hG'.2 (.inl a), hG'.2 (.inr true), hG'.2 (.inr false), hdecay, rfl⟩

end QG.Scalar.Microscopic

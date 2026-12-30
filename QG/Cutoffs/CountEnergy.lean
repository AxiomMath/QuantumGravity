import QG.Cutoffs.OrderDerivative
import QG.Cutoffs.ProjectedEnergy
import QG.Cutoffs.BandFit
import QG.Cutoffs.RecoveredColumns

/-! Both count limits in energy graphs, including the operator
on the whole minimizing subspace after any mixed derivative.
One rectangle works before the choice of levels. -/

noncomputable section
open Filter InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Construction
open QG.Approximation hiding Pattern

theorem Runs.projectedEnergyDerivative {H : Hilbert} {hbar : ℝ}
    {D : Dynamics H hbar} {X : Values H} {n : ℕ} (h : Runs D X)
    (hw : HalfStep D) (hs : D.simple) (p : ℝ) (i : Fin n) (w : Pattern n)
    (d : List (Fin n)) (z : Sample n) (s : ℝ) :
    let A := fun d t => rankOne ℂ (energyOutput D X (derivatives hbar w d) p (along z i t))
      D.S.vacuum
    (∀ e t, Projected D (D.energy.power p) w e (along z i t) (A e t)) ∧
      HasDerivAt (A d) (A (i::d) s) s :=
  ⟨fun e t => projectedLine hs (h.mixed hw w e (along z i t)) (h.energyOutputGraph _ _ _),
    rankDerivative (h.energyDerivative hw p i (derivatives hbar w d) z s) _⟩

variable {c : Constants} {C : Continuum c.hbar} {Z : Values C.H}

def EnergyCounts (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C) : Prop :=
  ∀ g s n (p : ℝ) (w : Pattern n) (d : List (Fin n)) (K : Set (Sample n)),
    IsCompact K → ∀ ε > 0, ∃ N, ∀ i : Setting g s r.series.threshold,
      N ≤ i.g → N ≤ i.s → ∀ l, allowedAt r.series.threshold (site i) l →
        ∀ z ∈ K, EnergyClose (r.law (site i) l).dyn C.D (U (site i)) p w d z ε

theorem energyCountsOfFit {r : Regulator c} {U : Placement r C}
    (h : FullFit r C U)
    (runs : ∀ a l, allowedAt r.series.threshold a l → ∃ X, Runs (r.law a l).dyn X) :
    EnergyCounts r C U := by
  intro g s n p w d K hK ε he
  let A := levelArray r g s
  let V : ∀ i, Unitary (A.H i) C.H := fun i => U (site i.setting)
  obtain ⟨hs,hc,hl,_⟩ := (allLevelsOfFit h g s).simultaneous
  choose X hx using fun i : LevelSetting g s r.series.threshold =>
    runs (site i.setting) i.level i.eligible
  obtain ⟨Z,hz,hr⟩ := recoverColumns (f := A.grid.tail) (F := A.H) (U := V)
    (.of_forall hx) hc
  have ht := hr.energyColumns (A := A) (U := V) hx hz hs hl p w d hK he
  obtain ⟨N,hN⟩ := A.grid.rectangle.mp ht
  exact ⟨N,fun i hg hs l hl => hN ⟨i,l,hl⟩ hg hs⟩

theorem RadialData.energyCounts {q : Plan c} (I : RadialData q)
    {U : Placement I.regulator C} (hf : FullFit I.regulator C U) :
    EnergyCounts I.regulator C U :=
  energyCountsOfFit hf fun _ _ hl => ⟨_,I.runsAt hl⟩

theorem BandMatch.energyCounts {P : WeightedAxes} {L : Bands} {V : SitePlacement C.H}
    {t : Counts → Demand} {m : ℕ → ℕ} (h : BandMatch c P L V Z)
    (b : TestedSeries c P L t m) (ht : Exhausts t) (hz : Runs C.D Z) :
    EnergyCounts b.data.regulator C V :=
  (testedData b).energyCounts (h.fit b ht hz)

end QG.Cutoffs

import QG.Boson.SmoothActions
import QG.Cutoffs.Mixed

/-! Successive maximal graphs and their mixed derivative columns on the continuum, in the
same order and variables as the defining tests. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Boson
open ScalarModel Cutoffs
open QG.Spectral (graphUnique powerClosed powerMono fixedPowerLimit)

variable {H : Hilbert} {h : ℝ} {n : ℕ} {A : Spectrum H} {D : Dynamics H h}
  {X : Values H}

theorem SmoothFamily.power {ι : Type} [TopologicalSpace ι] {x : ι → H.E}
    (hx : SmoothFamily A x) (ha : A.nonnegative) {p : ℝ} (hp : 0 ≤ p) :
    ∃ y : ι → H.E, Continuous y ∧ ∀ i, Graph (A.power p) (x i) (y i) := by
  obtain ⟨m,hm⟩ := exists_nat_gt p
  obtain ⟨v,hv,hg⟩ := hx m
  choose y hy _ using fun i => powerMono ha hm.le (hg i)
  refine ⟨y, continuous_iff_continuousAt.mpr fun i => ?_, hy⟩
  have hb : ∀ᶠ j in 𝓝 i, A.graphBound m (x j) (‖v i‖ + 1) := by
    filter_upwards [(hv.norm.tendsto i).eventually_le_const (lt_add_one _)] with j hj
    exact ⟨_,hg j,hj⟩
  exact fixedPowerLimit ha hp hm (hx.continuous.tendsto i) hb (Eventually.of_forall hy) (hy i)

namespace SmoothActions
variable (a : SmoothActions D A)
include a

theorem smooth_mark (m : Mark n) {x : Sample n → H.E} (hx : SmoothFamily A x) :
    ∃ y : Sample n → H.E, SmoothFamily A y ∧ ∀ z, Graph (action D z m) (x z) (y z) := by
  have hz (i : Fin n) : Continuous fun z : Sample n => labelAt z i := by
    unfold labelAt
    fun_prop
  cases m with
  | energy => exact a.energy hx
  | heat i =>
    have hq : Continuous fun z : Sample n => (z.1 i).2.2 := by fun_prop
    have ht : Continuous fun z : Sample n => z.2 i := by fun_prop
    exact ⟨_, a.heat hq ht hx, fun z => (Recognition.everywhereGraph _).mpr rfl⟩
  | disp i => exact ⟨_, a.disp (hz i) hx, fun z => (Recognition.everywhereGraph _).mpr rfl⟩
  | gen i => exact a.field (hz i) hx
  | dir i => exact a.field (show Continuous fun z : Sample n => (z.1 i).2.1 by fun_prop) hx

private def run : Mixed n → {x : Sample n → H.E // SmoothFamily A x}
  | [] => ⟨_, a.vacuum⟩
  | m :: w =>
    let y := a.smooth_mark m (run w).property
    ⟨y.choose, y.choose_spec.1⟩

def values : Values H := fun _ w => (a.run w).val

theorem runs : Runs D a.values where
  start _ _ := rfl
  step _ m w z := (a.smooth_mark m (a.run w).property).choose_spec.2 z
  regular _ w _ _ := (a.run w).property.continuous.continuousOn

theorem smooth_word (hX : Runs D X) (w : Mixed n) : SmoothFamily A (X n w) := by
  induction w with
  | nil =>
    rw [funext (hX.start n)]
    exact a.vacuum
  | cons m w ih =>
    obtain ⟨y,hy,hg⟩ := a.smooth_mark m ih
    rwa [funext fun z => graphUnique (hX.step _ m w z) (hg z)]

theorem smooth_terms (hX : Runs D X) (L : Terms n) : SmoothFamily A (combine X L) := by
  induction L with
  | nil => exact fun _ => ⟨fun _ => 0, continuous_const, fun _ =>
      Recognition.graphMem.mpr (Submodule.zero_mem _)⟩
  | cons e L ih =>
    rcases e with ⟨c,w⟩
    rw [funext (combineCons X c w L)]
    exact ((a.smooth_word hX w).const_smul c).add ih

theorem mixed (hX : Runs D X) (hw : HalfStep D) (w : Pattern n) (δ : List (Fin n)) :
    let y := combine X (derivatives h w δ)
    SmoothFamily A y ∧ ∀ z : Sample n, ColumnAt D w z.1 δ z.2 (y z) :=
  ⟨a.smooth_terms hX _, hX.mixed hw w δ⟩

/-- Each further parameter derivative exists in every nonnegative real
power graph, also for shared slots and boundary dates. -/
theorem derivative_power (hX : Runs D X) (hw : HalfStep D) (L : Terms n)
    (i : Fin n) {p : ℝ} (hp : 0 ≤ p) :
    ∃ u v : Sample n → H.E, Continuous u ∧ Continuous v ∧
      (∀ z, Graph (A.power p) (combine X L z) (u z)) ∧
      (∀ z, Graph (A.power p) (combine X (expand h i L) z) (v z)) ∧
      ∀ z s, HasDerivAt (fun t => u (along z i t)) (v (along z i s)) s := by
  obtain ⟨u,hu,hgu⟩ := (a.smooth_terms hX L).power a.nonnegative hp
  obtain ⟨v,hv,hgv⟩ := (a.smooth_terms hX (expand h i L)).power a.nonnegative hp
  refine ⟨u,v,hu,hv,hgu,hgv,fun z => ?_⟩
  exact closedDerivative (powerClosed A p) (atIncrement (hX.expandDerivative hw i L) z)
    (fun t => hgu _) (fun t => hgv _) (hv.comp (alongContinuous z i))

end SmoothActions

def values (c : Constants) : Values completedHilbert := (actions c).values

theorem runs (c : Constants) : Runs (continuum c).D (values c) := (actions c).runs

theorem mixed (c : Constants) (w : Pattern n) (δ : List (Fin n)) :
    let y := combine (values c) (derivatives c.hbar w δ)
    SmoothFamily (fock c.hbar).energy y ∧
    (∀ s, 0 ≤ s → SmoothFamily (completedSectors.jointEnergy c.hbar s) y) ∧
    ∀ z : Sample n, ColumnAt (continuum c).D w z.1 δ z.2 (y z) :=
  ⟨(actions c).smooth_terms (runs c) _, fun _ hs => (jointActions c hs).smooth_terms (runs c) _,
    (runs c).mixed (continuumHalfStep (continuum c)) w δ⟩

end QG.Boson

import QG.Cutoffs.Blocks
import QG.Cutoffs.FlightLimit

/-! Identification at each fixed site. Carry the graph at every suffix
through the comparison, with the same L² chart across all levels. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

variable {c : Constants} {r : Regulator c} {J : Schedule r.series}
    {X : FiniteValues r}

/-- The Schrödinger formula fixes the same operators even on carriers
presented through different coordinate equalities. -/
theorem sameDisplacement (r : Regulator c) (a : Site) (l : Level) (z : Label) (v : (r.H a).E) :
    (r.law a l).dyn.S.act (.disp z) v = (r.law a none).dyn.S.act (.disp z) v := by
  have h := (r.law a l).schrodinger z v
  have k := (r.law a none).schrodinger z v
  rw [r.sameSpace, r.axes] at h k
  apply (r.coordinates a).injective
  apply Lp.ext
  filter_upwards [h,k] with x hx kx
  exact hx.trans kx.symm

theorem sameField (r : Regulator c) (a : Site) (l : Level) (z : Label) :
    ((r.law a l).dyn.field z).operator = ((r.law a none).dyn.field z).operator := by
  apply Recognition.graphExt
  intro v w
  rw [← ((r.law a l).dyn.stone z).2 v w, ← ((r.law a none).dyn.stone z).2 v w]
  simp_rw [sameDisplacement r a l]

theorem fixedGraphLimit {H : Hilbert} {ι : Type} {l : Filter ι} [l.NeBot]
    {T : PartialOp H} (ht : T.IsClosed)
    {x y : ι → H.E} {u v : H.E} (hg : ∀ᶠ i in l, Graph T (x i) (y i))
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) : Graph T u v :=
  Recognition.graphMem.mpr (IsClosed.mem_of_tendsto ht (hx.prodMk_nhds hy)
    (hg.mono fun _ h => Recognition.graphMem.mp h))

/-- Pass one successive graph to infinity. The initial vectors may
vary with the cutoff. The hypothesis concerns each undifferentiated
suffix on the same fixed input at that cutoff. -/
theorem stepAtLimit {a : Site} {n : ℕ} (b : Mark n) (w : Mixed n) (z : Sample n)
    (hr : ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v) (degreeTail a r.series)
      (𝓝 (resolvent (r.law a none) v)))
    (hb : Tendsto (fun m => (r.law a (some m)).bottom)
      (degreeTail a r.series) (𝓝 (r.law a none).bottom))
    {A : ℕ × Wall → Values (r.H a)} {Y : Values (r.H a)} {v : ℕ × Wall → (r.H a).E}
    (hm : ∀ᶠ m in degreeTail a r.series, Runs (r.law a (some m)).dyn (A m) (v m))
    (hlim : ∀ t, Tendsto (fun m => A m n t z) (degreeTail a r.series) (𝓝 (Y n t z))) :
    Graph (action (r.law a none).dyn z b) (Y n w z) (Y n (b :: w) z) := by
  let _ := degreeNonempty a r.series
  have hv := hlim w
  have hg := hlim (.energy :: w)
  have hE := hm.mono fun _ h => h.step n .energy w z
  have fixed (m : Mark n) (he : ∀ l, action (r.law a l).dyn z m = action (r.law a none).dyn z m) :
      Graph (action (r.law a none).dyn z m) (Y n w z) (Y n (m :: w) z) :=
    fixedGraphLimit (actionClosed _ _ _) (hm.mono fun t h =>
      he (some t) ▸ h.step n m w z) hv (hlim _)
  cases b with
  | energy => exact shiftedGraphLimit hr hb hE hv hg
  | heat i =>
    apply (Recognition.everywhereGraph _).mpr
    have ht := flightLimit hr hb hv (z.1 i).2.2 (z.2 i)
    exact tendsto_nhds_unique (ht.congr' (hm.mono fun _ h => (h.heat i w z).symm))
      (hlim _)
  | disp i =>
    apply fixed
    intro l
    have he : (r.law a l).dyn.S.act (.disp (labelAt z i)) =
        (r.law a none).dyn.S.act (.disp (labelAt z i)) :=
      LinearIsometryEquiv.ext (sameDisplacement _ _ _ _)
    rw [action, action, he]
  | gen i => exact fixed _ fun _ => sameField _ _ _ _
  | dir i => exact fixed _ fun _ => sameField _ _ _ _

namespace BlockTests

variable (B : BlockTests r J X) (hx : FiniteRuns r X) (a : Site)
  (hr : ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v) (degreeTail a r.series)
    (𝓝 (resolvent (r.law a none) v)))
  (hb : Tendsto (fun m => (r.law a (some m)).bottom)
    (degreeTail a r.series) (𝓝 (r.law a none).bottom))

include hx hr hb in
theorem step {n : ℕ} (b : Mark n) (w : Mixed n) (z : Sample n) :
    Graph (action (r.law a none).dyn z b) (B.limit a n w z) (B.limit a n (b :: w) z) :=
  stepAtLimit (r := r) (a := a) b w z hr hb (hx.eventual a) (fun t => B.tendsto a t z)

include hx hr hb in
theorem atSite (ho : GroundAt r a) : AtSite r X a (B.limit a) := by
  let _ := degreeNonempty a r.series
  refine ⟨⟨?_, fun _ => B.step hx a hr hb, B.regular hx a⟩, B.raw a⟩
  intro n z
  exact tendsto_nhds_unique (B.tendsto a [] z)
    (Filter.Tendsto.congr' ((hx.eventual a).mono fun _ h => (h.start n z).symm) ho)

include B hx hr hb in
theorem oriented (ho : GroundAt r a) :
    UniformColumns (F := fun _ => r.H a) (degreeTail a r.series)
      (fun m => (r.law a (some m)).dyn) (r.law a none).dyn
      (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E) :=
  (B.atSite hx a hr hb ho).oriented hx

end BlockTests

/-- Starting exclusively from finite tests and the unsubtracted operator comparison,
identify all word limits on the full wall interval. -/
theorem TrialFamily.atSite (F : TrialFamily r J) (B : BlockTests r J X)
    (hx : FiniteRuns r X) (a : Site)
    (hr : ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v)
      (degreeTail a r.series) (𝓝 (resolvent (r.law a none) v)))
    (hcore : ∀ f, Hermite c.hbar f → ∀ v, Represents (r.coordinates a) v f →
      ∃ y w, (∀ᶠ m in degreeTail a r.series, Graph (r.law a (some m)).raw v (y m)) ∧
        Tendsto y (degreeTail a r.series) (𝓝 w)) :
    (r.law a none).dyn.simple ∧
    Tendsto (fun m => (r.law a (some m)).bottom)
      (degreeTail a r.series) (𝓝 (r.law a none).bottom) ∧
    AtSite r X a (B.limit a) := by
  obtain ⟨h,hb,ho⟩ := F.limits a hr hcore
  exact ⟨h.simple,hb,B.atSite hx a hr hb ho⟩

end QG.Cutoffs

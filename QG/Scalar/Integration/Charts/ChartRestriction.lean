import QG.Scalar.Integration.PairedLimits

/-! Volumes I and V · Shrink the classical ball of both registrations. The jets, count
placements, cut laws and two waits are retained on the original arrays. -/

noncomputable section

namespace QG.Scalar.Integration.ChartRestriction

open ScalarModel Witness Canonical Boson QG.Approximation QG.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : ℝ}

def chart (C : Chart c) (hs : 0 < s) (hr : s ≤ C.radius) : Chart c :=
  { C with
    radius := s
    radii := ⟨hs, C.radii.2⟩
    branch := fun z hz => C.branch z (QG.Geometry.smallData_mono hr hz)
    positive := fun z hz => C.positive z (QG.Geometry.smallData_mono hr hz) }

theorem tensor (C : Chart c) (hs : 0 < s) (hr : s ≤ C.radius) (z : Label) (y : Space3)
    (l : List Factor) (a : List Axis) :
    tensorProductAt (chart C hs hr) z y l a = tensorProductAt C z y l a := by
  induction l generalizing a with
  | nil => rfl
  | cons t l ih =>
    rw [tensorProductAt, tensorProductAt, ih]
    rfl

theorem density (C : Chart c) (hs : 0 < s) (hr : s ≤ C.radius)
    {j} (a : Contraction j) : a.density (chart C hs hr) = a.density C := by
  funext z x
  simp only [Contraction.density, tensor]
  rfl

theorem jet (C : Chart c) (hs : 0 < s) (hr : s ≤ C.radius)
    (b : Series) {m k} (B : Resolution m k) (d : ℕ) (p : SymbolPoly (m+k)) :
    Jet (chart C hs hr) b B d p = Jet C b B d p := by
  have H : b.germ (chart C hs hr) d = b.germ C d := by
    funext z
    simp only [Series.germ, density]
    rfl
  simp only [Jet, H]

def grid (D : Regulator c) (hs : 0 < s) (hr : s ≤ D.chart.radius) : Regulator c :=
  { D with
    chart := chart D.chart hs hr
    analytic := by
      intro a
      refine ⟨(D.analytic a).1, QG.Geometry.smallData_lift _ hs, ?_⟩
      simp only [density]
      exact (D.analytic a).2.2
    prescribed := by
      intro a d he ht w
      simp only [FiniteLaw, jet]
      exact D.prescribed a d he ht w }

theorem symbols (D : Regulator c) (hs : 0 < s) (hr : s ≤ D.chart.radius)
    (h : ∃ F, Intrinsic D F ∧ ∀ a, EntireSymbol D a (F a)) :
    ∃ F, Intrinsic (grid D hs hr) F ∧ ∀ a, EntireSymbol (grid D hs hr) a (F a) := by
  obtain ⟨F, hF, hf⟩ := h
  refine ⟨F, hF, fun a => ?_⟩
  simp only [EntireSymbol, grid, jet]
  exact hf a

variable (x : Realized c) (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)

def cut : Realized c :=
  { C := x.C
    θ := { x.θ with classical := { x.θ.classical with localChart := chart x.Q.cutoff.chart hs hr } }
    Q := { x.Q with cutoff := grid x.Q.cutoff hs hr, reductions := rfl } }

def maps (f : Factors x) : Factors (cut x hs hr) := { f with }
def fields (w : Field x) : Field (cut x hs hr) := { w with }
def bg (e : Canonical.Background x) : Canonical.Background (cut x hs hr) :=
  { e with agrees := fun z hz => e.agrees z (QG.Geometry.smallData_mono hr hz) }

theorem fit (t : FullFit x.Q.cutoff x.C x.Q.embed) :
    FullFit (cut x hs hr).Q.cutoff (cut x hs hr).C (cut x hs hr).Q.embed :=
  ⟨t.finite, ⟨symbols _ hs hr t.iterated.1, t.iterated.2⟩, t.projections⟩

theorem limits (D : InstalledLimits x) : InstalledLimits (cut x hs hr) := by
  have m := D.comparisons
  have n := D.degree
  exact ⟨⟨fit x hs hr m.1, m.2⟩,
    ⟨symbols _ hs hr n.symbols, n.compact, n.resolvents, n.bottoms, n.oriented⟩, D.energy⟩


theorem comparison (f : Factors x) (y : Realized c) (hy : s ≤ y.Q.cutoff.chart.radius)
    (U : Unitary y.H x.H) (h : StoppedComparison x y f U) :
    StoppedComparison (cut x hs hr) (cut y hs hy) (maps x hs hr f) U :=
  ⟨h.1, h.2.1, h.2.2.1, fit y hs hy h.2.2.2⟩

set_option maxHeartbeats 1800000 in
/-- Two independent floors and two operating records on one smaller ball.
The stopped witness in the comparison is the indicated second registration. -/
theorem pair (hc : s ≤ (einsteinChart c).radius)
    {P : WeightedAxes} {m k : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o t : OperatingData completedHilbert) :
    let x := cut (finalCut F p o) hs hc
    let y := cut (stoppedCut F q t) hs hc
    let f := maps (finalCut F p o) hs hc (registeredFactors F p o)
    x.Q.cutoff.chart.radius = s ∧ y.Q.cutoff.chart.radius = s ∧
    ScalarContinuum x ∧ installedArrays x ∧ Assigned x f ∧ FactorBounds f ∧
    (LowSectorIdentities F → NewSupports f) ∧
    StoppedComparison x y f (LinearIsometryEquiv.refl ℂ _) ∧ IdentityInjections y ∧
    StoppedFit x f ∧ InstalledLimits x ∧ InstalledLimits y ∧
    Transport.registers x ∧ Transport.registers y ∧
    RecordMasks.Measured x ∧ RecordMasks.Measured y ∧
    Nonempty (BorelPlacement (H := completedHilbert) x.Q.embed) ∧
    Nonempty (BorelPlacement (H := completedHilbert) y.Q.embed) ∧
    (∀ a v, x.Q.embed a v = f.finalMap (p.registered.place a v)) ∧
    (∀ a v, y.Q.embed a v = f.stopped (q.registered.place a v)) ∧
    (∀ b v, y.wait b v = x.wait b v) ∧ (∀ v, y.J.symm v = f.stopped.symm v) ∧
    ∀ v, f.finalMap.symm (f.stopped v) = F.relative.map v := by
  intro X Y f
  have h := registerPair F p q o t
  have reg := h.registrations
  obtain ⟨⟨hC, hA, hF⟩, hG, stop, inj, l, l', _, _, p₁, p₂, w, j, u⟩ := h
  have hStop := comparison (finalCut F p o) hs hc (registeredFactors F p o)
    (stoppedCut F q t) hc _ stop
  exact ⟨rfl, rfl, ⟨fit _ hs hc hC.1, hC.2⟩, hA, hF, hG, registeredSupports F p o,
    hStop, inj, ⟨Y, LinearIsometryEquiv.refl ℂ _, hStop, inj, w, j⟩,
    limits _ hs hc l, limits _ hs hc l', reg.1, reg.2,
    measuredCut F.finalLaws p o, measuredCut F.stopLaws q t,
    ⟨finalRegistration F p o⟩, ⟨stoppedRegistration F q t⟩, p₁, p₂, w, j, u⟩

end QG.Scalar.Integration.ChartRestriction

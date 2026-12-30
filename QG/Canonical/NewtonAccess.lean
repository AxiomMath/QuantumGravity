import QG.Canonical.Supplied
import QG.Canonical.ChargeCeilings

/-! Grants at the actual preparation, free wait and final observation on each calibration
copy. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.NewtonAccess
open ScalarModel Witness Admission

variable {c : Constants} {x : Realized c} (D : Rule x) (w : Field x)

def displacement (z : Label) (L : ℝ) :=
  w.W (L • dilate L (amplitude c.hbar z))

def prepared (z : Label) (L : ℝ) : State x.H :=
  Density.pure (launch w z L)
    (((displacement w z L).norm_map x.o).trans (Cutoffs.vacuumNorm x.D))

def evolved (z : Label) (L t : ℝ) : State x.H :=
  Density.pure (x.wait (L*t) (launch w z L))
    (((x.wait (L*t)).norm_map _).trans
      (((displacement w z L).norm_map x.o).trans (Cutoffs.vacuumNorm x.D)))

def physical (k : Command) (stock : State x.H) (U : Unitary x.H x.H)
    (peak work : ℝ) (finite : Native.Index x → Unitary x.H x.H) : Prop :=
  let req := fieldRequest stock (rotation U) x.D.energy [] peak work
  D.operate k req fun family => ∀ i B,
    ((family i).event 0 Set.univ).pull B = pullOp (finite i) B

def prepare (z : Label) (L budget : ℝ) : Prop :=
  let v := launch w z L
  let cost := rawMean x.D.energy v
  v ∈ x.D.energy.operator.domain ∧ cost ≤ budget ∧
    physical D (.prepare z L) (ground x) (displacement w z L) cost cost
      (fun _ => displacement w z L)

def readAt (k : Command) (ρ : State x.H) (price : ℝ) (A : Algebra x.H) : Prop :=
  let U := LinearIsometryEquiv.refl ℂ x.H.E
  physical D k ρ U price 0 (fun _ => U) ∧ D.reads k A

/-- The full spectral read is granted on the prepared copy. Remove the
two counts at fixed ceiling, then use the domain in prepare. -/
def weighing (z : Label) (L budget : ℝ) : Prop :=
  let v := launch w z L
  prepare D w z L budget ∧
    readAt D (.weigh z L) (prepared w z L) (rawMean x.D.energy v)
      {T | ∃ S, MeasurableSet S ∧ T = x.D.energy.P S} ∧
    ∀ b > (0:ℝ), ∀ ε > (0:ℝ), Native.EventuallyBoth (x := x) fun i =>
      let cap := fun e : ℝ => (ChargeCeilings.Kind.signed.cap b e : ℂ)
      let u := (x.Q.embed i.site).symm v
      ‖ev u (i.energy.bounded cap) - ev v (x.D.energy.bounded cap)‖ < ε

def timing (z h : Label) (L t budget : ℝ) : Prop :=
  let cost := rawMean x.D.energy (launch w z L)
  let U := unitaryOp (w.W (responseProbe L (amplitude c.hbar h)))
  prepare D w z L budget ∧
    physical D (.delay z L t) (prepared w z L) (x.wait (L*t)) cost 0
      (fun i => i.wait (L*t)) ∧
    readAt D (.phase z h L t) (evolved w z L t) cost {U, U.adjoint}

def trials (p q f : Test) (e : TT) (a t L budget : ℝ) : Prop :=
  weighing D w (a • momentumPulse p) L budget ∧
    (∀ i j,
      let z := (a*fairSign i) • momentumPulse p
      let y := (a*fairSign j) • momentumPulse q
      timing D w (z+y) (momentumPulse q) L t budget ∧
        timing D w y (momentumPulse q) L t budget) ∧
    timing D w (a • configPulse f) ((-e,0),0) L t budget

def Grants : Prop :=
  ∀ p q f e, calibrationData p q f e →
    ∃ B > (0:ℝ), ∀ᶠ y in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), ∀ᶠ L in atTop,
      trials D w p q f e y.1 y.2 L (B*L*y.1^2)

end QG.Canonical.NewtonAccess

import QG.ScalarModel.Waves

/-! Separate free translates of the particle comparison and exponentiation of a skew form
on finite counts and bounded energies (Volumes I, II and V). -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Canonical.RadialGroup
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The form entry is ⟪v,Xu⟫. Its graph on the collision core determines the
generator, including for the upper direct sum with no global norm bound. -/
structure Flow (x : Realized c) where
  run : ℝ → Unitary x.H x.H
  zero : ∀ v, run 0 v = v
  group : ∀ s t v, run (s+t) v = run s (run t v)
  continuous : ∀ v, Continuous fun t => run t v
  core : ∀ u ∈ collisionCore x, ∃ y, HasDerivAt (fun t => run t u) y 0
  closed : ∀ u y, HasDerivAt (fun t => run t u) y 0 ↔
    (u,y) ∈ closure {p : x.H.E × x.H.E | p.1 ∈ collisionCore x ∧
      HasDerivAt (fun t => run t p.1) p.2 0}

def Flow.entries (F : Flow x) (form : ℕ → x.H.E → x.H.E → ℂ → Prop) : Prop :=
  ∀ N D u v y, boundedEnergy x D u → boundedEnergy x D v →
    finiteCount x N u → finiteCount x N v →
    HasDerivAt (fun t => F.run t u) y 0 → form N u v ⟪v,y⟫_ℂ

/-- End limits of a single named factor in the Hilbert norm and each
fixed positive energy graph. The same test is applied to its inverse. -/
def translates (x : Realized c) (U : Unitary x.H x.H) (out : Bool) (T : Op x.H) :=
  let V := fun (t : ℝ) (v : x.H.E) => x.F.free (-t) (U (x.F.free t v))
  (∀ v, Tendsto (fun t => V t v) (times out) (𝓝 (T v))) ∧
    ∀ p > (0 : ℝ), ∀ v : (x.F.energy.power p).domain, ∀ ε > (0 : ℝ),
      ∀ᶠ t in times out, x.F.energy.graphBound p (V t v - T v) ε

def trivialEnds (x : Realized c) (U : Unitary x.H x.H) : Prop :=
  ∀ out, translates x U out 1 ∧ translates x U.symm out 1

def RadialEnds (f : Factors x) : Prop :=
  ∀ out, let phase : ℝ := if out then -1/2 else 1/2
    translates x f.radial out (collision x phase) ∧
    translates x f.radial.symm out (collision x (-phase))

end QG.Canonical.RadialGroup

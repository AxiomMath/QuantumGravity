import QG.Canonical.LogMass
import QG.Canonical.RadialGroup

/-! Weak off-energy entries. Both active sides have their own radial coordinate, with
Cartesian spectators held fixed as in the lifted collision kernel. The adjoint of a real
skew principal value carries a minus sign. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Canonical.RadialForms
open ScalarModel

variable {c : Constants} {x : Realized c} {r s : ℕ}

def coefficient (r s n : ℕ) : ℝ :=
  Real.sqrt ((r+n).factorial * (s+n).factorial : ℝ) /
    (n.factorial * Real.sqrt (r.factorial * s.factorial : ℝ))

abbrev Pairing (r s : ℕ) := Sector r → Sector s → ℂ

def lifted (x : Realized c) (b : Pairing r s) (n : ℕ) (u v : x.H.E) : ℂ :=
  coefficient r s n * ∑ a : Spins n, ∫ k : Shell n,
    b (spectator x u k a) (spectator x v k a)

/-- Specify the section domains before the outer integral. -/
def Sections (x : Realized c) (b : Pairing r s) (ok : Sector r → Sector s → Prop)
    (n : ℕ) (u v : x.H.E) : Prop :=
  ∀ a : Spins n,
    (∀ᵐ k : Shell n ∂volume, ok (spectator x u k a) (spectator x v k a)) ∧
    Integrable (fun k : Shell n => b (spectator x u k a) (spectator x v k a)) volume

def entry (p : Packets x) (K : KernelRS r s) : Pairing r s :=
  fun u v => ∫ z, contraction K u v z ∂p.measure r s

def readable (p : Packets x) (K : KernelRS r s) (u : Sector r) (v : Sector s) : Prop :=
  Integrable (contraction K u v) (p.measure r s)

def active (p : Packets x) (ϑ : LogMass.Cutoff) (w : Option ℝ) (K : KernelRS r s) : Pairing r s :=
  fun u v => (entry p K u (LogMass.transform ϑ w v) -
    entry p K (LogMass.transform ϑ w u) v) / 4

def activeDomain (p : Packets x) (ϑ : LogMass.Cutoff) (w : Option ℝ) (K : KernelRS r s)
    (u : Sector r) (v : Sector s) : Prop :=
  Ordered (cartesian c u) ∧ Ordered (cartesian c v) ∧
  LogMass.HasPrincipalValue c ϑ w u ∧ LogMass.HasPrincipalValue c ϑ w v ∧
  readable p K u (LogMass.transform ϑ w v) ∧ readable p K (LogMass.transform ϑ w u) v

/-- Weak anticommutator with the actual self-adjoint generator. Only
the core test columns need to be passed through the unbounded operator. -/
def totalEntry (x : Realized c) (T : Op x.H) (u v : x.H.E) (z : ℂ) : Prop :=
  ∃ Ku Kv, Graph x.K.operator u Ku ∧ Graph x.K.operator v Kv ∧
    z = -(⟪v,T Ku⟫_ℂ + ⟪Kv,T u⟫_ℂ) / 4

end QG.Canonical.RadialForms

import QG.Canonical.RadialForms
import QG.Canonical.RadialDelay

/-! Volumes I and II · On a fast piece use the original quartic in both cancelling
exponents, even in the mixed adjusted model. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Canonical.RadialPulse
open ScalarModel RadialDelay RadialGroup RadialForms

variable {c : Constants} {x : Realized c} {M : UpperMesh}
  (A : CollisionData) (p : Packets x) (ϑ : LogMass.Cutoff) (d : Design c M)

def masked (n : ℕ) (b : Pairing 2 2) : Pairing 2 2 :=
  fun u v => b (restrictPair c d.windows n u) (restrictPair c d.windows n v)

def maskedDomain (n : ℕ) (ok : Sector 2 → Sector 2 → Prop) (u v : Sector 2) :=
  ok (restrictPair c d.windows n u) (restrictPair c d.windows n v)

/-- The active masks bracket the *whole* pair anticommutator. -/
def star (k : ℕ) (a : ℤ) (u v : x.H.E) (z : ℂ) : Prop :=
  let P := Pna x d (2+k) a
  let K := pairKernel A c false
  let b := masked d (2+k) (active p ϑ none K)
  Sections x b (maskedDomain d (2+k) (activeDomain p ϑ none K)) k (P u) (P v) ∧
    z = RadialForms.lifted x b k (P u) (P v)

/-- For the delayed pulse the masks surround only the lifted quartic.
The total transform sees the slow spectators too. -/
def circle (T : Op x.H) (k : ℕ) (a : ℤ) (u v : x.H.E) (z : ℂ) : Prop :=
  let n := 2+k
  let D := Pna x d n a * (1 - Lna x d n a)
  let K := pairKernel A c false
  let b := masked d n (entry p K)
  let ok := maskedDomain d n (readable p K)
  Sections x b ok k (D u) (T (D v)) ∧ Sections x b ok k (T (D u)) (D v) ∧
    z = (RadialForms.lifted x b k (D u) (T (D v)) -
      RadialForms.lifted x b k (T (D u)) (D v)) / 4

def pieces (law : ℕ → ℤ → x.H.E → x.H.E → ℂ → Prop)
    (_N : ℕ) (u v : x.H.E) (z : ℂ) : Prop :=
  ∃ row : ℕ × ℤ → ℂ, (∀ k a, law k a u v (row (k,a))) ∧ HasSum row z

structure Pulse where
  total : LogMass.Carrier x ϑ (fun n => some (d.d n))
  first : Flow x
  second : Flow x
  activeStar : first.entries (pieces (star A p ϑ d))
  delayed : second.entries (pieces (circle A p d total.op))

def Pulse.apply {A : CollisionData} {p : Packets x} {ϑ : LogMass.Cutoff}
    {d : Design c M} (Y : Pulse A p ϑ d) : Unitary x.H x.H :=
  (Y.first.run 1).trans (Y.second.run (-1))

end QG.Canonical.RadialPulse

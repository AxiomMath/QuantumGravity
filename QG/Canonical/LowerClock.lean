import QG.Canonical.ActiveBands
import QG.Canonical.RadialForms
import QG.Canonical.HardShift

/-! Volume II · The low clock uses the signed adjusted lift in both parts of the count
splice. Only the raising shift changes the marked total, and lowering is its actual
adjoint. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Canonical.LowerClock
open ScalarModel RadialGroup RadialForms

variable {c : Constants} {x : Realized c} {B : ℝ}
  (p : Packets x) (A : CollisionData) (ϑ : LogMass.Cutoff) (bands : ActiveBands.Data)

def low (x : Realized c) (B : ℝ) : Op x.H :=
  x.F.energy.P (Set.Ioo 0 B)

/-- On a test through count N this finite sum acts as P_ℓ. -/
def cut (x : Realized c) (B : ℝ) (N : ℕ) : Op x.H :=
  ∑ n ∈ Finset.Icc 2 N, x.F.number.P {(n : ℝ)} *
    x.F.energy.P {e | 0 < e ∧ e < B ∧ (n : ℝ) ≤ Real.sqrt (Real.log (c.mass/e))}

def band (j N : ℕ) (u v : x.H.E) : ℂ :=
  let w := some (ActiveBands.width bands j)
  let M := ActiveBands.block bands A c j
  ∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a b - 1),
    RadialForms.lifted x (active p ϑ w (M (a-n) (b-n))) n u v

def bandDomain (j N : ℕ) (u v : x.H.E) : Prop :=
  let w := some (ActiveBands.width bands j)
  let M := ActiveBands.block bands A c j
  ∀ a ∈ Finset.Icc 2 N, ∀ b ∈ Finset.Icc 2 N, ∀ n ∈ Finset.range (min a b - 1),
    let K := M (a-n) (b-n)
    Sections x (active p ϑ w K) (activeDomain p ϑ w K) n u v

def splice (B : ℝ) (T : Op x.H) (N : ℕ) (u v : x.H.E) (z : ℂ) : Prop :=
  let L := low x B
  let D := L * T * L
  let P := cut x B N
  ∃ all inside adjusted, totalEntry x D u v all ∧ totalEntry x D (P u) (P v) inside ∧
    (∀ j, bandDomain p A ϑ bands j N (P u) (P v)) ∧
    HasSum (fun j => band p A ϑ bands j N (P u) (P v)) adjusted ∧
    z = all + (adjusted - inside)

def shiftPair (d : HardShift.Data c B) : Pairing 2 3 :=
  fun u v => sectorInner (cartesian c v) (cartesian c (HardShift.raise d u))

def raising (d : HardShift.Data c B) (N : ℕ) (u v : x.H.E) :=
  ∑ n ∈ Finset.range (N-2), RadialForms.lifted x (shiftPair d) n u v

def shiftEntry (d : HardShift.Data c B) (N : ℕ) (u v : x.H.E) (z : ℂ) : Prop :=
  let P := cut x B N
  let ok := fun (a : Sector 2) (b : Sector 3) =>
    HardShift.Domain d a ∧ SymmetricSector (cartesian c b)
  (∀ n ∈ Finset.range (N-2), Sections x (shiftPair d) ok n (P u) (P v) ∧
    Sections x (shiftPair d) ok n (P v) (P u)) ∧
  z = raising d N (P u) (P v) - conj (raising d N (P v) (P u))

structure Data (B : ℝ) where
  offPoles : ∀ r s, 2 ≤ r → 2 ≤ s → ∀ᵐ z ∂p.measure r s, ActiveBands.OffPairPoles r s z.1 z.2
  total : LogMass.Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))
  shifts : HardShift.Data c B
  shift : Flow x
  insert : Flow x
  displaced : shift.entries (shiftEntry shifts)
  lifted : insert.entries (splice p A ϑ bands B total.op)

def Data.apply {p : Packets x} {A : CollisionData} {ϑ : LogMass.Cutoff}
    {bands : ActiveBands.Data} (Y : Data p A ϑ bands B) : Unitary x.H x.H :=
  (Y.shift.run 1).trans (Y.insert.run 1)

end QG.Canonical.LowerClock

import QG.Canonical.BlackHoles.ClockChart

/-! The walk and its two finite reads use only data chosen before
registration. An installed opening forgets to these same inputs. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting}

structure OriginalWalk (x : Realized c) (H : Harmonics) (F : Barrier) (s : IdleLaw.Setting) where
  d : Mesh s
  initial : ℕ
  gates : Gates F d
  walk : Walk x H gates
  orient : ℕ
  frame : Canonical.BH.IdleLaw.Frames s orient (dimension d initial)
  partnerFrame : PartnerFrame.Data s frame.μ
  ports : PartnerPorts.Data x H F d partnerFrame
  axes : PartnerSplit.Data ports
  transport : PartnerWalk.Data walk ports
  turn : ℝ → ℝ
  shape : step turn (Real.pi / 2) (3 * Real.pi / 2)
  join : Combine x H s

namespace OriginalWalk

structure Entry (P : OriginalWalk x H F s) where
  sections : Canonical.BH.OldSource.Sections x P.frame
  admission : PartnerEntry.Admission P.axes sections

structure Exit (P : OriginalWalk x H F s) where
  Z : Option ℕ → Op x.H
  resolve : (∀ i, Body.project (Z i)) ∧ Pairwise (fun i j => Z i * Z j = 0) ∧
    ∀ v, HasSum (fun i => Z i v) v
  dates : ∀ a : ℕ, (r s.1)^3 < (a : ℝ) → Z (some a) = 0
  bands : ExitBands.Data P.gates P.ports
  decode : ∀ a : ℕ, (a : ℝ) ≤ (r s.1)^3 → ∀ v, Z (some a) v = v ↔ ExitBands.Sector bands a v

def seed {P : OriginalWalk x H F s} (G : Entry P) (g : Mat3) (a : PartnerFrame.Signs)
    (j : Fin P.orient) :=
  PartnerEntry.seed G.admission P.transport g a (ket j)

def moving (P : OriginalWalk x H F s) (E : Exit P) (z : ScalarModel.BH.IdleLaw.Slot)
    (t : ℝ) (a : Option P.partnerFrame.Index) (v : P.transport.K.E) :=
  match z with
  | .resident i m k =>
    if h : 0 < m ∧ k < dimension P.d m then
      (P.transport.body m ⟨k,h.2⟩ a).adjoint (P.transport.ongoing P.turn t i v)
    else 0
  | .departed i outcome =>
    if a.isSome then 0
    else x.F.free (c.length * t) (E.Z outcome (P.transport.lastSector P.turn t i v))

variable {w : Field x} {f : Factors x} {J : ℝ} {B : Canonical.BH.System w f J F}
    {O : Canonical.BH.IdleLaw.Opening B s}

def ofOpening (O : Canonical.BH.IdleLaw.Opening B s) : OriginalWalk x B.H F s :=
  ⟨O.d, O.initial, O.gates, O.walk, O.orient, O.frame, O.partnerFrame, O.ports, O.axes,
    O.transport, O.turn, O.shape, O.join⟩

def ofFeed {b : Radius} {p : Body.Calibration b} (G : Canonical.BH.IdleLaw.Feed p O) :
    Entry (ofOpening O) :=
  ⟨G.sections, G.admission⟩

def ofExit (E : Canonical.BH.IdleLaw.Exit O) : Exit (ofOpening O) :=
  ⟨E.Z, E.resolve, E.dates, E.bands, E.decode⟩

end OriginalWalk

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid

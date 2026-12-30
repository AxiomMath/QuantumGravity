import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest
import QG.Scalar.Laboratory.Communication.Offers.BankProfiles

/-! Laboratory data retained on the same free Hilbert space after registration. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Registration

open ScalarModel ScalarModel.Lab
open Scattering.RadialRegistration (base)
open Canonical.InstalledSupply (Clock)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c) {j k : ℕ}

/-- Registration retains the labelled selector and its literal momentum slices. -/
def labels (D : Labels (base c) j) : Labels r.x j where
  U := D.U
  selects := D.selects
  momentum := D.momentum
  reads := D.reads

/-- The same projection satisfies the laboratory conditions on the registered carrier. -/
theorem projection (D : Labels (base c) j) (P : Op (base c).H)
    (hP : ScalarModel.Lab.projection D P) : ScalarModel.Lab.projection (r.labels D) P := hP

/-- The interaction and all requested flight columns are the original ones. -/
theorem flight (D : Labels (base c) j) (hj : 2 ≤ j) (E : Envelopes)
    (d : Op (base c).H) (hs : IsSelfAdjoint d) (hd : ‖d‖ ≤ physicalS j)
    {I : Type} [Finite I] (τ : I → State (base c).H) {V : Set (Op (base c).H)}
    (hV : IsCompact V) :
    flightRequest (r.labels D) hj E d hs hd τ hV = flightRequest D hj E d hs hd τ hV := rfl

/-- The finite bank retains its modes, projection and excitation columns. -/
def bank (B : Canonical.Timing.DialBank (base c) k) : Canonical.Timing.DialBank r.x k where
  f := B.f
  smooth := B.smooth
  distinct := B.distinct
  Q := B.Q
  finite := B.finite
  V := B.V
  one := B.one
  orthogonal := B.orthogonal
  reverse := B.reverse

variable {ι : Type} {m : ℕ} {A : OscFrame (baseField c) ι} {A' : OscFrame r.field ι}
  {O : Ordinary A} {O' : Ordinary A'} {F : Canonical.Spares.Frame O m}
  {F' : Canonical.Spares.Frame O' m}

/-- Equal spare quadratures retain the disjointness certificate for the same dial modes. -/
def modes (M : QG.Scalar.Laboratory.InstalledDialModes F k) (hq : F'.q = F.q) (hp : F'.p = F.p) :
    QG.Scalar.Laboratory.InstalledDialModes F' k where
  f := M.f
  smooth := M.smooth
  distinct := M.distinct
  disjoint := by simpa only [hq, hp] using M.disjoint
  unitSupport := M.unitSupport

/-- The registered bank has the same sharp stock on the original ladder columns. -/
theorem sharp (M : QG.Scalar.Laboratory.InstalledDialModes F k) (hq : F'.q = F.q) (hp : F'.p = F.p)
    {T : Columns (base c).H (Clock k → ℕ)} {D R : ℝ}
    {B : Canonical.Timing.DialBank (base c) k} (h : SignedBank.SharpStock M T D R B) :
    SignedBank.SharpStock (r.modes M hq hp) T D R (r.bank B) := by
  have hModes : (r.bank B).f = (r.modes M hq hp).f := h.modes
  obtain ⟨hDisjoint, hLow⟩ := (r.modes M hq hp).forInstalledLowGram (r.bank B) hModes
  exact ⟨hModes, h.nonzero, h.sign, hDisjoint, hLow, h.zeroClock, h.stockCut, h.rowCut,
    h.ordinaryColumn⟩

end QG.Scalar.Measurements.Laboratory.Registration

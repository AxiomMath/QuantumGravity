import QG.Scalar.Laboratory.Communication.Controllers.UniformChargeBefore
import QG.Scalar.Laboratory.Communication.Controllers.UniformFlightBand
import QG.Scalar.Fields.Operators.MixedLadders

/-! The ordinary spare columns and corrected axes of a registered frame
can be used at the elementary boundary. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.InstalledSupply
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Measurements.Laboratory.Registration

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c) {n m j order : ℕ} {ε : ℝ}

def baseSpares (E : Equipment r.field (physicalS j) n)
    (U : Canonical.Timing.StockBand E.modes j ε) (F : Canonical.Spares.Frame U.D m) :
    Canonical.Spares.Frame (r.baseBand (A₀ := (r.before E).modes) rfl rfl U).D m :=
  { F with }

/-- Install the same corrected quadratures at the elementary boundary
using the original packet and the same ordinary spare columns. -/
theorem baseFrame (E : Equipment r.field (physicalS j) n)
    (U : Canonical.Timing.StockBand E.modes j ε)
    {F : Canonical.Spares.Frame U.D m} (P : Frame U F order) :
    ∃ F₀ : Canonical.Spares.Frame (r.baseBand (A₀ := (r.before E).modes) rfl rfl U).D m,
      ∃ P₀ : Frame (r.baseBand (A₀ := (r.before E).modes) rfl rfl U) F₀ order,
        P₀.q = P.q ∧ P₀.p = P.p := by
  let U₀ := r.baseBand (A₀ := (r.before E).modes) rfl rfl U
  let F₀ := r.baseSpares E U F
  obtain ⟨P₀, _, hq, hp, _⟩ := Fields.installedFrame (x := base c)
    E.a E.B E.b E.hx (baseField c) (order := order) U₀ F₀
    (χ := P.χ) P.cutoff (q := P.q) (p := P.p) (clock := P.clock)
    P.species P.clockSpecies P.skew P.corrected P.correctedWorking P.correctedClock
    P.packets P.distinctPackets
  exact ⟨F₀, P₀, hq, hp⟩

end QG.Scalar.Measurements.Laboratory.Registration

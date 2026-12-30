import QG.Scalar.Laboratory.Communication.Controllers.UniformFrame
import QG.Scalar.Laboratory.Communication.Offers.StageDesign
import QG.Scalar.Laboratory.Communication.Offers.StageCorrection

/-! Choose corrected-frame readiness before the later registration. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.InstalledSupply

namespace QG.Scalar.Measurements.Laboratory.StageDesign

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- One elementary readiness threshold works on every later registered
chart with the chosen spare plan. -/
theorem uniform_correctedReady {c : Constants} {k : ℕ}
    (A : StageDesign (baseField c) k) (b : Budget k) :
    ∀ᶠ j in atTop, ∀ r : Registration c, (r.plan A.H).CorrectedReady r.field b j := by
  filter_upwards [A.H.eventually_correctedReady (baseField c) b A.E.a A.E.B A.E.b A.E.hx]
    with j hReady
  intro r E U F M hE hM hq hp
  let U₀ := r.baseBand (A₀ := (r.before E).modes) rfl rfl U
  let F₀ := r.baseSpares E U F
  let M₀ : QG.Scalar.Laboratory.InstalledDialModes F₀ U₀.r := { M with }
  obtain ⟨P₀, hχ, hClock, hq₀, hp₀⟩ := hReady (r.before E) U₀ F₀ M₀ hE hM hq hp
  obtain ⟨P, hPχ, hPq, hPp, hPclock⟩ := Fields.installedFrame (x := r.x)
    E.a E.B E.b E.hx r.field (order := graphOrder k) U F
    (χ := P₀.χ) P₀.cutoff (q := P₀.q) (p := P₀.p) (clock := P₀.clock)
    P₀.species P₀.clockSpecies P₀.skew P₀.corrected P₀.correctedWorking P₀.correctedClock
    P₀.packets P₀.distinctPackets
  exact ⟨P, hPχ.trans hχ, hPclock.trans hClock, hPq.trans hq₀, hPp.trans hp₀⟩

end QG.Scalar.Measurements.Laboratory.StageDesign

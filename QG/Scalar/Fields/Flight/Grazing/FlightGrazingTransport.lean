import QG.Scalar.Fields.Flight.Grazing.FlightGrazingMass
import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Geometry.Flow.TangentKernel
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions

/-! Symplectic transport and the mass of a fitted grazing packet. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open QG.ScalarModel
open QG.Scalar.Geometry (AmpCore EinsteinFlow)
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions (energyFlight)
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol (ordinaryPacket)

set_option autoImplicit false

theorem flight_grazing_transport {c : Constants} (F : EinsteinFlow c)
    {d A δ D t : ℝ} (W : F.TangentWindow d A)
    (hδ : δ ∈ Ioc 0 d) (hD : 4*D < F.time / δ)
    {z : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) (ht : |t| < D)
    {f g : Amp} (hf : AmpCore c f) (hg' : AmpCore c g) :
    let p := toAmp c (energyFlight F z 0 t f)
    let q := toAmp c (energyFlight F z 0 t g)
    Amplitude p ∧ Amplitude q ∧
    (pairAmp p q).im = (pairAmp (toAmp c f) (toAmp c g)).im := by
  intro p q
  have hStart : |(0 : ℝ)| ≤ D := by
    rw [abs_zero]
    exact (abs_nonneg t).trans ht.le
  have hWait : |t - 0| ≤ F.time / δ := by
    rw [sub_zero]
    linarith [abs_nonneg t]
  have hInterval := W.at_date hδ hz hb hD hg hStart
  exact ⟨((hInterval.physical hf).1 (t - 0) hWait).1.2,
    ((hInterval.physical hg').1 (t - 0) hWait).1.2, hInterval.symplectic hWait hf hg'⟩

theorem flight_grazing_unit {c : Constants} (F : EinsteinFlow c) {M : ℝ} (hM : 1 ≤ M) :
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ {d A δ D t : ℝ}, ∀ (_W : F.TangentWindow d A),
    δ ∈ Ioc 0 d → 4*D < F.time / δ →
    ∀ {z : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
    (∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) → |t| < D →
    ∀ {f g : Amp}, AmpCore c f → AmpCore c g →
    |(pairAmp (toAmp c f) (toAmp c g)).im - 1| ≤ η →
    ∀ {lam : ℝ}, 0 < lam → Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
    ∀ {u : Amp}, Amplitude u →
    normAmp (toAmp c (energyFlight F z 0 t f) - ordinaryPacket lam u) ≤ η →
    normAmp (toAmp c (energyFlight F z 0 t g) - ordinaryPacket lam (Complex.I • u)) ≤ η →
    |(normAmp u)^2-1| ≤ ε := by
  intro ε hε
  obtain ⟨η, hη, hMass⟩ := flight_grazing_mass hM ε hε
  refine ⟨η, hη, ?_⟩
  intro d A δ D t W hδ hD z hz hb hg ht f g hf hg' hpair lam hlam hroot hinv u hu hp hq
  obtain ⟨hpValid, hqValid, hTransport⟩ := flight_grazing_transport F W hδ hD hz hb hg ht hf hg'
  refine hMass hlam hroot hinv hu hpValid hqValid ?_ hp hq
  rw [hTransport]
  exact hpair

end QG.Scalar.Fields

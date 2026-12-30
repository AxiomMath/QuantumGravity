import QG.Scalar.Measurements.Stations.StationBlankPrice

/-! Keep the calibrated equipment spectra and the pilot allowance with
the physical system. The blank and the live input use the same arms. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
    {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
    {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {k : Scale N}
    {C₅ : Encoder} {E : Code k C₅}

/-- The total spectra price every joint state on the installed splits.
The additional pilot work bound is uniform in the incoming state. -/
structure StationInstallationPrices (I : Installation w S P k E L C) where
  writer : ∀ β, WriterAdmission.FreeCharge (I.write β)
  writer_nonnegative : ∀ β, (writer β).total.nonnegative
  reader : ∀ d, ReaderAdmission.FreeCharge (I.get d)
  reader_nonnegative : ∀ d, (reader d).total.nonnegative
  incoming : ∀ d σ base, MeanBound σ x.D.energy base → PilotPrice (I.pilot d) σ base

/-- One set of spectra per installed system, before the input and mask. -/
abbrev StationNetworkPrices (U : Network w S P) :=
  ∀ n L h, StationInstallationPrices (U.system n L h)

theorem StationInstallationPrices.blank {I : Installation w S P k E L C}
    (prices : StationInstallationPrices I) {δ : ℝ} (hL : 0 < L) (hC : 0 < C)
    (sound : Sound I δ) (d : Fin 5) (β : P.box) {σ : State x.H}
    (reduced : Reduced (waitMap x (L*(I.pilot d).ready)) (I.write β).field σ) :
    PilotPrice (I.pilot d) σ (stateMean (I.write β).field x.D.energy) :=
  stationBlankPrice I hL hC sound d β (prices.incoming d) reduced

end QG.Scalar.Measurements.Stations

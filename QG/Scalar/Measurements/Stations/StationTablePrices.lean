import QG.Scalar.Measurements.Stations.StationInstallationPrices

/-! Retain the calibrated table's prices on its assembled installation. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {k : Scale N}
  {C₅ : Encoder} {E : Code k C₅}

/-- Transport the price witnesses along the installed writer and reader identities. -/
theorem stationTablePrices (I : Installation w S P k E L C)
    {A : Slots P k} {W : ∀ β : P.box, Writer w S P A E β L C}
    {T : Fin 5 → PilotPlan w P N L C} {get : ∀ d, Reader w S A (T d)}
    (ports : I.ports = A) (write : ∀ β, HEq (I.write β) (W β))
    (pilot : I.pilot = T) (read : ∀ d, HEq (I.get d) (get d))
    (writers : ∀ β, ∃ Q : WriterAdmission.FreeCharge (W β), Q.total.nonnegative)
    (readers : ∀ d, ∃ Q : ReaderAdmission.FreeCharge (get d), Q.total.nonnegative)
    (incoming : ∀ d σ base, MeanBound σ x.D.energy base → PilotPrice (T d) σ base) :
    Nonempty (StationInstallationPrices I) := by
  subst A
  subst T
  have installedWriters (β : P.box) :
      ∃ Q : WriterAdmission.FreeCharge (I.write β), Q.total.nonnegative := by
    rw [eq_of_heq (write β)]
    exact writers β
  have installedReaders (d : Fin 5) :
      ∃ Q : ReaderAdmission.FreeCharge (I.get d), Q.total.nonnegative := by
    rw [eq_of_heq (read d)]
    exact readers d
  exact ⟨{
    writer := fun β => (installedWriters β).choose
    writer_nonnegative := fun β => (installedWriters β).choose_spec
    reader := fun d => (installedReaders d).choose
    reader_nonnegative := fun d => (installedReaders d).choose_spec
    incoming := incoming }⟩

end QG.Scalar.Measurements.Stations

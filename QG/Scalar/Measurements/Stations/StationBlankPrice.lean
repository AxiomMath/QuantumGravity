import QG.Scalar.Measurements.Survey.Apparatus.NativePilotStages

/-! Price every presentation of the separately advanced writer blank. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open QG.Scalar.Laboratory.NativePilotAdmission (blank_energy_law)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ} {k : Scale N}
  {C₅ : Encoder} {E : Code k C₅}

/-- The writer's positive base price certifies a finite mean. The wait
preserves that mean at the pilot entrance. -/
theorem stationBlankPrice (I : Installation w S P k E L C) {δ : ℝ}
    (hL : 0 < L) (hC : 0 < C) (sound : Sound I δ) (d : Fin 5) (β : P.box)
    (incoming : ∀ σ base, MeanBound σ x.D.energy base → PilotPrice (I.pilot d) σ base)
    {σ : State x.H}
    (reduced : Reduced (waitMap x (L*(I.pilot d).ready)) (I.write β).field σ) :
    PilotPrice (I.pilot d) σ (stateMean (I.write β).field x.D.energy) := by
  have writerPrice : (I.write β).price := ((sound β).2 d).1.2.2.1
  have basePos : 0 < stateMean (I.write β).field x.D.energy :=
    (div_pos hL hC).trans_le writerPrice.1
  have finite : (I.write β).field.mean x.D.energy ≠ ⊤ := by
    intro h
    exact basePos.ne' (by rw [stateMean, h, ENNReal.toReal_top])
  have meanEq : σ.mean x.D.energy = (I.write β).field.mean x.D.energy := by
    rw [trueMean, trueMean, blank_energy_law (T := I.pilot d) (I.write β) reduced]
  apply incoming σ
  exact ⟨meanEq.le.trans (ENNReal.ofReal_toReal finite).symm.le, basePos.le⟩

end QG.Scalar.Measurements.Stations

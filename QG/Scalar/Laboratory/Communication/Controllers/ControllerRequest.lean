import QG.Scalar.Laboratory.Communication.Controllers.Preplacement
import QG.Scalar.Laboratory.Communication.Controllers.InstalledController

/-! A carried controller announces the exact drive and preset columns
used by the entrance and flight comparisons. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Labels)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}
  (K : UnitController E₀ install₀ F₀ P R η r)

/-- The carried bank is orthogonal to the addressed axes of the actual
equipment, by the installed dial on its scaled spare frame. -/
theorem UnitController.scaledClockPlane (E : Equipment w (physicalS j) (linkCount k)) :
    clockPlane (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank) E.modes := by
  let F := ScaledSpares.stageSpares E₀ E F₀
  obtain ⟨hq, hp⟩ := ScaledSpares.stageSpares_axes E₀ E F₀
  have hOne : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  let modes : QG.Scalar.Laboratory.InstalledDialModes F r := ScaledDial.modes K.modes hOne hq hp
  let bank := ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank
  have hAmp : bank.f = modes.f := by
    funext s l
    rw [ScaledBank.bank_f, ScaledDial.modes_f, K.sharp.modes]
  have hDisjoint := (modes.forInstalledLowGram bank hAmp).1
  intro s l i
  simpa only [(F.first i).1, (F.first i).2] using hDisjoint s l (.inl i)

/-- At sufficiently large scale the carried drive fits the same request
norm budget, since unitary transport does not increase its norm. -/
theorem UnitController.eventually_scaledDrive_norm :
    ∀ᶠ j : ℕ in atTop, ‖carry (E₀.B.scaling (physicalS j)) K.d‖ ≤ physicalS j := by
  have hScale : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (hScale.eventually_ge_atTop ‖K.d‖).mono fun j hj =>
    (carryBound (E₀.B.scaling (physicalS j)) K.d).trans hj

/-- The exact request of the carried controller on the physical equipment. -/
def UnitController.request (E : Equipment w (physicalS j) (linkCount k)) (b : Budget k)
    (labels : Labels x j) (hj : 2 ≤ j)
    (hc : ‖carry (E₀.B.scaling (physicalS j)) K.d‖ ≤ physicalS j)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r) : Request x.H j :=
  E.request labels hj b.packet (carry (E₀.B.scaling (physicalS j)) K.d)
    (ScaledBank.conjugateRows_bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank K.conjugate).1
    hc (K.scaledPulse e j)

end QG.Scalar.Measurements.Laboratory

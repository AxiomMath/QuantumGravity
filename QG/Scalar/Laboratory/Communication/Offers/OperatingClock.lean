import QG.Scalar.Laboratory.Communication.Controllers.OperatingTable
import QG.Scalar.Laboratory.Communication.Offers.ScaledSharpStock

/-! The placed operating table retains the scaled controller's sharp clock
stock and its exact ordinary and reflected ladders. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.OperatingTable

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Program)

set_option autoImplicit false

private theorem scale_one_le (j : ℕ) : 1 ≤ physicalS j := by
  unfold physicalS
  exact one_le_pow₀ (by norm_num)

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
  {E : Equipment w (physicalS j) (linkCount k)} {U : StockBand E.modes j (tolerance k)}
  {K : UnitController E₀ install₀ F₀ P R η U.r}
  {encoding : ℕ ≃ Occupations (StageIndex (linkCount k)) m U.r}
  (T : OperatingTable E U K encoding)

/-- The installed dial modes in the operating table's actual spare frame. -/
def dialModes : QG.Scalar.Laboratory.InstalledDialModes T.F U.r :=
  ScaledDial.modes K.modes (scale_one_le j) T.q T.p

/-- The controller's scaled stock is sharp on the operating table's
literal bank, with both energy and radius caps at the physical scale. -/
theorem clockSharpStock :
    SignedBank.SharpStock T.dialModes (ScaledLadders.columns E₀.B (physicalS j) K.T)
      (K.D / physicalS j) (R / physicalS j) U.modes := by
  rw [T.bank]
  exact ScaledSharpStock.sharpStock E₀.B (PresetScale.unit_fock E₀) (scale_one_le j)
    K.modes T.q T.p K.sharp

include T in
/-- The same physical columns give the ordinary ladders at the actual
clock addresses, including the reflection mate of every mode. -/
theorem clockLadders :
    ∀ i, ladderAt (ScaledLadders.columns E₀.B (physicalS j) K.T)
      (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp U.modes i))) (w.freeΦ (modeP (clockAmp U.modes i))) i := by
  have hL := ScaledDial.ladders (w' := w) K.modes (scale_one_le j) T.q T.p
    E₀.a E₀.B E₀.b E₀.hx K.T K.ladder
  simpa only [clockAmp, T.clockSharpStock.modes, ScaledDial.clockLabel, dialModes] using hL

end QG.Scalar.Measurements.Laboratory.OperatingTable

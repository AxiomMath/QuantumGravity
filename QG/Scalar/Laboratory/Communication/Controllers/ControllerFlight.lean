import QG.Scalar.Laboratory.Communication.Offers.UnitController
import QG.Scalar.Laboratory.Communication.Controllers.ScaledFrames
import QG.Scalar.Laboratory.Communication.Offers.ScaledList
import QG.Scalar.Laboratory.Communication.Offers.PresetScale

/-! A common signed-flight rule on the actual apparatus request, at
every required order and after fixing the common unit clock drive. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Recognition Boson Canonical.InstalledSupply
open Canonical.Timing (Preset)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m r : ℕ}
  {E₀ : Equipment w₀ 1 n} {install : Program → State x.H} {F : Canonical.Spares.Frame E₀.D m}
  {ε M ρ κ δ R η : ℝ} {P : UnitTable E₀ install F ε M ρ κ δ}

local instance controllerPresetFinite : Finite Preset := Fields.preset_finite

theorem UnitController.eventually_flight (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hRows : RowOrders (E₀.B.jointEnergy c.hbar 1) (Equipment.ordinaryRows (j := 0) E₀))
    (hPulse : ∀ s, ListOrders (E₀.B.jointEnergy c.hbar 1) (K.pulse e s).vec)
    (A : Envelopes) {C : ℝ} (hC : confined A C) (q : ℕ) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ D : ℕ, ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n) (U : Canonical.Timing.StockBand E.modes j ε),
        E.D = ScaledSpares.stageOrdinary E₀ E →
        U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = A →
        U.d = carry (E₀.B.scaling (physicalS j)) K.d →
        ∀ (τ : Preset → State x.H) (hj : 2 ≤ j) (hc : ‖U.d‖ ≤ physicalS j),
          (∀ s i, (τ s).vec i = E₀.B.scaling (physicalS j) ((K.pulse e s).vec i)) →
          (E.request U.labels hj U.E U.d U.symmetry.1 hc τ).Covers U.P →
          FlightRule U E₀.B q D p ∧
            CoveredFrames U (comparisonOrder q (D+1)+3) τ E.ordinaryRows := by
  obtain ⟨p, hp, h⟩ := eventually_scaledFrames w hOrders (PresetScale.unit_fock E₀)
    K.conjugate hRows hPulse A hC q
  refine ⟨p, hp, fun D => ?_⟩
  filter_upwards [h D] with j hj
  intro E U hD hB hE hd τ hTwo hc hτ hCover
  exact hj U hB hE hd (hj := hTwo) (hc := hc) (hs := U.symmetry.1)
    (hW := E.ordinaryRows_compact) hτ (ScaledList.ordinaryRows_scale E₀ E hD)
    E.ordinaryRows_norm hCover

end QG.Scalar.Measurements.Laboratory

import QG.Scalar.Laboratory.Communication.WorkingSpace.OrdinaryPrices
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeOrders
import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseOrders
import QG.Scalar.Laboratory.Communication.Controllers.ControllerFlight
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance

/-! Close both ordinary power estimates used by the frame list.
The signed-flight order is fixed before the entrance price. -/

noncomputable section
open Filter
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

theorem Equipment.ordinary_orders {j : ℕ} (E : Equipment w (physicalS j) n) :
    RowOrders (E.B.jointEnergy c.hbar 1) E.ordinaryRows := by
  have hStone := fun f => @Fields.field_ordinary c x E.a E.B E.b E.hx w f
  have hq := fun i => (E.modes.skew.1 i).1
  have hp := fun i => (E.modes.skew.1 i).2
  have hwq := fun i => (E.axes_weighted i).1
  have hwp := fun i => (E.axes_weighted i).2
  exact E.ordinaryRows_rowOrders _ (E.B.joint_nonnegative c.quantum zero_le_one)
    (ordinary_field_orders E.B c.quantum hq hwq _ hStone)
    (ordinary_field_orders E.B c.quantum hp hwp _ hStone)
    (ordinary_unit_prices (x := x) E.B c.quantum _ hStone E.modes.skew E.axes_weighted
      E.D.toColumns E.D.ladder)
    (ordinary_line_prices E.B c.quantum hq hwq)

theorem Equipment.vacuum_joint_orders {L : ℝ} (E : Equipment w L n) (j : ℕ) :
    (E.B.jointEnergy c.hbar 1).graphBound j x.o 1 := by
  have ho : x.o = E.B.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rw [E.hx] at h
    exact h
  rw [ho]
  exact ⟨_, Fields.relativeEntry_vacuum_joint_graph _ _ _, E.B.vac_norm.le⟩

theorem UnitController.pulse_orders (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (s : Preset) :
    ListOrders (E₀.B.jointEnergy c.hbar 1) (K.pulse e s).vec := by
  have hStone := fun f => @Fields.field_ordinary c x E₀.a E₀.B E₀.b E₀.hx w₀ f
  have hL (i : Clock r) : ladderAt K.T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w₀.freeΦ (modeQ (clockAmp K.bank i))) (w₀.freeΦ (modeP (clockAmp K.bank i))) i := by
    unfold clockAmp
    rw [K.sharp.modes]
    exact K.ladder i
  exact K.pulse_listOrders _ (E₀.B.joint_nonnegative c.quantum zero_le_one)
    E₀.vacuum_joint_orders
    (ordinary_field_orders E₀.B c.quantum (fun i => (F.pairs.1 i).1)
      (fun i => (E₀.spare_weighted F i).1) _ hStone)
    (ordinary_field_orders E₀.B c.quantum (fun i => (F.pairs.1 i).2)
      (fun i => (E₀.spare_weighted F i).2) _ hStone)
    (ordinary_unit_prices (x := x) E₀.B c.quantum _ hStone F.pairs
      (E₀.spare_weighted F) F.toColumns F.ladder)
    (ordinary_unit_prices (x := x) E₀.B c.quantum _ hStone (QG.Scalar.Laboratory.clockAmp_shift K.bank)
      (WeightedLabel.clock K.bank) K.T hL)
    (ordinary_line_prices E₀.B c.quantum (fun i => (E₀.modes.skew.1 i).2)
      (fun i => (E₀.axes_weighted i).2)) e s

/-- The signed flight and the whole frame list for the common controller,
with no additional ordinary graph assumptions. -/
theorem UnitController.eventually_controller_flight (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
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
            CoveredFrames U (comparisonOrder q (D+1)+3) τ E.ordinaryRows :=
  K.eventually_flight e w hOrders (Equipment.ordinary_orders (j := 0) E₀) (K.pulse_orders e) A hC q

end QG.Scalar.Measurements.Laboratory

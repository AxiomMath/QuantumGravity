import QG.Scalar.Laboratory.Communication.Offers.UnitController
import QG.Scalar.Laboratory.Communication.Offers.ScaledPulse
import QG.Scalar.Laboratory.Communication.Offers.PresetScale

/-! Transport the selected pulse and the aligned spare reset through the
same dilation as the selected bank and circle. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program)
open AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m r j : ℕ}
  {E₀ : Equipment w₀ 1 n} {install : Program → State x.H}
  {F : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install F ε M ρ κ δ}

/-- Keep the unit preset's means and gates and scale its physical slots. -/
def UnitTable.scaledCircle (P : UnitTable E₀ install F ε M ρ κ δ)
    (E : Equipment w (physicalS j) n) (s : Preset) :
    Circle (ScaledSpares.stageOrdinary E₀ E) (physicalS j) ε
      (PresetTable.means E₀ install s) (PresetTable.gates E₀ install s)
      ((PresetTable.slots E₀ install s).map (ScaledCircle.scaleSlot (physicalS j))) :=
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  ScaledCircle.circle E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2 (P s).circle

/-- Carry the individual columns of the selected unit pulse on the
original occupation enumeration. -/
def UnitController.scaledPulse (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (j : ℕ) (s : Preset) : State x.H where
  vec i := E₀.B.scaling (physicalS j) ((K.pulse e s).vec i)
  trace_one := by
    simpa only [LinearIsometryEquiv.norm_map] using (K.pulse e s).trace_one

theorem UnitController.scaledPulse_vec (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (j : ℕ) (s : Preset) (i : ℕ) :
    (K.scaledPulse e j s).vec i = E₀.B.scaling (physicalS j) ((K.pulse e s).vec i) := rfl

theorem AlignedReset.ordinaryReset_stageSpares_vec (E : Equipment w (physicalS j) n)
    (F : Canonical.Spares.Frame E₀.D m) (e : ℕ ≃ Occupations (StageIndex n) m r) (i : ℕ) :
    (ordinaryReset (ScaledSpares.stageSpares E₀ E F) e).vec i =
      E₀.B.scaling (physicalS j) ((ordinaryReset F e).vec i) :=
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  ScaledReset.ordinaryReset_vec_scaling E₀.a E₀.B E₀.b E₀.hx (PresetScale.unit_fock E₀)
    E.hS hAxes.1 hAxes.2 F e i

/-- The transported pulse satisfies the same preparation tolerance with
the actual scaled spare reset and the transported bank and circle. -/
theorem UnitController.scaledPulse_prepared (K : UnitController E₀ install F P R η r)
    (E : Equipment w (physicalS j) n) (e : ℕ ≃ Occupations (StageIndex n) m r) (s : Preset) :
    Canonical.Spares.prepared (ScaledSpares.stageSpares E₀ E F)
      (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank) (P.scaledCircle E s) s
      (K.scaledPulse e j s) (ordinaryReset (ScaledSpares.stageSpares E₀ E F) e) := by
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have hψ : (P.scaledCircle E s).ψ = (P s).circle.ψ := rfl
  refine ⟨ordinaryReset_reset _ e, ?_⟩
  simp_rw [UnitController.scaledPulse_vec, ordinaryReset_stageSpares_vec,
    ScaledReset.pilotShift_scaling E₀.B (PresetScale.unit_fock E₀) E.hS hAxes.2,
    ScaledPulse.startClock_scaling E₀.B (PresetScale.unit_fock E₀) E.hS K.bank hψ,
    ← map_sub, LinearIsometryEquiv.norm_map]
  exact (K.prepared e s).2

end QG.Scalar.Measurements.Laboratory

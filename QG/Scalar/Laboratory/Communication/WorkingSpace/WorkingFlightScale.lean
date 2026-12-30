import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingFlights
import QG.Scalar.Laboratory.Communication.Controllers.ControllerScale
import QG.Scalar.Laboratory.Communication.Offers.ScaledWaitCentre
import QG.Scalar.Laboratory.Communication.Offers.ScaledList
import QG.Scalar.Measurements.Laboratory.Calendar

/-! Pull the physical flights back to the same unit compact tests. -/

noncomputable section

open Filter Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Boson Canonical.InstalledSupply Canonical.Timing OccupationSeries
open ScalarModel.Lab (Program centres)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ : Field x} {k m r : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R₀ η : ℝ}
  {P : UnitTable E₀ install F₀ (tolerance k) M ρ κ δ}

/-- A single scale tail controls every pulled-back centre flight through
an actual ordinary return of any scaled equipment with the specified drive. -/
theorem UnitController.eventually_workingFlight_error (K : UnitController E₀ install F₀ P R₀ η r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r) (w : Field x)
    (F : ℕ → Set (Op x.H)) (hNorm : ∀ j, ∀ Q ∈ F j, ‖Q‖ ≤ 1)
    (hComm : ∀ (b : StageIndex (linkCount k) → ℕ) (v : E₀.D.rem.E),
      ∀ γ > (0 : ℝ), ∀ᶠ j in atTop, ∀ Q ∈ F j,
        ‖(Q * matrixUnit E₀.D.toColumns b 0 - matrixUnit E₀.D.toColumns b 0 * Q)
          (E₀.D.V 0 v)‖ ≤ γ)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ j in atTop, ∀ Q ∈ F j,
      ∀ (E : Equipment w (physicalS j) (linkCount k)) (U : StockBand E.modes j (tolerance k)),
        E.D = ScaledSpares.stageOrdinary E₀ E → U.B = QG.Scalar.Laboratory.LabTriangle.triangle →
        U.d = carry (E₀.B.scaling (physicalS j)) K.d →
        ∀ (R : Op x.H), R ∈ returns E.ordinaryRows →
        ∀ (s : Preset) (t : ℝ), t ∈ Icc (-(physicalS j)) (4 * physicalS j) →
        ∀ h : ℝ, |h| ≤ 5 * physicalS j →
          let u (i : ℕ) := (E₀.B.scaling (physicalS j)).symm
            (lowWait U centres h (R (lowWait U centres (t + physicalS j) ((K.scaledPulse e j s).vec i))))
          centreColumnError (Q ∘ u)
            (workingSpectator E₀.D.toColumns (workingZeroCompression E₀.D.toColumns Q) ∘ u) ≤
              ENNReal.ofReal B := by
  let _ : Finite Preset := Fields.preset_finite
  filter_upwards [eventually_workingFlight_columns E₀.D.toColumns K.d K.conjugate.1 (K.pulse e)
    (Equipment.ordinaryRows (j := 0) E₀) (Equipment.ordinaryRows_compact (j := 0) E₀)
    (Equipment.ordinaryRows_norm (j := 0) E₀) F hNorm hComm hB] with j hj
  intro Q hQ E U hD hTriangle hDrive R hR s t ht h hh
  let J := E₀.B.scaling (physicalS j)
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hRows : returns E.ordinaryRows = carry J '' returns (Equipment.ordinaryRows (j := 0) E₀) := by
    rw [← ScaledList.ordinaryRows_scale E₀ E hD, returns_carry]
  rw [hRows] at hR
  obtain ⟨R, hR, rfl⟩ := hR
  have htUnit : t / physicalS j ∈ Icc (-1 : ℝ) 4 :=
    ⟨(le_div_iff₀ hS).mpr (by simpa only [neg_mul, one_mul] using ht.1),
      (div_le_iff₀ hS).mpr ht.2⟩
  have hhUnit : |h / physicalS j| ≤ 5 := by
    rw [abs_div, abs_of_pos hS]
    exact (div_le_iff₀ hS).mpr hh
  have hColumn (i : ℕ) :
      J.symm (lowWait U centres h (carry J R
        (lowWait U centres (t + physicalS j) ((K.scaledPulse e j s).vec i)))) =
      circleWait K.d K.conjugate.1 (h / physicalS j)
        (R (circleWait K.d K.conjugate.1 (t / physicalS j + 1) ((K.pulse e s).vec i))) := by
    rw [K.scaledPulse_vec, lowWait_at_centres_carry U hTriangle J K.conjugate.1 hDrive (t + physicalS j),
      carryAt, lowWait_at_centres_carry U hTriangle J K.conjugate.1 hDrive h, J.symm_apply_apply,
      add_div, div_self hS.ne']
  let u (i : ℕ) := J.symm (lowWait U centres h (carry J R
    (lowWait U centres (t + physicalS j) ((K.scaledPulse e j s).vec i))))
  have hu : u = fun i => circleWait K.d K.conjugate.1 (h / physicalS j)
      (R (circleWait K.d K.conjugate.1 (t / physicalS j + 1) ((K.pulse e s).vec i))) :=
    funext hColumn
  change centreColumnError (Q ∘ u)
    (workingSpectator E₀.D.toColumns (workingZeroCompression E₀.D.toColumns Q) ∘ u) ≤ ENNReal.ofReal B
  rw [hu]
  exact hj Q hQ s R hR (t / physicalS j) htUnit (h / physicalS j) hhUnit

end QG.Scalar.Measurements.Laboratory

import QG.Scalar.Laboratory.Controls.LabSpareVacuumReset
import QG.Scalar.Laboratory.Controls.LabSelectedPreparation

/-! Full clock pulses on the exact joint reset, using the finite bank
already selected for its column and profile bounds. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step pilotShift)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {m r : ℕ}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- The original shifted joint reset has square mass one in the untouched
clock factor, using the same enumeration as the physical reset. -/
theorem labSpareVacuumReset_coordinate_hasSum (F : Canonical.Spares.Frame D m)
    (T : Columns x.H (Clock r → ℕ)) (y : Means ι)
    (hZero : ∀ j, pilotShift A y ((labSpareVacuumReset F).vec j) ∈ range (T.V 0)) :
    HasSum (fun j => ‖zeroClockCoordinate T (pilotShift A y ((labSpareVacuumReset F).vec j))‖ ^ 2) 1 := by
  refine (labSpareVacuumReset F).trace_one.congr_fun fun j => ?_
  rw [← (T.V 0).norm_map (zeroClockCoordinate T _),
    zeroClockCoordinate_reconstruct T (hZero j), (pilotShift A y).norm_map]

/-- The normalized original full pulse on each joint reset column. -/
def labSpareClockState (F : Canonical.Spares.Frame D m) (T : Columns x.H (Clock r → ℕ))
    (C : Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ j, pilotShift A y ((labSpareVacuumReset F).vec j) ∈ range (T.V 0)) : State x.H where
  vec j :=
    ordinaryClockPulse T C s (zeroClockCoordinate T (pilotShift A y ((labSpareVacuumReset F).vec j)))
  trace_one := (labSpareVacuumReset_coordinate_hasSum F T y hZero).congr_fun fun j => by
    rw [ordinaryClockPulse_norm T C hw]

/-- The bank's preparation error on the shifted joint reset controls the
full pulse error with the original tolerance and the same bank. -/
theorem labSpareClockState_prepared (F : Canonical.Spares.Frame D m)
    (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    (C : Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ j, pilotShift A y ((labSpareVacuumReset F).vec j) ∈ range (T.V 0))
    (hColumn : ∀ k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    (hPrep : let u j := zeroClockCoordinate T (pilotShift A y ((labSpareVacuumReset F).vec j))
      (∑' j, ENNReal.ofReal (‖T.V 0 (u j) - B.Q (T.V 0 (u j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2)) :
    Canonical.Spares.prepared F B C s (labSpareClockState F T C hw s hZero) (labSpareVacuumReset F) := by
  refine ⟨labSpareVacuumReset_reset F, (ENNReal.tsum_le_tsum fun j => ?_).trans hPrep⟩
  let v := pilotShift A y ((labSpareVacuumReset F).vec j)
  have hReconstruct : T.V 0 (zeroClockCoordinate T v) = v :=
    zeroClockCoordinate_reconstruct T (hZero j)
  change ENNReal.ofReal (‖ordinaryClockPulse T C s (zeroClockCoordinate T v) -
    startClock B C s v‖ ^ 2) ≤
    ENNReal.ofReal (‖T.V 0 (zeroClockCoordinate T v) - B.Q (T.V 0 (zeroClockCoordinate T v))‖ ^ 2)
  rw [hReconstruct]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (selectedBank_fullPulse_error T B C hw s hColumn v) 2)

/-- Both full pulses use the same joint vacuum reset and the same finite
bank, with exact columns and the canonical spare preparation predicate. -/
theorem exists_labSpareClockState_prepared_pair (F : Canonical.Spares.Frame D m)
    (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    {S : Bool → ℝ} {y : Bool → Means ι} {g : Bool → List (Step ι)} {t : Bool → List (ℝ × ℝ)}
    (C : ∀ b, Circle D (S b) ε (y b) (g b) (t b)) (hw : ∀ b, 0 < (C b).weight r)
    (s : Bool → Preset)
    (hZero : ∀ b j, pilotShift A (y b) ((labSpareVacuumReset F).vec j) ∈ range (T.V 0))
    (hColumn : ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    (hPrep : let u b j := zeroClockCoordinate T (pilotShift A (y b) ((labSpareVacuumReset F).vec j))
      ∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.Q (T.V 0 (u b j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2)) :
    ∃ τ : Bool → State x.H,
      (∀ b j, (τ b).vec j = ordinaryClockPulse T (C b) (s b)
        (zeroClockCoordinate T (pilotShift A (y b) ((labSpareVacuumReset F).vec j)))) ∧
      ∀ b, Canonical.Spares.prepared F B (C b) (s b) (τ b) (labSpareVacuumReset F) := by
  let τ b := labSpareClockState F T (C b) (hw b) (s b) (hZero b)
  exact ⟨τ, fun _ _ => rfl, fun b =>
    labSpareClockState_prepared F T B (C b) (hw b) (s b) (hZero b) (hColumn (s b)) (hPrep b)⟩

end QG.Scalar.Laboratory

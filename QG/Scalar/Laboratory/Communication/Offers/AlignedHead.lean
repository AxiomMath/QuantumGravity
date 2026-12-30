import QG.Scalar.Laboratory.Communication.Offers.HeadZero
import QG.Scalar.Laboratory.Communication.Offers.CircleHead
import QG.Scalar.Laboratory.Communication.Offers.AlignedSupply

/-! The ordinary pulse and its centre comparisons on the shared occupation index. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Means Step pilotShift)
open AlignedReset AlignedSupply

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ} {ε : ℝ}
  {y : Means ι} {g : List (Step ι)} {dates : List (ℝ × ℝ)}
  {C : Circle O 1 ε y g dates}

/-- Both centre comparisons use the same bank, centred wait, and pulse
state. The countable error sum includes every padded column. -/
structure CircleCentreEstimates (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (d : Op x.H) (hd : IsSelfAdjoint d) (τ : State x.H) (v : ℕ → x.H.E)
    (V : Set (Op x.H)) (η : ℝ) : Prop where
  pre : ∀ a : CircleDate, centreColumnError (fun i => circleWait d hd (a + 1) (τ.vec i))
    (fun i => circlePreLift P B s a (v i)) ≤ ENNReal.ofReal (η ^ 2)
  post : ∀ R ∈ V, ∀ t a : CircleDate,
    centreColumnError (fun i => circleWait d hd (a - t) (R (circleWait d hd (t + 1) (τ.vec i))))
      (fun i => circlePostLift P B s t a R (v i)) ≤ ENNReal.ofReal (η ^ 2)

/-- The ordinary pulse formed before choosing the common occupation enumeration. -/
def unalignedPulseState (F : Canonical.Spares.Frame O m) (T : Columns x.H (Clock r → ℕ))
    (C : Circle O 1 ε y g dates) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, spareShiftedColumns F y i ∈ range (T.V 0)) : State x.H where
  vec i := ordinaryClockPulse T C s (zeroClockCoordinate T (spareShiftedColumns F y i))
  trace_one := (spareShiftedColumns_hasSum F y).congr_fun fun i => by
    rw [ordinaryClockPulse_norm T C hw, ← (T.V 0).norm_map (zeroClockCoordinate T _),
      zeroClockCoordinate_reconstruct T (hZero i)]

theorem unalignedPulseState_norm (F : Canonical.Spares.Frame O m)
    (T : Columns x.H (Clock r → ℕ)) (C : Circle O 1 ε y g dates)
    (hw : 0 < C.weight r) (s : Preset) (hZero : ∀ i, spareShiftedColumns F y i ∈ range (T.V 0))
    (i : ℕ) : ‖(unalignedPulseState F T C hw s hZero).vec i‖ = ‖spareShiftedColumns F y i‖ := by
  change ‖ordinaryClockPulse T C s (zeroClockCoordinate T (spareShiftedColumns F y i))‖ = _
  rw [ordinaryClockPulse_norm T C hw, ← (T.V 0).norm_map (zeroClockCoordinate T _),
    zeroClockCoordinate_reconstruct T (hZero i)]

theorem unalignedPulseState_error (F : Canonical.Spares.Frame O m)
    (T : Columns x.H (Clock r → ℕ)) (C : Circle O 1 ε y g dates)
    (hw : 0 < C.weight r) (s : Preset) (hZero : ∀ i, spareShiftedColumns F y i ∈ range (T.V 0))
    {M : InstalledDialModes F r} {D R : ℝ} {B : DialBank x r}
    (hStock : SignedBank.SharpStock M T D R B) :
    centreColumnError (unalignedPulseState F T C hw s hZero).vec
      (fun i => startClock B C s (spareShiftedColumns F y i)) =
      ∑' i, ENNReal.ofReal (‖spareShiftedColumns F y i - B.Q (spareShiftedColumns F y i)‖ ^ 2) := by
  unfold centreColumnError
  apply tsum_congr
  intro i
  change ENNReal.ofReal (‖ordinaryClockPulse T C s (zeroClockCoordinate T (spareShiftedColumns F y i)) -
    startClock B C s (spareShiftedColumns F y i)‖ ^ 2) = _
  rw [ordinaryClockPulse_error_of_columns B hStock.zeroClock hStock.ordinaryColumn C hw s (hZero i)]

private theorem ordinaryPulse_centreError_reindex (F : Canonical.Spares.Frame O m)
    (e : ℕ ≃ Occupations ι m r) (T : Columns x.H (Clock r → ℕ))
    (C : Circle O 1 ε y g dates) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, spareShiftedColumns F y i ∈ range (T.V 0))
    (hAligned : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0))
    (U W : x.H.E → x.H.E) (hU : U 0 = 0) (hW : W 0 = 0) :
    centreColumnError (fun i => U ((ordinaryPulseState F e T C hw s hAligned).vec i))
      (fun i => W (pilotShift A y ((ordinaryReset F e).vec i))) =
      centreColumnError (fun i => U ((unalignedPulseState F T C hw s hZero).vec i))
        (fun i => W (spareShiftedColumns F y i)) := by
  let f (v : x.H.E) := ENNReal.ofReal
    (‖U (ordinaryClockPulse T C s (zeroClockCoordinate T (pilotShift A y v))) - W (pilotShift A y v)‖ ^ 2)
  exact ordinaryReset_tsum F e f (by simp [f, zeroClockCoordinate, hU, hW])

/-- The shared occupation enumeration leaves both entire centre error
sums unchanged. The added zero columns carry no Fourier lift. -/
theorem circleCentreEstimates_aligned (F : Canonical.Spares.Frame O m)
    (e : ℕ ≃ Occupations ι m r) (T : Columns x.H (Clock r → ℕ))
    (P : Trajectory C) (B : DialBank x r) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, spareShiftedColumns F y i ∈ range (T.V 0))
    (hAligned : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0))
    (d : Op x.H) (hd : IsSelfAdjoint d) (V : Set (Op x.H)) {η : ℝ}
    (h : CircleCentreEstimates P B s d hd (unalignedPulseState F T C hw s hZero)
      (spareShiftedColumns F y) V η) :
    CircleCentreEstimates P B s d hd (ordinaryPulseState F e T C hw s hAligned)
      (fun i => pilotShift A y ((ordinaryReset F e).vec i)) V η := by
  constructor
  · intro a
    rw [ordinaryPulse_centreError_reindex F e T C hw s hZero hAligned
      (circleWait d hd (a + 1)) (circlePreLift P B s a) (map_zero _)
      (by simp [circlePreLift, liftPacket])]
    exact h.pre a
  · intro R hR t a
    rw [ordinaryPulse_centreError_reindex F e T C hw s hZero hAligned
      (fun u => circleWait d hd (a - t) (R (circleWait d hd (t + 1) u)))
      (circlePostLift P B s t a R) (by simp)
      (by simp [circlePostLift, circleOpenedSeed, liftPacket])]
    exact h.post R hR t a

end QG.Scalar.Measurements.Laboratory

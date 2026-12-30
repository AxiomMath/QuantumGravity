import QG.Scalar.Laboratory.Communication.WorkingSpace.ResetOrders
import QG.Scalar.Laboratory.Communication.Offers.UnitController
import QG.Scalar.Laboratory.Communication.Offers.PilotEvolution

/-! Graph orders for the installed unit-controller pulse, using the
actual pilot translation and the ordinary clock coefficients. -/

noncomputable section
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing Canonical.InstalledSupply
open QG.Scalar.Laboratory (ordinaryClockPulse zeroClockCoordinate occupiedClock)
open AlignedReset OccupationSeries

/-- The initial pilot translation uses the momentum axes, with coefficient
`-y i (-1)` on each of the equipment's actual pilot labels. -/
theorem pilotShift_rowPrice {c : Constants} {x : Realized c} {w : Field x} {S : ℝ} {n : ℕ}
    (A : Equipment w S n) {E : Spectrum x.H} {m d : ℕ} {C : ℝ} (hE : E.nonnegative)
    (hR : ∀ i (a : ℝ), RowPrice E m m (C * (1 + |a|) ^ d)
      (unitaryOp (A.B.displacement (a • A.modes.p i)))) (y : Means (StageIndex n)) :
    RowPrice E m m (∏ i, C * (1 + |-y i (-1)|) ^ d) (unitaryOp (pilotShift A.modes y)) := by
  let a : StageIndex n → ℝ := fun i => -y i (-1)
  have hCarrier : x.F.D = A.B.displacement := by unfold Realized.F; rw [A.hx]; rfl
  have hSet (s : Finset (StageIndex n)) :
      RowPrice E m m (∏ i ∈ s, C * (1 + |a i|) ^ d)
        (unitaryOp (x.F.D (pilotMomentumLabel A.modes s a))) := by
    induction s using Finset.induction_on with
    | empty =>
      have hId : unitaryOp (x.F.D (pilotMomentumLabel A.modes ∅ a)) = 1 := by
        apply ContinuousLinearMap.ext
        intro v
        change x.F.D (pilotMomentumLabel A.modes ∅ a) v = v
        rw [hCarrier, pilotMomentumLabel, Finset.sum_empty, A.B.displacement_zero]
      rw [Finset.prod_empty, hId]
      exact RowPrice.one hE (le_refl _) (le_refl _)
    | @insert i s hi ih =>
      have hStep : unitaryOp (x.F.D (pilotMomentumLabel A.modes (insert i s) a)) =
          unitaryOp (x.F.D (a i • A.modes.p i)) *
            unitaryOp (x.F.D (pilotMomentumLabel A.modes s a)) := by
        apply ContinuousLinearMap.ext
        intro v
        change x.F.D (pilotMomentumLabel A.modes (insert i s) a) v =
          x.F.D (a i • A.modes.p i) (x.F.D (pilotMomentumLabel A.modes s a) v)
        have hInsert :
            @insert (StageIndex n) (Finset (StageIndex n))
              (@Finset.instInsert (StageIndex n) (Classical.decEq _)) i s = insert i s := by
          ext j
          simp
        rw [← hInsert]
        exact pilotMomentum_insert A.modes hi a v
      rw [Finset.prod_insert hi, hStep]
      have hAxis : RowPrice E m m (C * (1 + |a i|) ^ d) (unitaryOp (x.F.D (a i • A.modes.p i))) := by
        rw [hCarrier]
        exact hR i (a i)
      exact hAxis.mul ih
  exact hSet Finset.univ

/-- Applying the clock pulse after taking its original zero-coordinate is
a finite linear combination of the exact clock matrix units. -/
theorem ordinaryClockPulse_rowPrice {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {O : Ordinary A}
    {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)} {r : ℕ}
    (T : Columns x.H (Clock r → ℕ)) (P : Canonical.Timing.Circle O S ε y g t) (s : Preset)
    {E : Spectrum x.H} {m d : ℕ} {C : ℝ} (hUnits : UnitPrices E T m d C) :
    RowPrice E m m (∑ k : Frequency r, ‖P.initial k / (P.weight r : ℂ)‖ *
      (C * wt (occupiedClock (s, k) false) ^ d))
      ((ordinaryClockPulse T P s).comp (T.V 0).toContinuousLinearMap.adjoint) := by
  intro v b hv
  let a (k : Frequency r) := occupiedClock (s, k) false
  let z (k : Frequency r) : ℂ := P.initial k / P.weight r
  change E.graphBound m (ordinaryClockPulse T P s (zeroClockCoordinate T v))
    ((∑ k, ‖z k‖ * (C * wt (a k) ^ d)) * b)
  rw [Finset.sum_mul]
  simp only [ordinaryClockPulse, sum_apply, smul_apply]
  apply PlanePrice.bound_sum
  intro k _
  rw [mul_assoc]
  apply PlanePrice.bound_smul
  change E.graphBound (m : ℝ) (matrixUnit T (a k) 0 v) (C * wt (a k) ^ d * b)
  have h := hUnits (a k) 0 hv
  simpa only [wt_zero, one_pow, mul_one] using h

set_option maxHeartbeats 1400000 in
/-- The installed pulse has all square-summable spectral graph orders on
the supplied spectrum, with the original aligned reset and pilot shift. -/
theorem UnitController.pulse_listOrders {c : Constants} {x : Realized c} {w : Field x}
    {n m r : ℕ} {ε M ρ κ δ R η : ℝ}
    {A : Equipment w 1 n} {install : Program → State x.H} {F : Canonical.Spares.Frame A.D m}
    {P : UnitTable A install F ε M ρ κ δ} (K : UnitController A install F P R η r)
    (E : Spectrum x.H) (hE : E.nonnegative) (hVac : ∀ n : ℕ, E.graphBound (n : ℝ) x.o 1)
    (hQ : PlanePrice.FieldOrders E fun i => w.freeΦ (F.q i))
    (hP : PlanePrice.FieldOrders E fun i => w.freeΦ (F.p i))
    (hReset : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ UnitPrices E F.toColumns m d C)
    (hClock : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ UnitPrices E K.T m d C)
    (hPilot : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ i (a : ℝ), RowPrice E m m (C * (1 + |a|) ^ d)
        (unitaryOp (A.B.displacement (a • A.modes.p i))))
    (e : ℕ ≃ Occupations (StageIndex n) m r) (s : Preset) :
    ListOrders E (K.pulse e s).vec := by
  let U := unitaryOp (pilotShift A.modes (PresetTable.means A install s))
  have hShift : ListOrders E (fun j => U ((ordinaryReset F e).vec j)) :=
    (ordinaryReset_listOrders F e E hE hVac hQ hP hReset).map_rowPrices (fun j => by
      obtain ⟨d, C, _, h⟩ := hPilot j
      exact ⟨j, _, pilotShift_rowPrice A hE h (PresetTable.means A install s)⟩)
  let V := (ordinaryClockPulse K.T (P s).circle s).comp (K.T.V 0).toContinuousLinearMap.adjoint
  have hPulse : ListOrders E (fun j => V (U ((ordinaryReset F e).vec j))) :=
    hShift.map_rowPrices (fun j => by
      obtain ⟨d, C, _, h⟩ := hClock j
      exact ⟨j, _, ordinaryClockPulse_rowPrice K.T (P s).circle s h⟩)
  have hVec (j : ℕ) : (K.pulse e s).vec j = V (U ((ordinaryReset F e).vec j)) := K.pulse_eq e s j
  rw [funext hVec]
  exact hPulse

end QG.Scalar.Measurements.Laboratory

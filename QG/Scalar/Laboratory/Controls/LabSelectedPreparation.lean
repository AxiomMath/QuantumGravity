import QG.Scalar.Laboratory.Dials.DialPreparedPair
import QG.Scalar.Laboratory.Dials.LabCircleOpening
import QG.Scalar.Laboratory.Controls.LabVacuumReset

/-! Normalize the full clock pulse on the original vacuum reset and
transfer the selected finite bank's preparation error to that pulse. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step pilotShift startingAxes)

variable {c : Constants} {x : Realized c} {r : ℕ} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- The finite clock starts by projecting the physical input onto its
selected stock, followed by the original full clock pulse. -/
theorem selectedBank_startClock (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    (C : Circle D S ε y g t) (s : Preset)
    (hColumn : ∀ k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v)) (v : x.H.E) :
    startClock B C s v = ordinaryClockPulse T C s (zeroClockCoordinate T (B.Q v)) := by
  rw [startClock, ordinaryClockPulse, sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_apply, hColumn]
  rfl

/-- The selected stock's error controls the full pulse error with
constant one on the original physical Hilbert space. -/
theorem selectedBank_fullPulse_error (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    (C : Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hColumn : ∀ k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v)) (v : x.H.E) :
    ‖ordinaryClockPulse T C s (zeroClockCoordinate T v) - startClock B C s v‖ ≤
      ‖v - B.Q v‖ := by
  rw [selectedBank_startClock T B C s hColumn, ← map_sub, ordinaryClockPulse_norm T C hw]
  let J := (T.V 0).toContinuousLinearMap.adjoint
  have hJ : ‖J‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact (T.V 0).norm_toContinuousLinearMap_le
  change ‖J v - J (B.Q v)‖ ≤ _
  rw [← map_sub]
  exact ((opNorm_le_iff zero_le_one).mp hJ _).trans_eq (one_mul _)

/-- The shifted original reset columns have squared mass one in the
untouched dial factor whenever they lie in the ordinary zero column. -/
theorem labVacuumReset_coordinate_hasSum (D : Ordinary A) (T : Columns x.H (Clock r → ℕ))
    (y : Means ι) (hZero : ∀ j, pilotShift A y ((labVacuumReset D).vec j) ∈ range (T.V 0)) :
    HasSum (fun j => ‖zeroClockCoordinate T (pilotShift A y ((labVacuumReset D).vec j))‖ ^ 2) 1 := by
  refine (labVacuumReset D).trace_one.congr_fun fun j => ?_
  rw [← (T.V 0).norm_map (zeroClockCoordinate T _),
    zeroClockCoordinate_reconstruct T (hZero j), (pilotShift A y).norm_map]

/-- Apply the normalized full pulse to every column of the original
shifted vacuum reset, in the same natural-number presentation. -/
def labVacuumClockState (T : Columns x.H (Clock r → ℕ))
    (C : Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ j, pilotShift A y ((labVacuumReset D).vec j) ∈ range (T.V 0)) : State x.H where
  vec j := ordinaryClockPulse T C s (zeroClockCoordinate T (pilotShift A y ((labVacuumReset D).vec j)))
  trace_one := (labVacuumReset_coordinate_hasSum D T y hZero).congr_fun fun j => by
    rw [ordinaryClockPulse_norm T C hw]

/-- The full pulse state satisfies the preparation error bound using the
very same finite stock chosen for the reset columns. -/
theorem labVacuumClockState_stock_error (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    (C : Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ j, pilotShift A y ((labVacuumReset D).vec j) ∈ range (T.V 0))
    (hColumn : ∀ k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    (hPrep : let u j := zeroClockCoordinate T (pilotShift A y ((labVacuumReset D).vec j))
      (∑' j, ENNReal.ofReal (‖T.V 0 (u j) - B.Q (T.V 0 (u j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2)) :
    (∑' j, ENNReal.ofReal (‖(labVacuumClockState T C hw s hZero).vec j -
      startClock B C s (pilotShift A y ((labVacuumReset D).vec j))‖ ^ 2)) ≤ ENNReal.ofReal (ε ^ 2) := by
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans hPrep
  let v := pilotShift A y ((labVacuumReset D).vec j)
  have hReconstruct : T.V 0 (zeroClockCoordinate T v) = v :=
    zeroClockCoordinate_reconstruct T (hZero j)
  change ENNReal.ofReal (‖ordinaryClockPulse T C s (zeroClockCoordinate T v) -
    startClock B C s v‖ ^ 2) ≤
    ENNReal.ofReal (‖T.V 0 (zeroClockCoordinate T v) - B.Q (T.V 0 (zeroClockCoordinate T v))‖ ^ 2)
  rw [hReconstruct]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (selectedBank_fullPulse_error T B C hw s hColumn v) 2)

/-- The main and calibration branches use the same original vacuum reset
and the same selected bank. Each prepared state has the exact full-pulse
columns of its own pilot and circle. -/
theorem exists_labVacuumClockState_prepared_pair (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    {S : Bool → ℝ} {y : Bool → Means ι} {g : Bool → List (Step ι)} {t : Bool → List (ℝ × ℝ)}
    (C : ∀ b, Circle D (S b) ε (y b) (g b) (t b)) (hw : ∀ b, 0 < (C b).weight r)
    (s : Bool → Preset)
    (hZero : ∀ b j, pilotShift A (y b) ((labVacuumReset D).vec j) ∈ range (T.V 0))
    (hColumn : ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    (hPrep : let u b j := zeroClockCoordinate T (pilotShift A (y b) ((labVacuumReset D).vec j))
      ∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.Q (T.V 0 (u b j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2)) :
    ∃ τ : Bool → State x.H,
      (∀ b j, (τ b).vec j = ordinaryClockPulse T (C b) (s b)
        (zeroClockCoordinate T (pilotShift A (y b) ((labVacuumReset D).vec j)))) ∧
      startingAxes D (labVacuumReset D) ∧
      ∀ b, (∑' j, ENNReal.ofReal (‖(τ b).vec j -
        startClock B (C b) (s b) (pilotShift A (y b) ((labVacuumReset D).vec j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2) := by
  let τ b := labVacuumClockState T (C b) (hw b) (s b) (hZero b)
  refine ⟨τ, fun _ _ => rfl, labVacuumReset_startingAxes D, fun b => ?_⟩
  exact labVacuumClockState_stock_error T B (C b) (hw b) (s b) (hZero b) (hColumn (s b)) (hPrep b)

variable {m : ℕ}

/-- When the original ordinary vacuum coefficients lie in the joint
spare vacuum, the same reset presentation also computes the canonical
reset on the combined working and spare columns. -/
theorem labVacuumReset_spares_reset (F : Canonical.Spares.Frame D m)
    (hVac : ∀ a, (D.V a).toContinuousLinearMap.adjoint x.o ∈ range (F.spare.V 0)) :
    Canonical.Spares.reset F.toColumns 0 x.o (labVacuumReset D) := by
  let d (a : ι → ℕ) := (D.V a).toContinuousLinearMap.adjoint x.o
  have hAdj (a : (ι ⊕ Fin m) → ℕ) :
      F.remaining ((F.V a).toContinuousLinearMap.adjoint x.o) =
        (F.spare.V (a ∘ Sum.inr)).toContinuousLinearMap.adjoint (d (a ∘ Sum.inl)) := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨u, rfl⟩ := F.remaining.surjective v
    rw [F.remaining.inner_map_map, adjoint_inner_right, adjoint_inner_right]
    change ⟪F.V a u, x.o⟫_ℂ =
      ⟪F.spare.V (a ∘ Sum.inr) (F.remaining u), (D.V (a ∘ Sum.inl)).toContinuousLinearMap.adjoint x.o⟫_ℂ
    rw [adjoint_inner_right, F.split]
    rfl
  have hColumn (a : (ι ⊕ Fin m) → ℕ) :
      F.V 0 ((F.V a).toContinuousLinearMap.adjoint x.o) =
        D.V 0 (F.spare.V 0
          ((F.spare.V (a ∘ Sum.inr)).toContinuousLinearMap.adjoint (d (a ∘ Sum.inl)))) := by
    rw [F.split, hAdj]
    rfl
  let e : (ι → ℕ) ↪ ((ι ⊕ Fin m) → ℕ) :=
    ⟨fun a => Sum.elim a 0, fun a b h => funext fun i => congrFun h (Sum.inl i)⟩
  intro R
  rw [labVacuumReset_startingAxes D R]
  let f (a : ι → ℕ) := ev (D.V 0 (d a)) R
  change (∑' a, f a) = ∑' a, ev (F.V 0 ((F.V a).toContinuousLinearMap.adjoint x.o)) R
  calc
    _ = ∑' a, Function.extend e f 0 a := (tsum_extend_zero e.injective f).symm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [hColumn]
      by_cases ha : a ∈ range e
      · obtain ⟨b, rfl⟩ := ha
        rw [e.injective.extend_apply]
        change ev (D.V 0 (d b)) R = ev (D.V 0
          (F.spare.V 0 ((F.spare.V 0).toContinuousLinearMap.adjoint (d b)))) R
        obtain ⟨u, hu⟩ := hVac b
        change F.spare.V 0 u = d b at hu
        rw [← hu, Recognition.adjointIso]
      · rw [Function.extend_apply' (f := e) f 0 a ha]
        have hne : (a ∘ Sum.inr : Fin m → ℕ) ≠ 0 := by
          intro hz
          apply ha
          refine ⟨a ∘ Sum.inl, ?_⟩
          funext i
          cases i with
          | inl j => rfl
          | inr j => exact (congrFun hz j).symm
        obtain ⟨u, hu⟩ := hVac (a ∘ Sum.inl)
        have hOff : (F.spare.V (a ∘ Sum.inr)).toContinuousLinearMap.adjoint (F.spare.V 0 u) = 0 := by
          apply ext_inner_left ℂ
          intro v
          rw [adjoint_inner_right, inner_zero_right]
          exact F.spare.orthogonal _ _ hne v u
        change F.spare.V 0 u = d (a ∘ Sum.inl) at hu
        rw [← hu, hOff]
        simp [ev]

/-- The canonical spare preparation uses the same normalized pulse and
reset presentation when the original vacuum coefficients have zero spare
occupation. -/
theorem labVacuumClockState_spares_prepared {m : ℕ} (F : Canonical.Spares.Frame D m)
    (hVac : ∀ a, (D.V a).toContinuousLinearMap.adjoint x.o ∈ range (F.spare.V 0))
    (T : Columns x.H (Clock r → ℕ)) (B : DialBank x r)
    (C : Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ j, pilotShift A y ((labVacuumReset D).vec j) ∈ range (T.V 0))
    (hColumn : ∀ k v, B.V s k v = labUncompressedColumn (T.V 0)
      (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v))
    (hPrep : let u j := zeroClockCoordinate T (pilotShift A y ((labVacuumReset D).vec j))
      (∑' j, ENNReal.ofReal (‖T.V 0 (u j) - B.Q (T.V 0 (u j))‖ ^ 2)) ≤
        ENNReal.ofReal (ε ^ 2)) :
    Canonical.Spares.prepared F B C s (labVacuumClockState T C hw s hZero) (labVacuumReset D) :=
  ⟨labVacuumReset_spares_reset F hVac, labVacuumClockState_stock_error T B C hw s hZero hColumn hPrep⟩

end QG.Scalar.Laboratory

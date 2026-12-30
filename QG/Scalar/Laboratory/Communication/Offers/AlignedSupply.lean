import QG.Scalar.Laboratory.Communication.Offers.AlignedReset
import QG.Scalar.Laboratory.Communication.Offers.BankProfiles

/-! Exact ordinary pulses on the same occupation index as the installed
physical preparation. The sharp stock budget transfers by reindexing. -/

noncomputable section
open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory.AlignedSupply

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step pilotShift)
open QG.Scalar.Laboratory AlignedReset SignedBank

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

variable (F : Canonical.Spares.Frame O m) (e : ℕ ≃ Occupations ι m r)
  (T : Columns x.H (Clock r → ℕ))

/-- The exact normalized ordinary pulse on every aligned reset column. -/
def ordinaryPulseState (C : Circle O S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0)) : State x.H where
  vec i := ordinaryClockPulse T C s (zeroClockCoordinate T (pilotShift A y ((ordinaryReset F e).vec i)))
  trace_one := (ordinaryReset F e).trace_one.congr_fun fun i => by
    rw [ordinaryClockPulse_norm T C hw,
      ← (T.V 0).norm_map (zeroClockCoordinate T _),
      zeroClockCoordinate_reconstruct T (hZero i), (pilotShift A y).norm_map]

theorem ordinaryPulseState_vec (C : Circle O S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0)) (i : ℕ) :
    (ordinaryPulseState F e T C hw s hZero).vec i =
      ordinaryClockPulse T C s (zeroClockCoordinate T (pilotShift A y ((ordinaryReset F e).vec i))) := rfl

/-- Padding and reindexing leave the full sharp stock projection sum
of the shifted ordinary reset unchanged. -/
theorem projection_budget_eq (B : DialBank x r) (y : Means ι) :
    (∑' i, ENNReal.ofReal (‖pilotShift A y ((ordinaryReset F e).vec i) -
      B.Q (pilotShift A y ((ordinaryReset F e).vec i))‖ ^ 2)) =
    ∑' i, ENNReal.ofReal (‖pilotShift A y ((labSpareVacuumReset F).vec i) -
      B.Q (pilotShift A y ((labSpareVacuumReset F).vec i))‖ ^ 2) :=
  ordinaryReset_tsum F e
    (fun v => ENNReal.ofReal (‖pilotShift A y v - B.Q (pilotShift A y v)‖ ^ 2)) (by simp)

/-- The canonical preparation estimate on the common index, with the
original sharp bank and the original projection budget. -/
theorem ordinaryPulseState_prepared {M : InstalledDialModes F r} {D R : ℝ}
    {B : DialBank x r} (hStock : SharpStock M T D R B)
    (C : Circle O S ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0))
    (hPrep : (∑' i, ENNReal.ofReal (‖pilotShift A y ((labSpareVacuumReset F).vec i) -
      B.Q (pilotShift A y ((labSpareVacuumReset F).vec i))‖ ^ 2)) ≤ ENNReal.ofReal (ε ^ 2)) :
    Canonical.Spares.prepared F B C s (ordinaryPulseState F e T C hw s hZero) (ordinaryReset F e) := by
  refine ⟨ordinaryReset_reset F e, ?_⟩
  refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal
    (‖pilotShift A y ((ordinaryReset F e).vec i) -
      B.Q (pilotShift A y ((ordinaryReset F e).vec i))‖ ^ 2)) fun i => ?_).trans ?_
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (selectedBank_fullPulse_error T B C hw s (hStock.ordinaryColumn s)
        (pilotShift A y ((ordinaryReset F e).vec i))) 2)
  · exact (projection_budget_eq F e B y).le.trans hPrep

/-- Each preset uses the same aligned ordinary reset. The pulse states
keep their exact column formula and satisfy the original spare predicate. -/
theorem prepare_spare_family {M : InstalledDialModes F r} {D R : ℝ}
    {B : DialBank x r} (hStock : SharpStock M T D R B)
    {J : Type*} {S : J → ℝ} {y : J → Means ι}
    {g : J → List (Step ι)} {t : J → List (ℝ × ℝ)}
    (C : ∀ i, Circle O (S i) ε (y i) (g i) (t i))
    (hw : ∀ i, 0 < (C i).weight r) (s : J → Preset)
    (hZero : ∀ i j, pilotShift A (y i) ((labSpareVacuumReset F).vec j) ∈ range (T.V 0))
    (hPrep : ∀ i, (∑' j, ENNReal.ofReal (‖pilotShift A (y i) ((labSpareVacuumReset F).vec j) -
      B.Q (pilotShift A (y i) ((labSpareVacuumReset F).vec j))‖ ^ 2)) ≤ ENNReal.ofReal (ε ^ 2)) :
    ∃ τ : J → State x.H,
      (∀ i j, (τ i).vec j = ordinaryClockPulse T (C i) (s i)
        (zeroClockCoordinate T (pilotShift A (y i) ((ordinaryReset F e).vec j)))) ∧
      ∀ i, Canonical.Spares.prepared F B (C i) (s i) (τ i) (ordinaryReset F e) := by
  let hAligned i := ordinaryReset_pilotShift_mem_zero F e T (y i) (hZero i)
  exact ⟨fun i => ordinaryPulseState F e T (C i) (hw i) (s i) (hAligned i),
    fun _ _ => rfl, fun i =>
      ordinaryPulseState_prepared F e T hStock (C i) (hw i) (s i) (hAligned i) (hPrep i)⟩

end QG.Scalar.Measurements.Laboratory.AlignedSupply

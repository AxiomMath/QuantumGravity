import QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotInstrument
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

/-! The actual and native instruments of one installed six-stage pilot. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record prefixRecord)
open private oneKraus_comp_mul pullOp_eq_oneKraus fold_pulls from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ}

variable (T : PilotPlan w P N L C)

private theorem actual_mass (i : Fin 6) (r : NativePilot.Prefix T i) (v : x.H.E) :
    ∑ m ∈ Finset.range (PilotAdmission.resultCount T i r.val),
      ‖PilotAdmission.branch T i r.val m v‖ ^ 2 = ‖v‖ ^ 2 := by
  by_cases h : T.authorized i r.val
  · simpa only [PilotAdmission.resultCount, PilotAdmission.branch, ite_eq_left h,
      NativePilot.armBranch_actual] using arm_normalized (T.arms i r.val) (T.arms i r.val).U v
  · simp [PilotAdmission.resultCount, PilotAdmission.branch, h, unitaryOp]

private theorem native_mass (F : NativePilot.Flights T) (κ : Native.Index x)
    (i : Fin 6) (r : NativePilot.Prefix T i) (v : x.H.E) :
    ∑ m ∈ Finset.range (PilotAdmission.resultCount T i r.val),
      ‖NativePilot.branch T F κ i r m v‖ ^ 2 = ‖v‖ ^ 2 := by
  by_cases h : T.authorized i r.val
  · simpa only [PilotAdmission.resultCount, NativePilot.branch, ite_eq_left h, dite_eq_left h] using
      arm_normalized (T.arms i r.val) (F κ i r h).U v
  · simp [PilotAdmission.resultCount, NativePilot.branch, h, unitaryOp]

/-- Keep the installed coherent arm readout and the actual wait after a veto. -/
def actualInstrument (i : Fin 6) : PilotAdmission.StageInstrument x :=
  stageInstrument T i (fun r => PilotAdmission.branch T i r.val) (actual_mass T i)

/-- Use the same phase weights, record set and schedule with the given
native flights and native waits. -/
def nativeInstrument (F : NativePilot.Flights T) : NativePilot.Instruments x :=
  fun κ i => stageInstrument T i (NativePilot.branch T F κ i) (native_mass T F κ i)

theorem nativeInstrument_law (F : NativePilot.Flights T) :
    NativePilot.InstrumentLaw T F (nativeInstrument T F) := by
  intro κ i r D _ B
  exact stageInstrument_pull T i (NativePilot.branch T F κ i) (native_mass T F κ i) r D B

/-- Every retained complete record uses the specified native outcome
operator, including all waits and the original veto schedule. -/
theorem native_complete (F : NativePilot.Flights T) (κ : Native.Index x) (r : ↥T.records) :
    NativePilot.completePull T (nativeInstrument T F) κ r.val =
      oneKraus (NativePilotBranches.outcome F κ r) :=
  NativePilotBranches.completePull_eq_oneKraus (nativeInstrument_law T F) κ r

private theorem branch_prefix (r : Record) (i : Fin 6) (m : ℕ) :
    PilotAdmission.branch T i (prefixRecord r i) m = PilotAdmission.branch T i r m := by
  rw [PilotAdmission.branch, PilotAdmission.branch, T.authorized_prefix, ← T.adaptive i r]

private theorem actual_singleton (r : ↥T.records) (i : Fin 6) (B : Op x.H) :
    ((actualInstrument T i).event (PilotAdmission.history i r.val) {r.val i}).pull B =
      oneKraus (T.stage i r.val) B := by
  rw [← NativePilot.prefixHistory i r.val]
  let p : NativePilot.Prefix T i := ⟨prefixRecord r.val i, Finset.mem_image_of_mem _ r.property⟩
  change ((stageInstrument T i (fun r => PilotAdmission.branch T i r.val) (actual_mass T i)).event
    (PilotAdmission.history i p.val) {r.val i}).pull B = _
  rw [stageInstrument_pull, Finset.sum_eq_single_of_mem (r.val i)
    (NativePilotBranches.outcome_mem_range r i)]
  · simp only [Set.mem_singleton_iff, ite_true, p, branch_prefix]
    rfl
  · intro m _ hm
    simp [hm]

private def signedStage (r : Record) (i : Fin 6) : Op x.H :=
  let last := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r).stop
  T.stage i r * unitaryOp (x.wait (L * ((T.arms i r).start-last)))

private theorem actual_eventPull (r : ↥T.records) (i : Fin 6) :
    PilotAdmission.eventPull T (actualInstrument T) r.val i = oneKraus (signedStage T r.val i) := by
  let last := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r.val).stop
  let U := x.wait (L * ((T.arms i r.val).start-last))
  change pullOp U ∘ ((actualInstrument T i).event (PilotAdmission.history i r.val) {r.val i}).pull.toFun = _
  rw [pullOp_eq_oneKraus, show ((actualInstrument T i).event (PilotAdmission.history i r.val)
    {r.val i}).pull.toFun = oneKraus (T.stage i r.val) from funext (actual_singleton T r i), oneKraus_comp_mul]
  rfl

private theorem fold_mul (l : List (Op x.H)) (Q : Op x.H) :
    l.foldr (fun A B => B * A) Q = Q * l.reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_assoc]

private theorem actual_prefix (r : ↥T.records) (i : Fin 6) :
    PilotAdmission.prefixPull T (actualInstrument T) r.val i = oneKraus (T.prior r.val i) := by
  have h (j : Fin 6) : (if j < i then PilotAdmission.eventPull T (actualInstrument T) r.val j else id) =
      oneKraus (if j < i then signedStage T r.val j else 1) := by
    by_cases hj : j < i
    · simpa only [hj, ite_true] using actual_eventPull T r j
    · simp only [hj, ite_false]
      funext B
      unfold oneKraus
      rw [ContinuousLinearMap.adjoint_one, show (1 : Op x.H) = ContinuousLinearMap.id ℂ x.H.E from rfl,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
      rfl
  unfold PilotAdmission.prefixPull
  rw [show (fun j : Fin 6 => _) = oneKraus ∘ (fun j => if j < i then signedStage T r.val j else 1)
    from funext h, ← List.map_ofFn]
  let last := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r.val).stop
  let U := x.wait (L * ((T.arms i r.val).start-last))
  change _ = oneKraus (T.prior r.val i)
  rw [show PilotAdmission.interstageWait T r.val i = pullOp U from rfl,
    pullOp_eq_oneKraus, fold_pulls, fold_mul]
  rfl

private theorem actual_complete (r : ↥T.records) :
    PilotAdmission.completePull T (actualInstrument T) r.val = oneKraus (T.outcome r.val) := by
  unfold PilotAdmission.completePull
  rw [show PilotAdmission.eventPull T (actualInstrument T) r.val = oneKraus ∘ signedStage T r.val
    from funext (actual_eventPull T r), ← List.map_ofFn]
  rw [show waitMap x (L * (T.finish - (T.arms 5 r.val).stop)) =
    pullOp (x.wait (L * (T.finish - (T.arms 5 r.val).stop))) from rfl,
    pullOp_eq_oneKraus, fold_pulls, fold_mul]
  rfl

theorem actualInstrument_law : PilotAdmission.InstrumentLaw T (actualInstrument T) := by
  refine ⟨fun i r hr D _ B => ?_, fun i r hr => ?_, fun r hr => actual_complete T ⟨r, hr⟩⟩
  · exact stageInstrument_pull T i (fun r => PilotAdmission.branch T i r.val)
      (actual_mass T i) ⟨r, hr⟩ D B
  · obtain ⟨r₀, hr₀, h⟩ := Finset.mem_image.mp hr
    subst r
    exact actual_prefix T ⟨prefixRecord r₀ i, T.paddedRecord r₀ hr₀ i⟩ i

end QG.Scalar.Laboratory.NativePilotAdmission

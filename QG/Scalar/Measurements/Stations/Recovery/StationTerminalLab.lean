import QG.Scalar.Measurements.Stations.Recovery.StationTerminalStock
import QG.Scalar.Measurements.Stations.Recovery.StationChronology
import QG.Scalar.Measurements.Stations.Writing.StationPowerSupply
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle

/-! The occupied branch entries of the actual chronological read. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness QG.Scalar.Records

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C}

private theorem outer_fix {K : Hilbert} (z : K.E) (hz : ‖z‖ = 1) :
    outer z z z = z := by
  rw [outer, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hz]
  simp

private theorem fixed_after {K : Hilbert} (Q A : Op K) (h : Commute A Q)
    (v : K.E) (hv : Q v = v) : Q (A v) = A v := by
  have hApply := DFunLike.congr_fun h.eq v
  simpa only [mul_apply_eq_comp, hv] using hApply.symm

/-- The actual recorded receiver entries are the branch sum on the
prescribed laboratory, field, and equipment splits. -/
theorem stationTerminalLab (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (hStart : W.start = isometry W.encoded ∘ (partialExpectation (swapLegs W.lab.split) W.field).pull)
    (u : D.lab.equipment.E) (hu : ‖u‖ = 1) (hStock : ∀ X, D.stock.read X = ev u X)
    {K I V Y I₀ I₁ : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
    (U : Split K I V) (R : Split x.H V Y)
    (J₀ : Split W.lab.H I₀ Y) (J₁ : Split D.lab.H I₁ Y)
    (hField₀ : ∀ B, R.left.pull B = J₀.left.pull (W.lab.split.left.pull B))
    (hField₁ : ∀ B, R.left.pull B = J₁.left.pull (D.lab.split.left.pull B))
    (hEquip₀ : ∀ B, R.right.pull (U.left.pull (X.left.pull B)) =
      J₀.left.pull (W.lab.split.right.pull B))
    (hEquip₁ : ∀ B, R.right.pull (U.left.pull (X.right.pull B)) =
      J₁.left.pull (D.lab.split.right.pull B))
    (y : I.E) (hy : ‖y‖ = 1) (M : Mask) :
    let start := fun a => R.pair (entrance w (P.z θ.val) L x.o) (U.pair (X.pair (W.encoded a) u) y)
    let write := J₀.left.pull (unitaryOp (W.U (3*L*W.σ)))
    let flight := unitaryOp (x.wait (L*(T.ready-3*W.σ)))
    let read := fun r : ↥T.records => J₁.left.pull (unitaryOp (D.U M r.val (L*P.time)))
    let branch := fun (r : ↥T.records) a =>
      read r (R.left.pull (T.outcome r.val) (R.left.pull flight (write (start a))))
    ∀ B a b, ⟪a,Canonical.Stations.received D W M B b⟫_ℂ =
      ∑ r, ⟪branch r a, R.right.pull (U.left.pull (X.right.pull (D.blockRead B r))) (branch r b)⟫_ℂ := by
  intro start write flight read branch B a b
  let z := entrance w (P.z θ.val) L x.o
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hz : ‖z‖ = 1 := ((entrance w (P.z θ.val) L).norm_map x.o).trans ho
  let Q := R.right.pull (U.left.pull (X.right.pull (outer u u)))
  have hStockStart (v : k.Message.E) : Q (start v) = start v := by
    dsimp only [Q, start]
    rw [R.second, U.first, X.second, outer_fix u hu]
  have hWriteStock : Commute write Q := by
    apply stationTerminalLab_commute x.o ho W.lab.split J₀
    · intro Z
      rw [← hField₀]
      exact (split_commute R Z _).symm
    · intro Z
      rw [← hEquip₀]
      exact stationPrefixIdle_commute (swapLegs R)
        (stationPrefixIdle_commute U (split_commute X Z (outer u u)).symm)
  let written := fun v => write (start v)
  let arrived := fun v => R.left.pull flight (written v)
  let selected := fun (r : ↥T.records) v => R.left.pull (T.outcome r.val) (arrived v)
  have hSelectedStock (r : ↥T.records) (v : k.Message.E) : Q (selected r v) = selected r v :=
    fixed_after _ _ (split_commute R _ _) _ (fixed_after _ _ (split_commute R _ _) _
      (fixed_after _ _ hWriteStock _ (hStockStart v)))
  have hBlankStart (v : k.Message.E) :
      J₀.left.pull (W.lab.split.left.pull (outer z z)) (start v) = start v := by
    rw [← hField₀]
    dsimp only [start, z]
    rw [R.first, outer_fix _ hz]
  have hWriter (F : Op W.lab.H) :
      ⟪a, W.start F b⟫_ℂ = ⟪start a, J₀.left.pull F (start b)⟫_ℂ := by
    have he := stationTerminalStock_entry (swapLegs W.lab.split) J₀ W.field
      (partialExpectation (swapLegs W.lab.split) W.field).pull
      (blankFresh (swapLegs W.lab.split) W.field) z hz W.prepared F
      (start a) (start b) (hBlankStart a) (hBlankStart b)
    change ⟪start a, J₀.left.pull F (start b)⟫_ℂ =
      ⟪start a, J₀.left.pull (W.lab.split.right.pull
        ((partialExpectation (swapLegs W.lab.split) W.field).pull F)) (start b)⟫_ℂ at he
    rw [he, hStart, Function.comp_apply, ← hEquip₀]
    change ⟪a, sandwich W.encoded.toContinuousLinearMap
      ((partialExpectation (swapLegs W.lab.split) W.field).pull F) b⟫_ℂ = _
    rw [sandwichEntry]
    dsimp only [start]
    rw [R.second, U.first, X.first, R.inner, U.inner, X.inner]
    have hNorm : ‖(entrance w (P.z θ.val) L) x.o‖ = 1 := hz
    simp only [inner_self_eq_norm_sq_to_K, hNorm, hu, hy, one_pow, RCLike.ofReal_one,
      mul_one, one_mul]
    rfl
  let readerU (r : ↥T.records) := D.U M r.val (L*P.time)
  let readerObs (r : ↥T.records) := D.lab.split.right.pull (D.blockRead B r)
  let readerPull (r : ↥T.records) := D.init (pullOp (readerU r) (readerObs r))
  let recordPull (r : ↥T.records) := oneKraus (T.outcome r.val) (readerPull r)
  have hCollect : (D.collect M).pull B = ∑ r, recordPull r := D.read M B
  change ⟪a, W.start (pullOp (W.U (3*L*W.σ)) (W.lab.split.left.pull
    (pullOp (x.wait (L*(T.ready-3*W.σ))) ((D.collect M).pull B)))) b⟫_ℂ = _
  rw [hCollect, hWriter, stationTerminalLab_rotationEntry, ← hField₀,
    stationTerminalLab_rotationEntry]
  change ⟪arrived a, R.left.pull (∑ r, recordPull r) (arrived b)⟫_ℂ = _
  simp only [map_sum, sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [show recordPull r = oneKraus (T.outcome r.val) (readerPull r) from rfl,
    stationTerminalLab_krausEntry, hField₁ (readerPull r)]
  change ⟪selected r a, J₁.left.pull (D.lab.split.left.pull (readerPull r)) (selected r b)⟫_ℂ = _
  have hSelected (v : k.Message.E) :
      J₁.left.pull (D.lab.split.right.pull (outer u u)) (selected r v) = selected r v := by
    rw [← hEquip₁]
    exact hSelectedStock r v
  have hEntry := stationTerminalStock_entry D.lab.split J₁ D.stock D.init D.supply
    u hu hStock (pullOp (readerU r) (readerObs r))
    (selected r a) (selected r b) (hSelected a) (hSelected b)
  rw [← hEntry, stationTerminalLab_rotationEntry, ← hEquip₁ (D.blockRead B r)]

end QG.Scalar.Measurements.Stations

import QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
import QG.Scalar.Scattering.Delay.DelayStarGenerator
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! The signed strong limit of each Cartesian active matrix operator. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private LowerClockSlotBound lowerClock_slotForm lowerClock_slotForm_phase
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_rawColumn lowerClock_conjugateColumn lowerClock_differenceColumn
  lowerClock_differenceColumn_apply lowerClock_differenceColumn_strong lowerClock_differenceColumn_dual
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_free lowerClock_pvColumn_free from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private rieszBoundedForm rieszBoundedForm_inner from QG.Scalar.Scattering.Delay.DelayStarGenerator
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

set_option maxHeartbeats 950000

private def lowerClock_pullback {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (Q : F →L[ℂ] G →L⋆[ℂ] ℂ) (U : E →L[ℂ] F) (V : E →L[ℂ] G) : E →L[ℂ] E →L⋆[ℂ] ℂ :=
  ((compSL E G ℂ (RingHom.id ℂ) (starRingEnd ℂ)).flip V).comp (Q.comp U)

private def lowerClock_slotPair (p : Packets x) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (ϑ : Cutoff) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotBound p K n i j C) : Op x.H :=
  rieszBoundedForm (lowerClock_pullback (lowerClock_slotForm p K n i j hC)
    (lowerClock_rawColumn ϑ m n a i) (lowerClock_rawColumn ϑ l n a j))

private def lowerClock_slotGenerator (p : Packets x) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (ϑ : Cutoff) (w : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotBound p K n i j C) : Op x.H :=
  let Q := lowerClock_slotForm p K n i j hC
  rieszBoundedForm ((1 / 4 : ℂ) •
    (lowerClock_pullback Q (lowerClock_rawColumn ϑ m n a i) (lowerClock_conjugateColumn ϑ w l n a j 0) -
     lowerClock_pullback Q (lowerClock_conjugateColumn ϑ w m n a i 0) (lowerClock_rawColumn ϑ l n a j)))

private theorem lowerClock_slotPair_inner (p : Packets x) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (ϑ : Cutoff) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotBound p K n i j C) (u v : x.H.E) :
    ⟪v, lowerClock_slotPair p K ϑ a i j hC u⟫_ℂ =
      lowerClock_slotForm p K n i j hC (lowerClock_rawColumn ϑ m n a i u) (lowerClock_rawColumn ϑ l n a j v) :=
  rieszBoundedForm_inner _ _ _

private theorem lowerClock_slotGenerator_free_inner (p : Packets x) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotBound p K n i j C) (t : ℝ) (u v : x.H.E) :
    let Q := lowerClock_slotForm p K n i j hC
    ⟪v, delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u⟫_ℂ =
      (Q (lowerClock_rawColumn ϑ m n a i u) (lowerClock_conjugateColumn ϑ w l n a j t v) -
       Q (lowerClock_conjugateColumn ϑ w m n a i t u) (lowerClock_rawColumn ϑ l n a j v)) / 4 := by
  rw [delayFreeConjugate_apply, ← delay_free_adjoint t, adjoint_inner_right]
  rw [lowerClock_slotGenerator, rieszBoundedForm_inner]
  let Q := lowerClock_slotForm p K n i j hC
  change (1 / 4 : ℂ) *
    (Q (lowerClock_rawColumn ϑ m n a i (x.F.free t u)) (lowerClock_conjugateColumn ϑ w l n a j 0 (x.F.free t v)) -
     Q (lowerClock_conjugateColumn ϑ w m n a i 0 (x.F.free t u)) (lowerClock_rawColumn ϑ l n a j (x.F.free t v))) = _
  rw [lowerClock_slotForm_phase p K i j hC t _ _ _ _ (lowerClock_rawColumn_free ϑ m n a i u t)
      (lowerClock_pvColumn_free ϑ hw l n a j v t),
    lowerClock_slotForm_phase p K i j hC t _ _ _ _ (lowerClock_pvColumn_free ϑ hw m n a i u t)
      (lowerClock_rawColumn_free ϑ l n a j v t)]
  ring

/-- Both signed strong limits of the actual active matrix slot, with the
same physical measures and the unchanged spectator column in both terms. -/
private theorem lowerClock_slotGenerator_free_tendsto (p : Packets x) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hC : LowerClockSlotBound p K n i j C) (out : Bool) (u : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (lowerClock_slotGenerator p K ϑ w a i j hC) t u) (times out)
      (𝓝 (((if out then -Complex.I/2 else Complex.I/2) • lowerClock_slotPair p K ϑ a i j hC) u)) := by
  let σ := if out then Complex.I else -Complex.I
  let Q := lowerClock_slotForm p K n i j hC
  let U := lowerClock_rawColumn (x := x) ϑ m n a i
  let V := lowerClock_rawColumn (x := x) ϑ l n a j
  let Y := (-σ / 2) • lowerClock_slotPair p K ϑ a i j hC
  let X := lowerClock_slotGenerator p K ϑ w a i j hC
  let f (t : ℝ) := delayFreeConjugate x X t u - Y u
  let D := lowerClock_differenceColumn (x := x) ϑ w l n a j out
  let d (t : ℝ) := lowerClock_differenceColumn ϑ w m n a i out t u
  have hσ : star σ = -σ := by
    change conj σ = -σ
    cases out <;> simp [σ]
  have hi (t : ℝ) (v : x.H.E) : ⟪v, f t⟫_ℂ = (Q (U u) (D t v) - Q (d t) (V v)) / 4 := by
    dsimp only [f, X, Y]
    rw [inner_sub_right, lowerClock_slotGenerator_free_inner p K ϑ hw a i j hC t u v,
      smul_apply, inner_smul_right, lowerClock_slotPair_inner]
    dsimp only [d, D]
    rw [lowerClock_differenceColumn_apply, lowerClock_differenceColumn_apply]
    change _ = (Q (U u) (lowerClock_conjugateColumn ϑ w l n a j t v - σ • V v) -
      Q (lowerClock_conjugateColumn ϑ w m n a i t u - σ • U u) (V v)) / 4
    simp only [map_sub, sub_apply, map_smul, map_smulₛₗ, smul_apply, smul_eq_mul, starRingEnd_apply, hσ]
    ring
  have hf := lowerClock_tendsto_of_activeForm Q V d D (U u) f
    (lowerClock_differenceColumn_strong ϑ hw.1 m n a i out u)
    (lowerClock_differenceColumn_dual ϑ hw.1 l n a j out) hi
  have hY : (-σ / 2) = (if out then -Complex.I/2 else Complex.I/2) := by cases out <;> simp [σ]
  simpa only [f, sub_add_cancel, zero_add, Y, X, hY] using hf.add_const (Y u)

end QG.Scalar.Scattering

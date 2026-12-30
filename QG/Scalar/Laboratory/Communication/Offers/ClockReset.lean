import QG.Scalar.Laboratory.Communication.Offers.ClockSpectator
import QG.Scalar.Laboratory.Communication.Offers.AlignedReset

/-! The uncompressed dated pulse on the original aligned ordinary reset. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.AlignedReset

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Means Ordinary Step)
open private labVacuumResetIndex from QG.Scalar.Laboratory.Controls.LabVacuumReset
open private labSpareVacuumReset_vec_at from QG.Scalar.Laboratory.Communication.Offers.AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {D : Ordinary A} {m r : ℕ}
  (F : Canonical.Spares.Frame D m) (e : ℕ ≃ Occupations ι m r)

/-- Every aligned ordinary reset column has zero working occupation,
including the indices padded by zero. -/
theorem ordinaryReset_mem_workingZero (i : ℕ) :
    (ordinaryReset F e).vec i ∈ range (D.V 0) := by
  by_cases hi : i ∈ range (ordinaryResetIndex e)
  · obtain ⟨d, rfl⟩ := hi
    change (ordinaryReset F e).vec (e.symm (resetOccupation ι m r d)) ∈ range (D.V 0)
    rw [ordinaryReset_vec_at]
    refine ⟨F.spare.V 0 (F.remaining ((F.V d).toContinuousLinearMap.adjoint x.o)), ?_⟩
    exact (F.split 0 _).symm
  · rw [ordinaryReset_vec_outside F e hi]
    exact ⟨0, (D.V 0).map_zero⟩

variable [Fintype ι]
  (a : Shear c) (K : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary K b)
  (B : DialBank x r) (hB : Canonical.Spares.disjointClock F B)
  (T : Columns x.H (Clock r → ℕ))
  (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)

include hx hB hL in
/-- The same aligned reset columns are in the zero column of the
disjoint dial, before the clock pulse is inserted. -/
theorem ordinaryReset_mem_clockZero (i : ℕ) :
    (ordinaryReset F e).vec i ∈ range (T.V 0) := by
  by_cases hi : i ∈ range (ordinaryResetIndex e)
  · obtain ⟨d, rfl⟩ := hi
    have h := QG.Scalar.Laboratory.labSpareVacuumReset_mem_dialZero F a K b hx B hB T hL
      (labVacuumResetIndex (ι ⊕ Fin m) d)
    rw [labSpareVacuumReset_vec_at] at h
    change (ordinaryReset F e).vec (e.symm (resetOccupation ι m r d)) ∈ range (T.V 0)
    rwa [ordinaryReset_vec_at]
  · rw [ordinaryReset_vec_outside F e hi]
    exact ⟨0, (T.V 0).map_zero⟩

variable {w' : Field x} {ι' : Type} [Fintype ι'] {A' : OscFrame w' ι'} {O : Ordinary A'}
  {S ε : ℝ} {y : Means ι'} {g : List (Step ι')} {slots : List (ℝ × ℝ)}
  (C : Circle O S ε y g slots) (hw : 0 < C.weight r) (s : Preset) (u : ℝ)

include hx hB hL hw in
/-- The normalized dated pulse is obtained by applying the uncompressed
clock sum to each of the original aligned reset columns. -/
def datedClockReset : State x.H where
  vec i := uncompressedClockSum C T s u ((ordinaryReset F e).vec i)
  trace_one := (ordinaryReset F e).trace_one.congr_fun fun i => by
    rw [uncompressedClockSum_norm_on_zeroClock C T hw s u
      (ordinaryReset_mem_clockZero F e a K b hx B hB T hL i)]

theorem datedClockReset_vec (i : ℕ) :
    (datedClockReset F e a K b hx B hB T hL C hw s u).vec i =
      uncompressedClockSum C T s u ((ordinaryReset F e).vec i) := rfl

theorem datedClockReset_mem_workingZero (i : ℕ) :
    (datedClockReset F e a K b hx B hB T hL C hw s u).vec i ∈ range (D.V 0) := by
  rw [datedClockReset_vec]
  exact uncompressedClockSum_mapsTo_workingZero C T a K b hx B hL F hB s u
    (ordinaryReset_mem_workingZero F e i)

end QG.Scalar.Measurements.Laboratory.AlignedReset

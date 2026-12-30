import QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalIntegral

/-! A restriction of the released age and centre section pays only its
omitted L² mass in the weighted capped removal chart. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

/-- Capped removal read on two measured release targets through the
same stopped chart and the same capped test array. -/
def releasedCappedRemoval (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B)
    (target : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)) :
    JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E :=
  let read := QG.Scalar.Binding.coefficientIso (I.released.placement R).output
  receiptCappedRemovalFromTests V U (fun a j =>
    ⟪read (f.stopped.symm (receiptCappedRemovedModeTest V U a j)), target⟫_ℂ)

set_option maxHeartbeats 2200000 in
/-- The original weighted capped test array is Lipschitz in the whole
measured target, with a squared constant depending on the cap alone
and the weight norm. -/
theorem releasedCappedRemoval_difference_le (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (u v : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)) :
    (∑ a, ‖S (releasedCappedRemoval V U I u a - releasedCappedRemoval V U I v a)‖ ^ 2) ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * ‖u - v‖ ^ 2 := by
  let read := QG.Scalar.Binding.coefficientIso (I.released.placement R).output
  let C := read.toContinuousLinearMap
  let lift (target : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)) :=
    f.stopped (C.adjoint target)
  have he (target : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)) :
      releasedCappedRemoval V U I target =
        joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (lift target)) := by
    rw [← receiptCappedRemovalFromTests_eq, releasedCappedRemoval]
    congr 1
    funext a j
    let test := receiptCappedRemovedModeTest V U a j
    change ⟪C (f.stopped.symm test), target⟫_ℂ = ⟪test, f.stopped (C.adjoint target)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right C, ← f.stopped.inner_map_map,
      f.stopped.apply_symm_apply]
  have hn : ‖lift u - lift v‖ ≤ ‖u - v‖ := by
    change ‖f.stopped (C.adjoint u) - f.stopped (C.adjoint v)‖ ≤ _
    rw [← map_sub, f.stopped.norm_map, ← map_sub]
    exact (C.adjoint.le_opNorm _).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) read.norm_toContinuousLinearMap_le)
  simp only [he]
  exact (joinRemovalFrom_receiptCappedPhysicalArrival_difference_le V U S _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity))

set_option maxHeartbeats 2800000 in
/-- A measurable restriction of the exact released arrival costs only
the squared L² norm of the omitted section times the same receipt cap.
This permits a working-age cutoff in the physical Weyl comparison. -/
theorem releasedCappedRemoval_indicator_error (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : Letters.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m)
    {E : Set ReleaseIndex} (hE : MeasurableSet E) :
    let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let g := arrivalReleasedSection I R hR (loadTime R) (arrival A i R h v)
    ∃ (hin : MemLp (E.indicator g) 2 ν) (hout : MemLp (Eᶜ.indicator g) 2 ν),
      let full := releasedArrivalTarget I hR m v hTransfer
      let cut := I.released.fourier R true (hin.toLp (E.indicator g))
      (∑ a, ‖S (releasedCappedRemoval V U I full a - releasedCappedRemoval V U I cut a)‖ ^ 2) ≤
        (‖S‖ ^ 2 * V.oldReceipt.cap) * ‖hout.toLp (Eᶜ.indicator g)‖ ^ 2 := by
  intro ν g
  obtain ⟨hg, hEq⟩ :=
    transfer_target_eq_releasedSection I R hR (loadTime R) (arrival A i R h v) m hTransfer
  change MemLp g 2 ν at hg
  have hin := hg.indicator hE.nullMeasurableSet
  have hout := hg.indicator hE.compl.nullMeasurableSet
  refine ⟨hin, hout, ?_⟩
  intro full cut
  have hfull : full = I.released.fourier R true (hg.toLp g) := hEq
  have hSplit : hg.toLp g = hout.toLp (Eᶜ.indicator g) + hin.toLp (E.indicator g) := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, (hout.add hin).coeFn_toLp] with z hz hw
    rw [hz, hw, E.indicator_compl_add_self]
  have hn : ‖full - cut‖ = ‖hout.toLp (Eᶜ.indicator g)‖ := by
    have hc : cut = I.released.fourier R true (hin.toLp (E.indicator g)) := rfl
    rw [hfull, hSplit, hc, map_add, add_sub_cancel_right, LinearIsometry.norm_map]
  exact (releasedCappedRemoval_difference_le V U S I full cut).trans_eq (by rw [hn])

end QG.Scalar.Records

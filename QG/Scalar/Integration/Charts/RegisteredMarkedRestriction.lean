import QG.Scalar.Integration.Charts.ChartRestriction
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.NarrowPriceTransfer
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRegisteredOccupied
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveProduct

/-! Transfer the chosen marked reserve and its installed binding to the
smaller chart on the same physical rows. -/

noncomputable section

namespace QG.Scalar.Integration.ChartRestriction

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Canonical QG.Scalar.Binding

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : ℝ}
variable (x : Realized c) (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)

section Assignment

variable {f : Factors x} {b : Radius} {p : Body.Calibration b}
    (m : Body.Assignment f p)

def marker : Body.Assignment (maps x hs hr f) p := { m with }

theorem rapid (h : RapidFixedPriceGraph x m.fixed m.compressed) :
    RapidFixedPriceGraph (cut x hs hr) (marker x hs hr m).fixed
      (marker x hs hr m).compressed := h

def binding (k : BindingRanges.Binding m) : BindingRanges.Binding (marker x hs hr m) :=
  { k with
    compression := { k.compression with }
    firstChain := { k.firstChain with }
    assignedChain := { k.assignedChain with }
    firstVacancy := fun i j => { k.firstVacancy i j with }
    assignedVacancy := fun i j l => { k.assignedVacancy i j l with } }

end Assignment

variable {τ : ℝ} (S : PrivateSchedule.Schedule x radiusCalibration τ)

def markedSchedule : PrivateSchedule.Schedule (cut x hs hr) radiusCalibration τ :=
  { S with
    family := fun n hn =>
      let Y := S.family n hn
      { source := fun i =>
          let A := Y.source i
          ⟨A.chart, A.space, A.finite, A.rank, A.fit, A.read⟩
        code := ⟨Y.code.digit, Y.code.cut, Y.code.band, Y.code.across, Y.code.gram, Y.code.mesh⟩
        inside := Y.inside } }

variable {j : ℕ} (T : PrivateBinding.Table S j)

include T in
theorem markedTable : PrivateBinding.Table (markedSchedule x hs hr S) j where
  start := T.start
  energy := T.energy
  vacancy := fun n hn copy U _ hv I V _ hw =>
    T.vacancy n hn copy U hv (I := I) ⟨V.five, V.six⟩ hw

theorem markedRows (a : MovingProduct.Cell) :
    PrivateMovingRows.attachment (markedTable x hs hr S T).schedule a =
      PrivateMovingRows.attachment T.schedule a := rfl

variable {f : Factors x}

def markedProductAttachment (A : FixedCompression.Completion T.fixed f)
    (hC : 0 < S.C) (a : MovingProduct.Cell) :
    Iso (MovingCellCoefficients.hilbert a c (GlobalTableSpectrum.floor j)
      (PrivateSchedule.digits T.schedule a.scaleIndex)) x.H :=
  ((OccupiedReserve.product (.marked T) A hC S.width).row a).attach

theorem markedProduct_attach (A : FixedCompression.Completion T.fixed f)
    (hC : 0 < S.C) (a : MovingProduct.Cell) :
    markedProductAttachment x S T A hC a =
      PrivateMovingRows.attachment T.schedule a := rfl

variable (G : FixedCompression.Inputs radiusCalibration x j)
    (K : FixedCompression.Completion G f)

private def fixedInputs : FixedCompression.Inputs radiusCalibration (cut x hs hr) j :=
  { G with }

private def completion : FixedCompression.Completion (fixedInputs x hs hr G) (maps x hs hr f) :=
  ⟨K.I₁, K.I₂, K.firstProjector, K.secondProjector, K.binding, K.unmoved, K.narrow⟩

private theorem fixedInputs_ext {y : Realized c}
    {U V : FixedCompression.Inputs radiusCalibration y j} (h : U.moving = V.moving) :
    U = V := by
  cases U
  cases V
  congr

private theorem markedFixedInputs :
    fixedInputs x hs hr T.fixed = (markedTable x hs hr S T).fixed :=
  fixedInputs_ext (congrArg (MovingReserveSum.projection (H := x.H))
    (funext (markedRows x hs hr S T)).symm)

private theorem exists_binding (b : BindingRanges.Binding (FixedCompression.assignment G K))
    (U : FixedCompression.Inputs radiusCalibration (cut x hs hr) j)
    (h : fixedInputs x hs hr G = U) :
    ∃ A : FixedCompression.Completion U (maps x hs hr f),
      FixedCompression.assignment U A = marker x hs hr (FixedCompression.assignment G K) ∧
      ∃ b' : BindingRanges.Binding (FixedCompression.assignment U A),
        b'.firstChain.level = b.firstChain.level ∧
        b'.assignedChain.level = b.assignedChain.level := by
  subst U
  exact ⟨completion x hs hr G K, rfl, binding x hs hr _ b, rfl, rfl⟩

/-- One completion on the restricted marked table carries the same two
binding chains, the rapid graph estimate, and all the original row attachments. -/
theorem markedReserve (A : FixedCompression.Completion T.fixed f)
    (b : BindingRanges.Binding (FixedCompression.assignment T.fixed A))
    (hRapid : RapidFixedPriceGraph x (FixedCompression.assignment T.fixed A).fixed
      (FixedCompression.assignment T.fixed A).compressed) :
    let T' := markedTable x hs hr S T
    let hC : 0 < S.C := (show (0 : ℝ) < 3 by norm_num).trans_le S.constant
    ∃ A' : FixedCompression.Completion T'.fixed (maps x hs hr f),
      let M' := FixedCompression.assignment T'.fixed A'
      M' = marker x hs hr (FixedCompression.assignment T.fixed A) ∧
      ∃ b' : BindingRanges.Binding M',
        b'.firstChain.level = b.firstChain.level ∧
        b'.assignedChain.level = b.assignedChain.level ∧
        RapidFixedPriceGraph (cut x hs hr) M'.fixed M'.compressed ∧
        ∀ a : MovingProduct.Cell,
          markedProductAttachment (cut x hs hr) (markedSchedule x hs hr S) T' A' hC a =
            markedProductAttachment x S T A hC a := by
  intro T' hC
  obtain ⟨A', hMarker, b', hFirst, hAssigned⟩ :=
    exists_binding x hs hr T.fixed A b T'.fixed (markedFixedInputs x hs hr S T)
  refine ⟨A', hMarker, b', hFirst, hAssigned, ?_, ?_⟩
  · rw [hMarker]
    exact rapid x hs hr _ hRapid
  · intro a
    exact (markedProduct_attach (x := cut x hs hr) (S := markedSchedule x hs hr S) T' A' hC a).trans
      ((markedRows x hs hr S T a).trans (markedProduct_attach (x := x) (S := S) T A hC a).symm)

end QG.Scalar.Integration.ChartRestriction

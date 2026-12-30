import QG.Canonical.BlackHoles.MovingProduct
import QG.Witness.MatrixEntries

/-! Old clock analysis by the adjoints of the installed cell attachments. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.BH (HighClock)
open QG.Canonical.MovingProduct
open ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Binding.MovingOldAnalysis

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {Q : ℕ → Op x.H} {J : ℝ}

/-- Read the high-clock block in the installed binding and placement coordinates. -/
def blockRead (clock : HighClock x f J) (j : ℕ) (v : x.H.E) : (clock.H j).E :=
  (clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))

/-- The signed image of the literal open cutoff interval in the line coordinate. -/
def lineEvent (clock : HighClock x f J) (a : Cell) : Set ℝ :=
  (fun u => (if a.positive then 1 else -1) * clockSpeed clock.s a.dyad * u) ''
    Set.Ioo (4 * r a.dyad * clock.s.h a.dyad) ((r a.dyad) ^ 4)

private theorem lineEvent_measurable (clock : HighClock x f J) (a : Cell) :
    MeasurableSet (lineEvent clock a) := by
  have hs : (if a.positive then (1 : ℝ) else -1) ≠ 0 := by
    cases a.positive <;> simp
  have hg : gain clock.s a.dyad ≠ 0 := by
    unfold gain
    exact (Real.rpow_pos_of_pos (by unfold r; positivity) _).ne'
  exact (measurableEmbedding_mulLeft₀
    (mul_ne_zero hs (inv_ne_zero hg))).measurableSet_image.mpr measurableSet_Ioo

/-- The actual line spectral operator pulled back to the joined clock block. -/
def lineProjection (clock : HighClock x f J) (a : Cell) : Op (clock.H a.dyad) :=
  (clock.join a.dyad).right.pull (clock.line.X.P (lineEvent clock a))

private theorem lineProjection_adjoint (clock : HighClock x f J) (a : Cell) :
    (lineProjection clock a).adjoint = lineProjection clock a := by
  unfold lineProjection
  rw [← QG.Witness.pullAdjoint,
    (clock.line.X.symm _ (lineEvent_measurable clock a)).adjoint_eq]

/-- A physical transfer into the old good head. Its adjoint sends each attached
cell into the signed cutoff on its own clock block. Each good head is detected
only by cells of its own dyad. -/
structure Transfer (A : Product M) (clock : HighClock x f J) (Q : ℕ → Op x.H) where
  block : ∀ j, Between (clock.H j) x.H
  cutoff : ∀ a u,
    lineProjection clock a ((block a.dyad).adjoint ((A.row a).attach u)) =
      (block a.dyad).adjoint ((A.row a).attach u)
  onBlock : ∀ j v, block j (blockRead clock j (Q j v)) =
    M.moving (f.occupied.symm (Q j v))
  offDyad : ∀ a j, a.dyad ≠ j → ∀ v,
    projector (A.row a).attach (M.moving (f.occupied.symm (Q j v))) = 0

variable {A : Product M} {clock : HighClock x f J} (T : Transfer A clock Q)

/-- Read an installed cell by applying its attachment adjoint after the transfer. -/
def Transfer.analyse (a : Cell) : Between (clock.H a.dyad) (A.row a).product.H :=
  (A.row a).attach.toContinuousLinearMap.adjoint.comp (T.block a.dyad)

private theorem Transfer.analyse_fromLine (a : Cell) (v : (clock.H a.dyad).E) :
    T.analyse a (lineProjection clock a v) = T.analyse a v := by
  let R := (T.block a.dyad).adjoint.comp (A.row a).attach.toContinuousLinearMap
  have hR : (lineProjection clock a).comp R = R := by
    ext u
    exact T.cutoff a u
  have h := congrArg adjoint hR
  rw [adjoint_comp, lineProjection_adjoint] at h
  have ha : R.adjoint = T.analyse a := by
    simp only [R, adjoint_comp, adjoint_adjoint, Transfer.analyse]
  rw [ha] at h
  exact DFunLike.congr_fun h v

private theorem Transfer.analyse_good (j : ℕ) (v : x.H.E) :
    HasSum (fun a : Cell => if a.dyad = j then
        (A.row a).attach (T.analyse a (blockRead clock a.dyad (Q j v))) else 0)
      (M.moving (f.occupied.symm (Q j v))) := by
  let y := M.moving (f.occupied.symm (Q j v))
  have hy : M.moving y = y :=
    DFunLike.congr_fun M.reserved.1.2 (f.occupied.symm (Q j v))
  change HasSum _ y
  rw [← hy]
  apply (A.rangeSum y).congr_fun
  intro a
  by_cases h : a.dyad = j
  · rw [ite_eq_left h]
    change (A.row a).attach ((A.row a).attach.toContinuousLinearMap.adjoint
      (T.block a.dyad (blockRead clock a.dyad (Q j v)))) = _
    rw [h, T.onBlock]
    rfl
  · rw [ite_eq_right h]
    exact (T.offDyad a j h v).symm

/-- Construct the frozen old analysis for the installed moving product. -/
def Transfer.toOld (O : LateRanges.OldImage M Q) : Old O A clock where
  analyse := T.analyse
  fromLine := T.analyse_fromLine
  good := T.analyse_good

end QG.Scalar.Binding.MovingOldAnalysis

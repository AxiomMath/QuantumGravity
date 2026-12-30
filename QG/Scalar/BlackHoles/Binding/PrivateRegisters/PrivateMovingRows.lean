import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingAttachment
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInactiveRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveRows

/-! Actual moving rows on a common stage choice. The projection is
specified before any assignment, with the entire admissible coefficient
space available at each cell. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.ScalarModel.BH
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PrivateMovingRows

open MovingFillingFamilies (ActiveCell)
open PrivateSchedule (Schedule digits positive)
open PrivateMovingAttachment (attach shifted admissible)
open private wave_zero_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInactiveRow

set_option maxHeartbeats 1600000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ)

/-- The chosen address, code and stage data restrict to any later
floor, including the one fixed by the binding table. -/
def restrict {first : ℕ} (h : S.first ≤ first) : Schedule x p τ where
  C := S.C
  constant := S.constant
  width := S.width
  first := first
  large := S.large.trans h
  stage := S.stage
  mono := S.mono
  diverges := S.diverges
  pos := S.pos
  slow m hm := S.slow m (h.trans hm)
  collar := S.collar
  interior := S.interior
  family m hm := S.family m (h.trans hm)
  bands a ha := S.bands a (h.trans ha)
  floor a ha := S.floor a (h.trans ha)
  margin a ha := S.margin a (h.trans ha)
  primary a ha := S.primary a (h.trans ha)
  full m hm := S.full m (h.trans hm)
  apart a z ha hz := S.apart a z (h.trans ha) (h.trans hz)

abbrev X (a : Cell) : ProductCoordinates x S.first a :=
  MovingCellSections.product x (positive S a.scaleIndex)

private def active (a : Cell) (h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty) :
    Iso (MovingCellCoefficients.hilbert a c S.first (digits S a.scaleIndex)) x.H :=
  attach S h.1 (⟨a,rfl,h.2⟩ : ActiveCell a.scaleIndex)

/-- This isometry is chosen on the original realization, with neither
the binding nor the occupied factor as a parameter. -/
def attachment (a : Cell) : Iso (MovingCellCoefficients.hilbert a c S.first
    (digits S a.scaleIndex)) x.H :=
  if h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty then active S a h
  else MovingInactiveRow.attachment x h

theorem inRows : MovingReserveRows.InRows (attachment S) p S.first := by
  intro a u hu
  by_cases h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [attachment,dite_eq_left h]
    exact ⟨h.1,shifted S h.1 ⟨a,rfl,h.2⟩ u⟩
  · rw [attachment,dite_eq_right h] at hu
    exact (hu rfl).elim

theorem event (a : Cell) (v : MovingCellCoefficients.State a c S.first (digits S a.scaleIndex)) (L : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave L (attachment S a v) k σ ≠ 0 →
      (k,σ) ∈ PrivateCellHard.event c a L := by
  unfold attachment
  split
  · rename_i h
    exact PrivateMovingAttachment.event S h.1 ⟨a,rfl,h.2⟩ v L
  · exact (wave_zero_ae x L).mono fun _ hw σ h => (h (congrFun hw σ)).elim

theorem sameScale {a z : Cell} (hne : a ≠ z) (hscale : a.scaleIndex = z.scaleIndex)
    (v : (X S a).H.E) (u : (X S z).H.E) :
    ⟪attachment S a v,attachment S z u⟫_ℂ = 0 := by
  let V := attachment S a v
  let U := attachment S z u
  rw [← (x.F.inner V U).tsum_eq]
  suffices ∀ l, sectorInner (x.F.wave l V) (x.F.wave l U) = 0 by simp only [this,tsum_zero]
  intro l
  have hd := PrivateCellHard.event_disjoint c
    (show a.scale = z.scale by rw [Cell.scale,Cell.scale,hscale]) hne l
  rw [sectorInner, ← integral_zero (α := Shell l) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [event S a v l,event S z u l] with k ha hz
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases h : x.F.wave l V k σ = 0
  · simp [h]
  · have h' : x.F.wave l U k σ = 0 :=
      not_ne_iff.mp (fun hn => (Set.disjoint_left.mp hd) (ha σ h) (hz σ hn))
    simp [h']

def filling (a : Cell) : ∀ n, ℕ → Sector n :=
  if h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty then
    PrivateMovingCell.fill S h.1 (⟨a,rfl,h.2⟩ : ActiveCell a.scaleIndex)
  else 0

variable {f : Factors x} {M : Body.Assignment f p}

/-- Canonical moving row. The full coefficient space and its isometry
are definitionally the pre-assignment choices, also on empty cells. -/
def row (hs : S.first ≤ M.first) (a : Cell) : Row M a S.C τ where
  product := X (restrict S hs) a
  attach := attachment (restrict S hs) a
  hardMeasure := MovingHardGeometry.hardMeasure c a
  fibreEmbedding := fun _ _ hz => PrivateMovingCell.fibre (restrict S hs) hz.1
    (⟨a,rfl,hz.2.1⟩ : ActiveCell a.scaleIndex) hz
  fill := filling (restrict S hs) a
  hard := PrivateCellHard.hard c a
  hardRotate := PrivateCellHard.hard_rotate c a
  filling := by
    intro l i
    let D := restrict S hs
    by_cases h : D.first ≤ a.scaleIndex ∧ a.band.Nonempty
    · rw [filling,dite_eq_left h]
      exact ae_of_all _ fun k σ hn =>
        (PrivateMovingCell.support D h.1 ⟨a,rfl,h.2⟩ hn).2.1
    · rw [filling,dite_eq_right h]
      exact ae_of_all _ fun _ _ hn => (hn rfl).elim
  complementRead := by
    intro d P hz i
    let D := restrict S hs
    let a' : ActiveCell a.scaleIndex := ⟨a,rfl,hz.2.1⟩
    rw [filling, dite_eq_left ⟨hz.1,hz.2.1⟩]
    exact PrivateCellHard.complementRead (X D a) _ _
      (PrivateMovingCell.filling D hz.1 a') (PrivateMovingCell.supported D hz.1 a' hz) i
  support := by
    intro l v
    let D := restrict S hs
    by_cases h : D.first ≤ a.scaleIndex ∧ a.band.Nonempty
    · erw [attachment,dite_eq_left h]
      let a' : ActiveCell a.scaleIndex := ⟨a,rfl,h.2⟩
      exact PrivateMovingWhole.row_support D h.1 a' v (admissible D h.1 a' v) l
    · erw [attachment,dite_eq_right h]
      exact (wave_zero_ae x l).mono fun _ hw σ h => (h (congrFun hw σ)).elim
  shiftedRow := by
    intro v _
    by_cases h : attachment (restrict S hs) a v = 0
    · erw [h]
      exact subset_closure ((Submodule.span ℂ _).zero_mem)
    exact (inRows (restrict S hs) a v h).2
  belowStart := fun v hv => (inRows (restrict S hs) a v hv).1
  physical := by
    intro v
    let D := restrict S hs
    by_cases h : D.first ≤ a.scaleIndex ∧ a.band.Nonempty
    · erw [attachment,dite_eq_left h]
      exact PrivateMovingAttachment.physical_read D h.1 ⟨a,rfl,h.2⟩ v
    · exact ae_of_all _ fun _ hz => (h ⟨hz.1,hz.2.1⟩).elim

end QG.Scalar.Binding.PrivateMovingRows

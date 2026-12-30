import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateBinding
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadixActions

/-! Attach the occupied coefficient analysis to either of the two physical
tables. At a marked table the natural multiplicity, including the whole
quotient, indexes the same ordered analysis in a different radix. -/

noncomputable section

open Set QG.Canonical.MovingProduct
open QG.ScalarModel hiding total
open QG.ScalarModel.BH hiding total
open QG.Canonical.BindingRanges (Vacancy rowSpan)
open scoped InnerProductSpace

namespace QG.Scalar.Binding

open GlobalTableSpectrum (floor)
open PrivateSchedule (Schedule)
open PrivateBinding (Table)
open MovingDigitSupply (digits digits_pos)

/-- The coefficient Hilbert space of a cell at the selected table floor. -/
abbrev OccupiedSynthesis.E (c : Constants) (n : ℕ) (a : Cell) : Hilbert :=
  MovingCellCoefficients.hilbert a c (floor n) (digits a.scaleIndex)

/-- A table selected before the factor maps. Both constructors carry
their actual Fock rows and the enclosure at the very same floor. -/
inductive OccupiedReserve {c : Constants} (x : Realized c) {b : Radius}
    (p : Body.Calibration b) (n : ℕ) : ℝ → ℝ → Type where
  | original {C τ : ℝ} (D : BindingReserveInputs.Data x p n C τ) : OccupiedReserve x p n C τ
  | marked {τ : ℝ} {S : Schedule x p τ} (D : Table S n) : OccupiedReserve x p n S.C τ

namespace OccupiedReserve

open OccupiedSynthesis (E)
open private space total from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ}

variable (D : OccupiedReserve x p n C τ)

def fixed : FixedCompression.Inputs p x n :=
  match D with
  | original T => T.fixed
  | marked T => T.fixed

include D in
theorem enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) n :=
  D.fixed.enclosure

include D in
theorem rowVacancyApart : ∀ m ≥ floor n, ∀ copy U {v : x.H.E},
    v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
    V.reads w → ⟪v,w⟫_ℂ = 0 := by
  cases D with
  | original T => exact T.rowVacancyApart
  | marked T => exact T.vacancy

include D in
theorem aggregate_vacancy_zero (copy : Bool) {I : Set ℝ} (V : Vacancy x I)
    {w : x.H.E} (hw : V.reads w) : RowProjections.aggregate x p (floor n) copy w = 0 :=
  BindingReserveInputs.aggregate_vacancy x p D.enclosure D.rowVacancyApart copy V hw

def reindex {S : Schedule x p τ} (T : Table S n) (a : Cell) :
    (E c n a).E ≃ₗᵢ[ℂ] MovingCellCoefficients.State a c (floor n)
      (PrivateSchedule.digits T.schedule a.scaleIndex) :=
  PrivateRadix.state a c (floor n) (digits_pos _) (PrivateSchedule.positive T.schedule _)

/-- Attach directly to the selected product by a surjective change
of coefficient coordinates on the marked branch. -/
def attachment (a : Cell) : Iso (E c n a) x.H :=
  match D with
  | original T => MovingRowSet.attachment x T.supply a
  | marked T => (PrivateMovingRows.attachment T.schedule a).comp (reindex T a).toLinearIsometry

theorem inRows : MovingReserveRows.InRows D.attachment p (floor n) := by
  cases D with
  | original T => exact MovingReserveInstall.inRows x T.supply T.charts
  | marked T =>
    intro a u hu
    exact PrivateMovingRows.inRows T.schedule a (reindex T a u) hu

theorem sameScale {a z : Cell} (hne : a ≠ z) (hscale : a.scaleIndex = z.scaleIndex)
    (u : (E c n a).E) (v : (E c n z).E) :
    ⟪D.attachment a u, D.attachment z v⟫_ℂ = 0 := by
  cases D with
  | original T => exact MovingReserveInstall.sameScale x T.supply hne hscale u v
  | marked T =>
    exact PrivateMovingRows.sameScale T.schedule hne hscale (reindex T a u) (reindex T z v)

private theorem marked_range {S : Schedule x p τ} (T : Table S n) (a : Cell) :
    space (marked T).attachment a = space (PrivateMovingRows.attachment T.schedule) a := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨reindex T a u,rfl⟩
  · rintro _ ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := (reindex T a).surjective u
    exact ⟨v,rfl⟩

theorem projection : D.fixed.moving = MovingReserveSum.projection D.attachment := by
  cases D with
  | original T => rfl
  | marked T =>
    change MovingReserveSum.projection (PrivateMovingRows.attachment T.schedule) = _
    unfold MovingReserveSum.projection total
    simp only [marked_range]

theorem moving (a : Cell) (v : (E c n a).E) :
    D.fixed.moving (D.attachment a v) = D.attachment a v := by
  rw [projection]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (le_iSup (space D.attachment) a ⟨v,rfl⟩))

theorem mate_attachment (a : Cell) (v : (E c n a).E) :
    D.attachment a.mate (MovingCellMate.input v) =
      x.θ.boundary.symmetry.mate (D.attachment a v) := by
  cases D with
  | original T => exact MovingReserveInstall.mate_attachment x T.supply a v
  | marked T =>
    have h := PrivateRadix.state_input_mate (digits_pos a.scaleIndex)
      (PrivateSchedule.positive T.schedule a.scaleIndex) v
    exact (congrArg (PrivateMovingRows.attachment T.schedule a.mate) h).trans
      (PrivateMovingProduct.mate_attachment T.schedule a (reindex T a v))

end OccupiedReserve

end QG.Scalar.Binding

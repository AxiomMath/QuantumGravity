import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadixFibre

/-! The installed product and its canonical fibre. A coefficient from
the ordered analysis is read through the inverse change of multiplicity
on the same measured base. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedReserve

open GlobalTableSpectrum (floor)
open OccupiedSynthesis (E)
open MovingDigitSupply (digits digits_pos)
open MovingReleaseFibre (extension)

set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (K : FixedCompression.Completion D.fixed f) (hC : 0 < C)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (1/2048))

local notation "M₀" => FixedCompression.assignment D.fixed K

def product : Product M₀ := by
  cases D with
  | original T => exact MovingReserveInstall.assignedProduct x T.supply T.charts T.enclosure K hC hτ
  | @marked _ S T => exact PrivateMovingProduct.assignedProduct S T.start T.energy K

local notation "A₀" => product D K hC hτ

private def changeCoordinates {a : Cell} {first : ℕ} {P T : ProductCoordinates x first a}
    (h : P = T) : Unitary T.H P.H := by
  subst P
  exact LinearIsometryEquiv.refl ℂ _

private def changeComplement {a : Cell} {first : ℕ} {P T : ProductCoordinates x first a}
    (h : P = T) : Unitary P.complement T.complement := by
  subst P
  exact LinearIsometryEquiv.refl ℂ _

private theorem change_apply {a : Cell} {first : ℕ} {P T : ProductCoordinates x first a}
    (h : P = T) (u : T.H.E) :
    changeCoordinates h u =
      cast (congrArg (fun Q : ProductCoordinates x first a => Q.H.E) h).symm u := by
  subst P
  rfl

/-- A unitary on the full coefficient space, including inactive rows. -/
def fromState (a : Cell) : Unitary (E c n a) ((A₀).row a).product.H := by
  cases D with
  | original T =>
    exact changeCoordinates (MovingRowSet.product_eq
      (M := FixedCompression.assignment T.fixed K) T.supply T.charts a)
  | marked T => exact reindex T a

theorem original_fromState (D : BindingReserveInputs.Data x p n C τ)
    (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048))
    (a : Cell) (v : (E c n a).E) :
    (original D).fromState K hC hτ a v =
      MovingRowSet.fromState (M := FixedCompression.assignment D.fixed K) D.supply D.charts a v :=
  change_apply (MovingRowSet.product_eq (M := FixedCompression.assignment D.fixed K)
    D.supply D.charts a) v

def readBack (a : Cell) :
    Unitary ((A₀).row a).product.complement (MovingCellInternal.complement (digits a.scaleIndex)) := by
  cases D with
  | original T =>
    exact changeComplement (MovingRowSet.product_eq
      (M := FixedCompression.assignment T.fixed K) T.supply T.charts a)
  | marked T =>
    exact (PrivateRadixFibre.complement (digits_pos a.scaleIndex)
      (PrivateSchedule.positive T.schedule a.scaleIndex)).symm

theorem attach_fromState (a : Cell) (v : (E c n a).E) :
    ((D.product K hC hτ).row a).attach (D.fromState K hC hτ a v) = D.attachment a v := by
  cases D with
  | original T =>
    let M := FixedCompression.assignment T.fixed K
    have h := change_apply (MovingRowSet.product_eq (M := M) T.supply T.charts a) v
    refine (congrArg (MovingRowSet.row (M := M) T.supply T.charts a).attach h).trans ?_
    exact (MovingRowSet.attach_state (M := M) T.supply T.charts a _).trans
      (congrArg (MovingRowSet.attachment x T.supply a)
        (MovingRowSet.state_fromState (M := M) T.supply T.charts a v))
  | marked T => rfl

variable {μ : Measure (Front.Fine × ℝ)}

private theorem change_extension {a : Cell} {first : ℕ} {P T : ProductCoordinates x first a}
    (h : P = T) (S : Split x.H x.H x.H)
    (V : T.complement.E →ₗᵢ[ℂ] Lp x.H.E 2 μ) (v : T.H.E) (d : ℝ) (p : Space3) :
    extension P.split S (V.comp (changeComplement h).toLinearIsometry)
      (P.fibre (changeCoordinates h v) d p) =
      extension T.split S V (T.fibre v d p) := by
  subst P
  have h : V.comp (changeComplement (P := T) rfl).toLinearIsometry = V := by ext; rfl
  rw [h]
  rfl

theorem extension_ae (a : Cell) (S : Split x.H x.H x.H)
    (V : (MovingCellInternal.complement (digits a.scaleIndex)).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)
    (v : (E c n a).E) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space3)),
      extension ((A₀).row a).product.split S (V.comp (D.readBack K hC hτ a).toLinearIsometry)
        (((A₀).row a).product.fibre (D.fromState K hC hτ a v) z.1 z.2) =
      extension (MovingCellInternal.split x.H (digits a.scaleIndex)) S V
        ((MovingCellSections.product (a := a) (first := floor n) x (digits_pos a.scaleIndex)).fibre
          v z.1 z.2) := by
  cases D with
  | original T =>
    exact ae_of_all _ fun z => change_extension (MovingRowSet.product_eq
      (M := FixedCompression.assignment T.fixed K) T.supply T.charts a) S V v z.1 z.2
  | marked T =>
    exact PrivateRadixFibre.extension_fibre_ae (digits_pos a.scaleIndex)
      (PrivateSchedule.positive T.schedule a.scaleIndex) x a (floor n) S V v

end QG.Scalar.Binding.OccupiedReserve

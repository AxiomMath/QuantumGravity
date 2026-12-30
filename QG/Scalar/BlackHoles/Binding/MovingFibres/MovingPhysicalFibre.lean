import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingComplement
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFillingRead
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellSections

/-! The concrete complementary reads for a calibrated moving mesh cell. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical

set_option maxHeartbeats 1000000

namespace QG.Scalar.Binding.MovingPhysicalFibre

open MovingFillingFamilies

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)

include x in
/-- Full occupation orthonormality on the actual filling bins. -/
theorem filling : MovingComplement.Filling (N (rowCell a)) (MovingMarkerFilling.fill F c a) where
  memLp := MovingFillingRead.memLp x F a
  orthonormal := by
    have he : (fun i : Fin (N (rowCell a)) =>
        (MovingFillingRead.memLp x F a i).toLp
          (MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i)) =
        MovingFillingRead.profile x F a :=
      funext (MovingFillingRead.toLp_eq_profile x F a)
    rw [he]
    exact MovingFillingRead.profile_orthonormal x F a

theorem supported {first : ℕ} {d : ℝ} {P : Space3} (hz : a.val.fibreDomain first d P)
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000) :
    MovingComplement.FillingSupported c d P (N (rowCell a)) (MovingMarkerFilling.fill F c a) :=
  MovingFillingRead.recoil_of_nonzero F a hz hmargin

/-- The full canonical fibre over every admissible hard total and centre
momentum, using the same count and physical filling at all those totals. -/
def fibre {first : ℕ} (hN : 0 < N (rowCell a)) {d : ℝ} {P : Space3}
    (hz : a.val.fibreDomain first d P)
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000) :
    FibreEmbedding (MovingCellSections.product (a := a.val) (first := first) x hN)
      (MovingHardGeometry.hardMeasure c a.val) d P :=
  MovingComplement.fibre (MovingCellSections.product x hN) d P (filling x F a)
    (supported F a hz hmargin)

theorem complementRead {first : ℕ} (hN : 0 < N (rowCell a)) {d : ℝ} {P : Space3}
    (hz : a.val.fibreDomain first d P)
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (i : MovingComplement.Index (N (rowCell a))) :
    ∀ᵐ q ∂(MovingHardGeometry.hardMeasure c a.val).recoiling d P,
      let X := MovingCellSections.product (a := a.val) (first := first) x hN
      let K := fibre x F a hN hz hmargin
      K.remainingRead (K.complement (X.basis i)) q =
        if hardShape (a := a.val) (shape q.1) ∧
            (∀ j, frequency c (q.1 j) / d ∈ Set.Ioo (1/10 : ℝ) (15/100)) ∧
            ‖Body.momentum c q.1‖ < d / 100 then
          ((MovingHardGeometry.hardMeasure c a.val).halfDensity q.1 : ℂ) *
            MovingMarkerFilling.fill F c a q.2.1 i.1.1 q.2.2.1 q.2.2.2 *
            MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)
        else 0 :=
  MovingComplement.complementRead (MovingCellSections.product x hN) d P
    (filling x F a) (supported F a hz hmargin) i

end QG.Scalar.Binding.MovingPhysicalFibre

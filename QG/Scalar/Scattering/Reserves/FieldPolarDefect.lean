import QG.Scalar.Scattering.Reserves.FieldPolarClass
import QG.Scalar.Scattering.Reserves.FittedFibreSumPointwise

/-! Replace the reserve-excluded polars by the full overlap on a
momentum fibre. The two errors have opposite reserve supports. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical UpperClock QG.Scalar.Binding
open BindingSourceBundle (InternalFibre)
open private fibreClass fibreClass_projection from QG.Scalar.Scattering.Reserves.FittedFibreSumPointwise

local notation "K" => internalFibreHilbert

set_option maxHeartbeats 450000 in
/-- The discarded input is sent into the reserve. The difference on
retained inputs is supported on the incoming reserve, even if the
actual axial reserve spans only part of the available radial lane. -/
theorem fieldPolarDefect (P : Space3) (X Z G Y : Op K)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hY : IsStarProjection Y) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ s odd, let D := (physicalAxialAction P).classProjection (-s) odd
      ∃ R Q B L : Op K, Y * R = R ∧ FourReserveCellPolar (D * X) (D * Z) R Q B a ∧
        G * D = L ∧ D * G = L ∧ G * Q = B ∧
        R * (L * (D * X - R - Q)) = L * (D * X - R - Q)) :
    let q := goodOverlap X Z hX hZ a
    let b := fittedPartial X Z hX hZ a
    Y * (G * (X - q)) = G * (X - q) ∧ (G * q - b) * Y = G * q - b := by
  intro q b
  have hc (i : ℤ × Bool) :
      let D := fibreClass P i
      Y * (D * (G * (X-q))) = D * (G * (X-q)) ∧
        D * ((G*q-b)*Y) = D * (G*q-b) := by
    intro D
    obtain ⟨R,Q,B,L,hr,hp,hg,hl,hq,hd⟩ := hs i.1 i.2
    obtain ⟨he,hf⟩ := fieldPolarClass X Z D R Q B hX hZ (fibreClass_projection P i) hp ha
    change D * q = R + Q at he
    change D * b = R + B at hf
    have hcomm : D * G = G * D := hl.trans hg.symm
    have heq : D * (X-q) = D*X-R-Q := by rw [mul_sub, he, sub_add_eq_sub_sub]
    have hRY : R * Y = R := by
      simpa only [star_mul, hp.reserveProjection.isSelfAdjoint.star_eq,
        hY.isSelfAdjoint.star_eq] using congrArg star hr
    constructor
    · have hx : D * (G * (X-q)) = L * (D*X-R-Q) := by
        rw [← mul_assoc, hl, ← heq, ← hg, ← mul_assoc, mul_assoc G D D,
          (fibreClass_projection P i).isIdempotentElem.eq]
      rw [hx, ← hd, ← mul_assoc, hr]
    · have hb : D * (G*q-b) = G*R-R := by
        rw [mul_sub, ← mul_assoc, hcomm, mul_assoc, he, hf, mul_add, hq]
        abel
      rw [← mul_assoc, hb, sub_mul, mul_assoc, hRY]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hsum := physicalAxialClass_hasSum P ((G * (X-q)) v)
    exact (hsum.mapL Y).unique (hsum.congr_fun fun i => DFunLike.congr_fun (hc i).1 v)
  · apply ContinuousLinearMap.ext
    intro v
    have hsum := physicalAxialClass_hasSum P ((G*q-b) v)
    exact (physicalAxialClass_hasSum P (((G*q-b)*Y) v)).unique
      (hsum.congr_fun fun i => DFunLike.congr_fun (hc i).2 v)

end QG.Scalar.Scattering

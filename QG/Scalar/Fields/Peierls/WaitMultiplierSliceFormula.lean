import QG.Scalar.Fields.Peierls.WaitGaugeLapseShift

noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM

theorem boundaryMultiplierVariation_add (h : Four → Mat3) (N : Function4)
    (V : Axis → Function4) (m k : Metric4) (q : Four) :
    boundaryLapseVariation N V (m + k) q =
      boundaryLapseVariation N V m q + boundaryLapseVariation N V k q ∧
    ∀ i, boundaryShiftVariation h V (m + k) i q =
      boundaryShiftVariation h V m i q + boundaryShiftVariation h V k i q := by
  have he : frameMetric (m + k) (admFrame V) q =
      frameMetric m (admFrame V) q + frameMetric k (admFrame V) q := by
    simp only [frameMetric, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
  constructor
  · simp only [boundaryLapseVariation, he, Matrix.add_apply, neg_add, add_div]
  · intro i
    have hv : (fun j : Axis => frameMetric (m + k) (admFrame V) q j.succ 0) =
        (fun j : Axis => frameMetric m (admFrame V) q j.succ 0) +
        (fun j : Axis => frameMetric k (admFrame V) q j.succ 0) := by
      funext j
      rw [he]
      rfl
    simp only [boundaryShiftVariation, hv, Matrix.mulVec_add, Pi.add_apply]

/-- Split the restoring variation into its time derivative and the spatial terms. -/
theorem flatGaugeVector_lapse_shift_slice {h : Four → Mat3} {N m : Function4}
    {V Y : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (hm : DifferentiableAt ℝ m (t,r))
    (hY : ∀ i, DifferentiableAt ℝ (Y i) (t,r)) :
    let M := Null.lie (admMetric h N V) (flatGaugeVector N m V Y)
    let mₜ (x : Space3) := m (t,x)
    let Nₜ (x : Space3) := N (t,x)
    let Yₜ (i : Axis) (x : Space3) := Y i (t,x)
    let Vₜ (i : Axis) (x : Space3) := V i (t,x)
    boundaryLapseVariation N V M (t,r) =
      d4 m 0 (t,r) + (-(∑ j, Vₜ j r * partialD mₜ j r) +
        ∑ j, Yₜ j r * partialD Nₜ j r) ∧
    ∀ i : Axis, boundaryShiftVariation h V M i (t,r) =
      d4 (Y i) 0 (t,r) + (-(∑ j, Vₜ j r * partialD (Yₜ i) j r) +
        (∑ j, Yₜ j r * partialD (Vₜ i) j r) +
        ∑ j, (h (t,r))⁻¹ i j * (mₜ r * partialD Nₜ j r - Nₜ r * partialD mₜ j r)) := by
  intro M mₜ Nₜ Yₜ Vₜ
  obtain ⟨hN, hV⟩ := flatGaugeVector_lapse_shift H hm hY
  have hNd := d4_space (H.lapse.differentiableAt (by simp))
  have hVd (i : Axis) := d4_space ((H.shift i).differentiableAt (by simp))
  constructor
  · rw [hN]
    simp only [normalD, d4_space hm, hNd]
    ring
  · intro i
    rw [hV i]
    simp only [normalD, d4_space (hY i), d4_space hm, hNd, hVd]
    ring

end QG.Scalar.Fields

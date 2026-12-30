import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalMetric
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedSourced

/-! The exact sourced focusing comparison from the selected canonical background. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource
open QG.Scalar.Geometry (auxiliarySlot)
open QG.Canonical.BH.RegularFlow (coordinates)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

/-- The admitted test supplies the signed evolution and the exact sourced
area comparison for the original read and matched cone. -/
theorem areaSource_focusing_of_admitted_canonical {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e QG.Scalar.Barriers.modes I)
    (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b) :
    let D := QG.Canonical.Null.loss e I (B.test Y) (B.bundle Y)
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  let M := |2 * I.center| + |I.B + 2| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨A, hA, hZero, hPhase, hAux⟩ := canonical_ray_fields_contDiffOn e hY.2 hM
  let V := A ×ˢ Ioo (-M) M
  have hV : IsOpen V := hA.prod isOpen_Ioo
  have hVac (t : ℝ) (ht : t ∈ Icc 0 (I.B + 2)) : (0, 2 * I.center - t) ∈ V := by
    refine ⟨hZero, abs_lt.mp ?_⟩
    calc
      |2 * I.center - t| ≤ |2 * I.center| + |t| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (2 * I.center) (-t)
      _ ≤ |2 * I.center| + |I.B + 2| := by
        apply add_le_add_right
        rw [abs_of_nonneg ht.1]
        exact ht.2.trans (le_abs_self _)
      _ < M := lt_add_of_pos_right _ zero_lt_one
  have h3 : (3 : ℕ∞ω) ≤ ∞ := by simp
  exact areaSource_focusing_of_signedFields_canonical B w hY hS hAssigned a T b hBoundary
    (η := 1) zero_lt_one hV (by simpa only [mul_one] using hVac)
    (fun p hp => hPhase.1 p hp 7) ((hPhase.2 7).of_le h3)
    (by simpa only [auxiliarySlot] using (hAux (false, none)).of_le h3)
    (by simpa only [auxiliarySlot] using (hAux (true, none)).of_le h3)
    (fun i => by
      simpa only [auxiliarySlot] using (hAux (true, some i)).of_le h3)

end QG.Scalar.Laboratory

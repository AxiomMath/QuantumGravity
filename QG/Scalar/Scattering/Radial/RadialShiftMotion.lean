import QG.Scalar.Scattering.Radial.RadialShiftMotionRotate
import QG.Scalar.Scattering.Radial.RadialShiftMotionScalar

/-! Equivariance of the hard shift on its canonical domain. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding Canonical.HardShift

private theorem rotateSector_neg {n : ℕ} (u : Sector n) :
    rotateSector (LinearIsometryEquiv.neg ℝ (E := Space3)) u = fun k => u (-k) := by
  funext k
  let N := LinearIsometryEquiv.neg ℝ (E := Space3)
  have hN : vacancyShellIsometry N.symm n k = -k := funext fun i => rfl
  change BindingSourceRotation.spinMix N (u (vacancyShellIsometry N.symm n k)) = u (-k)
  rw [hN, shiftSpinMix_neg]

/-- The canonical raising law commutes with the physical symmetry actions
on ordered momentum sectors. -/
theorem raise_commute (S : RadialMotion) {c : Constants} {B : ℝ}
    (d : Data c B) {u : Sector 2} (hu : Domain d u) :
    Canonical.HardShift.raise d (S.onSector c u) =ᵐ[volume]
      S.onSector c (Canonical.HardShift.raise d u) := by
  cases S with
  | sign => exact Filter.EventuallyEq.of_eq (raise_sign d u)
  | spatial y => exact Filter.EventuallyEq.of_eq (raise_spatial d y u)
  | rotate A hA => exact raise_rotate_ae (vacancyLorentzRotation A hA).val d hu.2.1
  | mate =>
    let v : Sector 2 := fun p a => conj (u p a)
    have hv : ∀ᵐ k ∂sectorMeasure 3, massShell k → d.mask (arguments k) ≠ 0 →
        ∀ i a, Integrable (sample c k i a v) sampleMeasure := by
      filter_upwards [hu.2.1] with k hk hs hm i a
      rw [shiftSample_conj]
      exact Complex.conjCLE.integrable_comp_iff.mpr (hk hs hm i a)
    have h := raise_rotate_ae (LinearIsometryEquiv.neg ℝ (E := Space3)) d hv
    rw [rotateSector_neg, rotateSector_neg, show Canonical.HardShift.raise d v =
      (fun k a => conj (Canonical.HardShift.raise d u k a)) from raise_conj_eq d u] at h
    exact h

end QG.Scalar.Scattering.RadialMotion

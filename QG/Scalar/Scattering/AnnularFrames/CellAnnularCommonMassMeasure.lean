import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestMeasureAction
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFockSymmetry

/-! The common log-mass and velocity measure before the occupation sum. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private preserve_withDensity from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots
open private velocityPacketReverse_measurePreserving from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockSymmetry

/-- The product chart with the common Lebesgue log-mass factor.
The velocity and unit-rest shell measures are the original ones. -/
def occupationCommonVelocityProduct (n : ℕ) : Measure (OccupationVelocitySpace n) :=
  (volume : Measure ℝ).prod (velocityMeasure.prod (occupationRestMeasure n))

/-- Square root of the physical occupation's log-mass density. -/
def velocityMassScale (ϑ : Cutoff) (n : ℕ) (y : ℝ) : ℝ :=
  massAt ϑ y ^ (n+2) / (2 * Real.pi) ^ 2

theorem measurable_velocityMassScale (ϑ : Cutoff) (n : ℕ) :
    Measurable (velocityMassScale ϑ n) := by
  unfold velocityMassScale massAt
  fun_prop

theorem velocityMassScale_pos (ϑ : Cutoff) (n : ℕ) (y : ℝ) :
    0 < velocityMassScale ϑ n y := by
  unfold velocityMassScale
  positivity [massAt_pos ϑ y, Real.pi_pos]

theorem velocityMassScale_sq (ϑ : Cutoff) (n : ℕ) (y : ℝ) :
    ENNReal.ofReal (velocityMassScale ϑ n y ^ 2) = velocityMassDensity ϑ n y := by
  have hn : (n+2)*2 = 2*n+4 := by omega
  simp only [velocityMassScale, velocityMassDensity, div_pow, ← pow_mul, hn]

theorem occupationVelocityProduct_eq_withDensity (ϑ : Cutoff) (n : ℕ) :
    occupationVelocityProduct ϑ n = (occupationCommonVelocityProduct n).withDensity
      (fun z => ENNReal.ofReal (velocityMassScale ϑ n z.1 ^ 2)) := by
  let : SFinite velocityMeasure := by
    unfold velocityMeasure
    infer_instance
  simp only [occupationVelocityProduct, occupationVelocityMass, occupationCommonVelocityProduct,
    prod_withDensity_left (measurable_velocityMassDensity ϑ n), velocityMassScale_sq]

private theorem commonVelocityProduct_preserving {ϑ : Cutoff} {n : ℕ}
    {T : OccupationVelocitySpace n → OccupationVelocitySpace n}
    (hT : MeasurePreserving T (occupationVelocityProduct ϑ n) (occupationVelocityProduct ϑ n))
    (hmass : ∀ z, (T z).1 = z.1) :
    MeasurePreserving T (occupationCommonVelocityProduct n) (occupationCommonVelocityProduct n) := by
  let d (z : OccupationVelocitySpace n) := ENNReal.ofReal (velocityMassScale ϑ n z.1 ^ 2)
  have hd : Measurable d := by
    exact ENNReal.measurable_ofReal.comp (((measurable_velocityMassScale ϑ n).comp measurable_fst).pow_const 2)
  have h := preserve_withDensity hT hd.inv
  have he : d⁻¹ ∘ T = d⁻¹ := by
    funext z
    change (ENNReal.ofReal (velocityMassScale ϑ n (T z).1 ^ 2))⁻¹ =
      (ENNReal.ofReal (velocityMassScale ϑ n z.1 ^ 2))⁻¹
    rw [hmass]
  rw [he, occupationVelocityProduct_eq_withDensity] at h
  have hzero : ∀ᵐ z ∂occupationCommonVelocityProduct n, d z ≠ 0 :=
    Eventually.of_forall fun z => ENNReal.ofReal_ne_zero_iff.mpr
      (sq_pos_of_pos (velocityMassScale_pos ϑ n z.1))
  have htop : ∀ᵐ z ∂occupationCommonVelocityProduct n, d z ≠ ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  change MeasurePreserving T
    (((occupationCommonVelocityProduct n).withDensity d).withDensity (fun z => (d z)⁻¹))
    (((occupationCommonVelocityProduct n).withDensity d).withDensity (fun z => (d z)⁻¹)) at h
  rwa [withDensity_inv_same hd hzero htop] at h

theorem occupationCommonVelocityAction_measurePreserving (ϑ : Cutoff) (A : Lorentz) (n : ℕ) :
    MeasurePreserving (occupationVelocityAction A (n := n))
      (occupationCommonVelocityProduct n) (occupationCommonVelocityProduct n) :=
  commonVelocityProduct_preserving (occupationVelocityAction_measurePreserving ϑ A n) fun _ => rfl

theorem occupationCommonVelocityReverse_measurePreserving (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (occupationVelocityReverse (n := n))
      (occupationCommonVelocityProduct n) (occupationCommonVelocityProduct n) :=
  commonVelocityProduct_preserving (velocityPacketReverse_measurePreserving ϑ n) fun _ => rfl

end QG.Scalar.Scattering.AnnularFrame

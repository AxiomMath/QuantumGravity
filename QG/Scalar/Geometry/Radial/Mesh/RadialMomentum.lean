import QG.Scalar.Geometry.Radial.Evolution.RadialBase
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! The pointwise canonical Energy.shift constraint on the conformal scalar slice.
The compact shift tests vary independently of the actual multiplier. -/

noncomputable section
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical.Energy MeasureTheory Filter
open QG.ScalarModel.BH (units)
open QG.Canonical
open scoped Topology

private theorem metric_entry_conformal {u : Function3} (x : Space3) (i k l : Axis) :
    entryD (conformalMetric u) i k l x = kr k l * partialD (fun z => u z ^ 4) i x := by
  have he : (fun z => conformalMetric u z k l) = fun z => kr k l * u z ^ 4 := by
    funext z
    rw [conformalMetric, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← kr, mul_comm]
  rw [entryD, he, partialD_scale]

private theorem conformal_shift_energy {y : Amp} {a : Aux} {u : Function3}
    (hm : spatialMetric units y a = conformalMetric u)
    (ht : ∀ x, (spatialMomentum units y a x).trace = 0)
    (i : Axis) (v : Function3) (x : Space3) :
    Energy.shift units (data y) (potentials a) i v x =
      v x * (velocity y sc x * partialD (position y sc) i x) +
      2 * ∑ k, partialD v k x * (u x ^ 4 • spatialMomentum units y a x) i k := by
  have hsum : (∑ k, ∑ l, spatialMomentum units y a x k l * entryD (conformalMetric u) i k l x) = 0 := by
    simp only [metric_entry_conformal, ← mul_assoc, ← Finset.sum_mul]
    have hdiag : (∑ k, ∑ l, spatialMomentum units y a x k l * kr k l) =
        (spatialMomentum units y a x).trace := by
      norm_num [kr, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    rw [hdiag, ht, zero_mul]
  have hV (k : Axis) :
      momentumVector (conformalMetric u) (spatialMomentum units y a) i k x =
        (u x ^ 4 • spatialMomentum units y a x) i k := by
    change ((conformalMetric u x) * spatialMomentum units y a x) i k = _
    rw [conformalMetric, Matrix.smul_mul, Matrix.one_mul]
  simp only [Energy.shift, metric_data, momentum_data, hm, hsum, hV, add_zero]
  rfl

/-- The pointwise divergence constraint for the conformally rescaled
spatial momentum follows from independent compact Energy.shift variations. -/
theorem conformal_shift_equation {y : Amp} {a : Aux} {u : Function3}
    (h : Energy.Stationary units y 0 a) (hs : SmoothEnergy y) (hy : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = u x ^ 4 - 1) (hn : ∀ x, 0 ≤ u x) (i : Axis) (x : Space3) :
    (∑ j, partialD (fun z => (u z ^ 4 • spatialMomentum units y a z) i j) j x) =
      velocity y sc x * partialD (position y sc) i x / 2 := by
  obtain ⟨hm, _, _, he⟩ := conformal_stationary_geometry h hy hu hn
  obtain ⟨_, _, _, _, _, hV⟩ := radial_fields h hy hu hn he
  let A : Vector3 := fun j z => (u z ^ 4 • spatialMomentum units y a z) i j
  let B : Function3 := fun z => velocity y sc z * partialD (position y sc) i z
  have hA : Current A := by
    have hAx (j : Axis) : momentumVector ((data y).metric units (potentials a))
        ((data y).momentum units (potentials a)) i j = A j := by
      rw [metric_data, momentum_data, hm]
      funext z
      change ((conformalMetric u z) * spatialMomentum units y a z) i j = _
      rw [conformalMetric, Matrix.smul_mul, Matrix.one_mul]
    intro j
    rw [← hAx]
    exact (hV i).1 j
  have hB : Continuous B := (velocity_smooth hs sc).continuous.mul
    (partialD_continuous ((position_smooth hs sc).of_le (by decide)) i)
  have hD : Continuous (divergence A) := continuous_finsetSum _ fun j _ =>
    partialD_continuous (hA j) j
  have h₂D : Continuous (fun z => 2 * divergence A z) := continuous_const.mul hD
  have hae : B =ᵐ[volume] fun z => 2 * divergence A z := by
    apply ae_eq_of_integral_contDiff_smul_eq hB.locallyIntegrable h₂D.locallyIntegrable
    intro g hg hgc
    have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
    obtain ⟨hi, hibp⟩ := divergence_ibp hA hg₁ hgc
    have hBg : Integrable (fun z => g z * B z) := by
      exact (hg.continuous.mul hB).integrable_of_hasCompactSupport hgc.mul_right
    have hshift (z : Space3) : Energy.shift units (data y) (potentials a) i g z =
        g z * B z + 2 * ∑ j, partialD g j z * A j z :=
      conformal_shift_energy hm (scalar_momentum_trace units hy a) i g z
    have hI := (hBg.add (hi.const_mul 2)).congr (Eventually.of_forall fun z => (hshift z).symm)
    have hz := stationary_shift_compact h i (fun n => hg.of_le (by simp)) hgc hI
    simp_rw [hshift] at hz
    rw [integral_add hBg (hi.const_mul 2), integral_const_mul] at hz
    change (∫ z, g z * B z) = ∫ z, g z * (2 * divergence A z)
    simp_rw [mul_left_comm (g _) (2 : ℝ)]
    rw [integral_const_mul]
    linarith only [hz, hibp]
  have hx := congrFun (Measure.eq_of_ae_eq hae hB h₂D) x
  change divergence A x = B x / 2
  linarith

end QG.Scalar.Geometry

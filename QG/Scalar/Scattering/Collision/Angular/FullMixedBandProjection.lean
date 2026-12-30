import QG.Scalar.Scattering.Collision.Angular.FullMixedDiagonal

/-! The orthogonal physical mixed-pair projection in a fixed lab-energy band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

theorem mixedPairProjection_energy_commute (x : Realized c) (D : ℝ) :
    Commute (mixedPairProjection x) (x.F.energy.P (Iic D)) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [mul_apply_eq_comp, x.F.totalEnergy _ measurableSet_Iic]
  let S : Set Four := Prod.fst ⁻¹' Iic D
  have hS : MeasurableSet S := measurable_fst measurableSet_Iic
  change mixedPairProjection x (x.F.charge.P S u) = x.F.charge.P S (mixedPairProjection x u)
  apply wave_extensionality x.F
  intro n
  filter_upwards [mixedPairProjection_wave x n (x.F.charge.P S u),
    x.F.particles S hS n (mixedPairProjection x u),
    mixedPairProjection_wave x n u, x.F.particles S hS n u] with k h₁ h₂ h₃ h₄
  funext i
  by_cases hi : mixedPairOccupation i
  · rw [h₁ i, ite_eq_left hi, h₄, h₂]
    split <;> simp [h₃ i, hi]
  · rw [h₁ i, ite_eq_right hi, h₂]
    split <;> simp [h₃ i, hi]

theorem mixedPairProjection_selfAdjoint (x : Realized c) :
    IsSelfAdjoint (mixedPairProjection x) := by
  change (mixedPairProjection x).adjoint = mixedPairProjection x
  ext u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, mixedPairProjection_inner]

/-- First select the mixed pair, then cut its total lab energy. -/
def fullMixedBandProjection (x : Realized c) (D : ℝ) : Op x.H :=
  x.F.energy.P (Iic D) * mixedPairProjection x

theorem fullMixedBandProjection_selfAdjoint (x : Realized c) (D : ℝ) :
    IsSelfAdjoint (fullMixedBandProjection x D) := by
  unfold fullMixedBandProjection
  change star (_ * _) = _ * _
  rw [star_mul, (mixedPairProjection_selfAdjoint x).star_eq,
    (x.F.energy.symm _ measurableSet_Iic).star_eq]
  exact (mixedPairProjection_energy_commute x D).eq

theorem fullMixedBandProjection_idempotent (x : Realized c) (D : ℝ) :
    fullMixedBandProjection x D * fullMixedBandProjection x D = fullMixedBandProjection x D := by
  let E := x.F.energy.P (Iic D)
  let M := mixedPairProjection x
  have hM : M * M = M := ContinuousLinearMap.ext (mixedPairProjection_idempotent x)
  have hEM : M * E = E * M := (mixedPairProjection_energy_commute x D).eq
  have hE : E * E = E := by
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  change (E * M) * (E * M) = E * M
  calc
    _ = E * ((M * E) * M) := by simp only [mul_assoc]
    _ = (E * E) * (M * M) := by rw [hEM]; simp only [mul_assoc]
    _ = _ := by rw [hE, hM]

theorem fullMixedBandProjection_mixed (x : Realized c) (D : ℝ) (w : x.H.E) :
    mixedPairProjection x (fullMixedBandProjection x D w) = fullMixedBandProjection x D w := by
  let M := mixedPairProjection x
  let E := x.F.energy.P (Iic D)
  change M (E (M w)) = E (M w)
  rw [← mul_apply_eq_comp, (mixedPairProjection_energy_commute x D).eq,
    mul_apply_eq_comp, mixedPairProjection_idempotent]

theorem fullMixedBandProjection_energy (x : Realized c) (D : ℝ) (v : x.H.E) :
    boundedEnergy x D (fullMixedBandProjection x D v) := by
  change x.F.energy.P (Iic D) (x.F.energy.P (Iic D) (mixedPairProjection x v)) =
    x.F.energy.P (Iic D) (mixedPairProjection x v)
  rw [← mul_apply_eq_comp, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

theorem fullMixedBandProjection_count (x : Realized c) (D : ℝ) (v : x.H.E) :
    finiteCount x 2 (fullMixedBandProjection x D v) := by
  change finiteCount x 2 (x.F.energy.P (Iic D) (mixedPairProjection x v))
  rw [x.F.totalEnergy _ measurableSet_Iic]
  exact charge_cut_count (measurable_fst measurableSet_Iic) (mixedPairProjection_finiteCount v)

theorem collisionCompressionCut_fullMixedBandProjection (x : Realized c) (D : ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    collisionCompressionCut x D N * fullMixedBandProjection x D = fullMixedBandProjection x D := by
  apply ContinuousLinearMap.ext
  intro v
  exact collisionCompressionCut_fixed (fullMixedBandProjection_energy x D v)
    (finiteCount_mono hN (fullMixedBandProjection_count x D v))

theorem fullMixedBandProjection_collisionCompressionCut (x : Realized c) (D : ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    fullMixedBandProjection x D * collisionCompressionCut x D N = fullMixedBandProjection x D := by
  have h := congrArg star (collisionCompressionCut_fullMixedBandProjection x D hN)
  rwa [star_mul, (fullMixedBandProjection_selfAdjoint x D).star_eq,
    (collisionCompressionCut_selfAdjoint x D N).star_eq] at h

end QG.Scalar.Scattering

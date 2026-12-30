import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
import QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets

/-! The exact free part of the mixed stationary load has the lower norm price. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option maxHeartbeats 700000

/-- Every free rate differentiated at most `m` times has the compact-load
Lebesgue L² price in the free `X_m` norm. The bound is independent of the
date and the physical component. -/
theorem radial_free_mass_rate_word_price {m : ℕ} {w : Amp} (hw : SmoothEnergy w)
    (l : List Axis) (hl : l.length ≤ m) (i : RateIndex) :
    let f := spatialDerivative (freeMassRate w i) l
    MemLp f 2 volume ∧
      lpNorm f 2 volume ≤ 2 * max 1 (max ‖units.kappa‖ ‖units.kappa⁻¹‖) * xNorm m w := by
  dsimp only
  let D := max 1 (max ‖units.kappa‖ ‖units.kappa⁻¹‖)
  have hwN := xNorm_nonneg m w
  have hScale {f : Function3} {a : ℝ} (ha : ‖a‖ ≤ D)
      (hF : MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ 2 * xNorm m w) :
      let g := spatialDerivative (a • f) l
      MemLp g 2 volume ∧ lpNorm g 2 volume ≤ 2 * D * xNorm m w := by
    dsimp only
    rw [radial_word_scale]
    refine ⟨hF.1.const_smul a, ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm]
    exact (mul_le_mul ha hF.2 lpNorm_nonneg (norm_nonneg a |>.trans ha)).trans_eq (by ring)
  have hOne : ‖(1 : ℝ)‖ ≤ D := by
    rw [norm_one]
    exact le_max_left _ _
  have hGrad (c : Component) (k : Axis) :
      let f := spatialDerivative (partialD (position w c) k) l
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ 2 * xNorm m w := by
    dsimp only
    simpa only [spatialDerivative,List.foldr_append,List.foldr_cons,List.foldr_nil] using
      radial_position_word_l2 (m := m) (l ++ [k]) (by simp)
        (by simpa only [List.length_append,List.length_singleton] using Nat.succ_le_succ hl) hw c
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · change _ ∧ lpNorm (spatialDerivative (units.kappa • partialD (position w (tt i j)) k) l) 2 volume ≤ _
    exact hScale ((le_max_left _ _).trans (le_max_right _ _)) (hGrad (tt i j) k)
  · have hRate : freeMassRate w (.inr (.inl (i,j))) = units.kappa⁻¹ • velocity w (tt i j) := by
      funext x
      simp [freeMassRate,div_eq_mul_inv,mul_comm]
    rw [hRate]
    exact hScale ((le_max_right _ _).trans (le_max_right _ _))
      (radial_velocity_word_l2 l hl hw (tt i j))
  · simpa only [freeMassRate,one_smul] using hScale (a := 1) hOne
      (radial_velocity_word_l2 l hl hw sc)
  · simpa only [freeMassRate,one_smul] using hScale (a := 1) hOne (hGrad sc i)
  · rw [freeMassRate,spatialDerivative_zero]
    exact ⟨MemLp.zero, by rw [lpNorm_zero]; positivity⟩
  · rw [freeMassRate,spatialDerivative_zero]
    exact ⟨MemLp.zero, by rw [lpNorm_zero]; positivity⟩

end QG.Scalar.Geometry.Dirichlet

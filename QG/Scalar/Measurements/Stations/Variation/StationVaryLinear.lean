import QG.Scalar.Geometry.Flow.TangentRestart
import QG.Scalar.Geometry.Dirichlet.VariationEstimate
import QG.Scalar.Geometry.Flow.TangentLaws

/-! Subtraction for the difference of two linearizations applied to the same tangent. -/

noncomputable section

open MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

theorem stationVary_linear {c : Constants} {F : Geometry.EinsteinFlow c}
    {K T t : ℝ} {x y : Amp} (I : F.TangentInterval K x T) (ht : |t| < T)
    (hy : inBall F.gradient.radius (F.flow y t)) :
    let A := fun v => F.gradient.linearization (F.flow x t) (F.tangent x v t) -
      F.gradient.linearization (F.flow y t) (F.tangent x v t)
    ∀ v u, SmoothEnergy v → SmoothEnergy u → A (v-u) =ᵐ[volume] A v - A u := by
  dsimp only
  intro v u hv hu
  have hTangent :
      F.tangent x (v-u) t =ᵐ[volume] F.tangent x v t - F.tangent x u t := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg, add_comm] using I.linear ht hu hv (-1)
  have hv₂ := (I.equation v hv t ht.le).1 2
  have hu₂ := (I.equation u hu t ht.le).1 2
  have hx : inBall F.gradient.radius (F.flow x t) := by
    have hBall := (I.solved.2 t (abs_le.mp ht.le)).1
    exact ⟨hBall.1, hBall.2.trans_le F.subset⟩
  let linearized (z w : Amp) := F.gradient.linearization z (F.tangent x w t)
  have hSub {z : Amp} (hz : inBall F.gradient.radius z) :
      linearized z (v-u) =ᵐ[volume] linearized z v - linearized z u := by
    have hCongr : linearized z (v-u) =
        F.gradient.linearization z (F.tangent x v t - F.tangent x u t) := by
      simp only [linearized, Geometry.Dirichlet.PhaseGradient.linearization,
        tangent_coordinates_congr 2 hTangent]
    rw [hCongr]
    exact F.gradient.linearization_sub_ae hz hv₂ hu₂
  change linearized (F.flow x t) (v-u) - linearized (F.flow y t) (v-u) =ᵐ[volume]
    (linearized (F.flow x t) v - linearized (F.flow y t) v) -
      (linearized (F.flow x t) u - linearized (F.flow y t) u)
  filter_upwards [hSub hx, hSub hy] with p hpx hpy
  simp only [Pi.sub_apply, hpx, hpy]
  abel

end QG.Scalar.Measurements.Stations

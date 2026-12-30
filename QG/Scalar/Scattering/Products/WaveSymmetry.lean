import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.ScalarModel.Realization

/-! Translation and boost transport for the closed wave maps. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

theorem waveMap_translation {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {full : Bool} (g : GeneratorLaw p A full) :
    ∀ out y v, waveMap x out (freeTranslation x y v) = x.C.V y (waveMap x out v) := by
  intro out y v
  unfold waveMap
  rw [collision_translation g, x.C.translates]
  exact Spectral.transportBounded (Spectral.transportSymm x.Q.charges)
    (Recognition.charBB c.hbar y) _

/-- A boost preserving the closed collision graph commutes with all collision phases. -/
theorem collision_boost_of_graph {c : Constants} {x : Realized c}
    (hboost : ∀ L : Lorentz, ∀ v w, Graph x.K.operator v w →
      Graph x.K.operator (x.F.boost L v) (x.F.boost L w))
    (t : ℝ) (L : Lorentz) (v : x.H.E) :
    collision x t (x.F.boost L v) = x.F.boost L (collision x t v) :=
  (collision_commute_of_graph (unitaryOp (x.F.boost L)) (hboost L) t v).symm

/-- The positive collision half-phase suffices for covariance at both ends. -/
theorem waveMap_boost {c : Constants} (x : Realized c)
    (hboost : ∀ L v, collision x (1 / 2) (x.F.boost L v) =
      x.F.boost L (collision x (1 / 2) v)) :
    ∀ out L v, waveMap x out (x.F.boost L v) = x.Q.boosts L (waveMap x out v) := by
  intro out L v
  unfold waveMap
  rw [x.Q.action, x.energyMap.apply_symm_apply]
  apply congrArg x.energyMap.symm
  cases out
  · exact hboost L v
  · have hinv (w : x.H.E) : collision x (1 / 2) (collision x (-1 / 2) w) = w := by
      rw [collision_add, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num]
      change x.K.bounded (Recognition.wave 0) w = w
      rw [Recognition.waveZero, Recognition.boundedOne]
    change collision x (-1 / 2) (x.F.boost L v) = x.F.boost L (collision x (-1 / 2) v)
    apply (collisionUnitary x (1 / 2)).injective
    rw [collisionUnitary_apply, collisionUnitary_apply, hinv, hboost, hinv]

/-- The strong limits and the one-particle identity give complete waves once the
collision half-phase intertwines the free boosts. -/
theorem completeWaves_of_limits {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {full : Bool} (g : GeneratorLaw p A full) (f : Factors x)
    (hlimits : ∀ out v, Tendsto (fun t => x.wait (-t) (x.F.free t v))
      (times out) (𝓝 (waveMap x out v)))
    (hsingle : ∀ out a, Amplitude a → waveMap x out (p.single a) = f.particle (p.single a))
    (hboost : ∀ L v, collision x (1 / 2) (x.F.boost L v) =
      x.F.boost L (collision x (1 / 2) v)) : CompleteWaves p f := by
  refine ⟨waveUnitary x, ?_, hsingle, waveUnitary_comp x⟩
  intro out v
  exact ⟨rfl, hlimits out v, fun y => waveMap_translation g out y v,
    fun L => waveMap_boost x hboost out L v⟩

end QG.Scalar.Scattering

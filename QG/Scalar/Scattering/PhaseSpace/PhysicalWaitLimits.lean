import QG.Scalar.Scattering.PairComparison.PairComparisonWaves
import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Canonical.CellFrame

/-! Free comparison on either realization. The forward particle defect
alone suffices. Its inverse has exactly the same norm at every time. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.RadialGroup

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- Exact error in replacing the conjugated energy map by the radial
factor. This uses the order of the physical particle identification. -/
theorem energyMap_radial_error (he : x.energyMap = f.particle.symm.trans f.radial)
    (t : ℝ) (v : x.H.E) :
    ‖freeTranslate x x.energyMap t v - freeTranslate x f.radial t v‖ =
      ‖(unitaryOp f.particle - 1) (x.F.free t v)‖ := by
  rw [he, freeTranslate_apply, freeTranslate_apply, ← map_sub, free_norm,
    LinearIsometryEquiv.trans_apply, ← map_sub, f.radial.norm_map,
    ← f.particle.norm_map (f.particle.symm _ - _), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  rfl

/-- The strong physical limits for all incoming and outgoing states,
without any estimate on the graph norm of the particle defect. -/
theorem physicalWaitLimits (he : x.energyMap = f.particle.symm.trans f.radial)
    (hRadial : RadialEnds f)
    (hParticle : Canonical.CellFrame.decaysOnFree x (unitaryOp f.particle - 1))
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => x.wait (-t) (x.F.free t v)) (times out) (𝓝 (waveMap x out v)) := by
  let z := collision x (if out then -1/2 else 1/2) v
  have hd : Tendsto (fun t => freeTranslate x x.energyMap t v - freeTranslate x f.radial t v)
      (times out) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [energyMap_radial_error he]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hParticle out v)
  have hr : Tendsto (fun t => freeTranslate x f.radial t v) (times out) (𝓝 z) :=
    (hRadial out).1.1 v
  have hu : Tendsto (fun t => freeTranslate x x.energyMap t v) (times out) (𝓝 z) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hr
  refine ((x.energyMap.symm.continuous.tendsto z).comp hu).congr ?_
  intro t
  apply x.energyMap.injective
  rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, wait_energyMap, freeTranslate_apply]

/-- The two signed constructions have the same wave criterion. -/
theorem completeWaves_of_radial {p : Packets x} {A : CollisionData} {full : Bool}
    (g : GeneratorLaw p A full)
    (he : x.energyMap = f.particle.symm.trans f.radial) (hRadial : RadialEnds f)
    (hParticle : Canonical.CellFrame.decaysOnFree x (unitaryOp f.particle - 1))
    (hSingle : ∀ a, Amplitude a → x.energyMap (f.particle (p.single a)) = p.single a)
    (hBoost : ∀ L : Lorentz, ∀ v w, Graph x.K.operator v w →
      Graph x.K.operator (x.F.boost L v) (x.F.boost L w)) :
    CompleteWaves p f := by
  refine completeWaves_of_limits g f (physicalWaitLimits he hRadial hParticle) ?_
    (collision_boost_of_graph hBoost _)
  intro out a ha
  apply x.energyMap.injective
  rw [waveMap, LinearIsometryEquiv.apply_symm_apply, collision_low g _ (single_count p ha), hSingle a ha]

end QG.Scalar.Scattering

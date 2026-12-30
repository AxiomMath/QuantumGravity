import QG.Scalar.Scattering.PairComparison.PairComparisonData
import QG.Scalar.Scattering.Products.PoleSpace
import QG.Spectral.Translations

/-! Exact wait and pole transport for the separately registered pair realization. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The time component of the physical translation intertwining law. -/
theorem wait_energyMap (y : Realized c) (t : ℝ) (v : y.H.E) :
    y.energyMap (y.wait t v) = y.F.free t (y.energyMap v) := by
  rw [Realized.wait, ← y.C.time, y.C.translates]
  exact (Spectral.transportBounded y.Q.charges (Recognition.charBB c.hbar (-t, 0)) v).trans
    (QG.Spectral.translations_time y.F t (y.energyMap v))

/-- The finite-time free wave has the exact conjugation form of the pair clock. -/
theorem pairComparison_wait_free (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (t : ℝ) (v : x.H.E) :
    let y := pairComparisonRealization p A hA
    y.wait (-t) (y.F.free t v) =
      y.energyMap.symm (y.F.free (-t) (y.energyMap (y.F.free t v))) := by
  dsimp only
  apply (pairComparisonRealization p A hA).energyMap.injective
  rw [wait_energyMap, LinearIsometryEquiv.apply_symm_apply]

/-- Strong wave limits are equivalent to strong limits of the assembled
spectral identification under free conjugation, at both time ends. -/
theorem pairComparison_wave_limit_iff (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (out : Bool) (v : x.H.E) :
    let y := pairComparisonRealization p A hA
    Tendsto (fun t => y.wait (-t) (y.F.free t v)) (times out) (𝓝 (waveMap y out v)) ↔
      Tendsto (fun t => y.F.free (-t) (y.energyMap (y.F.free t v))) (times out)
        (𝓝 (collision y (if out then -1 / 2 else 1 / 2) v)) := by
  dsimp only
  simp_rw [pairComparison_wait_free p A hA, waveMap]
  constructor
  · intro h
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
      ((pairComparisonRealization p A hA).energyMap.continuous.tendsto _).comp h
  · intro h
    exact ((pairComparisonRealization p A hA).energyMap.symm.continuous.tendsto _).comp h

variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)

local notation "Y" => pairComparisonRealization p A hA
local notation "Q" => pairComparisonPackets p A hA

/-- The auxiliary physical pole is the one-particle count projection in
the spectral coordinates of that same realization. -/
theorem pairComparison_pole (v : x.H.E) :
    pole Y v = (Y).energyMap.symm ((Y).F.number.P {1} ((Y).energyMap v)) := by
  rw [← pole_energyMap Y v, LinearIsometryEquiv.symm_apply_apply]

/-- A vector belongs to the pole subspace precisely when its spectral image
is an admitted one-body packet. -/
theorem pairComparison_pole_range (v : x.H.E) :
    pole Y v = v ↔ ∃ g, Amplitude g ∧ (Y).energyMap v = (Q).single g :=
  pole_range Q v

/-- The registered spectral identification on single amplitudes gives the
range in physical particle coordinates. -/
theorem pairComparison_pole_particle (f : Factors Y)
    (hspectral : ∀ g, Amplitude g → (Y).energyMap (f.particle ((Q).single g)) = (Q).single g)
    (v : x.H.E) :
    pole Y v = v ↔ ∃ g, Amplitude g ∧ v = f.particle ((Q).single g) :=
  pole_particle Q f hspectral v

/-- The generator kills single packets, independently of the field residues. -/
theorem pairComparison_collision_single (t : ℝ) {g : Amp} (hg : Amplitude g) :
    collision Y t ((Q).single g) = (Q).single g :=
  collision_low (pairComparisonRealization_generator p A hA) t (single_count Q hg)

/-- The two conjugation limits, the single-particle spectral identification
and covariance of the collision half-phase supply the complete free waves. -/
theorem pairComparison_completeWaves (f : Factors Y)
    (hspectral : ∀ g, Amplitude g → (Y).energyMap (f.particle ((Q).single g)) = (Q).single g)
    (hlimits : ∀ out v, Tendsto (fun t => (Y).F.free (-t) ((Y).energyMap ((Y).F.free t v)))
      (times out) (𝓝 (collision Y (if out then -1 / 2 else 1 / 2) v)))
    (hboost : ∀ L v, collision Y (1 / 2) ((Y).F.boost L v) =
      (Y).F.boost L (collision Y (1 / 2) v)) :
    CompleteWaves Q f := by
  refine completeWaves_of_limits (pairComparisonRealization_generator p A hA) f
    (fun out v => (pairComparison_wave_limit_iff p A hA out v).mpr (hlimits out v)) ?_ hboost
  intro out g hg
  rw [waveMap, pairComparison_collision_single p A hA _ hg]
  exact (congrArg (Y).energyMap.symm (hspectral g hg)).symm.trans
    ((Y).energyMap.symm_apply_apply _)

end QG.Scalar.Scattering

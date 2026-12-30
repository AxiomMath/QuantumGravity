import QG.Scalar.Scattering.Radial.RadialMotionLower
import QG.Scalar.Scattering.Radial.RadialMotionPulse
import QG.Scalar.Scattering.Radial.RadialMotionUpper
import QG.Scalar.Scattering.Radial.RadialMotionGenerator
import QG.Scalar.Scattering.UpperClock.Operators.PhysicalRadialComparison

/-! Equivariance of the exact six-factor comparison including the vacuum,
the antilinear mate and every spatial translation. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {M : RadialDelay.UpperMesh} {d : Design c M} {ϑ : LogMass.Cutoff}
    {C : CellReserve.Blocks M} {hres : 1 ≤ C.Eres}
    {L : LowerClock.Data p A ϑ canonicalActiveBands (c.mass * M.B)}
    {U : UpperClock.Data d (physicalReserveData x C ϑ hres)}

private theorem RadialMotion.of_equivariant (S : RadialMotion) {T : Unitary x.H x.H}
    (h : x.θ.boundary.symmetry.equivariant T) (v : x.H.E) :
    T (S.act x v) = S.act x (T v) := by
  cases S with
  | sign => exact h.2.1 v
  | mate => exact h.2.2.1 v
  | spatial y => exact h.2.2.2.1 y v
  | rotate R hR => exact h.2.2.2.2 R hR v

theorem RadialMotion.comparison_commute (S : RadialMotion)
    (g : GeneratorLaw p A true) (h : FullCollisionCoreBounds p A)
    (L : LowerClock.Data p A ϑ canonicalActiveBands (c.mass * M.B))
    (U : UpperClock.Data d (physicalReserveData x C ϑ hres)) (v : x.H.E) :
    RadialProduct.comparison L U (S.act x v) = S.act x (RadialProduct.comparison L U v) := by
  have hK := S.generator_motion g
    (prescribedBlock_true_liftIntegrable p A h.ratio_eq h.mark_radius h.integrable_ordinary)
  simp only [RadialProduct.comparison,LinearIsometryEquiv.trans_apply]
  rw [S.pulse_commute, S.of_equivariant U.fit.realMap, S.lower_commute hK,
    S.of_equivariant U.frame.symmetric, S.upper_commute hK C hres]

private theorem vacuum_in_energy (x : Realized c) {D : Set ℝ}
    (hD : MeasurableSet D) (hz : 0 ∈ D) : x.F.energy.P D x.F.o = x.F.o := by
  have h₀ := projectGround _ _ (Boson.vacuum_energy x.F)
  have he : x.F.energy.P D * x.F.energy.P {0} = x.F.energy.P {0} := by
    rw [← x.F.energy.inter _ _ hD (measurableSet_singleton _),
      inter_eq_self_of_subset_right (singleton_subset_iff.mpr hz)]
  exact (congrArg (x.F.energy.P D) h₀.symm).trans
    ((DFunLike.congr_fun he x.F.o).trans h₀)

theorem PhysicalRadialBounds.vacuum (b : PhysicalRadialBounds L U) :
    RadialProduct.comparison L U x.F.o = x.F.o := by
  have hlow := b.outside x.F.o
  have hpulse := delayCanonicalPulse_below p A d ϑ b.above x.F.o
  have htop := U.below x.F.o
  have he := vacuum_in_energy x (D := Iio (c.mass * M.B)) measurableSet_Iio
    (mul_pos (planck_pos c) M.low)
  have he' := vacuum_in_energy x (D := (Ioo 0 (c.mass * M.B))ᶜ) measurableSet_Ioo.compl
    (fun h => (lt_irrefl _ h.1))
  dsimp only at hlow hpulse htop
  rw [he'] at hlow
  rw [he] at hpulse htop
  simp only [RadialProduct.comparison,LowerClock.Data.apply,LinearIsometryEquiv.trans_apply,
    hpulse,htop.2.2,hlow.1,hlow.2,htop.2.1,htop.1]

theorem PhysicalRadialBounds.equivariant (b : PhysicalRadialBounds L U)
    (g : GeneratorLaw p A true) (h : FullCollisionCoreBounds p A) :
    x.θ.boundary.symmetry.equivariant (RadialProduct.comparison L U) :=
  ⟨b.vacuum, RadialMotion.sign.comparison_commute g h L U,
    RadialMotion.mate.comparison_commute g h L U,
    fun y => (RadialMotion.spatial y).comparison_commute g h L U,
    fun R hR => (RadialMotion.rotate R hR).comparison_commute g h L U⟩

end QG.Scalar.Scattering

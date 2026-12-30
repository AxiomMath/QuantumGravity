import QG.Scalar.Scattering.PairComparison.PairLowerInstallation
import QG.Scalar.Scattering.PairComparison.PairUpperInstallation
import QG.Scalar.Scattering.PairComparison.PairRadialEnds
import QG.Scalar.Scattering.Radial.RadialMotionProduct

/-! The six physical pair factors have both graph bounds, both free ends
and the real, parity and spatial symmetries of the elementary boundary. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay RadialGroup
open private delayFlow_symm from QG.Scalar.Scattering.Delay.FieldDelayClose
open private RadialMotion.of_equivariant vacuum_in_energy from QG.Scalar.Scattering.Radial.RadialMotionProduct

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
    {M : RadialDelay.UpperMesh} {d : Design c M} {ϑ : LogMass.Cutoff}
    {V : CellReserve.Data x M ϑ} {C : CellReserve.Blocks M} {hres : 1 ≤ C.Eres}
    (Y : PairLowerData p A ϑ (c.mass * M.B))

private theorem pairFlow_graphs (L : Flow x)
    (h : ∀ s, GraphControl x.F.energy (L.run s) ∧ DS.jointPowers x.F (L.run s)) :
    GraphControl x.F.energy (L.run 1) ∧ GraphControl x.F.energy (L.run 1).symm ∧
      DS.jointPowers x.F (L.run 1) ∧ DS.jointPowers x.F (L.run 1).symm := by
  rw [delayFlow_symm]
  exact ⟨(h 1).1, (h (-1)).1, (h 1).2, (h (-1)).2⟩

theorem PairLowerData.graphs (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (U : UpperClock.Data d V) (hmatch : FittedClassMatch U.fit) (hcount : FittedCountBound U.fit) :
    let R := pairRadialProduct p A Y.shift Y.insert U
    GraphControl x.F.energy R ∧ GraphControl x.F.energy R.symm ∧
      DS.jointPowers x.F R ∧ DS.jointPowers x.F R.symm := by
  have hs := pairFlow_graphs Y.shift fun s =>
    ⟨(Y.shiftBounds s).2.1,(Y.shiftBounds s).2.2.1⟩
  have hi := pairFlow_graphs Y.insert fun s =>
    ⟨(Y.insertBounds s).2.1,(Y.insertBounds s).2.2.1⟩
  have ht := graphs_trans (delayCanonicalPulse_graphs p A d ϑ) (fitted_graphs U.fit hmatch hcount)
  exact graphs_trans (graphs_trans (graphs_trans (graphs_trans ht hs) hi) (swap_graphs U))
    (pairFlow_graphs U.insert (pairUpperInsertion_graphs g hA U))

theorem PairLowerData.ends (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (U : UpperClock.Data d V) (hf : f.radial = pairRadialProduct p A Y.shift Y.insert U) :
    RadialEnds f := by
  refine pairRadialEnds g hA Y.shift Y.insert U hf (Y.shiftBounds 1).1 (Y.insertBounds 1).1
    (fun out => ((Y.shiftBounds 1).2.2.2 out).2) (fun out => ?_)
  simpa only [RadialProduct.collisionOn, mul_one] using ((Y.insertBounds 1).2.2.2 out).2

theorem PairLowerData.equivariant (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (U : UpperClock.Data d (physicalReserveData x C ϑ hres)) (habove : M.B < d.windows.high) :
    x.θ.boundary.symmetry.equivariant (pairRadialProduct p A Y.shift Y.insert U) := by
  let R := pairRadialProduct p A Y.shift Y.insert U
  have hAct (S : RadialMotion) (v : x.H.E) : R (S.act x v) = S.act x (R v) := by
    have hK := S.generator_motion g (pairPrescription_liftIntegrable p A hA (fun D =>
      pairFibreSchurBound_of_energy_normalized (pairFibreSchurBound_energyNormalized A c false D)))
    simp only [R, pairRadialProduct, LinearIsometryEquiv.trans_apply]
    rw [S.pulse_commute, RadialMotion.of_equivariant S U.fit.realMap, S.pairShift_commute Y.shift Y.scalar,
      S.pairClock_commute hK (lowerClockCarrier x ϑ) Y.insert Y.original,
      RadialMotion.of_equivariant S U.frame.symmetric, S.upper_commute hK C hres]
  refine ⟨?_, hAct .sign, hAct .mate, fun y => hAct (.spatial y),
    fun L hL => hAct (.rotate L hL)⟩
  have hlow := Y.outside x.F.o
  have hpulse := delayCanonicalPulse_below p A d ϑ habove x.F.o
  have htop := U.below x.F.o
  have he := vacuum_in_energy x (D := Iio (c.mass * M.B)) measurableSet_Iio
    (mul_pos (planck_pos c) M.low)
  have he' := vacuum_in_energy x (D := (Ioo 0 (c.mass * M.B))ᶜ) measurableSet_Ioo.compl
    (fun h => lt_irrefl _ h.1)
  dsimp only at hlow hpulse htop
  rw [he'] at hlow
  rw [he] at hpulse htop
  simp only [pairRadialProduct, LinearIsometryEquiv.trans_apply,
    hpulse,htop.2.2,hlow.1,hlow.2,htop.2.1,htop.1]

end QG.Scalar.Scattering

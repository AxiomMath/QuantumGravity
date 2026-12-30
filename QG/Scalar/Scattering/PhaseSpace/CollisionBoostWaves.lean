import QG.Scalar.Scattering.PhaseSpace.CollisionBoostPrescribed
import QG.Scalar.Scattering.PairComparison.PairComparisonBook
import QG.Scalar.Scattering.PhaseSpace.PhysicalWaitLimits
import QG.Scalar.Scattering.Collision.Mixed.MixedCollisionChoice

/-! Covariance, physical waves and the unadjusted comparison for the same
selected collision datum, after the last choice of the adjustment. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialGroup

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem FullCollisionCoreBounds.generator_boost (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (L : Lorentz) :
    ∀ u v, Graph x.K.operator u v → Graph x.K.operator (x.F.boost L u) (x.F.boost L v) :=
  Scattering.generator_boost g (prescribedBlock_true_liftIntegrable p A h.ratio_eq h.mark_radius
    h.integrable_ordinary) L

theorem pairGenerator_boost (hA : A.ratio = ratio) (g : GeneratorLaw p A false) (L : Lorentz) :
    ∀ u v, Graph x.K.operator u v → Graph x.K.operator (x.F.boost L u) (x.F.boost L v) :=
  generator_boost g (pairPrescription_liftIntegrable p A hA (fun D =>
    pairFibreSchurBound_of_energy_normalized (pairFibreSchurBound_energyNormalized A c false D))) L

/-- The installed complete waves use the same one-particle identification
as the field calibration. -/
theorem FullCollisionCoreBounds.completeWaves (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) {f : Factors x} {w : Field x} (z : Residues p f w)
    (he : x.energyMap = f.particle.symm.trans f.radial) (hRadial : RadialEnds f)
    (hParticle : CellFrame.decaysOnFree x (unitaryOp f.particle - 1)) :
    CompleteWaves p f :=
  completeWaves_of_radial g he hRadial hParticle z.spectral (h.generator_boost g)

variable (p : Packets x) {T : ℝ} (D : MixedCollisionSolution c A T) (α : Adjustment)

private theorem solutionRatio (q : Packets x) (S : MixedCollisionSolution c A T)
    (δ : Adjustment) : (adjusted A δ).ratio = ratio :=
  ((S.preparation δ).2.2 q).2.1.ratio_eq

local notation "Y" => pairComparisonRealization p (adjusted A α) (solutionRatio p D α)
local notation "Q" => pairComparisonPackets p (adjusted A α) (solutionRatio p D α)

/-- The auxiliary comparison uses its own fit, energy map and residues.
The auxiliary spectrum, deflection, boost commutation and both stationary
estimates are supplied by the solved collision data. -/
theorem MixedCollisionSolution.bookPair (hfit : FullFit x.Q.cutoff x.C x.Q.embed)
    {f : Factors Y} {w : Field Y} {z : Residues Q f w} (m : Ends z)
    (he : (Y).energyMap = f.particle.symm.trans f.radial)
    (hRadial : RadialEnds f)
    (hParticle : CellFrame.decaysOnFree Y (unitaryOp f.particle - 1))
    (hpole : PoleCorrelation w) (hfield : FieldWaves m) :
    BookPair c (adjusted A α) := by
  have hA := ((D.preparation α).2.2 p).2.1.ratio_eq
  have g := pairComparisonRealization_generator p (adjusted A α) hA
  have hloss := pairComparison_uniformLoss p (adjusted A α) hA
  exact ⟨Y, Q, f, w, z, m, pairComparisonRealization_fit p _ hA hfit,
    pairComparisonRealization_identity p _ hA, g,
    completeWaves_of_radial g he hRadial hParticle z.spectral (pairGenerator_boost hA g),
    deflectionLaw_auxiliary Q _ g hA (D.preparation α).2.1, hpole, hfield, hloss,
    fun _ _ h => pairComparison_hard_of_charge p _ hA D.chargePrice h, local_pair_loss Q hloss⟩

end QG.Scalar.Scattering

import QG.Scalar.Scattering.RadialRegistrationProduct
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostWaves
import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedCollision

/-! Stationary pair estimates at the registered comparison cut. -/

noncomputable section

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical

/-- Install the pair comparison in the operating data of the registered cut. -/
def pairOperating {c : Constants} (p : Packets (base c)) (A : CollisionData)
    (hA : A.ratio = ratio) (o : OperatingData completedHilbert) :
    OperatingData completedHilbert :=
  { o with
    comparison := pairComparisonData p A hA
    inject := fun _ _ => rfl
    phase := fun _ _ _ => rfl }

/-- The registered pair packets have the same stationary estimates as the
auxiliary comparison, with the fit and waves of the registered cut. -/
theorem pairBook_atCut {c : Constants} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) (p : Packets (base c))
    (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
    (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert) :
    let B := adjusted A D.adjustment
    let ops := pairOperating p B D.ratio_eq o
    let X := QG.Scalar.Integration.finalCut F plan ops
    let f := QG.Scalar.Integration.registeredFactors F plan ops
    let q := atCut F plan ops (pairComparisonPackets p B D.ratio_eq)
    CompleteWaves q f → ∀ {w : Field X} {z : Residues q f w} {M : Ends z},
      PoleCorrelation w → FieldWaves M → BookPair c B := by
  intro B ops X f q hW w z M hpole hfield
  have hfit : FullFit X.Q.cutoff X.C X.Q.embed :=
    F.finalLaws.fitted (cutPowerCore c) plan.registeredApproximation ops
  have hinj : IdentityInjections X :=
    F.finalLaws.injections (cutPowerCore c) plan.registeredApproximation ops
  have g : GeneratorLaw q B false := pairComparisonRealization_generator p B D.ratio_eq
  have hloss : UniformPairLoss q := pairComparison_uniformLoss p B D.ratio_eq
  have hdefl : DeflectionLaw q B :=
    deflectionLaw_auxiliary q B g D.ratio_eq (D.solution.preparation D.adjustment).2.1
  exact ⟨X, q, f, w, z, M, hfit, hinj, g, hW, hdefl, hpole, hfield, hloss,
    fun _ _ h => pairComparison_hard_of_charge p B D.ratio_eq D.solution.chargePrice h,
    local_pair_loss q hloss⟩

end QG.Scalar.Scattering.RadialRegistration

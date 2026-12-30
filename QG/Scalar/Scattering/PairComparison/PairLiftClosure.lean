import QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkSpectator
import QG.Scalar.Scattering.PairComparison.PairLiftIntegrability
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Scalar.Scattering.PairComparison.Signed

/-! The signed pair prescription has nested absolute integrability once its
two-body entry has fixed-energy Schur bounds. The original marks are handled
on their actual asymmetric coarea charts. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The only remaining integrability estimate in the auxiliary prescription
is the rest-frame Schur bound for the full two-body entry. -/
theorem pairPrescription_liftIntegrable (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hpair : ∀ D, PairFibreSchurBound (pairKernel A c false) D) :
    CollisionLiftIntegrable p (prescribedBlock A c false) := by
  intro r s n hr hs u v a
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hj : Integrable (fun z : Shell n × (Shell r × Shell s) =>
      contraction (prescribedBlock A c false r s)
        (spectator x u z.1 a) (spectator x v z.1 a) z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    have hz {r s : ℕ} (h : prescribedBlock A c false r s = 0) :
        Integrable (fun z : Shell n × (Shell r × Shell s) =>
          contraction (prescribedBlock A c false r s)
            (spectator x u z.1 a) (spectator x v z.1 a) z.2)
          ((volume : Measure (Shell n)).prod (p.measure r s)) := by
      simp [h, contraction]
    rcases r with _ | (_ | r) <;> rcases s with _ | (_ | s)
    · obtain ⟨_, D, hu, _⟩ := u.property
      obtain ⟨_, E, hv, _⟩ := v.property
      have hu' : boundedEnergy x (max D E) u := (boundedEnergy_iff _ _).mpr fun k =>
        ((boundedEnergy_iff D _).mp hu k).mono fun _ hk h => hk ((le_max_left D E).trans_lt h)
      have hv' : boundedEnergy x (max D E) v := (boundedEnergy_iff _ _).mpr fun k =>
        ((boundedEnergy_iff E _).mp hv k).mono fun _ hk h => hk ((le_max_right D E).trans_lt h)
      have hm := measurable_pairKernel A c false
      exact integrable_spectator_contraction_of_weightedMarginals p (by decide) (by decide)
        (pairKernel A c false) hm (pairWeightedMarginals_of_fibreSchur p _ hm
          (hpair (max D E))) u v hu' hv' a
    · simpa only [prescribedBlock, Bool.false_eq_true, ite_false, add_zero]
        using integrable_originalMark_spectator p A hA (u : x.H.E) (v : x.H.E) a
    · exact hz rfl
    · simpa only [prescribedBlock, Bool.false_eq_true, ite_false, add_zero]
        using integrable_originalMark_adjoint_spectator p A hA (u : x.H.E) (v : x.H.E) a
    · exact hz rfl
    · exact hz rfl
    · exact hz rfl
    · exact hz rfl
    · exact hz rfl
  exact ⟨hj.prod_right_ae, hj.integral_prod_left⟩

/-- A two-body Schur estimate and the fixed-energy count bound suffice for
self-adjoint closure of the auxiliary pair prescription with the original mark. -/
theorem pairPrescription_selfAdjoint (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hpair : ∀ D, PairFibreSchurBound (pairKernel A c false) D)
    (hb : CollisionLiftCountBound p (prescribedBlock A c false)) :
    IsSelfAdjoint (collisionLiftCoreOperator (symmetric_prescription A c false)
      (pairPrescription_liftIntegrable p A hA hpair) hb).closure :=
  signedCollisionLiftCoreOperator_selfAdjoint A _ hb

end QG.Scalar.Scattering

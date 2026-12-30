import QG.Scalar.Scattering.Collision.Generators.BandedInteraction
import QG.Scalar.Scattering.Collision.Generators.CollisionBandAgreement
import QG.Scalar.Scattering.Collision.Generators.FullCollisionClosure

/-! The full signed group from the one-step count dynamics and the ordinary band lift. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem ordinaryBandOperator_compatible (h : FullCollisionCoreBounds p A)
    {d D : ℝ} (hle : d ≤ D) {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d (h.ordinaryBandOperator D v) ∧
      h.ordinaryBandOperator D v = h.ordinaryBandOperator d v := by
  obtain ⟨Cd, hCd, hd⟩ := h.ordinary_band d
  obtain ⟨CD, hCD, hD⟩ := h.ordinary_band D
  exact collisionBandOperator_compatible _ _ _ hCd hCD hd hD hle hv

variable (h : FullCollisionCoreBounds p A) (E : EnergyExhaustion.Family x.H ℝ)
  (hE : ∀ d v, v ∈ E.core d ↔ boundedEnergy x d v)
include hE

private theorem baseBand_closed (d : ℝ) : IsClosed (E.core d : Set x.H.E) := by
  have he : (E.core d : Set x.H.E) = {v | x.F.energy.P (Iic d) v = v} := by
    ext v
    exact hE d v
  rw [he]
  exact isClosed_eq (x.F.energy.P (Iic d)).continuous continuous_id

private theorem ordinary_preserves_baseBand (d : ℝ) (v : x.H.E) (hv : v ∈ E.core d) :
    h.ordinaryBandOperator d v ∈ E.core d :=
  (hE _ _).mpr (h.ordinaryBandOperator_compatible le_rfl ((hE _ _).mp hv)).1

private theorem ordinary_agrees_baseBand {d D : ℝ} (hd : d ≤ D)
    (v : x.H.E) (hv : v ∈ E.core d) :
    h.ordinaryBandOperator D v = h.ordinaryBandOperator d v :=
  (h.ordinaryBandOperator_compatible hd ((hE _ _).mp hv)).2

/-- The energy exhaustion of the full signed group, with the same lab-energy
bands and the uniformly count-bounded ordinary term. -/
def fullSignedFamily : EnergyExhaustion.Family x.H ℝ :=
  E.perturb h.ordinaryBandOperator h.ordinaryBandOperator_selfAdjoint (baseBand_closed E hE)
    (h.ordinary_preserves_baseBand E hE) (fun hd => h.ordinary_agrees_baseBand E hE hd)

/-- The full prescribed lift is the strong derivative of the full signed
group on every finite-energy, finite-count core column. -/
theorem fullSignedFamily_core_derivative
    (hderiv : ∀ u : collisionCoreSubmodule x,
      HasDerivAt (fun t => E.unitaryGroup t u) (Complex.I • h.baseCoreOperator u) 0)
    (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => (h.fullSignedFamily E hE).unitaryGroup t u)
      (Complex.I • h.fullCoreOperator u) 0 := by
  obtain ⟨_, d, hu, _⟩ := u.property
  have hfix : energyCutCore d u = u := Subtype.ext ((energyCutCore_coe d u).trans hu)
  have ho : h.ordinaryBandOperator d u = h.ordinaryCoreOperator u :=
    (h.ordinaryBandOperator_core d u).trans (congrArg h.ordinaryCoreOperator hfix)
  apply (E.perturb_hasDerivAt_iff h.ordinaryBandOperator h.ordinaryBandOperator_selfAdjoint
    (baseBand_closed E hE) (h.ordinary_preserves_baseBand E hE)
    (fun hd => h.ordinary_agrees_baseBand E hE hd) ((hE d u).mpr hu)).2
  rw [h.fullCoreOperator_eq_add, ho, add_sub_cancel_right]
  exact hderiv u

/-- The Stone spectrum of the constructed group is the exact self-adjoint
closure of the full signed collision lift. -/
theorem exists_fullSignedSpectrum
    (hderiv : ∀ u : collisionCoreSubmodule x,
      HasDerivAt (fun t => E.unitaryGroup t u) (Complex.I • h.baseCoreOperator u) 0) :
    ∃ S : Spectrum x.H, Stone S (h.fullSignedFamily E hE).unitaryGroup ∧
      S.operator = h.fullCoreOperator.closure :=
  (h.fullSignedFamily E hE).exhaustionGroup.exists_spectrum_eq_closure h.fullCoreOperator
    h.fullCoreOperator_selfAdjoint (h.fullSignedFamily_core_derivative E hE hderiv)

end FullCollisionCoreBounds
end QG.Scalar.Scattering

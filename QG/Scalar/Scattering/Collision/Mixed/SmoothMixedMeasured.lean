import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedCollision
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredLimit
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredScreen

/-! The angular observable of the installed collision. The packet identity
is an equality at positive radii. All narrowing and deflection conclusions
use the same fixed-total groups as the Picard equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- Stone groups of the actual fixed point, including moving total momenta. -/
def groups (P : futureCone) :
    BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property) :=
  D.solution.group D.solution.contraction.fixedPoint P

/-- The isolated series with the full two-crossing correction. -/
def measured (t : PositiveMassParameter) : AngularKernel :=
  let P := fixedTotalMixedRestCentre c t t.property
  fixedTotalMeasuredKernel A c D.adjustment.β (D.adjustment.smooth 0).continuousOn P (D.groups P)

theorem measured_spec (t : PositiveMassParameter) :
    (∀ i j, Measurable (fun z : Angle × Angle => D.measured t z.1 z.2 i j)) ∧
    angularHS (D.measured t) ∧
    (∀ i j, ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo,
      Screen v.val (Sum.elim (fun a => D.measured t v u a j) 0) ∧
      Screen u.val (Sum.elim (D.measured t v u i) 0)) ∧
    deflection (D.measured t) t = deflection (orderedExponential c (adjusted A D.adjustment) t) t := by
  let P := fixedTotalMixedRestCentre c t t.property
  let hβ := (D.adjustment.smooth 0).continuousOn
  refine ⟨measurable_fixedTotalMeasuredKernel_entries A c _ hβ P (D.groups P),
    angularHS_fixedTotalMeasuredKernel A c _ hβ P (D.groups P),
    screen_fixedTotalMeasuredKernel_at_centre A c _ hβ t.property (D.groups P), ?_⟩
  have he := deflection_fixedTotalMeasuredKernel A c _ hβ P (D.groups P)
  rw [show c.G * invariantMass P ^ 2 / c.hbar = t from
    fixedTotalMixedRestCentre_massParameter c _ t.property] at he
  exact he.trans (D.fixed_deflection t)

def average (m δ : ℝ) (u v : Angular) : ℂ :=
  ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
    fixedTotalMeasuredAngularPair A c D.adjustment D.groups u v P

theorem tendsto_average (t : PositiveMassParameter) {u v : Angular}
    (hu : AngularTest u) (hv : AngularTest v) :
    Tendsto (fun δ => D.average (c.mass * Real.sqrt t) δ u v)
      (𝓝[>] (0 : ℝ)) (𝓝 (angularPair (D.measured t) u v)) :=
  tendsto_fixedTotalMeasuredAngularPair_average A c D.adjustment D.groups
    (D.solution.continuous _) D.column t.property hu hv

variable {x : Realized c} (p : Packets x)

/-- The finite-radius formula used to connect the physical spectral
realization to the angular observable. -/
def PacketFormula : Prop :=
  ∀ {m δ : ℝ}, 0 < m → 0 < δ → δ < m / 4 → ∀ {u v}, AngularTest u → AngularTest v →
    ⟪p.inject 2 (mixedTest m δ v), (collision x 1 - 1) (p.inject 2 (mixedTest m δ u))⟫_ℂ =
      D.average m δ u v

theorem measuredSG (h : D.PacketFormula p) (t : PositiveMassParameter) :
    MeasuredSG p t (D.measured t) := by
  intro u v hu hv m ψ
  refine ⟨(D.tendsto_average t hu hv).congr' ?_, (D.measured_spec t).2.2.1⟩
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr t.property)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m / 4 by positivity)] with δ hδ
  exact (h hm hδ.1 hδ.2 hu hv).symm

theorem deflectionLaw (h : D.PacketFormula p) : DeflectionLaw p (adjusted A D.adjustment) := by
  refine (deflectionLaw_iff_measuredAgreement p _ (D.solution.preparation D.adjustment).2.1).2 ?_
  intro t ht
  obtain ⟨_,hhs,_,he⟩ := D.measured_spec ⟨t,ht⟩
  exact ⟨_, D.measuredSG p h ⟨t,ht⟩, hhs, he⟩

end SmoothMixedCollision
end QG.Scalar.Scattering

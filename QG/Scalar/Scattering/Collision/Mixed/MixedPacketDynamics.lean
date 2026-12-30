import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedMeasured
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketFibreGraph
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketSlots
import QG.Scalar.Scattering.Collision.Mixed.MixedSectionEvolution
import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityChartMap
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.Collision.Generators.CollisionUnitary
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable

/-! The mass-velocity decomposition intertwines the signed collision
with the physical fixed-total groups used in the Picard equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral AnnularFrame Canonical.LogMass Canonical.CellFrame

open private fixedTotalRestGroup_deriv_iff from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMiddleEvolution

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
    {x : Realized c} {p : Packets x} (g : GeneratorLaw p (adjusted A D.adjustment) true)
    (ϑ : Cutoff) {floor : ℝ} (hFloor : 0 < floor)

include g in
private theorem weakPairing {K : ℕ} (u y : massCutFock x floor)
    (hu : finiteCount x (K+2) u.val) {E : ℝ} (he : boundedEnergy x E u.val)
    (hy : Graph x.K.operator u.val y.val) :
    MassCutRestWeakPairing x ϑ hFloor (prescribedBlock (adjusted A D.adjustment) c true) K u y := by
  rintro N hN v hv ⟨E',he'⟩
  let L := max 0 (max E E')
  have hL : 0 ≤ L := le_max_left _ _
  have hU := boundedEnergy_mono (show E ≤ L by exact le_max_of_le_right (le_max_left _ _)) he
  have hV := boundedEnergy_mono (show E' ≤ L by exact le_max_of_le_right (le_max_right _ _)) he'
  have hrows := ((D.solution.preparation D.adjustment).2.2 p).2.2.2
  rw [g.2.1 (N+2) L _ _ _ hU hV (finiteCount_mono (Nat.add_le_add_right hN 2) hu) hv hy]
  exact liftElement_eq_integral_massCutRestSectionIntegrand_of_cartesian p ϑ hFloor _ N u v
    (fun _ _ => measurable_prescribedBlock _ _ _)
    (fun a b n _ _ => integrable_cartesianSpectatorEntry_prescribed p (adjusted A D.adjustment) D.ratio_eq
      D.mark hrows _ _ hL hU hV a b n)

include g in
/-- Disintegration of the generator on the finite-occupation core. -/
theorem ae_graph {K : ℕ} (u y : massCutFock x floor)
    (hu : finiteCount x (K+2) u.val) {E : ℝ} (he : boundedEnergy x E u.val)
    (hy : Graph x.K.operator u.val y.val) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      let P := massVelocityTotal ϑ t
      let hP := massVelocityTotal_future ϑ t
      let J := fixedTotalOccupationSumUnitary P hP
      let S := D.solution.spectrum D.solution.contraction.fixedPoint ⟨P,hP⟩
      Graph S.operator (J (massCutRestSections x ϑ hFloor u t))
        (J (massCutRestSections x ϑ hFloor y t)) := by
  let P (t : VelocityMassBase) : futureCone := ⟨massVelocityTotal ϑ t, massVelocityTotal_future ϑ t⟩
  let r := D.solution.contraction.fixedPoint
  have h := D.weakPairing g ϑ hFloor u y hu he hy
  rw [D.prescription] at h
  exact ae_massCutRestSections_graph x ϑ hFloor _ u y hu (fun t => D.solution.spectrum r (P t))
    (fun t => (D.solution.entry r (P t)).2.2.choose)
    (fun t => (D.solution.entry r (P t)).2.2.choose_spec) h

include g in
/-- Every signed time has the prescribed fibre evolution on every mass cut.
The input vector need only have finite norm. -/
theorem ae_collision (s : ℝ) (u : x.H.E) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      let P : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
      let J := (massCutRestSections x ϑ hFloor).toContinuousLinearMap.comp (massCutInput x floor)
      J (collision x s u) t = (fixedTotalRestGroup P P.property (D.groups P)).U s (J u t) := by
  let P (t : VelocityMassBase) : futureCone := ⟨massVelocityTotal ϑ t, massVelocityTotal_future ϑ t⟩
  have hP : Continuous P := by
    unfold P massVelocityTotal massAt velocityFour
    fun_prop
  let V (t) := fixedTotalRestGroup (P t) (P t).property (D.groups (P t))
  have hc (q : ℝ) (w : UnitRestCoefficient) : Continuous (fun t => (V t).U q w) :=
    (D.solution.continuous D.solution.contraction.fixedPoint q w).comp hP
  have hU : Stone x.K (collisionUnitary x) := stoneOfGroup x.K (fun _ _ => rfl)
  let J := (massCutRestSections x ϑ hFloor).toContinuousLinearMap.comp (massCutInput x floor)
  refine SectionEvolution.intertwines V hc hU (D := collisionCore x) g.2.2.1 J ?_ s u
  rintro a ⟨N,E,hE,hN⟩ b hab
  have hm := massEvent_measurable (c := c) floor
  have h := D.ae_graph g ϑ hFloor (K := N) (massCutInput x floor a) (massCutInput x floor b)
    (charge_cut_count hm (finiteCount_mono (Nat.le_add_right N 2) hN))
    (charge_cut_energy hm hE) (generator_charge g hm hab)
  filter_upwards [h] with t ht
  exact (fixedTotalRestGroup_deriv_iff (P t) (P t).property (D.groups (P t)) _ _).mpr
    (((D.solution.entry D.solution.contraction.fixedPoint (P t)).1.2 _ _).mpr ht)

end SmoothMixedCollision
end QG.Scalar.Scattering

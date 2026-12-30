import QG.Scalar.Scattering.Collision.Mixed.MixedPacketDynamics
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketCrossing
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketChart
import QG.Scalar.Scattering.Collision.Mixed.MixedPacketTriangle
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredSynthesis

/-! Identify the full number-changing generator column on the mass cut.
Testing against positive occupations removes its diagonal component. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition AnnularFrame Canonical.LogMass Canonical.CellFrame BoundedFibreKernel

open private mixedAdjustmentProfile_bounded
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private theorem pair_support (P : futureCone) (u : UnitRestCoefficient)
    (hu : ∀ n > 0, u n = 0) :
    ∀ n > 0, fixedTotalOccupationSumUnitary P P.property u n = 0 := by
  intro n hn
  rw [fixedTotalOccupationSumUnitary_apply,hu n hn]
  exact (fixedTotalOccupationUnitary n P P.property).map_zero

private theorem exit (P : futureCone) (u b y : UnitRestCoefficient)
    (hu : ∀ n > 0, u n = 0) (hb : ∀ n > 0, b n = 0) (hy : y 0 = 0)
    (hG : Graph (D.solution.spectrum D.solution.contraction.fixedPoint P).operator
      (fixedTotalOccupationSumUnitary P P.property u)
      (fixedTotalOccupationSumUnitary P P.property (b + y)))
    (hMixed : ∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ i : Spins 2,
      ¬ mixedPair i → fixedTotalOccupationWave (fixedTotalOccupationSumUnitary P P.property u 0) q i = 0)
    (g : AngularL2) (hg : ⇑g =ᵐ[angularPhase]
      fixedTotalMixedAngularWave (fixedTotalOccupationSumUnitary P P.property u 0)) :
    y = columnPair angularPhase (fixedTotalPhysicalMixedColumnLp A c P) g := by
  let r := D.solution.contraction.fixedPoint
  let J := fixedTotalOccupationSumUnitary P P.property
  let U : fixedTotalFiniteOccupations P P.property := ⟨J u,0,pair_support P u hu⟩
  have hT := D.solution.range
  have hβ (t : ℝ) (ht : 0 < t) : |mixedAdjustmentProfile r t| ≤ 1 :=
    (mixedAdjustmentProfile_bounded hT.1.le r t ht).trans
      (Real.rpow_le_one hT.1.le hT.2.le (by norm_num))
  apply fixedTotalPhysicalMixedColumn_synthesis A c _ (measurable_mixedAdjustmentProfile r) hβ
    D.ratio_eq D.mark P (D.integrable P) (D.summable P) U (pair_support P u hu) hMixed g hg y hy
  intro v hv
  obtain ⟨hDom,hEntry⟩ := (D.solution.entry r P).2.2
  have he : (D.solution.spectrum r P).operator ⟨U.val,hDom U.property⟩ = J (b+y) :=
    hG.choose_spec
  have hb' : ⟪v.val,J b⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    rw [← tsum_zero (α := ℂ) (β := ℕ)]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      rw [hv,inner_zero_left]
    · rw [show J b n = 0 from pair_support P b hb n (Nat.pos_of_ne_zero hn),inner_zero_right]
  rw [← hEntry,he,map_add,inner_add_right,hb',zero_add]

variable {x : Realized c} {p : Packets x}
    (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (ϑ : Cutoff) {floor : ℝ} (hFloor : 0 < floor)

set_option maxHeartbeats 1400000 in
/-- For any projected mixed chart label, the crossing acts fibrewise by
synthesis with the physical exit column, including its common mass scale. -/
theorem ae_exit {E : ℝ} {f : Four → Angular} (hf : Ordered (cartesian c (mixedChartLabel f)))
    (he : ∀ P, E < P.1 → f P = 0)
    (hm : ∀ P ∈ futureCone, P ∉ massEvent (c := c) floor → f P = 0)
    (g : futureCone → AngularL2) (hg : ∀ P : futureCone,
      ⇑(g P) =ᵐ[angularPhase] fun a => f P a.1 a.2) :
    let u := p.inject 2 (mixedChartLabel f)
    let y := h.mixedBandCrossing E u
    let J := (massCutRestSections x ϑ hFloor).toContinuousLinearMap.comp (massCutInput x floor)
    boundedEnergy x E y ∧ massCut x floor y = y ∧
      ∀ᵐ t ∂velocityMassBaseMeasure,
        let P : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
        J y t = columnSynthesis angularPhase (fixedTotalPhysicalMixedColumnLp A c P)
          ((velocityMassScale ϑ 0 t.1 : ℂ) • g P) := by
  intro u y J
  let b := h.mixedBandDiagonal E u
  obtain ⟨huM,huE⟩ := mixedChartLabel_inject_support p hf he
  have huP : fullMixedBandProjection x E u = u := fullMixedBandProjection_fixed huE huM
  have huN : finiteCount x 2 u := huP ▸ fullMixedBandProjection_count x E u
  have hmu : massCut x floor u = u := mixedChartLabel_inject_mem_massCutFock p hf hm
  obtain ⟨hG,hY,hB,hyE,hMass⟩ := h.mixedBandCrossing_graph huP
  obtain ⟨hmb,hmy⟩ := hMass floor hmu
  refine ⟨hyE,hmy,?_⟩
  let U : massCutFock x floor := ⟨u,hmu⟩
  let B : massCutFock x floor := ⟨b,hmb⟩
  let Y : massCutFock x floor := ⟨y,hmy⟩
  let R := massCutRestSections x ϑ hFloor
  have hJ : J y = R Y := congrArg R (Subtype.ext hmy)
  rw [hJ]
  have hGraph := D.ae_graph h.fullSignedRealization_generator ϑ hFloor (K := 0)
    U (B+Y) huN huE hG
  have hadd : ⇑(R (B+Y)) =ᵐ[velocityMassBaseMeasure] R B + R Y := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [hGraph, hadd, (finiteCount_iff_ae_massCutRestSections x ϑ hFloor U 0).mp huN,
    (finiteCount_iff_ae_massCutRestSections x ϑ hFloor B 0).mp hB,
    ae_massCutRestSections_two_eq_zero x ϑ hFloor Y hY,
    ae_massCutRestSections_mixedChartInjection p ϑ hFloor hf U rfl] with t hG' hsum hu hb hy ht
  let P : futureCone := ⟨massVelocityTotal ϑ t,massVelocityTotal_future ϑ t⟩
  apply D.exit P (R U t) (R B t) (R Y t) hu hb hy _ ht.1
  · apply EventuallyEq.trans _ ht.2.symm
    filter_upwards [Lp.coeFn_smul (velocityMassScale ϑ 0 t.1 : ℂ) (g P),hg P] with a ha hga
    rw [ha,Pi.smul_apply,hga,smul_eq_mul]
  · change R (B + Y) t = R B t + R Y t at hsum
    rw [← hsum]
    exact hG'

end SmoothMixedCollision
end QG.Scalar.Scattering

import QG.Scalar.Scattering.Collision.Mixed.MixedCollisionChoice
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalMiddle
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution

/-! Small-mass displacement of the full group on the two-particle column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private mixedAdjustmentProfile_bounded
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization
open private stoneGroup_orbit_sub_le from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedMiddleEstimate
open private tendsto_smallMassCountPrice
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution

/-- The full unit-rest evolution approaches the identity uniformly for
bounded times on the initial two-particle occupation. -/
def MixedCollisionSolution.SubleadingMiddle {c : Constants} {A : CollisionData} {T : ℝ}
    (D : MixedCollisionSolution c A T) : Prop :=
  ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
    ∀ (ξ : ℝ) (hξ : 0 < ξ) (s : ℝ), |s| ≤ 1 →
      ∀ u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future, (∀ n > 0, u n = 0) →
        let P := physicalRestCentre c ⟨ξ,hξ⟩
        ‖(fixedTotalRestGroup P P.property (D.group D.contraction.fixedPoint P)).U s u - u‖ ≤ L ξ * ‖u‖

/-- The ordinary cutoffs can be refined within any positive budget so the
actual prescribed group has the small-mass displacement bound. -/
theorem exists_subleadingMiddle (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (A : CollisionData) (T : ℝ), (∀ d, A.R d ≤ R d) →
        A.ratio = ratio → A.Rs ≤ 1/2 → ∀ D : MixedCollisionSolution c A T, D.SubleadingMiddle := by
  obtain ⟨R,_,hR,hRcap,hSmall⟩ := exists_trialPrescribed_fixedTotal_small_core_norm cap hcap
  refine ⟨R,hR,hRcap,?_⟩
  intro c A T hA hr hs₀ D
  let r := D.contraction.fixedPoint
  let β := mixedAdjustmentProfile r
  have hβ (ξ : ℝ) (hξ : 0 < ξ) : |β ξ| ≤ 1 :=
    (mixedAdjustmentProfile_bounded D.range.1.le r ξ hξ).trans
      (Real.rpow_le_one D.range.1.le D.range.2.le (by norm_num))
  obtain ⟨ε,hε,K,hK,hCore⟩ := hSmall A hA hr hs₀ c 1 zero_le_one
  let E (ξ : ℝ) := c.mass * Real.sqrt ξ
  let F (ξ : ℝ) := K * (E ξ)^2 * (1+|Real.log (E ξ)|)^6
  let L (ξ : ℝ) := if E ξ ≤ ε then F ξ else 2
  have hE : Tendsto E (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [E, Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp ht).const_mul c.mass
    · exact eventually_mem_nhdsWithin.mono fun ξ hξ =>
        mul_pos (planck_pos c) (Real.sqrt_pos.mpr (show 0 < ξ from hξ))
  have hL : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have hF : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      simpa only [F, Function.comp_def, mul_zero, mul_assoc] using
        (tendsto_smallMassCountPrice.comp hE).const_mul K
    refine hF.congr' ?_
    filter_upwards [(hE.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)]
      with ξ hξ
    change E ξ < ε at hξ
    exact (ite_eq_left hξ.le).symm
  refine ⟨L, fun ξ _ => ?_,hL,?_⟩
  · unfold L
    split
    · unfold F
      positivity
    · norm_num
  · intro ξ hξ s hs u hu P
    let G := (fixedTotalRestGroup P P.property (D.group D.contraction.fixedPoint P)).U s
    change ‖G u - u‖ ≤ L ξ * ‖u‖
    by_cases hξε : E ξ ≤ ε
    · let J := fixedTotalOccupationSumUnitary P P.property
      let S := D.spectrum r P
      obtain ⟨hStone,_,hDom,hEntry⟩ := D.entry r P
      have hU : ∀ n > 0, J u n = 0 := by
        intro n hn
        rw [fixedTotalOccupationSumUnitary_apply,hu n hn]
        exact (fixedTotalOccupationUnitary n P P.property).map_zero
      let U : fixedTotalFiniteOccupations P P.property := ⟨J u,0,hU⟩
      let w := S.operator ⟨U.val,hDom U.property⟩
      have hw : Graph S.operator (J u) w := ⟨hDom U.property,rfl⟩
      have hGen := hCore β (measurable_mixedAdjustmentProfile r) hβ P.property
        (show P.val.1 ≤ ε from hξε) S hDom hEntry 0 U hU
      have hnorm : ‖w‖ ≤ F ξ * ‖u‖ := by
        change ‖w‖ ≤ F ξ * ((0 : ℕ) + (1 : ℝ)) * ‖J u‖ at hGen
        simpa only [Nat.cast_zero,zero_add,mul_one,LinearIsometryEquiv.norm_map] using hGen
      have hEq : ‖G u-u‖ = ‖(D.group D.contraction.fixedPoint P).U s (J u) - J u‖ := by
        rw [← J.norm_map (G u-u), map_sub]
        change ‖J (J.symm ((D.group D.contraction.fixedPoint P).U s (J u))) - J u‖ = _
        rw [J.apply_symm_apply]
      rw [hEq, show L ξ = F ξ from ite_eq_left hξε]
      exact ((stoneGroup_orbit_sub_le (D.group D.contraction.fixedPoint P) hStone hw s).trans
        (mul_le_of_le_one_right (norm_nonneg _) hs)).trans hnorm
    · rw [show L ξ = 2 from ite_eq_right hξε]
      exact (norm_sub_le _ _).trans_eq (by rw [G.norm_map, two_mul])

end QG.Scalar.Scattering

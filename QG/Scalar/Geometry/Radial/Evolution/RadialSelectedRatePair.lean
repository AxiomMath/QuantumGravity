import QG.Scalar.Geometry.Radial.Evolution.RadialSymmetricRatePair
import QG.Scalar.Geometry.Radial.Evolution.RadialSpatialWeight
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate

/-! The undifferentiated symmetric energy pairing of the selected generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private sqrtWeight sqrtWeightRate radial_spatial_sqrt_weight radial_linear_spatial
  radial_linear_weighted_equation from QG.Scalar.Geometry.Radial.Evolution.RadialLinearWeighted
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_doubled_pair_abs {ι : Type*} [Fintype ι] (U V : ι → PhysicalL2) :
    |2 * ∑ i, ⟪U i,V i⟫_ℝ| ≤ (∑ i, ‖U i‖ ^ 2) + ∑ i, ‖V i‖ ^ 2 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := abs_real_inner_le_norm (U i) (V i)
  nlinarith only [h, sq_nonneg (‖U i‖ - ‖V i‖)]

/-- The physical Lebesgue L² pairing of the selected rate against the
square-root weighted state is bounded by its energy on compact dates. -/
theorem radial_selected_rate_pair_bound
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ K, ∀ (w : Amp) (F : Phase),
      SmoothEnergy (toEnergy units w) → RadialAffinePhaseRate A t (toEnergy units w) F →
      ∀ S : RadialEnergySlotSix → PhysicalL2 →L[ℝ] PhysicalL2,
      (∀ i z, ⇑(S i z) =ᵐ[volume] fun x => sqrtWeight A t i x * z x) →
      let U (i : RadialEnergySlotSix) := S i (radialRawProfileSixCLM i (coordinates 6 (toEnergy units w)))
      |2 * ∑ i, ⟪U i,S i (radialLinearSlot F i)⟫_ℝ| ≤ L * ∑ i, ‖U i‖ ^ 2 := by
  obtain ⟨C,hC,hDirections⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨E,hE,hTime⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A hK
  obtain ⟨m₀, hm₀, M₀, _, hMargins⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨m, hm, _, _, hNorm⟩ := radial_symmetrized_norm_comparison_on_compact A hK
  obtain ⟨B,hB,hRaw⟩ := radial_linear_raw_remainder (A := A) hK hC
  obtain ⟨D₀,hD₀,hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁,_,N,hN,hPrincipal⟩ := radial_principal_coefficients_on_compact A hK
  let D := max E (max D₁ (max (Real.sqrt M₀) (D₀ / (2 * Real.sqrt m₀))))
  have hD : 0 ≤ D := hE.trans (le_max_left _ _)
  let I := (Fintype.card RadialEnergySlotSix : ℝ)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  let L := 4 * I * (D * B + D + (Fintype.card Axis : ℝ) * I * D ^ 2) ^ 2 / m
  refine ⟨2 + 3 * (N * I ^ 2) + L + I * (2*E)^2/m, by dsimp only [I,L]; positivity,
    fun t ht w F hw hF S hS => ?_⟩
  intro U
  let z := toEnergy units w
  let u (i : RadialEnergySlotSix) := radialRawProfileSixCLM i (coordinates 6 z)
  let T (i : RadialEnergySlotSix) := radialSpatialWeight (hTime t ht i.1.2 i.2).1
    (.of_forall (hTime t ht i.1.2 i.2).2)
  let V (i : RadialEnergySlotSix) := S i (radialLinearSlot F i) + T i (u i)
  have hU (i) : ⇑(U i) =ᵐ[volume] radialSymmetrizedProfileSix A t w i := by
    filter_upwards [hS i (u i),radial_raw_profile_six_clm_ae hw i] with x h₁ h₂
    rw [show U i x = _ from h₁,show u i x = _ from h₂]
    rfl
  have hV (i) : ⇑(V i) =ᵐ[volume] fun x => sqrtWeight A t i x * radialLinearSlot F i x +
      sqrtWeightRate A t i x * rawRadialProfileSix z i x := by
    filter_upwards [Lp.coeFn_add (S i (radialLinearSlot F i)) (T i (u i)),
      hS i (radialLinearSlot F i),radialSpatialWeight_apply (hTime t ht i.1.2 i.2).1
        (.of_forall (hTime t ht i.1.2 i.2).2) (u i),radial_raw_profile_six_clm_ae hw i]
      with x h₁ h₂ h₃ h₄
    rw [show V i x = _ from h₁,Pi.add_apply,h₂,show T i (u i) x = _ from h₃,show u i x = _ from h₄]
  have hTd (i : RadialEnergySlotSix) : AEStronglyMeasurable (sqrtWeightRate A t i) volume ∧
      ∀ x, ‖sqrtWeightRate A t i x‖ ≤ D :=
    ⟨(hTime t ht i.1.2 i.2).1,fun x => ((hTime t ht i.1.2 i.2).2 x).trans (le_max_left _ _)⟩
  have hH (i : RadialEnergySlotSix) :
      ContDiff ℝ 1 (sqrtWeight A t i) ∧ (∀ x, ‖sqrtWeight A t i x‖ ≤ D) ∧
        ∀ k x, ‖partialD (sqrtWeight A t i) k x‖ ≤ D := by
    obtain ⟨hs, h₁, h₂⟩ := radial_spatial_sqrt_weight hm₀ hD₀
      ((hJets t ht).2 i.1.2 i.2) (fun x => hMargins t ht x i.1.2 i.2)
    exact ⟨hs, fun x => (h₁ x).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))), fun k x => (h₂ k x).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hP (k i j) : Continuous (fun x => radialSymmetricPrincipalSix A t k x i j) ∧
      ∀ x, ‖radialSymmetricPrincipalSix A t k x i j‖ ≤ D :=
    ⟨(hPrincipal t ht k i j).1.continuous, fun x => ((hPrincipal t ht k i j).2.1 x).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩
  obtain ⟨r,hr,hrz⟩ := hDirections t ht z hw
  have hSel : RadialSelectedPhaseRate r F :=
    (radial_selected_phase_rate_iff_affine r _).mpr (by simpa only [hr,hrz] using hF)
  choose R hR hRawRep using hRaw r F hSel
  simp only [hr,hrz,SelectedScalarDirection.weight] at hR hRawRep
  have hLow := (hNorm t ht w hw U hU).1
  obtain ⟨Q,hQ,hQNorm⟩ := radial_linear_weighted_equation (A := A) t w F R V U hD hB hm hw
    hLow hR hRawRep hV (fun x c b => hm₀.le.trans (hMargins t ht x c b).1) hTd hH hP
  have hSpatial := radial_linear_spatial (A := A) t w hw hD hH
  have hVPair := radial_symmetric_rate_pair (radialSymmetricPrincipalSix A t)
    (radialSymmetrizedProfileSix A t w) U V Q hN hU hQ (radialSymmetricPrincipalSix_isSymm A t)
    (fun k i j => (hPrincipal t ht k i j).1) (fun i => (hSpatial i).1)
    (fun i k => (hSpatial i).2 k) (fun k i j => (hPrincipal t ht k i j).2.1)
    (fun k i j => (hPrincipal t ht k i j).2.2)
  have hT (i) : ‖T i (u i)‖ ≤ (2*E) * xNorm 6 z := by
    have hu : ‖u i‖ ≤ 2 * xNorm 6 z :=
      ((radialRawProfileSixCLM i).le_opNorm _).trans
        (mul_le_mul (radial_raw_profile_six_clm_norm i) (coordinates_norm_le_xNorm (hw 6))
          (norm_nonneg _) (by norm_num))
    exact ((radialSpatialWeight_norm _ _ _).trans (mul_le_mul_of_nonneg_left hu hE)).trans_eq (by ring)
  have hTNorm : (∑ i, ‖T i (u i)‖^2) ≤ (I * (2*E)^2/m) * ∑ i, ‖U i‖^2 := by
    have hx := (le_div_iff₀ hm).2 (by simpa only [mul_comm] using hLow)
    calc
      _ ≤ ∑ _i : RadialEnergySlotSix, ((2*E) * xNorm 6 z)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hT i) 2
      _ = (I * (2*E)^2) * xNorm 6 z ^ 2 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
        ring
      _ ≤ (I * (2*E)^2) * ((∑ i, ‖U i‖^2)/m) := mul_le_mul_of_nonneg_left hx (mul_nonneg hI (sq_nonneg _))
      _ = _ := by ring
  have hTpair := (radial_doubled_pair_abs U (fun i => T i (u i))).trans (add_le_add le_rfl hTNorm)
  have hPairEq : (2 * ∑ i, ⟪U i,S i (radialLinearSlot F i)⟫_ℝ) =
      (2 * ∑ i, ⟪U i,V i⟫_ℝ) - 2 * ∑ i, ⟪U i,T i (u i)⟫_ℝ := by
    simp only [V,inner_add_right,Finset.sum_add_distrib,mul_add,add_sub_cancel_right]
  rw [hPairEq]
  refine (abs_sub _ _).trans ((add_le_add hVPair hTpair).trans ?_)
  change (∑ i, ‖Q i‖ ^ 2) ≤ L * ∑ i, ‖U i‖ ^ 2 at hQNorm
  linarith only [hQNorm]

end QG.Scalar.Geometry.Dirichlet

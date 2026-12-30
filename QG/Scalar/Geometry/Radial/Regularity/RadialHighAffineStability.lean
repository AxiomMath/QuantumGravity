import QG.Scalar.Geometry.Radial.Regularity.RadialHighForcedEnergy
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate

/-! Signed comparison with an ordinary phase forcing for the selected radial generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private sqrtWeight sqrtWeightRate radial_spatial_sqrt_weight radial_linear_spatial
  radial_linear_weighted_equation from QG.Scalar.Geometry.Radial.Evolution.RadialLinearWeighted
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private strong_readout_eq from QG.Scalar.Geometry.Radial.Evolution.RadialLinearPhaseTime
open private spatialOrderSixEnergy from QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected affine equation is stable in the signed physical order-six
norm under a uniformly small additive forcing in the phase coordinates. -/
theorem radial_affine_forced_stability (A : Canonical.BH.Continuation g J)
    (d T : ℝ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ (w : ℝ → Amp) (F U₁ : ℝ → Phase) {ε : ℝ},
      0 ≤ ε →
      (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
        HasDerivAt (fun r => coordinates 6 (toEnergy units (w r))) (F s + U₁ s) s ∧
        RadialAffinePhaseRate A (d+s) (toEnergy units (w s)) (F s) ∧ ‖U₁ s‖ ≤ ε) →
      ∀ s ∈ Icc (-T) T, xNorm 6 (toEnergy units (w s)) ^ 2 ≤
        C₀ * xNorm 6 (toEnergy units (w 0)) ^ 2 + C₁ * ε ^ 2 := by
  obtain ⟨C,hC,hDirections⟩ := radial_selected_direction_on_compact A
    (K := Icc (d-T) (d+T)) isCompact_Icc
  obtain ⟨E,hE,hTime₀⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A
    (K := Icc (d-T) (d+T)) isCompact_Icc
  have hTime (t : ℝ) (ht : t ∈ Icc (d-T) (d+T)) (i : RadialEnergySlotSix) :=
    hTime₀ t ht i.1.2 i.2
  let K := Icc (d-T) (d+T)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨m₀, hm₀, M₀, _, hMargins⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨m, hm, M, hM, hNorm⟩ := radial_symmetrized_norm_comparison_on_compact A hK
  obtain ⟨B, hB, hR⟩ := radial_linear_raw_remainder (A := A) hK hC
  obtain ⟨D₀, hD₀, hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁, _, _, _, hPrincipal⟩ := radial_principal_coefficients_on_compact A hK
  let D := max E (max D₁ (max (Real.sqrt M₀) (D₀ / (2 * Real.sqrt m₀))))
  have hD : 0 ≤ D := hE.trans (le_max_left _ _)
  have hH (t : ℝ) (ht : t ∈ K) (i : RadialEnergySlotSix) :
      ContDiff ℝ 1 (sqrtWeight A t i) ∧ (∀ x, ‖sqrtWeight A t i x‖ ≤ D) ∧
        ∀ k x, ‖partialD (sqrtWeight A t i) k x‖ ≤ D := by
    obtain ⟨hs, h₁, h₂⟩ := radial_spatial_sqrt_weight hm₀ hD₀
      ((hJets t ht).2 i.1.2 i.2) (fun x => hMargins t ht x i.1.2 i.2)
    exact ⟨hs, fun x => (h₁ x).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))), fun k x => (h₂ k x).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  let L := 4 * (Fintype.card RadialEnergySlotSix : ℝ) *
    (D * B + D + (Fintype.card Axis : ℝ) * (Fintype.card RadialEnergySlotSix : ℝ) * D ^ 2) ^ 2 / m
  obtain ⟨D₂, _, N, hN, hCoefficients⟩ := radial_principal_coefficients_on_compact A hK
  let Caux := 2 * (Fintype.card RadialEnergySlotSix : ℝ) * (2 * D) ^ 2
  let γ := Real.exp ((2 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + 2*L) * T) / m
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  refine ⟨γ*M,by positivity,γ*Caux,by positivity,fun w F U₁ ε hε hRate s hs => ?_⟩
  have hSm r hr := (hRate r hr).1
  obtain ⟨U,V,hProfile⟩ := radial_linear_profile_time_of_phase A d T w (F+U₁) hSm
    (fun r hr => (hRate r hr).2.1)
  have hSub (r : ℝ) (hr : r ∈ Icc (-T) T) : d+r ∈ K :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hBound (r : ℝ) (hr : r ∈ Icc (-T) T) :=
    hNorm (d+r) (hSub r hr) (w r) (hSm r hr) (U r) (fun i => (hProfile r hr i).2.1)
  have hEquation (r : ℝ) (hr : r ∈ Icc (-T) T) :
      ∃ Q : RadialEnergySlotSix → RadialLinearL2,
        (∀ i, ⇑(V r i) =ᵐ[volume] fun x => Q i x + ∑ k, ∑ j,
          radialSymmetricPrincipalSix A (d+r) k x i j *
            partialD (radialSymmetrizedProfileSix A (d+r) (w r) j) k x) ∧
        (∑ i, ‖Q i‖ ^ 2) ≤ (2*L) * (∑ i, ‖U r i‖ ^ 2) + Caux * ε ^ 2 := by
    obtain ⟨rd,ht,hw⟩ := hDirections (d+r) (hSub r hr) _ (hSm r hr)
    have hSel : RadialSelectedPhaseRate rd (F r) := by
      apply (radial_selected_phase_rate_iff_affine rd (F r)).mpr
      rw [ht,hw]
      exact (hRate r hr).2.2.1
    choose R hPrice hRaw using hR rd (F r) hSel
    simp only [ht,hw,SelectedScalarDirection.weight] at hPrice hRaw
    let Hfun (i : RadialEnergySlotSix) (x : Space3) :=
      sqrtWeight A (d+r) i x * radialLinearSlot (U₁ r) i x
    have hSrc (i : RadialEnergySlotSix) : ‖radialLinearSlot (U₁ r) i‖ ≤ 2*ε := by
      rw [← strong_readout_eq]
      exact ((radialRawProfileSixCLM i).le_opNorm _).trans
        (mul_le_mul (radial_raw_profile_six_clm_norm i) (hRate r hr).2.2.2 (norm_nonneg _) (by norm_num))
    have hF (i : RadialEnergySlotSix) :
        MemLp (Hfun i) 2 volume ∧ lpNorm (Hfun i) 2 volume ≤ D * (2*ε) := by
      have hi := hH _ (hSub r hr) i
      exact radial_memLp_mul_of_sup hi.1.continuous (Lp.memLp _) hD hi.2.1
        (by rw [← toReal_eLpNorm, ← Lp.norm_def]; exact hSrc i)
    let H : RadialEnergySlotSix → RadialLinearL2 := fun i => (hF i).1.toLp (Hfun i)
    have hHnorm (i : RadialEnergySlotSix) : ‖H i‖ ≤ 2*D*ε := by
      rw [show 2*D*ε = D*(2*ε) by ring, show ‖H i‖ = lpNorm (Hfun i) 2 volume by
        rw [← toReal_eLpNorm,Lp.norm_toLp]]
      exact (hF i).2
    have hV₀ (i : RadialEnergySlotSix) : ⇑(V r i - H i) =ᵐ[volume] fun x =>
        sqrtWeight A (d+r) i x * radialLinearSlot (F r) i x +
          sqrtWeightRate A (d+r) i x * rawRadialProfileSix (toEnergy units (w r)) i x := by
      have hAdd : radialLinearSlot ((F+U₁) r) i = radialLinearSlot (F r) i + radialLinearSlot (U₁ r) i := by
        simp only [← strong_readout_eq,Pi.add_apply,map_add]
      filter_upwards [Lp.coeFn_sub (V r i) (H i),(hProfile r hr i).2.2,
        (hF i).1.coeFn_toLp,Lp.coeFn_add (radialLinearSlot (F r) i) (radialLinearSlot (U₁ r) i)]
        with x hSubV hVR hHR hAddV
      have hHR' : H i x = Hfun i x := hHR
      rw [hSubV,Pi.sub_apply,hVR,hHR',hAdd, hAddV,Pi.add_apply]
      dsimp [Hfun]
      ring
    obtain ⟨Q,hQ,hQN⟩ := radial_linear_weighted_equation (d+r) (w r) (F r) R
      (fun i => V r i - H i) (U r) hD hB hm (hSm r hr) (hBound r hr).1 hPrice hRaw hV₀
      (fun x c b => hm₀.le.trans (hMargins _ (hSub r hr) x c b).1)
      (fun i => ⟨(hTime _ (hSub r hr) i).1,fun x => ((hTime _ (hSub r hr) i).2 x).trans
        (le_max_left _ _)⟩) (hH _ (hSub r hr))
      (fun k i j => ⟨(hPrincipal _ (hSub r hr) k i j).1.continuous,
        fun x => ((hPrincipal _ (hSub r hr) k i j).2.1 x).trans
          ((le_max_left _ _).trans (le_max_right _ _))⟩)
    refine ⟨Q+H,fun i => ?_,?_⟩
    · filter_upwards [hQ i,Lp.coeFn_sub (V r i) (H i),Lp.coeFn_add (Q i) (H i)]
        with x hQx hsub hadd
      change (V r i - H i) x = _ at hQx
      change (V r i - H i) x = _ at hsub
      change (Q i + H i) x = _ at hadd
      change V r i x = (Q i + H i) x + _
      simp only [Pi.sub_apply,Pi.add_apply] at hsub hadd
      rw [hsub] at hQx
      rw [hadd]
      linarith only [hQx]
    · have hSlot (i : RadialEnergySlotSix) :
          ‖(Q+H) i‖ ^ 2 ≤ 2 * ‖Q i‖ ^ 2 + 2 * ((2*D)*ε) ^ 2 := by
        rw [Pi.add_apply]
        have hi := (norm_add_le (Q i) (H i)).trans (add_le_add_right (hHnorm i) _)
        exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
          (by nlinarith only [sq_nonneg (‖Q i‖ - (2*D)*ε)])
      calc
        _ ≤ ∑ i, (2 * ‖Q i‖ ^ 2 + 2 * ((2*D)*ε) ^ 2) := Finset.sum_le_sum (fun i _ => hSlot i)
        _ = 2 * (∑ i, ‖Q i‖ ^ 2) + Caux * ε ^ 2 := by
          simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
            nsmul_eq_mul,Caux]
          ring
        _ ≤ _ := by linarith only [hQN]
  choose Q hEq hRem using fun r : Icc (-T) T => hEquation r r.2
  let force (r : ℝ) : RadialEnergySlotSix → RadialLinearL2 :=
    if hr : r ∈ Icc (-T) T then Q ⟨r,hr⟩ else 0
  have h := radial_order_six_forced_bound A d hm hN (L := 2*L)
    (by positivity) (ε := Caux * ε ^ 2) (by positivity) w U V force
    (fun r hr => hCoefficients _ (hSub r hr))
    (fun r hr i => ⟨(hProfile r hr i).1,(hProfile r hr i).2.1⟩)
    (fun r hr => radial_linear_spatial (d+r) (w r) (hSm r hr) hD (hH _ (hSub r hr)))
    (fun r hr i => by simpa only [force,dite_eq_left hr] using hEq ⟨r,hr⟩ i)
    (fun r hr => by simpa only [force,dite_eq_left hr,spatialOrderSixEnergy] using hRem ⟨r,hr⟩) hBound s (abs_le.mpr hs)
  refine h.trans_eq ?_
  dsimp only [γ]
  ring

end QG.Scalar.Geometry.Dirichlet

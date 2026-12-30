import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferNewtonEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSourceTail

/-! The two physical offer densities supply the Green sources at the same end. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem offer_newtonSourceEnds {c : Constants} {H : Space3 → DensityValues}
    {D : Space3 → DensityRates} {φ : Function3}
    (hReg : RegularOfferDensity c H D φ)
    (hL2 : ∀ i : RateIndex, MemLp (fun y => (D y).entry i) 2 volume)
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hEnd : ∀ y : Space3, R ≤ ‖y‖ →
      ‖densityValuePerturbation (H y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖(D y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ)) :
    ∃ T C : ℝ, R ≤ T ∧ 0 ≤ C ∧ ∀ j : AuxiliarySlot,
      Integrable (fun y => valueSource c (H y) (D y) (D y) j) ∧
      ∀ y : Space3, T ≤ ‖y‖ → ∀ i : Axis,
        ‖valueSource c (H y) (D y) (D y) j‖ ≤ C / ‖y‖ ^ 3 ∧
        ‖fluxSource c (H y) (D y) (j,i)‖ ≤ C * (‖y‖ ^ 2)⁻¹ := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_newtonSources_size_le c
  have hVan : Tendsto (fun r : ℝ => B * r ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := B)).mul
      (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num))
    simpa only [mul_zero, neg_div] using h
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hVan.eventually (gt_mem_nhds hδ))
  let T := max R T₀
  have hT (y : Space3) (hy : T ≤ ‖y‖) : ‖densityValuePerturbation (H y)‖ < δ :=
    (hEnd y ((le_max_left _ _).trans hy)).1.trans_lt (hT₀ _ ((le_max_right _ _).trans hy))
  refine ⟨T,K * B ^ 2,le_max_left _ _,by positivity,fun j => ⟨?_,?_⟩⟩
  · let f : Function3 := fun y => valueSource c (H y) (D y) (D y) j
    let w : Function3 := fun y => ∑ i : RateIndex, ‖(D y).entry i‖
    have hf : Continuous f := (hReg.newtonSources_regular j).1
    have hw : MemLp w 2 volume := memLp_finsetSum Finset.univ (fun i _ => (hL2 i).norm)
    have hw₀ (y : Space3) : 0 ≤ w y := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hwi (y : Space3) (i : RateIndex) : ‖(D y).entry i‖ ≤ w y :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hMaj : Integrable (fun y => K * w y ^ 2) :=
      ((memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw).const_mul K
    change Integrable f
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : Space3) T), integrableOn_union]
    refine ⟨hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _), ?_⟩
    apply hMaj.integrableOn.mono' hf.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
    have hyT : T ≤ ‖y‖ :=
      le_of_lt (not_le.mp (fun h => hy (mem_closedBall_zero_iff.mpr h)))
    have h := (hLoad (densityValuePerturbation (H y)) (D y) (hw₀ y) (hT y hyT) (hwi y) j 0).1
    rwa [perturbValues_densityValuePerturbation] at h
  · intro y hy i
    have hYr := (le_max_left R T₀).trans hy
    have hypos := zero_lt_one.trans_le (hR.trans hYr)
    obtain ⟨hV,hD⟩ := hEnd y hYr
    obtain ⟨hloadV,hloadF⟩ :=
      hLoad (densityValuePerturbation (H y)) (D y) (by positivity) (hT y hy) hD j i
    simp only [perturbValues_densityValuePerturbation] at hloadV hloadF
    have hVpower : (‖y‖ ^ (-3 / 2 : ℝ)) ^ 2 = (‖y‖ ^ 3)⁻¹ := by
      rw [← Real.rpow_mul_natCast hypos.le, show (-3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -3 by norm_num,
        Real.rpow_neg hypos.le, Real.rpow_ofNat]
    have hFpower : ‖y‖ ^ (-1 / 2 : ℝ) * ‖y‖ ^ (-3 / 2 : ℝ) = (‖y‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_add hypos, show (-1 / 2 : ℝ) + (-3 / 2) = -2 by norm_num,
        Real.rpow_neg hypos.le, Real.rpow_two]
    constructor
    · exact hloadV.trans_eq (by rw [mul_pow, hVpower, div_eq_mul_inv, mul_assoc])
    · refine hloadF.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hV (by positivity)) hK).trans_eq ?_)
      rw [show (B * ‖y‖ ^ (-1 / 2 : ℝ)) * (B * ‖y‖ ^ (-3 / 2 : ℝ)) =
        B ^ 2 * (‖y‖ ^ (-1 / 2 : ℝ) * ‖y‖ ^ (-3 / 2 : ℝ)) by ring,
        hFpower, mul_assoc]

/-- The literal old-to-new density sources satisfy the spatial integrability
and exterior bounds for the eight Green kernel equations. -/
theorem reopenedOffer_newtonSourceEnds {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))) :
    let a := A θ
    let H₀ := fun x => offerDensityValues (Z θ) (t,x)
    let D₀ := fun x => offerDensityRates c (Z θ) (t,x)
    let H₁ := reopenedOfferValues c v (Z θ) t a
    let D₁ := reopenedOfferRates c v (Z θ) t a
    ∀ {R B : ℝ}, 1 ≤ R → 0 ≤ B →
    (∀ i : RateIndex, MemLp (fun y => (D₀ y).entry i) 2 volume ∧
      MemLp (fun y => (D₁ y).entry i) 2 volume) →
    (∀ y : Space3, R ≤ ‖y‖ →
      ‖densityValuePerturbation (H₀ y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ‖densityValuePerturbation (H₁ y)‖ ≤ B * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖(D₀ y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ) ∧
        ‖(D₁ y).entry i‖ ≤ B * ‖y‖ ^ (-3 / 2 : ℝ)) →
    ∃ T C : ℝ, R ≤ T ∧ 0 ≤ C ∧ ∀ j,
      let V : Function3 := fun y =>
        valueSource c (H₁ y) (D₁ y) (D₁ y) j - valueSource c (H₀ y) (D₀ y) (D₀ y) j
      let F : Vector3 := fun i y =>
        fluxSource c (H₁ y) (D₁ y) (j,i) - fluxSource c (H₀ y) (D₀ y) (j,i)
      Integrable V ∧ ∀ (y : Space3), T ≤ ‖y‖ → ∀ i,
        ‖V y‖ ≤ C / ‖y‖ ^ 3 ∧ ‖F i y‖ ≤ C * (‖y‖ ^ 2)⁻¹ := by
  intro a H₀ D₀ H₁ D₁ R B hR hB hL2 hEnd
  have hNew := reopenedOfferDensity_regular hOld hv (hAux θ) (hWeak θ).1
  obtain ⟨T₀,C₀,hT₀,hC₀,h₀⟩ := offer_newtonSourceEnds hOld (fun i => (hL2 i).1) hR hB
    (fun y hy => ⟨(hEnd y hy).1,fun i => ((hEnd y hy).2.2 i).1⟩)
  obtain ⟨T₁,C₁,_,hC₁,h₁⟩ := offer_newtonSourceEnds hNew (fun i => (hL2 i).2) hR hB
    (fun y hy => ⟨(hEnd y hy).2.1,fun i => ((hEnd y hy).2.2 i).2⟩)
  refine ⟨max T₀ T₁,C₁ + C₀,hT₀.trans (le_max_left _ _),add_nonneg hC₁ hC₀,fun j => ?_⟩
  refine ⟨(h₁ j).1.sub (h₀ j).1,fun y hy i => ?_⟩
  have g₀ := (h₀ j).2 y ((le_max_left _ _).trans hy) i
  have g₁ := (h₁ j).2 y ((le_max_right _ _).trans hy) i
  exact ⟨(norm_sub_le _ _).trans ((add_le_add g₁.1 g₀.1).trans_eq (add_div ..).symm),
    (norm_sub_le _ _).trans ((add_le_add g₁.2 g₀.2).trans_eq (add_mul ..).symm)⟩

end QG.Scalar.Geometry.AuxiliaryPrice

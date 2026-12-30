import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSharpEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCoefficientJets

/-! The first angular derivative of the literal changed harmonic rate. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private finite_analytic_family_jet_bounds from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCoefficientJets
open private abs_sum_mul_le reopenedPhysicalRateCoefficient from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSharpEntrance
open private analyticAt_densityJetCoefficient densityJetCoefficient_sum from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart

private theorem analytic_linear_rate_angular {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] {f : I → E → ℝ} {y : ℝ → E} {r : ℝ → I → ℝ}
    {θ : ℝ} {v : E} {D : I → ℝ} {K L : ℝ}
    (hy : HasDerivAt y v θ) (hv : ‖v‖ ≤ 1)
    (hf : ∀ i, AnalyticAt ℝ (f i) (y θ) ∧ ‖f i (y θ)‖ ≤ K ∧
      ‖fderiv ℝ (f i) (y θ)‖ ≤ K)
    (hr : ∀ i, HasDerivAt (fun φ => r φ i) (D i) θ)
    (hK : 0 ≤ K) (hR : ∀ i, |r θ i| ≤ L) (hD : ∀ i, |D i| ≤ L) :
    ∃ d, HasDerivAt (fun φ => ∑ i, f i (y φ) * r φ i) d θ ∧
      |d| ≤ 2 * (Fintype.card I : ℝ) * K * L := by
  let a (i : I) := fderiv ℝ (f i) (y θ) v
  have ha (i : I) : |a i| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (f i) (y θ)).le_opNorm v).trans
      ((mul_le_mul ((hf i).2.2) hv (norm_nonneg _) hK).trans_eq (mul_one _))
  have hDeriv (i : I) : HasDerivAt (fun φ => f i (y φ) * r φ i)
      (a i * r θ i + f i (y θ) * D i) θ :=
    (((hf i).1.differentiableAt.hasFDerivAt).comp_hasDerivAt θ hy).mul (hr i)
  refine ⟨_, HasDerivAt.fun_sum (fun i _ => hDeriv i), ?_⟩
  rw [Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sum_mul_le a (r θ) hK ha hR)
    (abs_sum_mul_le (fun i => f i (y θ)) D hK (fun i => by simpa only [Real.norm_eq_abs] using (hf i).2.1) hD)).trans_eq ?_)
  ring

/-- The pointwise and angular first-rate bounds on the original physical
offer pass through its literal ADM change and harmonic jet. The required
angular configuration derivative at the old offer has norm at most one.
All constants are chosen before the phase and spatial point. -/
theorem exists_reopenedFourier_angular_rates (c : Constants) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ {Q t τ μ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
        (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (θ : ℝ) (x : Space3),
        0 ≤ μ → μ ≤ 1 → μ ≤ δ →
        (∀ φ, ‖fun j => carrierField (Z φ) j (t,x)‖ < δ) →
        (∀ φ, ∀ᶠ p in 𝓝 (t,x), ((Z φ).1 p).IsSymm) →
        (∀ φ j, DifferentiableAt ℝ (carrierField (Z φ) j) (t,x)) →
        (∃ V : ReducedComponent → ℝ,
          HasDerivAt (fun φ j => carrierField (Z φ) j (t,x)) V θ ∧ ‖V‖ ≤ 1) →
        (∀ k : ReducedRate, |d4 (carrierField (Z θ) k.2) k.1 (t,x)| ≤ C₀ * μ) →
        (∀ k : ReducedRate, ∃ R, HasDerivAt (fun φ => d4 (carrierField (Z φ) k.2) k.1 (t,x)) R θ ∧
          |R| ≤ C₀ * μ) →
        (∀ i, |densityValueOffset (reopenedOfferValues c v (Z θ) t (a θ) x) i -
          densityValueOffset (offerDensityValues (Z θ) (t,x)) i| ≤ μ) →
        (∀ i, |(reopenedOfferRates c v (Z θ) t (a θ) x).entry i -
          (offerDensityRates c (Z θ) (t,x)).entry i| ≤ μ) →
        (∀ i, ∃ d, HasDerivAt (fun φ =>
          densityValueOffset (reopenedOfferValues c v (Z φ) t (a φ) x) i -
          densityValueOffset (offerDensityValues (Z φ) (t,x)) i) d θ ∧ |d| ≤ μ) →
        (∀ i, ∃ d, HasDerivAt (fun φ =>
          (reopenedOfferRates c v (Z φ) t (a φ) x).entry i -
          (offerDensityRates c (Z φ) (t,x)).entry i) d θ ∧ |d| ≤ μ) →
        ∀ k : ReducedRate, ∃ d,
          HasDerivAt (fun φ => d4 (carrierField (E.extension φ) k.2) k.1 (τ,x)) d θ ∧
          |d| ≤ C * μ := by
  obtain ⟨r₀,hr₀,hOld⟩ := exists_offerDensity_of_reducedFirstJet
  obtain ⟨r₁,K₁,hr₁,hK₁,hA⟩ := finite_analytic_family_jet_bounds
    (fun i : RateIndex × ReducedRate => developedRateCoefficient c i.1 i.2)
    (fun i => analyticAt_developedRateCoefficient c i.1 i.2)
  obtain ⟨r₂,K₂,hr₂,hK₂,hB⟩ := finite_analytic_family_jet_bounds
    (fun i : ReducedRate × RateIndex => reopenedPhysicalRateCoefficient c i.1 i.2)
    (fun i => analyticAt_densityJetCoefficient c i.1 i.2)
  let F (i : ValueIndex) (z : ReducedComponent → ℝ) := densityValueOffset (developedDensityValues z) i
  obtain ⟨r₃,K₃,hr₃,hK₃,hF⟩ := finite_analytic_family_jet_bounds F analyticAt_developedDensityValueOffset
  have hV : ContinuousAt (fun z => fun i => F i z) 0 :=
    continuousAt_pi.mpr fun i => (analyticAt_developedDensityValueOffset i).continuousAt
  have hV₀ : ‖fun i => F i 0‖ < r₂ / 2 := by
    rw [show (fun i => F i 0) = 0 from funext developedDensityValueOffset_zero, norm_zero]
    positivity
  obtain ⟨r₄,hr₄,hVSmall⟩ := Metric.mem_nhds_iff.mp (hV.norm.eventually (gt_mem_nhds hV₀))
  let r := min r₀ (min r₁ (min r₃ (min r₄ (r₂/4))))
  let L := 2 * (Fintype.card ReducedRate : ℝ) * K₁ * C₀
  let C := 2 * (Fintype.card RateIndex : ℝ) * (K₂ * (K₃ + 1)) * (L + 1)
  refine ⟨r,C,lt_min hr₀ (lt_min hr₁ (lt_min hr₃ (lt_min hr₄ (by positivity)))),by positivity,?_⟩
  intro Q t τ μ v Z a B W E θ x hμ hμ₁ hμr hSmall hSym hDiff hY hG hG' hHV hDV hHA hDA k
  let y (φ : ℝ) := fun j => carrierField (Z φ) j (t,x)
  let g (φ : ℝ) (k : ReducedRate) := d4 (carrierField (Z φ) k.2) k.1 (t,x)
  let H (φ : ℝ) := reopenedOfferValues c v (Z φ) t (a φ) x
  let D (φ : ℝ) := reopenedOfferRates c v (Z φ) t (a φ) x
  let V (φ : ℝ) := densityValueOffset (H φ)
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hr₁' : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃' : r ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₄' : r ≤ r₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₂' : r ≤ r₂ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hOldRead (φ : ℝ) := hOld c (Z φ) (t,x) ((hSmall φ).trans_le hr₀') (hSym φ) (hDiff φ)
  obtain ⟨Y,hY,hY₁⟩ := hY
  choose G hGder hGcap using hG'
  choose HA hHder hHcap using hHA
  choose DA hDder hDcap using hDA
  have hVRead (φ : ℝ) (i : ValueIndex) :
      F i (y φ) = densityValueOffset (offerDensityValues (Z φ) (t,x)) i :=
    congrArg (fun H => densityValueOffset H i) (hOldRead φ).1.symm
  have hDRead (φ : ℝ) (i : RateIndex) :
      (offerDensityRates c (Z φ) (t,x)).entry i =
        ∑ j, developedRateCoefficient c i j (y φ) * g φ j := by
    rw [(hOldRead φ).2, developedDensityRates_entry_expand]
  have hVR : ‖V θ‖ < r₂ := by
    have hF₀ : ‖fun i => F i (y θ)‖ < r₂ / 2 :=
      hVSmall (by simpa only [Metric.mem_ball, dist_zero_right] using (hSmall θ).trans_le hr₄')
    have hInc : ‖V θ - fun i => F i (y θ)‖ ≤ μ := by
      refine (pi_norm_le_iff_of_nonneg hμ).mpr fun i => ?_
      simpa only [Pi.sub_apply,hVRead,Real.norm_eq_abs] using hHV i
    have hAdd := (norm_add_le (V θ - (fun i => F i (y θ))) (fun i => F i (y θ)))
    rw [sub_add_cancel] at hAdd
    exact hAdd.trans_lt (by linarith)
  let V' (i : ValueIndex) := HA i + fderiv ℝ (F i) (y θ) Y
  have hV' : HasDerivAt V V' θ := by
    apply hasDerivAt_pi.mpr
    intro i
    have hFi := (((hF (y θ) ((hSmall θ).trans_le hr₃') i).1.differentiableAt.hasFDerivAt).comp_hasDerivAt θ hY)
    change HasDerivAt (fun φ => F i (y φ)) (fderiv ℝ (F i) (y θ) Y) θ at hFi
    rw [show (fun φ => F i (y φ)) = _ from funext fun φ => hVRead φ i] at hFi
    simpa only [V',V,H,Pi.add_def,sub_add_cancel] using (hHder i).add hFi
  have hV'cap : ‖V'‖ ≤ K₃ + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hFi := (hF (y θ) ((hSmall θ).trans_le hr₃') i).2.2.1
    have hFcap := ((fderiv ℝ (F i) (y θ)).le_opNorm Y).trans
      ((mul_le_mul hFi hY₁ (norm_nonneg _) hK₃).trans_eq (mul_one _))
    change ‖HA i + fderiv ℝ (F i) (y θ) Y‖ ≤ _
    refine (norm_add_le _ _).trans ((add_le_add ?_ hFcap).trans_eq (add_comm _ _))
    rw [Real.norm_eq_abs]
    exact (hHcap i).trans hμ₁
  have hOldRate (i : RateIndex) : |(offerDensityRates c (Z θ) (t,x)).entry i| ≤ L * μ := by
    rw [hDRead]
    refine (abs_sum_mul_le (fun j => developedRateCoefficient c i j (y θ)) (g θ)
      hK₁ (fun j => ?_) hG).trans ?_
    · simpa only [Real.norm_eq_abs] using (hA (y θ) ((hSmall θ).trans_le hr₁') (i,j)).2.1
    · rw [← mul_assoc]
      dsimp only [L]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card ReducedRate by positivity)
        (mul_nonneg hK₁ (mul_nonneg hC₀ hμ))]
  have hDval (i : RateIndex) : |(D θ).entry i| ≤ (L + 1) * μ := by
    calc
      _ ≤ |(D θ).entry i - (offerDensityRates c (Z θ) (t,x)).entry i| +
          |(offerDensityRates c (Z θ) (t,x)).entry i| := by
        simpa only [sub_add_cancel] using abs_add_le
          ((D θ).entry i - (offerDensityRates c (Z θ) (t,x)).entry i)
          ((offerDensityRates c (Z θ) (t,x)).entry i)
      _ ≤ μ + L * μ := add_le_add (hDV i) (hOldRate i)
      _ = _ := by ring
  have hD' (i : RateIndex) : ∃ d, HasDerivAt (fun φ => (D φ).entry i) d θ ∧
      |d| ≤ (L + 1) * μ := by
    obtain ⟨R,hRd,hRcap⟩ := analytic_linear_rate_angular
      (f := fun j => developedRateCoefficient c i j) (r := g) hY hY₁
      (fun j => let h := hA (y θ) ((hSmall θ).trans_le hr₁') (i,j)
        ⟨h.1,h.2.1,h.2.2.1⟩) hGder hK₁ hG hGcap
    refine ⟨DA i + R,?_,?_⟩
    · change HasDerivAt (fun φ => ∑ j, developedRateCoefficient c i j (y φ) * g φ j) R θ at hRd
      rw [← show (fun φ => (offerDensityRates c (Z φ) (t,x)).entry i) = _ from
        funext fun φ => hDRead φ i] at hRd
      simpa only [D,Pi.add_def,sub_add_cancel] using (hDder i).add hRd
    · exact (abs_add_le _ _).trans ((add_le_add (hDcap i) (by simpa only [L,mul_assoc] using hRcap)).trans_eq (by ring))
  choose D' hDr hDrCap using hD'
  have hCoeff (i : RateIndex) :
      AnalyticAt ℝ (reopenedPhysicalRateCoefficient c k i) (V θ) ∧
      ‖reopenedPhysicalRateCoefficient c k i (V θ)‖ ≤ K₂ :=
    let hi := hB (V θ) hVR (k,i)
    ⟨hi.1,hi.2.1⟩
  let A (i : RateIndex) := fderiv ℝ (reopenedPhysicalRateCoefficient c k i) (V θ) (V')
  have hAcap (i : RateIndex) : |A i| ≤ K₂ * (K₃ + 1) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (reopenedPhysicalRateCoefficient c k i) (V θ)).le_opNorm V').trans
      (mul_le_mul (hB (V θ) hVR (k,i)).2.2.1 hV'cap (norm_nonneg _) hK₂)
  have hK₂₃ : 0 ≤ K₂ * (K₃ + 1) := by positivity
  have hK₂' : K₂ ≤ K₂ * (K₃ + 1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K₃ + 1 by linarith) hK₂
  have hDeriv (i : RateIndex) :
      HasDerivAt (fun φ => reopenedPhysicalRateCoefficient c k i (V φ) * (D φ).entry i)
        (A i * (D θ).entry i + reopenedPhysicalRateCoefficient c k i (V θ) * D' i) θ :=
    (((hCoeff i).1.differentiableAt.hasFDerivAt).comp_hasDerivAt θ hV').mul (hDr i)
  have hRead (φ : ℝ) :
      d4 (carrierField (E.extension φ) k.2) k.1 (τ,x) =
        ∑ i, reopenedPhysicalRateCoefficient c k i (V φ) * (D φ).entry i := by
    have h := (HasDensityCauchyJet.reduced_readouts (E.jet φ) x).2 k
    change _ = _ at h
    exact h.trans (densityJetCoefficient_sum c k (H φ) (D φ)).symm
  refine ⟨∑ i, (A i * (D θ).entry i + reopenedPhysicalRateCoefficient c k i (V θ) * D' i), ?_,?_⟩
  · rw [funext hRead]
    exact HasDerivAt.fun_sum (fun i _ => hDeriv i)
  · rw [Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans ((add_le_add
      (abs_sum_mul_le A (D θ).entry hK₂₃ hAcap hDval)
      (abs_sum_mul_le (fun i => reopenedPhysicalRateCoefficient c k i (V θ)) D'
        hK₂₃ (fun i => by rw [← Real.norm_eq_abs]; exact (hCoeff i).2.trans hK₂') hDrCap)).trans_eq ?_)
    dsimp only [C]
    ring

end QG.Scalar.Geometry.AuxiliaryPrice

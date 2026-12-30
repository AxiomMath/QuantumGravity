import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSharpADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSharpIncrement

/-! Sharp pointwise physical rates at the exact reopened Fourier entrance. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

open private densityJetCoefficient from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart in
private abbrev reopenedPhysicalRateCoefficient := densityJetCoefficient

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private analyticAt_densityJetCoefficient densityJetCoefficient_sum from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem exists_finite_coefficient_bound {E I : Type*}
    [NormedAddCommGroup E] [Fintype I] (F : I → E → ℝ)
    (hF : ∀ i, ContinuousAt (F i) 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : E, ‖z‖ < δ → ∀ i, |F i z| ≤ K := by
  let K := ∑ j : I, (|F j 0| + 1)
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => by positivity
  have hB (i : I) : |F i 0| + 1 ≤ K :=
    Finset.single_le_sum (f := fun j => |F j 0| + 1) (fun j _ => by positivity) (Finset.mem_univ i)
  have hNear (i : I) : ∀ᶠ z in 𝓝 0, |F i z| ≤ K :=
    ((hF i).abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hz => hz.le.trans (hB i)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hNear)
  exact ⟨δ,K,hδ,hK,fun z hz => hBall (by simpa only [Metric.mem_ball, dist_zero_right] using hz)⟩

private theorem abs_sum_mul_le {I : Type*} [Fintype I] (f r : I → ℝ) {C L : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) (hr : ∀ i, |r i| ≤ L) :
    |∑ i, f i * r i| ≤ (Fintype.card I : ℝ) * C * L := by
  calc
    _ ≤ ∑ i, |f i * r i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, C * L := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hf i) (hr i) (abs_nonneg _) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- At all sufficiently large scales the exact reopened physical first
derivatives have a fixed linear weak-scale bound. The constants and
threshold are uniform in the dates, carrier, phase, spatial point,
restart datum, solved auxiliary graph, and Fourier entrance. The old
physical reduced configuration is measured in the finite sup norm, and
its first rates use pointwise absolute value. -/
theorem exists_eventually_reopenedFourier_sharp_rates (c : Constants) {C₀ ξ κ : ℝ}
    (hC₀ : 0 ≤ C₀) (hξ : ξ < 1/2) (hκ : κ < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
      ∀ {Q t τ : ℝ} {v : CarrierData} (_hv : RestartInput S ξ v)
        {Z : ℝ → Development} {z : AuxiliaryModeGraph Q}
        (_hz : z ∈ RealAuxiliaryModeGraph 20 Q) (_hzρ : ‖z‖ ≤ carrierReopenRadius S κ)
        {B W : ℝ≥0∞}
        (E : CarrierReopenedFourierEntrance c Q t τ v Z
          (reconstructedAux Q (fun j => graphDensity 20 (z j))) B W)
        (θ : ℝ) (x : Space3),
        ‖fun j => carrierField (Z θ) j (t,x)‖ < δ →
        (∀ᶠ p in 𝓝 (t,x), ((Z θ).1 p).IsSymm) →
        (∀ j, DifferentiableAt ℝ (carrierField (Z θ) j) (t,x)) →
        (∀ k : ReducedRate, |d4 (carrierField (Z θ) k.2) k.1 (t,x)| ≤ C₀ * weakScale S) →
        ∀ k : ReducedRate, |d4 (carrierField (E.extension θ) k.2) k.1 (τ,x)| ≤ C * weakScale S := by
  obtain ⟨δ₀,hδ₀,hOldJet⟩ := exists_offerDensity_of_reducedFirstJet
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hOldCoeff⟩ := exists_finite_coefficient_bound
    (fun i : RateIndex × ReducedRate => developedRateCoefficient c i.1 i.2)
    (fun i => (analyticAt_developedRateCoefficient c i.1 i.2).continuousAt)
  obtain ⟨δ₂,K₂,hδ₂,hK₂,hNewCoeff⟩ := exists_finite_coefficient_bound
    (fun i : ReducedRate × RateIndex => reopenedPhysicalRateCoefficient c i.1 i.2)
    (fun i => (analyticAt_densityJetCoefficient c i.1 i.2).continuousAt)
  let V (y : ReducedComponent → ℝ) := densityValueOffset (developedDensityValues y)
  have hV : ContinuousAt V 0 :=
    continuousAt_pi.mpr fun i => (analyticAt_developedDensityValueOffset i).continuousAt
  have hV₀ : ‖V 0‖ < δ₂ / 2 := by
    rw [show V 0 = 0 from funext developedDensityValueOffset_zero, norm_zero]
    positivity
  obtain ⟨δ₃,hδ₃,hVSmall⟩ := Metric.mem_nhds_iff.mp (hV.norm.eventually (gt_mem_nhds hV₀))
  let δ := min δ₀ (min δ₁ δ₃)
  let L := (Fintype.card ReducedRate : ℝ) * K₁ * C₀
  let C := (Fintype.card RateIndex : ℝ) * K₂ * (L + 1)
  refine ⟨δ,C,lt_min hδ₀ (lt_min hδ₁ hδ₃),by positivity,?_⟩
  filter_upwards [eventually_reopenedOffer_pointwise_adm_increments c hξ hκ (show (0 : ℝ) < 1 by norm_num),
    weakScale_tendsto_zero.eventually_lt_const (half_pos hδ₂)] with S hInc hμ
  intro Q t τ v hv Z z hz hzρ B W E θ x hConfig hSym hDiff hRate k
  let a := reconstructedAux Q (fun j => graphDensity 20 (z j)) θ
  let y := fun j => carrierField (Z θ) j (t,x)
  let r := fun k j => d4 (carrierField (Z θ) j) k (t,x)
  let H := reopenedOfferValues c v (Z θ) t a x
  let D := reopenedOfferRates c v (Z θ) t a x
  have hOld := hOldJet c (Z θ) (t,x) (hConfig.trans_le (min_le_left _ _)) hSym hDiff
  obtain ⟨hVInc,hRInc⟩ := hInc hv hz hzρ (Z θ) x
  have hDiffV : ‖densityValueOffset H - V y‖ < δ₂ / 2 := by
    rw [pi_norm_lt_iff (half_pos hδ₂)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    change |densityValueOffset H i - densityValueOffset (developedDensityValues y) i| < _
    rw [← hOld.1]
    exact (hVInc i).trans_lt (by simpa only [one_mul] using hμ)
  have hH : ‖densityValueOffset H‖ < δ₂ := by
    have hy : ‖V y‖ < δ₂ / 2 :=
      hVSmall (by simpa only [Metric.mem_ball, dist_zero_right] using
        hConfig.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    calc
      _ ≤ ‖densityValueOffset H - V y‖ + ‖V y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (densityValueOffset H - V y) (V y)
      _ < δ₂ := by linarith
  have hD (i : RateIndex) : |D.entry i| ≤ (L + 1) * weakScale S := by
    have hOldRate : |(offerDensityRates c (Z θ) (t,x)).entry i| ≤ L * weakScale S := by
      rw [hOld.2, developedDensityRates_entry_expand]
      have hy : ‖y‖ < δ₁ := hConfig.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa only [L, mul_assoc] using abs_sum_mul_le (developedRateCoefficient c i · y)
        (fun j : ReducedRate => r j.1 j.2) hK₁ (fun j => hOldCoeff y hy (i,j)) hRate
    calc
      _ ≤ |D.entry i - (offerDensityRates c (Z θ) (t,x)).entry i| +
          |(offerDensityRates c (Z θ) (t,x)).entry i| := by
        simpa only [sub_add_cancel] using abs_add_le
          (D.entry i - (offerDensityRates c (Z θ) (t,x)).entry i)
          ((offerDensityRates c (Z θ) (t,x)).entry i)
      _ ≤ 1 * weakScale S + L * weakScale S := add_le_add (hRInc i) hOldRate
      _ = _ := by ring
  have hRead := (HasDensityCauchyJet.reduced_readouts (E.jet θ) x).2 k
  change d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) = k.2.elim
    (fun ij => densityCauchyMetricJet c H D k.1 ij.1 ij.2)
    (fun _ => densityCauchyScalarJet H D k.1) at hRead
  rw [hRead, ← densityJetCoefficient_sum]
  simpa only [C, mul_assoc] using
    abs_sum_mul_le (reopenedPhysicalRateCoefficient c k · (densityValueOffset H)) D.entry hK₂
      (fun j => hNewCoeff _ hH (k,j)) hD

end QG.Scalar.Geometry.AuxiliaryPrice

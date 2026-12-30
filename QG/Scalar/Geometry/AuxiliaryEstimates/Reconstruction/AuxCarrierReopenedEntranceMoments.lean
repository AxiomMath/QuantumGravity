import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedDensityMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance

/-! Retain all-order Fourier prices through the actual reopened Cauchy entrance. -/

noncomputable section
open Filter MeasureTheory Matrix Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal ContDiff NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private reopenedOffer_momentum_symm from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedHarmonicEntrance
open private contDiff_succ_of_spatialRates densityOffset_smooth densityRate_smooth reopenedOffer_metric_symm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance

set_option maxRecDepth 6000
set_option maxHeartbeats 5500000

/-- Use the exact auxiliary graph and the same literal changed values,
spatial derivatives and momenta. The higher Fourier moments hold on the
same harmonic completion and the same reduced densities. -/
theorem exists_reopenedOffer_fourierEntrance_with_envelopeMoments (c : Constants) :
    ∃ ε : ℝ≥0∞, ∃ δ : ℝ, ∃ K : ℝ≥0∞, 0 < ε ∧ 0 < δ ∧ K < (∞ : ℝ≥0∞) ∧
    ∀ {S Q ξ ρ t τ : ℝ} {v : CarrierData} (_hv : RestartInput S ξ v)
      {Z : ℝ → Development} {z : AuxiliaryModeGraph Q}
      (_hz : z ∈ RealAuxiliaryModeGraph 20 Q) (_hzρ : ‖z‖ ≤ ρ)
      (H₀ : ValueIndex → ModeDensity) (W₀ : RateIndex → ModeDensity) (φ₀ : ModeDensity)
      (h w σ : ℝ≥0∞),
      (∀ i l, Measurable (H₀ i l)) → (∀ i l, Measurable (W₀ i l)) → (∀ l, Measurable (φ₀ l)) →
      (∀ i, modeSourceNorm 20 1 (H₀ i) ≤ h) →
      (∀ i, modeSourceNorm 20 1 (W₀ i) ≤ w) → (∀ i, modeSourceNorm 20 2 (W₀ i) ≤ w) →
      modeSourceNorm 20 1 φ₀ ≤ σ →
      (∀ θ x i, evalMode Q (H₀ i) θ x = (densityValueOffset (offerDensityValues (Z θ) (t,x)) i : ℂ)) →
      (∀ θ x i, evalMode Q (W₀ i) θ x = ((offerDensityRates c (Z θ) (t,x)).entry i : ℂ)) →
      (∀ θ x, evalMode Q φ₀ θ x = ((Z θ).2 (t,x) : ℂ)) →
      (∀ θ, DensityCauchySpatialRates (fun x => offerDensityValues (Z θ) (t,x))
        (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))) →
      (∀ θ x, (offerDensityValues (Z θ) (t,x)).metric.IsSymm) →
      (∀ θ x, (densitized c (Z θ).1 (t,x)).IsSymm) →
      let b := carrierRestartBudget c S ξ
      let B := periodicValueBall (h + b) ρ
      let D := periodicRateBall (w + b) ρ
      let T := max B (σ + ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ))
      T < (∞ : ℝ≥0∞) → T ≤ ε → w < (∞ : ℝ≥0∞) →
      ‖(auxFourierNormalization : ℂ)‖ₑ * B < ENNReal.ofReal δ →
      ∃ E : CarrierReopenedFourierEntrance c Q t τ v Z
        (reconstructedAux Q (fun j => graphDensity 20 (z j))) (K * T) (K * D),
        (∀ i, HasSmoothEnvelopeOrbit 20 1 (affineCarrierValues 20 (changedCarrierValues c v H₀) z i)) →
        (∀ j, HasSmoothRateEnvelopeOrbit 20 (affineCarrierRates 20 (changedCarrierRates c v W₀) z j)) →
        HasSmoothEnvelopeOrbit 20 1 (φ₀ + ScalarModel.harmonic (v.q sc)) →
        (∀ j m, modeSourceNorm m 1 (E.config j) < ⊤) ∧
        ∀ k m, modeSourceNorm m 1 (E.rate k) < ⊤ ∧ modeSourceNorm m 2 (E.rate k) < ⊤ := by
  obtain ⟨ε,K,hε,hK,hChart⟩ := exists_densityCauchyFourierChart_with_envelopeMoments c 20
  obtain ⟨δ,hδ,hMargin⟩ := exists_densityCauchy_positiveMargins
  refine ⟨ε,δ,K,hε,hδ,hK,?_⟩
  intro S Q ξ ρ t τ v hv Z z hz hzρ H₀ W₀ φ₀ h w σ hH hW hφ₀ hV hW₁ hW₂ hΦ
    hReadV hReadW hReadφ hOld hS hP b B D T hTf hT hw hSmall
  let a := reconstructedAux Q (fun j => graphDensity 20 (z j))
  let H θ := reopenedOfferValues c v (Z θ) t (a θ)
  let P θ := reopenedOfferRates c v (Z θ) t (a θ)
  let φ θ := reopenedOfferScalar v (Z θ) t
  let F := affineCarrierValues 20 (changedCarrierValues c v H₀) z
  let G := affineCarrierRates 20 (changedCarrierRates c v W₀) z
  let Φ := φ₀ + ScalarModel.harmonic (v.q sc)
  have hh : h < (∞ : ℝ≥0∞) := (show h ≤ T from (show h ≤ h + b from le_self_add).trans
    ((show h + b ≤ B from le_self_add).trans (le_max_left _ _))).trans_lt hTf
  have hσ : σ < (∞ : ℝ≥0∞) := ((show σ ≤ σ + ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ) from le_self_add).trans
    (le_max_right B _)).trans_lt hTf
  have hb : b < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hDf : D < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hw,hb⟩, ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hzE : ‖z‖ₑ ≤ ENNReal.ofReal ρ := by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hzρ
  obtain ⟨hFreeV,hFree₁,hFree₂⟩ := RestartInput_freeBudgets (s := 20) (by decide) c hv
  have hHm (i l) : Measurable (changedCarrierValues c v H₀ i l) :=
    (hH i l).add (carrierFreeValues_measurable c v i l)
  have hWm (i l) : Measurable (changedCarrierRates c v W₀ i l) :=
    (hW i l).add (carrierFreeRates_measurable c 0 v i l)
  have hHn (i) : modeSourceNorm 20 1 (changedCarrierValues c v H₀ i) ≤ h + b :=
    (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (hV i) (hFreeV i))
  have hFn (i) : modeSourceNorm 20 1 (F i) ≤ B :=
    (affineCarrierValues_bound z i).trans (add_le_add (hHn i) (mul_le_mul_right hzE _))
  have hGn (i) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : modeSourceNorm 20 p (G i) ≤ D := by
    have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    refine (affineCarrierRates_bound z i hp).trans (add_le_add
      ((modeSourceNorm_add_le 20 hp' _ _).trans ?_) (mul_le_mul_right hzE _))
    rcases hp with rfl | rfl
    · exact add_le_add (hW₁ i) (hFree₁ i)
    · exact add_le_add (hW₂ i) (hFree₂ i)
  have hFm := affineCarrierValues_measurable (s := 20) hHm z
  have hGm := affineCarrierRates_measurable (s := 20) hWm z
  have hRead (θ x) := evalMode_changedCarrier_physical (s := 20) (by decide) c hv H₀ W₀ hH hW
    (fun i => (hV i).trans_lt hh) (fun i => (hW₁ i).trans_lt hw) hz θ x _ _ (hReadV θ x) (hReadW θ x)
  obtain ⟨hφm,hφn,hφr⟩ := restart_scalarMode_readout hv
  have hΦm (l) : Measurable (Φ l) := (hφ₀ l).add (hφm l)
  have hΦn : modeSourceNorm 20 1 Φ ≤ σ + ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ) :=
    (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add hΦ hφn)
  have hΦr (θ x) : evalMode Q Φ θ x = (φ θ x : ℂ) := by
    rw [show Φ = _ from rfl, evalMode_add Q θ x (fun l => (hφ₀ l).aestronglyMeasurable)
      (fun l => (hφm l).aestronglyMeasurable) (hΦ.trans_lt hσ) (hφn.trans_lt ENNReal.ofReal_lt_top),
      hReadφ, hφr, ← Complex.ofReal_add]
    rfl
  let X : ValueIndex ⊕ Unit → ModeDensity := Sum.elim F (fun _ => Φ)
  have hXm : ∀ i l, Measurable (X i l) := by rintro (i | ⟨⟩); exact hFm i; exact hΦm
  have hXn : ∀ i, modeSourceNorm 20 1 (X i) ≤ T := by
    rintro (i | ⟨⟩)
    · exact (hFn i).trans (le_max_left _ _)
    · exact hΦn.trans (le_max_right _ _)
  obtain ⟨V,R,hVm,hRm,hVR,hRR,hVb,hR₁,hR₂,hVr,hRr,hHigh⟩ :=
    hChart Q X G T D H P φ hXm hGm hT hDf hXn (fun i => hGn i (Or.inl rfl))
      (fun i => hGn i (Or.inr rfl)) (fun θ x => (hRead θ x).1) (fun θ x => (hRead θ x).2) hΦr
  have hm (θ x) := hMargin (H θ x) (reopenedOffer_metric_symm hv (hS θ) (a θ) x)
    (affineCarrier_valueOffset_lt hδ hHm hHn hzρ hSmall (hRead θ x).1)
  have hH₁ (θ x) : DensityValuesSmoothAt (fun y => offerDensityValues (Z θ) (t,y)) 1 x :=
    densityOffset_smooth (n := 1) (fun i => contDiff_mode_real_readout (hH i)
      ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt ((hV i).trans_lt hh))
      (fun y => hReadV θ y i)) x
  have hφ₁ (θ) : ContDiff ℝ 1 (fun x => (Z θ).2 (t,x)) :=
    contDiff_mode_real_readout hφ₀
      ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt (hΦ.trans_lt hσ)) (hReadφ θ)
  have hHa (θ j) := reconstructedAux_graph_slot_contDiff_order (s := 20) Q θ z j
  have hRates θ : DensityCauchySpatialRates (H θ) (P θ) (φ θ) :=
    reopenedOffer_spatialRates c v (Z θ) t (a θ) (hOld θ) (hH₁ θ) (hφ₁ θ)
      (fun j => (hHa θ j).of_le (by decide))
  have hPr θ : ∀ i, ContDiff ℝ 20 (fun x => (P θ x).entry i) := fun i =>
    contDiff_mode_real_readout (hGm i) ((hGn i (Or.inl rfl)).trans_lt hDf) (fun x => (hRead θ x).2 i)
  have hHr (θ x) : DensityValuesSmoothAt (H θ) 20 x :=
    densityOffset_smooth (n := 20) (fun i => contDiff_mode_real_readout (hFm i)
      ((hFn i).trans_lt ((le_max_left _ _).trans_lt hTf)) (fun y => (hRead θ y).1 i)) x
  have hφr' θ : ContDiff ℝ 20 (φ θ) := contDiff_mode_real_readout hΦm
    (hΦn.trans_lt ((le_max_right _ _).trans_lt hTf)) (hΦr θ)
  have hH21 (θ x) : DensityValuesSmoothAt (H θ) (20+1 : ℕ) x := by
    have hDiff {g : Function3} (hg : ∀ y, ContDiffAt ℝ 20 g y) : Differentiable ℝ g :=
      fun y => (hg y).differentiableAt (by decide)
    constructor
    · intro i j
      apply (contDiff_succ_of_spatialRates (n := 20) (hDiff fun y => (hHr θ y).metric i j) _).contDiffAt
      intro k
      rw [show partialD (fun y => (H θ y).metric i j) k = fun y => (P θ y).metricGrad k i j from
        funext fun y => ((hRates θ).metric y k i j).symm]
      exact hPr θ (.inl (k,i,j))
    · apply (contDiff_succ_of_spatialRates (n := 20) (hDiff fun y => (hHr θ y).lapse) _).contDiffAt
      intro k
      rw [show partialD (fun y => (H θ y).lapseCorrection) k = fun y => (P θ y).lapseGrad k from
        funext fun y => ((hRates θ).lapse y k).symm]
      exact hPr θ (.inr (.inr (.inr (.inr (.inl k)))))
    · intro j
      apply (contDiff_succ_of_spatialRates (n := 20) (hDiff fun y => (hHr θ y).shift j) _).contDiffAt
      intro k
      rw [show partialD (fun y => (H θ y).shift j) k = fun y => (P θ y).shiftGrad k j from
        funext fun y => ((hRates θ).shift y k j).symm]
      exact hPr θ (.inr (.inr (.inr (.inr (.inr (k,j))))))
  choose E hE hWave hSym hMetric hScalar using fun θ =>
    exists_density_harmonicCauchyExtension (n := 20) (by decide) c τ (hH21 θ)
      (densityRate_smooth (hPr θ)) (hφr' θ) (hRates θ)
      (fun x => ⟨(hm θ x).2.1, (by norm_num : (0 : ℝ) < 1/2).trans (hm θ x).2.2⟩)
      (fun x => reopenedOffer_momentum_symm c hv (Z θ) t (a θ) x (hP θ x))
  refine ⟨⟨V,R,E,hVm,hRm,hVR,hRR,hVb,fun j p hp => ?_,
    fun j => (cylinderL2_le_modeSourceNorm_two 10 (hRm j)).trans (hR₂ j),
    fun θ x => (hm θ x).1, fun θ x => (hm θ x).2.2,
    hE,?_,hWave,hSym,hMetric,hScalar,fun θ x j => ?_,fun θ x k => ?_⟩,?_⟩
  · rcases hp with rfl | rfl
    · exact hR₁ j
    · exact hR₂ j
  · intro θ
    exact (hE θ).offerDensity (fun _ i j => ((hMetric θ i j).of_le (by decide)).contDiffAt)
      (hRates θ) (fun x => ⟨(hm θ x).2.1, (by norm_num : (0 : ℝ) < 1/2).trans (hm θ x).2.2⟩)
  · rw [hVr, (HasDensityCauchyJet.reduced_readouts (hE θ) x).1 j]
  · rw [hRr, (HasDensityCauchyJet.reduced_readouts (hE θ) x).2 k]

  · intro hFOrbit hGOrbit hΦOrbit
    have hXOrbit : ∀ i, HasSmoothEnvelopeOrbit 20 1 (X i) := by
      rintro (i | ⟨⟩)
      · exact hFOrbit i
      · exact hΦOrbit
    exact hHigh hXOrbit hGOrbit

end QG.Scalar.Geometry.AuxiliaryPrice

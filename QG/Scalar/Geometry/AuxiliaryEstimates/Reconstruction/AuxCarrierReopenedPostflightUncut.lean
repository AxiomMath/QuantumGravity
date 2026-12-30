import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedPostflightPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedUncut

/-! Preserve the physical reopened prices on the actual signed uncut trajectory. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

/-- The signed reopened limit inherits the cutoff's configuration,
rate, longitudinal derivative and phase mean prices up to the closed
comparison endpoints. -/
theorem eventually_exists_reopenedUncut_on_priced_entrance_with_physical_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {ρ T B B₀ G₀ W₀ A₀ β η : ℝ}
    (hρ : 0 < ρ) (hρT : ρ < T)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hG₀ : 0 ≤ G₀) (hW₀ : 0 ≤ W₀) (hA₀ : 0 ≤ A₀)
    (hβ : 0 ≤ β) (hβ₁ : β < 1/4000) (hη : β < η) :
    ∃ G CM CZ : ℝ, 0 ≤ G ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let C := B*S^β
    ∀ (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
    (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) →
    (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) →
    P.Fits 2 a →
    (∀ j, modeSourceNorm 8 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (C*μ^2)) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (C*μ^2)) →
    (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (C*μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ᶠ n : ℕ in atTop,
      (∀ k (p : Space3 × ℝ),
        |(cylinderCutReadout n 0 p.2 p.1 (v₀ k)).re| ≤ G₀*μ ∧
        |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (v₀ k))).re| ≤ G₀*Q*μ) ∧
      (∀ k (p : Space3 × ℝ) i,
        |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (v₀ k))).re| ≤ (W₀*S^β)*μ) ∧
      (∀ j t, |t| < T → ∀ x : Space3,
        |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (cylinderCut n (v₀ (0,j)))) t x| ≤ A₀*(S^β*μ^2) ∧
        ∀ i : Axis, |carrierCutRealMeanGradient n
          (fun y => cylinderCutWaveSine Q n y (cylinderCut n (v₀ (0,j)))) (t,x) (axis i)| ≤ A₀*(S^β*μ^2)) ∧
      (∀ t ∈ Ioo (-T) T, ∀ j, ‖cylinderCutRescaledWeight ε 5 n
        (cylinderCutWaveCos Q n t (cylinderCut n (z₀ j)) - cylinderCut n (z₀ j) +
          cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))))‖ₑ ≤ ENNReal.ofReal (C*μ^2)) ∧
      (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)))) →
    ∃ (U : CarrierUncutEvolution c P M Q ρ a v₀) (u : ℕ → ℝ → CylinderReducedState),
      CarrierUncutComparison S C U u ∧
      (∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) ∧
      (∀ᶠ n in atTop, ∀ t ∈ Icc (-ρ) ρ,
        (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u n t (.inr k))).re‖ ≤ G*μ ∧
          ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u n t (.inr k)))).re‖ ≤ G*Q*μ) ∧
        carrierReachedMeanRate n (u n t) ≤ CM*(S^η*μ^2) ∧
        (∀ θ x, ‖reachedConfigurationReadout 2 n Q θ x a (u n t)‖ ≤ CZ*(S^η*μ^2))) ∧
      ∃ d : ℝ → ReducedRate → CylinderL2,
        (∀ t ∈ Icc (-ρ) ρ, ∀ k,
          ⇑(d t k) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q 2 (⇑(U.state t (.inr k)))) ∧
        ∀ t ∈ Icc (-ρ) ρ,
          (∀ θ x, ‖fun j => U.configurationField θ j (t,x)‖ ≤ CZ*(S^η*μ^2)) ∧
          (∀ k θ x, ‖(evalMode 0 (fun l ξ => U.state t (.inr k) (l,ξ)) θ x).re‖ ≤ G*μ ∧
            ‖(evalMode 0 (fun l ξ => d t k (l,ξ)) θ x).re‖ ≤ G*Q*μ) ∧
          (∀ k x, |carrierPhaseMean (2*Real.pi)
            (fun θ => (evalMode 0 (fun l ξ => U.state t (.inr k) (l,ξ)) θ x).re)| ≤ CM*(S^η*μ^2)) := by
  obtain ⟨G,CM,CZ,hG,hCM,hCZ,hFlow⟩ := eventually_exists_reopenedCutoff_reached_orderTen_with_physical_prices P M
    (s := 2) (by decide) (by decide) (hρ.trans hρT) hB hB₀ hG₀ hW₀ hA₀ hB hβ hβ₁ hη
  have hSmall := (tendsto_weakScale_power (b := β) (by linarith)).const_mul B
  simp only [mul_zero] at hSmall
  refine ⟨G,CM,CZ,hG,hCM,hCZ,?_⟩
  filter_upwards [hFlow,eventually_exists_reopenedUncut_of_reachedCaps P M hρ,
    eventually_ge_atTop (1 : ℝ),hSmall.eventually_le_const zero_lt_one] with S hFlow hLim hS hSmall
  intro Q hSQ hQ ε μ C a z₀ v₀ haR haS hvR hvS hPa haPrice haHigh hvHigh hGrad hGradHigh hCutoff
  have hμ := weakScale_nonneg hS
  have hC : 0 ≤ C := mul_nonneg hB (Real.rpow_nonneg (by linarith) _)
  have ha (j : ReducedComponent) : ‖a j‖ ≤ μ := by
    have hb : ‖a j‖ ≤ C*μ^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm,← modeSourceNorm_sourceDensity 2 (a j)]
      exact (modeSourceNorm_order_mono (by decide : 2 ≤ 8) 1 _).trans (haPrice j)
    refine hb.trans ?_
    rw [show C*μ^2 = (B*(S^β*μ))*μ by dsimp [C]; ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall hμ
  let J := Icc (-ρ) ρ
  let A n (u : ℝ → CylinderReducedState) : Prop :=
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ J, CarrierReachedCutoffAt P M S Q n C a u t ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) ∧
        (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u t (.inr k))).re‖ ≤ G*μ ∧
          ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u t (.inr k)))).re‖ ≤ G*Q*μ) ∧
        carrierReachedMeanRate n (u t) ≤ CM*(S^η*μ^2) ∧
        (∀ θ x, ‖reachedConfigurationReadout 2 n Q θ x a (u t)‖ ≤ CZ*(S^η*μ^2))
  have hPath : ∀ᶠ n in atTop, ∃ u, A n u := by
    filter_upwards [hFlow Q hSQ hQ,hCutoff] with n hn hPrice
    obtain ⟨hRaw,hSpatial,hMean,hHom,hDeriv⟩ := hPrice
    obtain ⟨u,hzero,hu⟩ := hn a z₀ v₀ haR haS hvR hvS hPa haPrice haHigh hvHigh
      hRaw hSpatial hMean hHom hGrad hGradHigh hDeriv
    refine ⟨u,hzero,fun t ht => ?_⟩
    have hI : t ∈ Ioo (-T) T := ⟨(neg_lt_neg hρT).trans_le ht.1,ht.2.trans_lt hρT⟩
    obtain ⟨hd,hr,hs,_,_,_,hRows,hSupport,hGrad,hE,hH,hSharp,hMean,hConfig⟩ := hu t hI
    have hcap := Real.rpow_nonneg (show 0 ≤ S by linarith) (1/100 : ℝ)
    exact ⟨⟨hd,hr,hs,hSupport,hRows,
      hE.trans (div_le_self (mul_nonneg hcap hμ) (by norm_num)),
      hH.trans (div_le_self (mul_nonneg hcap (sq_nonneg μ)) (by norm_num))⟩,hGrad,hSharp,hMean,hConfig Q⟩
  classical
  let u n := if hn : ∃ u, A n u then hn.choose else 0
  have hu : ∀ᶠ n in atTop, A n (u n) := hPath.mono fun n hn => by
    simpa only [u, dite_eq_left hn] using hn.choose_spec
  have hReached : ∀ᶠ n in atTop,
      u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ J, CarrierReachedCutoffAt P M S Q n C a (u n) t ∧
          ∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u n t (.inl j)) :=
    hu.mono fun n hn => ⟨hn.1,fun t ht => ⟨(hn.2 t ht).1,(hn.2 t ht).2.1⟩⟩
  obtain ⟨U,hU,hAdm⟩ := hLim Q hC a v₀ u ha haHigh hvHigh haR haS hReached
  have hPrices := hu.mono fun n hn t ht => (hn.2 t ht).2.2
  obtain ⟨H,hH,hOrdinary⟩ := hU.state_high
  have hCut := hReached.mono fun n hn t ht => (hn.2 t ht).1.support
  obtain ⟨d,hd,hRead⟩ := exists_uncutPhysicalReadout_prices_of_uniform
    hU.state_limit 2 Q a hH hOrdinary hCut
    (show 0 ≤ CZ*(S^η*μ^2) by positivity)
    (hPrices.mono fun n hn t ht => ⟨(hn t ht).2.2,(hn t ht).1,(hn t ht).2.1⟩)
  refine ⟨U,u,hU,hAdm,hPrices,d,hd,fun t ht => ?_⟩
  obtain ⟨hConfig,hSharp,hMean⟩ := hRead t ht
  refine ⟨fun θ x => ?_,hSharp,hMean⟩
  have hEq : (fun j => U.configurationField θ j (t,x)) =
      uncutConfigurationReadout 2 Q θ x a (U.state t) := by
    funext j
    rw [CarrierUncutEvolution.configurationField,U.configuration_readout ht,uncutConfigurationReadout,
      Complex.add_re]
  rw [hEq]
  exact hConfig θ x

/-- Any fixed multiple of the quadratic price fits the canonical speed
budget when the metric loss is strictly below the speed exponent. -/
theorem eventually_reopenedConfiguration_lt_canonicalSpeed {η δ C : ℝ} (hηδ : η < δ) :
    ∀ᶠ S : ℝ in atTop, C*(S^η*weakScale S^2) < S^(-1+δ) := by
  have hbase := tendsto_weakScale_power (b := (1+η-δ)/2) (by linarith)
  have hlim := (hbase.pow 2).const_mul C
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const zero_lt_one,eventually_gt_atTop (0 : ℝ)] with S hS hS₀
  rw [mul_pow,← Real.rpow_mul_natCast hS₀.le] at hS
  have hPower : ((1+η-δ)/2)*(2 : ℝ) = η-(-1+δ) := by ring
  simp only [Nat.cast_ofNat,hPower,Real.rpow_sub hS₀] at hS
  have hE : 0 < S^(-1+δ) := Real.rpow_pos_of_pos hS₀ _
  have hRatio : C*(S^η*weakScale S^2) / S^(-1+δ) < 1 := by
    rw [show C*(S^η*weakScale S^2) / S^(-1+δ) =
      C*(S^η / S^(-1+δ) * weakScale S^2) by ring]
    exact hS
  simpa only [one_mul] using (div_lt_iff₀ hE).mp hRatio

end QG.Scalar.Geometry.AuxiliaryPrice

import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowCoupled
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowAcceleration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEntrancePrices

/-! Raw rate and phase mean continuation for the same cutoff first wait
with the original frozen configuration and the reached L² increment. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxRecDepth 6500
set_option maxHeartbeats 15000000

theorem exists_eventually_carrierReached_bootstrap_low_prices_of_frozen_split {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    {T Binit B B₀ b : ℝ} (hT : 0 ≤ T) (hBinit : 0 ≤ Binit) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hb : 0 < b)
    {C₁ : ℝ≥0∞} (hC₁ : C₁ < ⊤) :
    ∃ G CM : ℝ, 0 ≤ G ∧ 0 ≤ CM ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (v₀ : ReducedRate → CylinderL2) (V : ReducedRate → ModeDensity),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s a →
    (∀ j, modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => V k p.1 p.2) →
    (∀ j, CarrierSlowBound Q 1 (V (0,j)) (C₁ * ENNReal.ofReal (μ^2))) →
    (∀ k, modeSourceNorm 1 1 (V k) ≤ ENNReal.ofReal (Binit*μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) →
    (∀ t ∈ Ioo (-r) r,
      HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧ (u t).FourierReal ∧
      (∀ k, cylinderCut n (u t k) = u t k) ∧
      (∀ i : Axis, ∀ j, u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u t (.inl j))) ∧
      carrierReachedConfigurationHigh ε 5 n (u t) ≤ cap*μ^2 ∧
      (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u t (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal ((2*cap)*μ))) →
    ∀ t ∈ Ioo (-r) r,
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u t (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u t (.inr k)))).re‖ ≤ G*Q*μ) ∧
      carrierReachedMeanRate n (u t) ≤ CM*(S^b*μ^2) := by
  obtain ⟨δ,Kjet,hδ,hKjet,hBudget⟩ := exists_uniform_carrierReachedMeanSpatial_budget_of_frozen_split P M s
  obtain ⟨K₀,hK₀,hEntrance⟩ := exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance
  obtain ⟨G,CW,CD,C,hG,hCW,hCD,hC,hBudget⟩ := hBudget T (K₀*Binit) B hT (mul_nonneg hK₀ hBinit) hB
  obtain ⟨δa,hδa,hδa₀,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_frozen_split P s
  obtain ⟨δf,hδf,hδf₀,hFlat⟩ := exists_cylinderFlatForcing_ordinaryEight_of_frozen_split P s
  let d := min δa δf
  have hd := lt_min hδa hδf
  have hd₁ : d < ⊤ := (min_le_left _ _).trans_lt hδa₀
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hd₁.ne
  let N := ‖(auxFourierNormalization : ℂ)‖
  let J := ∑ i : Axis, ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
  let D := (Fintype.card Axis : ℝ) * N * max 1 J * B
  let CM := CW + (N*(C₁.toReal+B) + (1+T)*(C+(1+D))*T)
  let K := max CD ((1+T)*C)
  have hCM : 0 ≤ CM := by dsimp only [CM,D,N]; positivity
  have hK : 0 ≤ K := hCD.trans (le_max_left _ _)
  let scale := Kjet * (B+2)
  have hscale : 0 ≤ scale := by dsimp only [scale]; positivity
  have hGrowth := eventually_exp_carrierGronwall_le_rpow (mul_nonneg hK hT) hb
  have hSmallLimit : Tendsto (fun S => B * weakScale S ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (weakScale_tendsto_zero.pow 2).const_mul B
  have hSmall := hSmallLimit.eventually_lt_const hdR
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs'
    (le_max_right B 1) hdR
  refine ⟨G,CM,hG,hCM,?_⟩
  filter_upwards [eventually_carrierUniformOrderTen_scale hscale hδ,hGrowth,hFit,hSmall,
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one] with S hScale hGrowth hFit hSmall hμ₁
  intro Q hSQ hQmax ε μ cap
  obtain ⟨hS,hε,hε₁,hμ,hL,hPrice,hScale,hSmallJet⟩ := hScale
  let L := (1+scale)*S^(3/200 : ℝ)
  have hCap : 1 ≤ cap := Real.one_le_rpow hS.le (by norm_num)
  have hCap₀ := zero_le_one.trans hCap
  have hInv : 1 ≤ (ε^10)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hε.le hε₁)
  have hP : Kjet * (B + (ε^10)⁻¹ * max cap (2*cap)) ≤ L := by
    rw [max_eq_right (show cap ≤ 2*cap by linarith)]
    have hp : 1 ≤ (ε^10)⁻¹*cap := by simpa only [one_mul] using mul_le_mul hInv hCap (by norm_num) (by positivity)
    calc
      _ ≤ Kjet * (B*((ε^10)⁻¹*cap) + (ε^10)⁻¹*(2*cap)) := mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_right hB hp) le_rfl) hKjet
      _ = scale * (ε^10)⁻¹ * cap := by dsimp only [scale]; ring
      _ ≤ L := hPrice
  have hQ := hS.le.trans hSQ
  let Hcap := cap*μ^2
  let Ecap := ENNReal.ofReal ((2*cap)*μ)
  obtain ⟨A,hA,hAcc⟩ := hAcc hε hε₁ Q (show 0 ≤ Hcap by positivity) (E := Ecap) ENNReal.ofReal_lt_top
  obtain ⟨F,hF,hFlat⟩ := hFlat hε hε₁ Q (show 0 ≤ Hcap by positivity) (E := Ecap) ENNReal.ofReal_lt_top
  have hBudget := hBudget hs hε hε₁ Q hQ hCap₀ (by positivity : 0 ≤ 2*cap) hμ hL hB₀
    (by norm_num : (0 : ℝ) < 1) hScale hSmallJet hP hA hF
  filter_upwards [hBudget] with n hn
  intro r hr a u v₀ V ha hPa hBf hV hSlow hVinit hMatch hEntry h₀ hFlow t ht
  let g₀ (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hEntrWeak j : ‖a j‖ ≤ max B 1 * μ := by
    have hh : ‖a j‖ ≤ B*μ^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm,← modeSourceNorm_sourceDensity s (a j)]
      exact (modeSourceNorm_order_mono (by omega : s ≤ 8) 1 _).trans (hBf j)
    exact hh.trans (calc
      _ ≤ B * μ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hμ₁.le)]) hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
  have hEntrδ j : modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ d := by
    refine (hBf j).trans ?_
    rw [← ENNReal.ofReal_toReal hd₁.ne]
    exact ENNReal.ofReal_le_ofReal hSmall.le
  obtain ⟨hRates,hCombined⟩ := hn hr a u g₀ (fun j => v₀ (0,j)) (fun j => V (0,j)) hC₁ ha
    (fun j => (modeSourceNorm_order_mono (by decide : 3 ≤ 8) 1 _).trans (hBf j))
    (fun j => hV (0,j)) hSlow hMatch hEntry
    (fun j => ⟨congrFun h₀ (.inl j),congrFun h₀ (.inr (0,j))⟩) (by
      intro k p
      have he : u 0 (.inr k) = cylinderCut n (v₀ k) := congrFun h₀ (.inr k)
      have hh := hEntrance Q hQ n (v₀ k) (V k) (mul_nonneg hBinit hμ.le) (hV k) (hVinit k) p
      have hcut : (cylinderCutReadout n 0 p.2 p.1) (cylinderCut n (v₀ k)) =
          (cylinderCutReadout n 0 p.2 p.1) (v₀ k) := by
        rw [cylinderCutReadout_apply,cylinderCut_idem,← cylinderCutReadout_apply]
      simp only [he,hcut,cylinderCutDerivative_cut_input]
      have hPriceLong : K₀ * Q * (Binit * μ) = (K₀ * Binit) * Q * μ := by ring
      exact ⟨by simpa only [mul_assoc] using hh.1, hh.2.2.trans_eq hPriceLong,
        fun i => by simpa only [mul_assoc] using hh.2.1 i⟩) (by
      intro τ hτ
      obtain ⟨hDeriv,hReal,hProj,hComp,hHigh,hRate⟩ := hFlow τ hτ
      obtain ⟨hZ,hFitP,hFitM,hMass⟩ := hFit n a (u τ) hEntrWeak hHigh
      have hZδ j : modeSourceNorm 0 1 (sourceDensity s (configurationSources s n a (u τ) j)) ≤ d := by
        calc
          _ ≤ ‖configurationSources s n a (u τ) j‖ₑ :=
            (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_eq (modeSourceNorm_sourceDensity s _)
          _ ≤ ‖configurationSources s n a (u τ)‖ₑ := by
            rw [← ofReal_norm,← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (configurationSources s n a (u τ)) j)
          _ ≤ d := by rw [← ofReal_norm,← ENNReal.ofReal_toReal hd₁.ne]
                      exact ENNReal.ofReal_le_ofReal hZ.le
      have hLow : carrierReachedConfigurationHigh ε 4 n (u τ) ≤ Hcap := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro j
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        rw [ofReal_norm,enorm_cylinderCutRescaledWeight_eq_projected]
        exact (carrierRescaledNorm_order_mono_density ε (by decide : 4 ≤ 5)
          (cutDensity_measurable n (u τ (.inl j)))).trans
          ((carrierReachedConfigurationHigh_bounds ε 5 n (u τ) j).trans (ENNReal.ofReal_le_ofReal hHigh))
      exact ⟨hDeriv,hReal,hFitP,hFitM,hMass.le,hProj,hComp,
        fun j => (carrierReachedConfigurationHigh_bounds ε 5 n (u τ) j).trans (ENNReal.ofReal_le_ofReal hHigh),
        hRate,fun j => ⟨hAcc n a (u τ) j hPa hFitP (fun k => (hEntrδ k).trans (min_le_left _ _))
          (fun k => (hZδ k).trans (min_le_left _ _)) hLow hRate,
          hFlat n a (u τ) j hPa hFitP (fun k => (hEntrδ k).trans (min_le_right _ _))
            (fun k => (hZδ k).trans (min_le_right _ _)) hLow hRate⟩⟩) t ht
  refine ⟨fun k θ x => by simpa only [Real.norm_eq_abs] using hRates k (x,θ),?_⟩
  have hW₀ := div_nonneg (carrierReachedSpatialRate_nonneg n (u t)) hμ.le
  have hExp : Real.exp (K*(1+Q*μ^2)*|t|) ≤ S^b := by
    refine (Real.exp_le_exp.mpr ?_).trans (hGrowth Q hQmax)
    calc
      _ ≤ K*(1+Q*μ^2)*T :=
        mul_le_mul_of_nonneg_left ((abs_lt.mpr ht).le.trans hr) (by positivity)
      _ = _ := by ring
  exact ((div_le_iff₀ (sq_pos_of_pos hμ)).mp
    ((le_add_of_nonneg_left hW₀).trans (hCombined.trans (mul_le_mul_of_nonneg_left hExp hCM)))).trans_eq
    (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice

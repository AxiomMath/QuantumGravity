import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCoupledBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowAcceleration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEntrancePrices

/-! Raw rate and phase mean continuation for the same cutoff restarted wait
with the original frozen configuration and the reached L² increment. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxRecDepth 6500
set_option maxHeartbeats 15000000

theorem exists_eventually_carrierReached_bootstrap_low_prices_of_reopened_split {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    {T G₀ B B₀ W₀ A₀ b β : ℝ} (hT : 0 ≤ T) (hG₀ : 0 ≤ G₀) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hW₀ : 0 ≤ W₀) (hA₀ : 0 ≤ A₀) (hb : 0 < b) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1/100) :
    ∃ G CM : ℝ, 0 ≤ G ∧ 0 ≤ CM ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (v₀ : ReducedRate → CylinderL2),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s a →
    (∀ j, modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal ((B*S^β)*μ^2)) →
    (∀ k (p : Space3 × ℝ),
      |(cylinderCutReadout n 0 p.2 p.1 (v₀ k)).re| ≤ G₀*μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (v₀ k))).re| ≤ G₀*Q*μ) →
    (∀ k (p : Space3 × ℝ) i,
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (v₀ k))).re| ≤ (W₀*S^β)*μ) →
    (∀ j t, |t| < r → ∀ x : Space3,
      |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (cylinderCut n (v₀ (0,j)))) t x| ≤ A₀*(S^β*μ^2) ∧
      ∀ i : Axis, |carrierCutRealMeanGradient n
        (fun y => cylinderCutWaveSine Q n y (cylinderCut n (v₀ (0,j)))) (t,x) (axis i)| ≤ A₀*(S^β*μ^2)) →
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
      carrierReachedMeanRate n (u t) ≤ CM*(S^(β+b)*μ^2) := by
  obtain ⟨δ,Kjet,hδ,hKjet,hBudget⟩ := exists_uniform_carrierReachedMeanSpatial_budget_of_reopened_split P M s
  obtain ⟨G,CW,CD,C,hG,hCW,hCD,hC,hBudget⟩ := hBudget T G₀ hT hG₀
  obtain ⟨δa,hδa,hδa₀,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_frozen_split P s
  obtain ⟨δf,hδf,hδf₀,hFlat⟩ := exists_cylinderFlatForcing_ordinaryEight_of_frozen_split P s
  let d := min δa δf
  have hd := lt_min hδa hδf
  have hd₁ : d < ⊤ := (min_le_left _ _).trans_lt hδa₀
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hd₁.ne
  let N := ‖(auxFourierNormalization : ℂ)‖
  let J := ∑ i : Axis, ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
  let D := (Fintype.card Axis : ℝ) * N * max 1 J * B
  let CM := CW*(1+W₀) + A₀ + N*B + (1+T)*(C+(1+D))*T
  let K := max CD ((1+T)*C)
  have hCM : 0 ≤ CM := by dsimp only [CM,D,N]; positivity
  have hK : 0 ≤ K := hCD.trans (le_max_left _ _)
  let scale := Kjet * (B+2)
  have hscale : 0 ≤ scale := by dsimp only [scale]; positivity
  have hGrowth := eventually_exp_carrierGronwall_le_rpow (mul_nonneg hK hT) hb
  have hWeakLimit : Tendsto (fun S => B * (S^β * weakScale S)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_weakScale_power (b := β) (by linarith)).const_mul B
  have hSmallLimit : Tendsto (fun S => B * (S^β * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [pow_two, mul_assoc, mul_zero] using hWeakLimit.mul weakScale_tendsto_zero
  have hSmall := hSmallLimit.eventually_lt_const hdR
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M hs'
    (le_rfl : (1 : ℝ) ≤ 1) hdR
  refine ⟨G,CM,hG,hCM,?_⟩
  filter_upwards [eventually_carrierUniformOrderTen_scale hscale hδ,hGrowth,hFit,hSmall,
    hWeakLimit.eventually_le_const zero_lt_one] with S hScale hGrowth hFit hSmall hWeak
  intro Q hSQ hQmax ε μ cap
  obtain ⟨hS,hε,hε₁,hμ,hL,hPrice,hScale,hSmallJet⟩ := hScale
  let L := (1+scale)*S^(3/200 : ℝ)
  have hCap : 1 ≤ cap := Real.one_le_rpow hS.le (by norm_num)
  have hCap₀ := zero_le_one.trans hCap
  have hInv : 1 ≤ (ε^10)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hε.le hε₁)
  let βS := S^β
  have hβS : 1 ≤ βS := Real.one_le_rpow hS.le hβ
  have hβcap : βS ≤ cap := Real.rpow_le_rpow_of_exponent_le hS.le hβ₁
  have hBS : 0 ≤ B*βS := by positivity
  have hP : Kjet * (B*βS + (ε^10)⁻¹ * max cap (2*cap)) ≤ L := by
    rw [max_eq_right (show cap ≤ 2*cap by linarith)]
    calc
      _ ≤ Kjet * (B*((ε^10)⁻¹*cap) + (ε^10)⁻¹*(2*cap)) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hβcap.trans (le_mul_of_one_le_left hCap₀ hInv)) hB) le_rfl) hKjet
      _ = scale * (ε^10)⁻¹ * cap := by dsimp only [scale]; ring
      _ ≤ L := hPrice
  have hQ := hS.le.trans hSQ
  let Hcap := cap*μ^2
  let Ecap := ENNReal.ofReal ((2*cap)*μ)
  obtain ⟨A,hA,hAcc⟩ := hAcc hε hε₁ Q (show 0 ≤ Hcap by positivity) (E := Ecap) ENNReal.ofReal_lt_top
  obtain ⟨F,hF,hFlat⟩ := hFlat hε hε₁ Q (show 0 ≤ Hcap by positivity) (E := Ecap) ENNReal.ofReal_lt_top
  have hBudget := hBudget hs hε hε₁ Q hQ hCap₀ (by positivity : 0 ≤ 2*cap) hμ hL hBS hB₀
    (by norm_num : (0 : ℝ) < 1) hScale hSmallJet hP hA hF
  filter_upwards [hBudget] with n hn
  intro r hr a u v₀ ha hPa hBf hRaw₀ hSpatial₀ hHom hMatch hEntry h₀ hFlow t ht
  let g₀ (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hEntrWeak j : ‖a j‖ ≤ 1 * μ := by
    have hh : ‖a j‖ ≤ (B*βS)*μ^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm,← modeSourceNorm_sourceDensity s (a j)]
      exact (modeSourceNorm_order_mono (by omega : s ≤ 8) 1 _).trans (hBf j)
    apply hh.trans
    rw [show (B*βS)*μ^2 = (B*(S^β*weakScale S))*μ by dsimp only [βS,μ]; ring]
    exact mul_le_mul_of_nonneg_right hWeak hμ.le
  have hEntrδ j : modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ d := by
    refine (hBf j).trans ?_
    rw [← ENNReal.ofReal_toReal hd₁.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact hSmall.le
  have hCut (k : ReducedRate) (p : Space3 × ℝ) :
      cylinderCutReadout n 0 p.2 p.1 (cylinderCut n (v₀ k)) = cylinderCutReadout n 0 p.2 p.1 (v₀ k) := by
    rw [cylinderCutReadout_apply,cylinderCut_idem,← cylinderCutReadout_apply]
  obtain ⟨hRates,hCombined⟩ := hn hr a u g₀ (fun j => v₀ (0,j))
    (W₀ := W₀*βS) (A₀ := A₀*(βS*μ^2)) (by positivity) (by positivity) ha
    (fun j => (modeSourceNorm_order_mono (by decide : 3 ≤ 8) 1 _).trans (hBf j))
    hMatch hEntry (fun j => ⟨congrFun h₀ (.inl j),congrFun h₀ (.inr (0,j))⟩) (by
      intro k p
      rw [show u 0 (.inr k) = cylinderCut n (v₀ k) from congrFun h₀ (.inr k),
        hCut,cylinderCutDerivative_cut_input]
      exact hRaw₀ k p) (by
      intro k p i
      rw [show u 0 (.inr k) = cylinderCut n (v₀ k) from congrFun h₀ (.inr k),
        cylinderCutDerivative_cut_input]
      exact hSpatial₀ k p i) hHom (by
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
  have hPrice : CW*(1+W₀*βS) + A₀*(βS*μ^2)/μ^2 +
      ((N*(B*βS)) + (1+T)*(C+(1+(Fintype.card Axis : ℝ)*N*max 1 J*(B*βS)))*T) ≤ CM*βS := by
    rw [mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hμ.ne')]
    dsimp only [CM,D]
    have p₁ := mul_le_mul_of_nonneg_left hβS hCW
    have p₂ := mul_le_mul_of_nonneg_left hβS
      (show 0 ≤ (1+T)*(C+1)*T by positivity)
    nlinarith only [p₁,p₂]
  have hPrice' : carrierReachedMeanRate n (u t) / μ^2 ≤ (CM*βS)*S^b :=
    (le_add_of_nonneg_left hW₀).trans (hCombined.trans
      (mul_le_mul hPrice hExp (Real.exp_nonneg _) (by positivity)))
  apply ((div_le_iff₀ (sq_pos_of_pos hμ)).mp hPrice').trans_eq
  rw [mul_assoc CM βS, show βS * S^b = S^(β+b) from (Real.rpow_add (zero_lt_one.trans hS) _ _).symm]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice

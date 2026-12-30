import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowSpatialTrajectory
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowSpatialConfiguration
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowSpatialSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowSpatialDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowTransverseGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialRatePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSpatialEntranceTail

/-! Signed spatial-rate bound on the reached tenth-order orbit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 12000000

/-- At fixed envelope and carrier scales the order-ten prices and the
uniform entrance-tail estimate yield the signed spatial-rate bound on
both halves of the reached slab. The direct rate prices keep the signed
constant uniform in the coarse envelope loss. -/
theorem exists_carrierReachedSpatialRate_signed_budget_of_reopened_split
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ Kjet : ℝ, 0 < δ ∧ 0 ≤ Kjet ∧
    ∀ (G T : ℝ), 0 ≤ G → 0 ≤ T → ∃ CW CD : ℝ, 0 ≤ CW ∧ 0 ≤ CD ∧
    (2 ≤ s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {H E μ L B B₀ : ℝ}, 0 ≤ H → 0 ≤ E → 0 < μ → 1 ≤ L → 0 ≤ B → 0 ≤ B₀ →
    (1 + 6 * Real.pi) * L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ →
    Kjet * (B + (ε ^ (10 : ℕ))⁻¹ * max H E) ≤ L →
    ∀ {A : ℝ≥0∞}, A < (⊤ : ℝ≥0∞) →
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T → ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 3 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
    (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
    (∀ b j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    ContinuousOn u (Ioo (-r) r) →
    (∀ τ ∈ Ioo (-r) r,
      let Z := configurationSources s n a (u τ)
      (u τ).FourierReal ∧ P.Fits s Z ∧ ‖cylinderMassSource M s Z‖ ≤ 1 / 2 ∧
      (∀ j, HasDerivAt (fun y => u y (.inl j)) (u τ (.inr (0,j))) τ) ∧
      (∀ j, HasDerivAt (fun y => u y (.inr (0,j)))
        (cylinderCompressedField P M s n Q a (u τ) (.inr (0,j))) τ) ∧
      (∀ b j, u τ (.inr (b.succ,j)) =
        cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u τ (.inl j))) ∧
      (∀ j, eLpNorm (cylinderWeightedMode 4 (fun l ξ =>
        (accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u τ) j)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ A) ∧
      (∀ j, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u τ (.inl j)) (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (H * μ ^ 2)) ∧
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u τ (.inr k)) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ))) →
    (∀ τ ∈ Ioo (-r) r, ∀ (p : Space3 × ℝ) (k : ReducedRate),
      |(cylinderCutReadout n 0 p.2 p.1 (u τ (.inr k))).re| ≤ G * μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (u τ (.inr k)))).re| ≤ G * Q * μ) →
    ∀ W₀ : ℝ, 0 ≤ W₀ →
    (∀ (p : Space3 × ℝ) (k : ReducedRate) (i : Axis),
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (u 0 (.inr k)))).re| ≤ W₀ * μ) →
    ∀ t ∈ Ioo (-r) r,
      carrierReachedSpatialRate n (u t) ≤ CW * (1 + W₀) * μ +
        CD * Q * μ * ∫ τ in Ι 0 t, carrierReachedMeanRate n (u τ)) := by
  obtain ⟨δz,K,hδz,hK,hSpatial⟩ := exists_reached_spatialRate_signed_budget_of_frozen_prices P M
  obtain ⟨δs,Ks,hδs,hKs,hSource⟩ := exists_reached_spatialLongitudinalSource_le_of_frozen_split c
  obtain ⟨Kz,hKz,hConfig⟩ := exists_configuration_frozen_low_jets_le
  obtain ⟨Kg,hKg,hGradient⟩ := exists_reached_spatialConfigurationGradient_le_of_separate_entrance_price
  obtain ⟨Kv,hKv,hRate⟩ := exists_cylinderCutReadout_lowSpatialRatePrices
  obtain ⟨Kt,hKt,hTrans⟩ := exists_reached_spatialTransverseGradient_le_of_frozen_split
  obtain ⟨Ke,hKe,hEntrance⟩ := exists_spatialEntranceTail_value_and_derivative_le
  let Kjet := max Kv (max Ks (max Kz (max Kg Kt)))
  refine ⟨min δz δs,Kjet,lt_min hδz hδs,hKv.trans (le_max_left _ _),?_⟩
  intro G T hG hT
  obtain ⟨A,hA,hSource⟩ := hSource G hG
  let U := max K G
  let J := K * (G + K * (G + 1))
  let C := A + 1 + J + 2 * U ^ 2
  let F := max (1 + 2 * K) 2
  let CW := max (F * ((1 + K) + C * T)) 1
  let CD := F * (2 * U ^ 2)
  refine ⟨CW,CD,by dsimp only [CW, F, C, J, U]; positivity,
    by dsimp only [CD, F, U]; positivity,?_⟩
  intro hs ε hε hε₁ Q hQ H E μ L B B₀ hH hE hμ hL hB hB₀ hScale hSmall hPrice Gacc hGacc
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let DL := 1 + 6 * Real.pi
  have hDL : 1 ≤ DL := by dsimp only [DL]; linarith [Real.pi_pos]
  have hL₂ : L ≤ L ^ 2 := by nlinarith
  have hOneL₂ : 1 ≤ L ^ 2 := hL.trans hL₂
  have hLS : L ^ 2 * μ ≤ 1 := by
    refine le_trans ?_ hScale
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hDL (show 0 ≤ L ^ 2 * μ by positivity)
  have hLμ : L * μ ≤ 1 := (mul_le_mul_of_nonneg_right hL₂ hμ.le).trans hLS
  have hμ₁ : μ ≤ 1 := (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOneL₂ hμ.le :
    μ ≤ L ^ 2 * μ).trans hLS
  have hDScale : (DL * L) * μ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₂
      (zero_le_one.trans hDL)) hμ.le).trans hScale
  have hKs' : Ks ≤ Kjet := (le_max_left _ _).trans (le_max_right _ _)
  have hKz' : Kz ≤ Kjet := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKg' : Kg ≤ Kjet := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hKt' : Kt ≤ Kjet := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hKjet : 0 ≤ Kjet := hKv.trans (le_max_left _ _)
  have hPriceL {k x : ℝ} (hk' : k ≤ Kjet) (hx : 0 ≤ x)
      (hx' : x ≤ max H E) : k * (B + (ε^10)⁻¹ * x) ≤ L :=
    (mul_le_mul hk' (add_le_add_right (mul_le_mul_of_nonneg_left hx'
      (show 0 ≤ (ε^10)⁻¹ by positivity)) B) (by positivity) hKjet).trans hPrice
  have hPriceAll {k : ℝ} (hk' : k ≤ Kjet) : k * (B + (ε^10)⁻¹ * max H E) ≤ L :=
    hPriceL hk' (hH.trans (le_max_left _ _)) le_rfl
  have hRateL : Kv * (ε^10)⁻¹ * E ≤ L := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hKv).trans
      (hPriceL (le_max_left _ _) hE (le_max_right _ _))
  have hConfigBudget {k : ℝ} (hk' : k ≤ Kjet) :
      k * (B*μ^2 + (ε^10)⁻¹*(H*μ^2)) ≤ L*μ^2 := by
    rw [← mul_assoc _ H,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hPriceL hk' hH (le_max_left _ _)) (sq_nonneg μ)
  have hDefect := eventually_cylinderCompressedField_spatialDefect_of_acceleration P M s Q hGacc hμ
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTailLim : Tendsto (fun n : ℕ => Ke * (1 + (n : ℝ) ^ 2)⁻¹ * B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      ((tendsto_inv_atTop_zero.comp hbase).const_mul Ke).mul_const B₀
  filter_upwards [hDefect, hTailLim.eventually_lt_const (div_pos hμ hQ₀)] with n hnDef hnTail
  intro r hr a u g₀ ha hBcap hg₀ hEntry hu hFlow hUniform W₀ hW₀ hOrdEntry t ht
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := by
    have ht' := abs_lt.mpr ht
    have hT' := (abs_nonneg t).trans_lt ht'
    exact ⟨neg_neg_of_pos hT',hT'⟩
  have hMem {τ : ℝ} (hτ : τ ∈ uIcc 0 t) : τ ∈ Ioo (-r) r :=
    ordConnected_Ioo.uIcc_subset h0 ht hτ
  let Z τ := configurationSources s n a (u τ)
  let z τ (p : Space3 × ℝ) j := realEnvelopeMode (sourceDensity s (Z τ j)) p
  let Tail (b : Axis) (j : ReducedComponent) (p : Space3 × ℝ) :=
    realEnvelopeMode (phaseModeDerivative Q b (sourceDensity s (a j))) p -
      (cylinderCutReadout n 0 p.2 p.1 (g₀ b j)).re
  have hTail b j := hEntrance s n hs Q b (a j) (g₀ b j) (hg₀ b j) hB₀ (hEntry b j)
  have hTV b j p : |Tail b j p| ≤ μ / Q := ((hTail b j).2 p).1.trans hnTail.le
  have hTD b j p i : DifferentiableAt ℝ (Tail b j) p ∧
      |envelopeLineD (Tail b j) p i| ≤ μ / Q :=
    ⟨(hTail b j).1.differentiable one_ne_zero p, (((hTail b j).2 p).2 i).trans hnTail.le⟩
  have hF τ (hτ : τ ∈ Ioo (-r) r) := hFlow τ hτ
  have hZcap τ hτ := (hF τ hτ).2.2.2.2.2.2.2.1
  have hVcap τ hτ := (hF τ hτ).2.2.2.2.2.2.2.2
  have hGgrad τ hτ := (hF τ hτ).2.2.2.2.2.1
  have hAcc τ hτ := (hF τ hτ).2.2.2.2.2.2.1
  have hBcap₂ j := (modeSourceNorm_order_mono (by decide : 2 ≤ 3) 1 _).trans (hBcap j)
  have hRate' τ hτ k p := hRate hε hε₁ Q hQ n (u τ (.inr k))
    (mul_nonneg hE hμ.le) (hVcap τ hτ k) p
  have hRateV τ hτ k (p : Space3 × ℝ) : |(cylinderCutReadout n 0 p.2 p.1 (u τ (.inr k))).re| ≤ G * μ :=
    (hUniform τ hτ p k).1
  have hConfigSmall τ (hτ : τ ∈ Ioo (-r) r) p : ‖z τ p‖ < δz := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (mul_nonneg hL₀ (sq_nonneg μ))).mpr
      (fun j => ?_)) (hSmall.trans_le (min_le_left _ _))
    rw [Real.norm_eq_abs]
    exact (hConfig hε hε₁ Q hQ s n a (u τ) j (mul_nonneg hB (sq_nonneg μ))
      (mul_nonneg hH (sq_nonneg μ)) (hBcap₂ j) (hZcap τ hτ j) p).1.trans (hConfigBudget hKz')
  have hTailQ : μ / Q ≤ μ := (div_le_iff₀ hQ₀).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ hμ.le)
  have hGrad τ (hτ : τ ∈ Ioo (-r) r) (p : Space3 × ℝ) i :
      ‖envelopeLineD (z τ) p i‖ ≤ carrierReachedMeanRate n (u τ) + DL * L * μ / Q := by
    have hgrad := hGradient hε hε₁ s n hs Q hQ a (u τ) g₀ p.1 p.2 i
      hB hH hE hμ.le (div_nonneg hμ.le hQ₀.le) hμ.le
      (hPriceAll hKg') (hGgrad τ hτ)
      hBcap₂ (hZcap τ hτ) (fun j => hVcap τ hτ (((2 : Axis).succ),j))
      (fun φ j => hTV i j (p.1,φ))
      (fun φ j => ⟨(hTD 2 j (p.1,φ) i).1, (hTD 2 j (p.1,φ) i).2.trans hTailQ⟩)
    have hLμ' : μ ≤ L * μ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hμ.le
    have hμ₂ : L * μ ^ 2 ≤ L * μ :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hμ₁ hμ.le]) hL₀
    have hNum : L * μ + L * μ ^ 2 + μ ≤ 3 * (L * μ) := by linarith
    calc
      _ ≤ carrierReachedMeanRate n (u τ) + μ / Q +
          ((L * μ + L * μ ^ 2 + μ) / Q) * (2 * Real.pi) := by
        simpa only [z,Z,Prod.mk.eta] using hgrad
      _ ≤ carrierReachedMeanRate n (u τ) + (L * μ) / Q +
          (3 * (L * μ) / Q) * (2 * Real.pi) :=
        add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hLμ' hQ₀.le))
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNum hQ₀.le) (by positivity))
      _ = _ := by dsimp only [DL]; ring
  refine (hSpatial s n (by omega) Q hQ₀ a u g₀
    ((abs_lt.mpr ht).le.trans hr) hT hμ.le (by positivity : 0 ≤ DL * L) hDScale hG hA
    (by norm_num : (0 : ℝ) ≤ 1) hW₀ (by norm_num : (0 : ℝ) ≤ 1) ha hg₀
    (hu.mono (fun _ hτ => hMem hτ)) ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro τ hτ
    have hτ' := hMem hτ
    have h := hF τ hτ'
    have hD j : HasDerivAt (fun y => u y (.inr (((2 : Axis).succ),j)))
        (cylinderCutDerivative Q n 2 (u τ (.inr (0,j)))) τ := by
      have hh := ((cylinderCutDerivative Q n 2).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ
        (h.2.2.2.1 j)
      have hh' := hh.const_add (cylinderCut n (g₀ 2 j))
      apply hh'.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hτ'.1 hτ'.2] with y hy
      exact hGgrad y hy 2 j
    exact ⟨h.1,h.2.1,h.2.2.1.trans_lt (by norm_num),h.2.2.2.1,h.2.2.2.2.1,
      hD,hGgrad τ hτ'⟩
  · intro p
    exact (pi_norm_le_iff_of_nonneg hμ.le).mpr (fun j => (hTV 2 j p).trans hTailQ)
  · intro τ hτ p
    have hτ' := hMem hτ
    have h := hF τ hτ'
    refine ⟨hConfigSmall τ hτ' p, fun k => hRateV τ hτ' k p, hGrad τ hτ' p, ?_⟩
    intro j
    have hSource' i := hSource hε hε₁ Q hQ s n (by omega) a (u τ) (fun b => g₀ b j) j p i
      hμ.le hL hLS (hSmall.trans_le (min_le_right _ _)) hB hH hE
      (hPriceAll hKs') (fun b => hg₀ b j) (fun b => hGgrad τ hτ' b j)
      hBcap (hZcap τ hτ') (hVcap τ hτ') (fun k => by
        simpa only [cylinderCutReadout_apply, realEnvelopeMode] using hRateV τ hτ' k p)
    have hErr := hnDef a (u τ) j h.2.2.1 (hAcc τ hτ' j)
    refine ⟨?_, hErr.1.differentiable (by decide) p, ?_, ?_⟩
    · simpa only [cylinderCutReadout_apply, realEnvelopeMode] using (hSource' 0).1
    · intro k
      exact (hUniform τ hτ' p (k,j)).2
    · intro i
      refine ⟨?_, by simpa only [one_mul] using hErr.2 p i, ?_⟩
      · simpa only [cylinderCutReadout_apply, realEnvelopeMode] using (hSource' i).2
      · exact ((hRate' τ hτ' (((2 : Axis).succ),j) p).2.1 i).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hRateL.trans (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hDL hL₀)) hμ.le)
  · intro j i p k
    exact hOrdEntry p (k,j) i
  · intro j b i p hb
    refine (hTrans hε hε₁ Q n b i hb (sourceDensity s (a j)) (g₀ b j)
      (u t (.inl j)) (u t (.inr (b.succ,j))) (mul_nonneg hB (sq_nonneg μ))
      (mul_nonneg hH (sq_nonneg μ)) (sourceDensity_measurable s (a j))
      (hg₀ b j) (hGgrad t ht b j) (hBcap₂ j) (hZcap t ht j) p).trans
      ((hConfigBudget hKt').trans ?_)
    calc
      _ = (L * μ) * μ := by ring
      _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hLμ hμ.le
  · dsimp only [CW, CD, F, C, J, U]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ hμ.le
    apply max_le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      have hC : 0 ≤ A + 1 + K * (G + K * (G + 1)) + 2 * max K G ^ 2 := by positivity
      have hKT : 0 ≤ (A + 1 + K * (G + K * (G + 1)) + 2 * max K G ^ 2) * T :=
        mul_nonneg hC hT
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hKT hW₀]
    · exact (le_max_right _ _).trans (le_mul_of_one_le_right
        (zero_le_one.trans (le_max_right _ _)) (by linarith only [hW₀]))

end QG.Scalar.Geometry.AuxiliaryPrice

import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowRaw
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSpatialBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowMeanSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCompressedMeanRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinalBudget

/-! The signed lower-order continuation with the physical restart entrance prices. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500
set_option maxHeartbeats 14000000

theorem exists_uniform_carrierReachedMeanSpatial_budget_of_reopened_split {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ Kjet : ℝ, 0 < δ ∧ 0 ≤ Kjet ∧
    ∀ (T G₀ : ℝ), 0 ≤ T → 0 ≤ G₀ →
    ∃ G CW CD C : ℝ, 0 ≤ G ∧ 0 ≤ CW ∧ 0 ≤ CD ∧ 0 ≤ C ∧
    (2 ≤ s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {H E μ L B B₀ η : ℝ}, 0 ≤ H → 0 ≤ E → 0 < μ → 1 ≤ L → 0 ≤ B → 0 ≤ B₀ → 0 < η →
    (1 + 6 * Real.pi) * L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ →
    Kjet * (B + (ε ^ (10 : ℕ))⁻¹ * max H E) ≤ L →
    ∀ {A F : ℝ≥0∞}, A < ⊤ → F < ⊤ →
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2) (v₀ : ReducedComponent → CylinderL2),
    ∀ {W₀ A₀ : ℝ}, 0 ≤ W₀ → 0 ≤ A₀ →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 3 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
    (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
    (∀ b j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    (∀ j, u 0 (.inl j) = 0 ∧ u 0 (.inr (0,j)) = cylinderCut n (v₀ j)) →
    (∀ k (p : Space3 × ℝ),
      |(cylinderCutReadout n 0 p.2 p.1 (u 0 (.inr k))).re| ≤ G₀*μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (u 0 (.inr k)))).re| ≤ G₀*Q*μ) →
    (∀ k (p : Space3 × ℝ) i,
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (u 0 (.inr k)))).re| ≤ W₀*μ) →
    (∀ j t, |t| < r → ∀ x : Space3,
      |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (cylinderCut n (v₀ j))) t x| ≤ A₀ ∧
      ∀ i : Axis, |carrierCutRealMeanGradient n
        (fun y => cylinderCutWaveSine Q n y (cylinderCut n (v₀ j))) (t,x) (axis i)| ≤ A₀) →
    (∀ τ ∈ Ioo (-r) r,
      let Z := configurationSources s n a (u τ)
      HasDerivAt u (cylinderCompressedField P M s n Q a (u τ)) τ ∧
      (u τ).FourierReal ∧ P.Fits s Z ∧ M.Fits s Z ∧ ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
      (∀ k, cylinderCut n (u τ k) = u τ k) ∧
      (∀ b j, u τ (.inr (b.succ,j)) =
        cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u τ (.inl j))) ∧
      (∀ j, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u τ (.inl j)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (H*μ^2)) ∧
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u τ (.inr k)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (E*μ)) ∧
      ∀ j, let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u τ) j)
        let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u τ (.inr (i.succ,j)))
        eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ A ∧
        eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤ F) →
    ∀ t ∈ Ioo (-r) r,
      let N := ‖(auxFourierNormalization : ℂ)‖
      let J := ∑ i : Axis, ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
      let D := (Fintype.card Axis : ℝ) * N * max 1 J * B
      let CB := N * B + (1 + T) * (C + (η+D)) * T
      let K := max CD ((1+T)*C)
      (∀ k (p : Space3 × ℝ),
        |(cylinderCutReadout n 0 p.2 p.1 (u t (.inr k))).re| ≤ G*μ ∧
        |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (u t (.inr k)))).re| ≤ G*Q*μ) ∧
      carrierReachedSpatialRate n (u t) / μ + carrierReachedMeanRate n (u t) / μ^2 ≤
        (CW * (1 + W₀) + A₀ / μ^2 + CB) * Real.exp (K * (1 + Q*μ^2) * |t|)) := by
  obtain ⟨δr,Kr,hδr,hKr,hRaw⟩ := exists_uniform_reached_cutoff_rate_prices_of_frozen_split P M s
  obtain ⟨δs,Ks,hδs,hKs,hSpace⟩ := exists_carrierReachedSpatialRate_signed_budget_of_reopened_split P M s
  obtain ⟨δm,Km,Ke,hδm,hKm,hKe,hPhysical⟩ :=
    exists_carrierMeanReadout_reachedFlatForcing_majorant_from_frozen_split c
  let Kjet := max Kr (max Ks Km)
  refine ⟨min δr (min δs δm),Kjet,lt_min hδr (lt_min hδs hδm),hKr.trans (le_max_left _ _),?_⟩
  intro T G₀ hT hG₀
  obtain ⟨Gr,hGr,hRaw⟩ := hRaw T G₀ hT hG₀
  let G := max Gr G₀
  have hG : 0 ≤ G := hGr.trans (le_max_left _ _)
  obtain ⟨CW,CD,hCW,hCD,hSpace⟩ := hSpace G T hG hT
  obtain ⟨C,hC,hPhysical⟩ := hPhysical G hG
  refine ⟨G,CW,CD,C,hG,hCW,hCD,hC,?_⟩
  intro hs ε hε hε₁ Q hQ H E μ L B B₀ η hH hE hμ hL hB hB₀ hη hScale hδ hPrice A F hA hF
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hLS : L^2*μ ≤ 1 := by
    refine le_trans ?_ hScale
    rw [mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos] :
      1 ≤ 1 + 6 * Real.pi) (by positivity : 0 ≤ L ^ 2 * μ)
  have hPrice' {k : ℝ} (hk : k ≤ Kjet) : k * (B + (ε^10)⁻¹ * max H E) ≤ L :=
    (mul_le_mul_of_nonneg_right hk (by positivity)).trans hPrice
  have hRaw := hRaw hs hε hε₁ Q hQ hH hE hμ hL hB hB₀ hLS
    (hδ.trans_le (min_le_left _ _)) (hPrice' (le_max_left _ _)) hA
  have hSpace := hSpace hs hε hε₁ Q hQ hH hE hμ hL hB hB₀ hScale
    (hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hPrice' ((le_max_left _ _).trans (le_max_right _ _))) hA
  have hMean := eventually_carrierCompressed_phaseMean_rates_le_of_homogeneous hμ hη (max_lt hA hF)
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => Ke * (1 + (n : ℝ)^2)⁻¹ * B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((tendsto_inv_atTop_zero.comp hbase).const_mul Ke).mul_const B₀
  filter_upwards [hRaw,hSpace,hMean,hlim.eventually_lt_const hμ] with n hnRaw hnSpace hnMean hnTail
  intro r hr a u g₀ v₀ W₀ A₀ hW₀ₑ hA₀ ha hBg hg₀ hEntry h₀ hInit hSpatial₀ hHom hFlow t ht N J D CB K
  have hu : ContinuousOn u (Ioo (-r) r) := fun τ hτ =>
    (hFlow τ hτ).1.continuousAt.continuousWithinAt
  have hLocal τ (hτ : τ ∈ Ioo (-r) r) := hFlow τ hτ
  have hComp τ hτ := (hLocal τ hτ).2.2.2.2.2.2.1
  have hMass τ hτ := (hLocal τ hτ).2.2.2.2.1
  have hCapZ τ hτ := (hLocal τ hτ).2.2.2.2.2.2.2.1
  have hCapV τ hτ := (hLocal τ hτ).2.2.2.2.2.2.2.2.1
  have hCapF τ hτ := (hLocal τ hτ).2.2.2.2.2.2.2.2.2
  have hTime τ (hτ : τ ∈ Ioo (-r) r) j : HasDerivAt (fun y => u y (.inl j)) (u τ (.inr (0,j))) τ := by
    simpa only [cylinderCompressedField] using hasDerivAt_pi.mp (hLocal τ hτ).1 (.inl j)
  have hVel τ hτ j := hasDerivAt_pi.mp (hLocal τ hτ).1 (.inr (0,j))
  have hUniform τ (hτ : τ ∈ Ioo (-r) r) (p : Space3 × ℝ) (k : ReducedRate) :
      |(cylinderCutReadout n 0 p.2 p.1 (u τ (.inr k))).re| ≤ G * μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (u τ (.inr k)))).re| ≤
        G * Q * μ := by
    obtain ⟨h₁,h₂⟩ := hnRaw hr a u g₀ ha hBg hg₀ (hEntry 2) hu
      (fun y hy => ⟨(hLocal y hy).2.1,(hLocal y hy).2.2.1,hMass y hy,hTime y hy,hVel y hy,
        hComp y hy,fun j => (hCapF y hy j).1,hCapZ y hy,hCapV y hy⟩)
      hInit τ hτ k p
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le),
      h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) hQ₀) hμ.le)⟩
  let W τ := carrierReachedSpatialRate n (u τ)
  let Y τ := carrierReachedMeanRate n (u τ)
  have hW : ContinuousOn W (Ioo (-r) r) :=
    (continuous_carrierReachedSpatialRate n).comp_continuousOn hu
  have hY : ContinuousOn Y (Ioo (-r) r) :=
    (continuous_carrierReachedMeanRate n).comp_continuousOn hu
  have hW₀ τ : 0 ≤ W τ := carrierReachedSpatialRate_nonneg n (u τ)
  have hY₀ τ : 0 ≤ Y τ := carrierReachedMeanRate_nonneg n (u τ)
  have hK : 0 ≤ K := hCD.trans (le_max_left _ _)
  have hCB : 0 ≤ CB := by dsimp only [CB,D,N]; positivity
  have hI {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (τ : ℝ) : 0 ≤ ∫ y in Ι 0 τ, f y :=
    setIntegral_nonneg measurableSet_uIoc fun y _ => hf y
  have hW' τ (hτ : τ ∈ Ioo (-r) r) : W τ ≤ (CW * (1 + W₀))*μ + K*Q*μ*∫ y in Ι 0 τ, Y y := by
    refine (hnSpace hr a u g₀ ha hBg hg₀ hEntry hu
      (fun y hy => ⟨(hLocal y hy).2.1,(hLocal y hy).2.2.1,hMass y hy,hTime y hy,hVel y hy,
        hComp y hy,fun j => (hCapF y hy j).1,hCapZ y hy,hCapV y hy⟩)
      hUniform W₀ hW₀ₑ (fun p k i => hSpatial₀ k p i) τ hτ).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ₀) hμ.le)
      (hI hY₀ τ))
  have hY' τ (hτ : τ ∈ Ioo (-r) r) : Y τ ≤ (A₀ / μ^2 + CB)*μ^2 + K*μ*∫ y in Ι 0 τ, W y := by
    apply carrierReachedMeanRate_le
    rintro ⟨b,j⟩ x
    have hPhysical' y (hy : y ∈ Ioo (-r) r) (x : Space3) :=
      hPhysical P s hs Q hQ hε hε₁ hμ.le hL hLS
        (hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hH hE hB
        (hPrice' ((le_max_right _ _).trans (le_max_right _ _)))
        n a (u y) (g₀ 2) j x hB₀ (hW₀ y) (hLocal y hy).2.2.1 ha (hLocal y hy).2.1
        (hComp y hy 2) (hg₀ 2) (hEntry 2) hnTail.le
        (fun k => (modeSourceNorm_order_mono (by decide : 2 ≤ 3) 1 _).trans (hBg k))
        (hCapZ y hy) (hCapV y hy)
        (fun θ k => by simpa only [realEnvelopeMode,cylinderCutReadout_apply] using
          (hUniform y hy (x,θ) k).1)
        (fun θ i k => by
          let w (p : Space3 × ℝ) (b : ReducedRate) :=
            (cylinderCutReadout n 0 p.2 p.1 (u y (.inr b))).re
          have hw : ContDiff ℝ 1 w := contDiff_pi.mpr fun b =>
            contDiff_cylinderCutReadout_unshifted n 1 (u y (.inr b))
          have he := abs_cylinderCutReadout_ordinaryRate_le_carrierReachedSpatialRate n (u y) i k x θ
          rw [← envelopeLineD_cylinderCutReadout n (u y (.inr k)) (x,θ) i,
            ← envelopeLineD_apply (hw.differentiable one_ne_zero (x,θ))] at he
          simpa only [w,realEnvelopeMode,cylinderCutReadout_apply] using he)
        ((hCapF y hy j).2.trans_lt hF)
    have hm := hnMean P M s Q a u j (fun b => g₀ b j) (v₀ j) hB
      (fun b => hg₀ b j 0) (hBg j) hC W hW (fun y _ => hW₀ y) hu (h₀ j).1 (h₀ j).2
      (fun y hy => ⟨(hLocal y hy).2.2.1,(hLocal y hy).2.2.2.1,
        (hLocal y hy).2.2.2.2.2.1,hTime y hy j,fun i => hComp y hy i j,hVel y hy j⟩)
      (fun y hy => ⟨hMass y hy,((hCapF y hy j).1.trans (le_max_left _ _)),
        ((hCapF y hy j).2.trans (le_max_right _ _)),hPhysical' y hy⟩) τ (abs_lt.mpr hτ) x (hHom j τ (abs_lt.mpr hτ) x).1 (hHom j τ (abs_lt.mpr hτ) x).2 b
    have he : carrierPhaseMean (2 * Real.pi)
        (fun θ => (evalMode Q (fun l k => u τ (.inr (b,j)) (l,k)) θ x).re) =
      (carrierCutMeanReadout n x (u τ (.inr (b,j)))).re := by
      simpa only [(hLocal τ hτ).2.2.2.2.2.1 (.inr (b,j))] using
        (carrierPhaseMean_evalMode_cylinderCut Q n (u τ (.inr (b,j))) x)
    rw [he] at hm
    refine hm.trans (add_le_add ?_ ?_)
    · have hA : (A₀ / μ^2 + CB)*μ^2 = A₀ + CB*μ^2 := by
        rw [add_mul, div_mul_cancel₀ A₀ (pow_ne_zero _ hμ.ne')]
      rw [hA]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg μ)
      dsimp only [CB,N,J,D]
      have hr₀ : 0 ≤ r := (abs_nonneg τ).trans (abs_lt.mpr hτ).le
      gcongr
    · gcongr
      · exact hI hW₀ τ
      · exact (mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hC).trans (le_max_right _ _)
  have hCW' : 0 ≤ CW * (1 + W₀) := by positivity
  have hCB' : 0 ≤ A₀ / μ^2 + CB := by positivity
  refine ⟨fun k p => hUniform t ht p k, ?_⟩
  simpa only [← add_assoc] using
    carrier_longitudinal_budget_bound hμ hQ₀ hK hCW' hCB' W Y hW hY
      (fun τ _ => ⟨hW₀ τ,hY₀ τ⟩) hW' hY' (abs_lt.mpr ht)

end QG.Scalar.Geometry.AuxiliaryPrice

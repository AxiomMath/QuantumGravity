import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowCompatibility
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedUniformColumns
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedConfigurationPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSpatialEntranceTail

/-! The raw and normalized longitudinal characteristics on the actual
compressed orbit with a frozen Fourier L¹ entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

set_option maxRecDepth 6000
set_option maxHeartbeats 22000000

theorem exists_uniform_reached_cutoff_rate_prices_of_frozen_split
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ Kjet : ℝ, 0 < δ ∧ 0 ≤ Kjet ∧
    ∀ (T G₀ : ℝ), 0 ≤ T → 0 ≤ G₀ → ∃ G : ℝ, 0 ≤ G ∧
    (2 ≤ s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {H E μ L B B₀ : ℝ}, 0 ≤ H → 0 ≤ E → 0 < μ → 1 ≤ L → 0 ≤ B → 0 ≤ B₀ →
    L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ → Kjet * (B + (ε ^ (10 : ℕ))⁻¹ * max H E) ≤ L →
    ∀ {A : ℝ≥0∞}, A < (⊤ : ℝ≥0∞) →
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T → ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 3 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B * μ ^ 2)) →
    (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
    (∀ j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ 2 j (l,ξ))) 2 phaseFrequencyMeasure ≤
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
    let W (v : CylinderL2) (p : Space3 × ℝ) := (cylinderCutReadout n 0 p.2 p.1 v).re
    let L₃ := cylinderCutDerivative Q n 2
    (∀ (k : ReducedRate) (p : Space3 × ℝ),
      |W (u 0 (.inr k)) p| ≤ G₀ * μ ∧ |W (L₃ (u 0 (.inr k))) p| ≤ G₀ * Q * μ) →
    ∀ t ∈ Ioo (-r) r, ∀ (k : ReducedRate) (p : Space3 × ℝ),
      |W (u t (.inr k)) p| ≤ G * μ ∧ |W (L₃ (u t (.inr k))) p| ≤ G * Q * μ) := by
  obtain ⟨δp,Kp,J,hδp,hKp,hJ,hPath⟩ := exists_reached_uniformCharacteristic_columns_le
  obtain ⟨δs,Cs,hδs,hCs,hSource⟩ := exists_reached_normalizedLongitudinalSource_le_of_pointwise_jets c
  obtain ⟨δc,Kc,hδc,hKc,hCoeffs⟩ := exists_reached_normalizedLongitudinal_principal_prices
  obtain ⟨Kr,hKr,hRates⟩ := exists_cylinderCutReadout_liftedMixedJets_le_of_orderTen
  obtain ⟨Kz,hKz,hConfig⟩ := exists_configuration_frozen_low_jets_le
  obtain ⟨Kf,hKf,hFlat⟩ := exists_reached_transverseDiagonal_and_lifted_le_of_frozen_split
  obtain ⟨Kt,hKt,hTrans⟩ := exists_reached_transverseRate_and_lifted_le_of_frozen_split
  obtain ⟨Ke,hKe,hEntrance⟩ := exists_spatialEntranceTail_value_and_derivative_le
  let δ := min δp (min δs δc)
  let Kjet := max Kr (max Kz (max Kf Kt))
  refine ⟨δ,Kjet,lt_min hδp (lt_min hδs hδc),hKr.trans (le_max_left _ _),?_⟩
  intro T G₀ hT hG₀
  let C := Cs + 1 + 2 * Kc
  let G := max (max (1 + 2 * Kp) 2 * ((1 + Kp) * G₀ + (C + J) * T)) 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨G,by dsimp only [G]; positivity,?_⟩
  intro hs ε hε hε₁ Q hQ H E μ L B B₀ hH hE hμ hL hB hB₀ hScale hSmall hPrice A hA
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLμ : L * μ ≤ 1 := (mul_le_mul_of_nonneg_right (by nlinarith : L ≤ L ^ 2) hμ.le).trans hScale
  have hP : L ^ 2 * μ ^ 2 ≤ μ := calc
    _ = (L ^ 2 * μ) * μ := by ring
    _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hScale hμ.le
    _ = _ := one_mul _
  have hDef := eventually_cylinderCompressedField_normalizedCharacteristicDefect_of_acceleration P M s Q hQ hA hμ
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTailLim : Tendsto (fun n : ℕ => Ke * (1 + (n : ℝ) ^ 2)⁻¹ * B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((tendsto_inv_atTop_zero.comp hbase).const_mul Ke).mul_const B₀
  filter_upwards [hDef,hTailLim.eventually_lt_const hμ] with n hnDef hnTail
  intro r hr a u g₀ ha hBg hg₀ hEntry hu hFlow W L₃ hInit t ht k p
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := by
    have hT' := (abs_nonneg t).trans_lt (abs_lt.mpr ht)
    exact ⟨neg_neg_of_pos hT',hT'⟩
  have hMem {τ : ℝ} (hτ : τ ∈ uIcc 0 t) : τ ∈ Ioo (-r) r :=
    ordConnected_Ioo.uIcc_subset h0 ht hτ
  let Z τ := configurationSources s n a (u τ)
  let z τ (q : Space3 × ℝ) j := realEnvelopeMode (sourceDensity s (Z τ j)) q
  let Tail (q : Space3 × ℝ) j := realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a j))) q -
    W (g₀ 2 j) q
  have hTail q j : |Tail q j| ≤ L * μ := by
    have h := (hEntrance s n hs Q 2 (a j) (g₀ 2 j) (hg₀ 2 j) hB₀ (hEntry j)).2 q
    exact (h.1.trans hnTail.le).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hμ.le)
  have hF τ (hτ : τ ∈ Ioo (-r) r) := hFlow τ hτ
  have hZcap τ hτ := (hF τ hτ).2.2.2.2.2.2.2.1
  have hVcap τ hτ := (hF τ hτ).2.2.2.2.2.2.2.2
  have hComp τ hτ := (hF τ hτ).2.2.2.2.2.1
  have hGcomp τ hτ j := hComp τ hτ 2 j
  have hAcc τ hτ := (hF τ hτ).2.2.2.2.2.2.1
  have hPriceL {k x : ℝ} (hk : 0 ≤ k) (hk' : k ≤ Kjet) (hx : 0 ≤ x)
      (hx' : x ≤ max H E) : k * (B + (ε ^ (10 : ℕ))⁻¹ * x) ≤ L :=
    (mul_le_mul hk' (add_le_add_right (mul_le_mul_of_nonneg_left hx' (show 0 ≤ (ε^10)⁻¹ by positivity)) B)
      (by positivity) (hKr.trans (le_max_left _ _))).trans hPrice
  have hPriceH {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ Kjet) :
      k * (B * μ ^ 2 + (ε ^ (10 : ℕ))⁻¹ * (H * μ ^ 2)) ≤ L * μ ^ 2 := by
    rw [← mul_assoc _ H,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hPriceL hk hk' hH (le_max_left _ _)) (sq_nonneg μ)
  have hBg₂ j := (modeSourceNorm_order_mono (by decide : 2 ≤ 3) 1 _).trans (hBg j)
  have hJet τ hτ q j := hConfig hε hε₁ Q hQ s n a (u τ) j (by positivity : 0 ≤ B*μ^2)
    (by positivity : 0 ≤ H*μ^2) (hBg₂ j) (hZcap τ hτ j) q
  have hZprice := hPriceH hKz ((le_max_left _ _).trans (le_max_right _ _))
  have hZnorm τ (hτ : τ ∈ Ioo (-r) r) q : ‖z τ q‖ ≤ L * μ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hJet τ hτ q j).1.trans hZprice
  let D := (Q⁻¹ : ℝ) • L₃
  have hDW v q : W (D v) q = Q⁻¹ * W (L₃ v) q := by
    change (cylinderCutReadout n 0 q.2 q.1 (Q⁻¹ • L₃ v)).re = _
    rw [(cylinderCutReadout n 0 q.2 q.1).map_smul_of_tower]
    change ((↑(Q⁻¹) : ℂ) * cylinderCutReadout n 0 q.2 q.1 (L₃ v)).re = _
    simp only [W,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hRate τ hτ k q := hRates hε hε₁ Q hQ n (u τ (.inr k)) (mul_nonneg hE hμ.le)
    (hVcap τ hτ k) q
  have hRPrice : Kr * (ε ^ (10 : ℕ))⁻¹ * (E * μ) ≤ L * μ := by
    rw [show Kr * (ε^10)⁻¹ * (E*μ) = (Kr * ((ε^10)⁻¹ * E))*μ by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hKr).trans
           (hPriceL hKr (le_max_left _ _) hE (le_max_right H E))) hμ.le
  have hW τ (hτ : τ ∈ Ioo (-r) r) k q : |W (u τ (.inr k)) q| ≤ L * μ := (hRate τ hτ k q).1.1.trans hRPrice
  have hWD τ (hτ : τ ∈ Ioo (-r) r) k q : |W (D (u τ (.inr k))) q| ≤ L * μ := by
    rw [hDW]
    simpa only [W,envelopeLiftedD_cylinderCutReadout] using (hRate τ hτ k q).1.2.trans hRPrice
  have hDR τ (hτ : τ ∈ Ioo (-r) r) k q : |W (L₃ (u τ (.inr k))) q| ≤ L * Q * μ := by
    have h := hWD τ hτ k q
    rw [hDW,abs_mul,abs_of_nonneg (inv_nonneg.mpr hQ₀.le),← div_eq_inv_mul] at h
    exact ((div_le_iff₀ hQ₀).mp h).trans_eq (by ring)
  have hDentry k q : |W (D (u 0 (.inr k))) q| ≤ G₀ * μ := by
    rw [hDW,abs_mul,abs_of_nonneg (inv_nonneg.mpr hQ₀.le),← div_eq_inv_mul]
    exact (div_le_iff₀ hQ₀).mpr ((hInit k q).2.trans_eq (by ring))
  have hGcoarse : (1 : ℝ) ≤ G := le_max_right _ _
  obtain ⟨b,j⟩ := k
  let v' τ := cylinderCompressedField P M s n Q a (u τ) (.inr (0,j))
  let w τ q k := W (u τ (.inr k)) q
  let m τ q b k := W (cylinderCutDerivative Q n b (u τ (.inr (k,j)))) q
  let R τ q := reducedLongitudinalSource c (z τ q) j (w τ q) (m τ q)
  let F τ : ModeDensity := fun l ξ => (v' τ -
    accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u τ) j)) (l,ξ)
  let Err τ := realEnvelopeMode (F τ)
  have hVel τ hτ := (hF τ hτ).2.2.2.2.1
  have hMass τ hτ := (hF τ hτ).2.2.1
  have hSource' τ (hτ : τ ∈ Ioo (-r) r) (q : Space3 × ℝ) := by
    have hZ₁ (k : ReducedComponent) : modeSourceNorm 1 1 (sourceDensity s (Z τ k)) < (⊤ : ℝ≥0∞) :=
      ((modeSourceNorm_order_mono (show 1 ≤ s by omega) 1 _).trans_eq
        (modeSourceNorm_sourceDensity s (Z τ k))).trans_lt enorm_lt_top
    have hZd : DifferentiableAt ℝ (z τ) q := (contDiff_pi.mpr fun k =>
      contDiff_realEnvelopeMode 1 (sourceDensity_measurable s (Z τ k)) (hZ₁ k) :
        ContDiff ℝ 1 (z τ)).differentiable one_ne_zero q
    have hZder : ‖(Q⁻¹ : ℝ) • fderiv ℝ (z τ) q (axis 2,Q)‖ ≤ L * μ ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
      have h := ((ContinuousLinearMap.proj k).hasFDerivAt.comp q hZd.hasFDerivAt).fderiv
      have he : fderiv ℝ (z τ) q (axis 2,Q) k =
          envelopeLiftedD Q (realEnvelopeMode (sourceDensity s (Z τ k))) q :=
        (congrArg (fun M : Space3 × ℝ →L[ℝ] ℝ => M (axis 2,Q)) h).symm
      rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,he,
        envelopeLiftedD_realEnvelopeMode Q _ (sourceDensity_measurable s (Z τ k)) (hZ₁ k)]
      exact (hJet τ hτ q k).2.2.1.trans hZprice
    have hM d k (hd : d ≠ 2) := (hRate τ hτ (k,j) q).2.1 d
    have hFlat' d (hd : d ≠ 2) := hFlat hε hε₁ Q hQ n d hd (sourceDensity s (a j))
      (g₀ d j) (u τ (.inl j)) (u τ (.inr (d.succ,j))) (by positivity : 0 ≤ B*μ^2)
      (by positivity : 0 ≤ H*μ^2) (sourceDensity_measurable s (a j)) (hg₀ d j)
      (hComp τ hτ d j) (hBg j) (hZcap τ hτ j) q
    have hFlatP := hPriceH hKf (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    exact hSource n Q (u τ) j q (z τ) hQ hμ.le hL hScale
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hZd (hZnorm τ hτ q) hZder
      (fun k => hW τ hτ k q)
      (fun k => by simpa only [W,hDW,envelopeLiftedD_cylinderCutReadout] using hWD τ hτ k q)
      (fun d k hd => by
        simp only [cylinderCutDerivative_transverse_eq_ordinary Q n d hd]
        exact (hM d k hd).1.trans hRPrice)
      (fun d k hd => by
        simp only [cylinderCutDerivative_transverse_eq_ordinary Q n d hd]
        exact (hM d k hd).2.trans hRPrice)
      (fun d hd => (hFlat' d hd).1.trans hFlatP)
      (fun d hd => (hFlat' d hd).2.trans hFlatP)
  have hErr τ hτ := hnDef a (u τ) j (hMass τ hτ) (hAcc τ hτ j)
  have hErrMeas τ : ∀ l, Measurable (F τ l) := measurable_cylinderL2Density _
  have hRaw τ hτ q := cylinderCompressed_velocity_longitudinal_readout_frozen P M s n (by omega)
    Q a u τ j (fun b => g₀ b j) ha (fun b => hg₀ b j) (hF τ hτ).1 (hF τ hτ).2.1
    ((hMass τ hτ).trans_lt (by norm_num)) (fun b => hComp τ hτ b j) (hVel τ hτ j) q
  have hTailBound q : ‖Tail q‖ ≤ L * μ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hL₀ hμ.le)).mpr (fun j => hTail q j)
  have hZsmall τ (hτ : τ ∈ Ioo (-r) r) q : ‖z τ q‖ < δp := (hZnorm τ hτ q).trans_lt (hSmall.trans_le (min_le_left _ _))
  have hPath' (A : CylinderL2 →L[ℂ] CylinderL2) (S : ℝ → Space3 × ℝ → ℝ)
      (hComm : ∀ v : CylinderL2, A (L₃ v) = L₃ (A v))
      (hCoarse : ∀ τ ∈ Ioo (-r) r, ∀ q, |W (A (u τ (.inr (((2 : Axis).succ),j)))) q| ≤ L * μ)
      (hEq : ∀ τ ∈ Ioo (-r) r, ∀ q,
        W (A (v' τ)) q =
          reducedLongitudinalVelocityCoeff (z τ q) * W (L₃ (A (u τ (.inr (0,j))))) q +
          reducedLongitudinalGradientCoeff (z τ q) * W (L₃ (A (u τ (.inr (((2 : Axis).succ),j))))) q +
          S τ q)
      (hS : ∀ τ ∈ Ioo (-r) r, ∀ q, |S τ q| ≤ C * μ)
      (hA : ∀ b (q : Space3 × ℝ), |W (A (u 0 (.inr (b,j)))) q| ≤ G₀ * μ)
      (q : Space3 × ℝ) :
      |W (A (u t (.inr (0,j)))) q| ≤ G * μ ∧
      |W (A (u t (.inr (((2 : Axis).succ),j)))) q| ≤ G * μ := by
    have h := hPath s n (by omega) Q hQ₀ a u (g₀ 2) j A v' S q.1 q.2 ((abs_lt.mpr ht).le.trans hr)
      hμ.le hL₀ hScale hG₀ hC (hu.mono fun _ hτ => hMem hτ) hComm
      (fun τ hτ k => ⟨((hF τ (hMem hτ)).2.2.2.1 k).hasDerivWithinAt,hGcomp τ (hMem hτ) k⟩)
      (fun τ hτ => (hVel τ (hMem hτ) j).hasDerivWithinAt) hTailBound
      (fun τ hτ q => ⟨hZsmall τ (hMem hτ) q,fun k => hW τ (hMem hτ) k q,hCoarse τ (hMem hτ) q⟩)
      (fun τ hτ => hEq τ (hMem hτ)) (fun τ hτ => hS τ (hMem hτ)) (fun q => ⟨hA 0 q,hA ((2 : Axis).succ) q⟩)
    let C' := (1 + Kp) * G₀ + (C + J) * T
    have hC' : 0 ≤ C' := by dsimp only [C']; positivity
    have hOut (x r : ℝ) (h : x ≤ r * (C' * μ)) (hr : r ≤ max (1 + 2 * Kp) 2) : x ≤ G * μ :=
      h.trans ((mul_le_mul_of_nonneg_right hr (mul_nonneg hC' hμ.le)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le))
    exact ⟨hOut _ _ h.1 (le_max_left _ _),hOut _ _ h.2 (le_max_right _ _)⟩
  have hV (q : Space3 × ℝ) :
      |W (u t (.inr (0,j))) q| ≤ G * μ ∧
      |W (u t (.inr (((2 : Axis).succ),j))) q| ≤ G * μ := by
    apply hPath' (ContinuousLinearMap.id ℂ CylinderL2) (fun τ q => R τ q + Err τ q)
      (fun _ => rfl) (fun τ hτ q => hW τ hτ (((2 : Axis).succ),j) q)
      (fun τ hτ q => by
        simpa only [ContinuousLinearMap.id_apply,add_assoc,R,w,m,Err,F,v',z,Z,W,L₃] using hRaw τ hτ q)
      _ (fun b q => (hInit (b,j) q).1)
    intro τ hτ q
    refine ((abs_add_le _ _).trans (add_le_add ((hSource' τ hτ q).2.1.trans
      (mul_le_mul_of_nonneg_left hP hCs)) ((hErr τ hτ).2 q).1)).trans ?_
    calc
      _ = (Cs + 1) * μ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hμ.le
  have hN (q : Space3 × ℝ) :
      |W (D (u t (.inr (0,j)))) q| ≤ G * μ ∧
      |W (D (u t (.inr (((2 : Axis).succ),j)))) q| ≤ G * μ := by
    let A τ := reducedLongitudinalVelocityCoeff ∘ z τ
    let B τ := reducedLongitudinalGradientCoeff ∘ z τ
    let S τ q := (Q⁻¹ * envelopeLiftedD Q (A τ) q) * m τ q 2 0 +
      (Q⁻¹ * envelopeLiftedD Q (B τ) q) * m τ q 2 ((2 : Axis).succ) +
      Q⁻¹ * envelopeLiftedD Q (R τ) q + Q⁻¹ * envelopeLiftedD Q (Err τ) q
    have hC' τ hτ q := hCoeffs s n (by omega) Q hQ₀ a (u τ) (g₀ 2) q hμ.le hL₀
      (hGcomp τ hτ) ((hZnorm τ hτ q).trans_lt
        (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      (fun j => hW τ hτ (((2 : Axis).succ),j) q) (hTail q)
    have hE' τ (hτ : τ ∈ Ioo (-r) r) : ContDiff ℝ 1 (Err τ) := contDiff_realEnvelopeMode 1 (hErrMeas τ) (hErr τ hτ).1
    apply hPath' D S (fun x => (L₃.map_smul_of_tower (Q⁻¹ : ℝ) (L₃ x)).symm)
      (fun τ hτ q => hWD τ hτ (((2 : Axis).succ),j) q) ?_ ?_ (fun b q => hDentry (b,j) q)
    · intro τ hτ q
      exact cylinderCutReadout_normalizedLongitudinal_row n Q (u τ (.inr (0,j)))
        (u τ (.inr (((2 : Axis).succ),j))) (v' τ) (A τ) (B τ) (R τ) (Err τ) q
        (hC' τ hτ q).1.1 (hC' τ hτ q).2.1 (hSource' τ hτ q).1
        ((hE' τ hτ).differentiable one_ne_zero q) (fun r => hRaw τ hτ r)
    · intro τ hτ q
      have h := abs_normalizedLongitudinal_inhomogeneity_le hμ.le hL₀ hQ₀ hCs
        (show (0 : ℝ) ≤ 0 by norm_num) hKc hScale (hSource' τ hτ q).2.2
        (D := 1) (E := Q⁻¹ * envelopeLiftedD Q (Err τ) q) (a := Q⁻¹ * envelopeLiftedD Q (A τ) q)
        (b := Q⁻¹ * envelopeLiftedD Q (B τ) q)
        (v₁ := m τ q 2 0) (v₂ := m τ q 2 ((2 : Axis).succ)) (β := 0) (g := 0)
      have hErrPrice : |Q⁻¹ * envelopeLiftedD Q (Err τ) q| ≤ 1 * μ := by
        rw [show Err τ = realEnvelopeMode (F τ) from rfl, envelopeLiftedD_realEnvelopeMode Q (F τ)
          (hErrMeas τ) (hErr τ hτ).1, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hQ₀.le), ← div_eq_inv_mul]
        exact (div_le_iff₀ hQ₀).mpr (((hErr τ hτ).2 q).2.trans_eq (by ring))
      simpa only [S,C,zero_mul,add_zero] using
        h hErrPrice (by simp) (by simpa only [abs_zero] using mul_nonneg hL₀ hμ.le) (hC' τ hτ q).1.2 (hC' τ hτ q).2.2
          (hDR τ hτ (0,j) q) (hDR τ hτ (((2 : Axis).succ),j) q)
  have hConvert {x : CylinderL2} (h : |W (D x) p| ≤ G * μ) : |W (L₃ x) p| ≤ G * Q * μ := by
    rw [hDW,abs_mul,abs_of_nonneg (inv_nonneg.mpr hQ₀.le),← div_eq_inv_mul] at h
    exact ((div_le_iff₀ hQ₀).mp h).trans_eq (by ring)
  induction b using Fin.cases with
  | zero => exact ⟨(hV p).1,hConvert (hN p).1⟩
  | succ b =>
    by_cases hb : b = 2
    · subst b
      exact ⟨(hV p).2,hConvert (hN p).2⟩
    · have h := hTrans hε hε₁ Q hQ n b hb (sourceDensity s (a j)) (g₀ b j) (u t (.inl j))
        (u t (.inr (b.succ,j))) (by positivity : 0 ≤ B*μ^2) (by positivity : 0 ≤ H*μ^2)
        (sourceDensity_measurable s (a j)) (hg₀ b j) (hComp t ht b j)
        (hBg₂ j) (hZcap t ht j) p
      have hJ := hPriceH hKt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hh : L * μ ^ 2 ≤ G * μ := calc
        _ = (L * μ) * μ := by ring
        _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hLμ hμ.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hGcoarse hμ.le
      exact ⟨h.1.trans (hJ.trans hh),
        h.2.trans (by
          calc
            _ = Q * (Kt * (B * μ ^ 2 + (ε ^ 10)⁻¹ * (H * μ ^ 2))) := by ring
            _ ≤ Q * (G * μ) :=
              mul_le_mul_of_nonneg_left (hJ.trans hh) hQ₀.le
            _ = G * Q * μ := by ring)⟩

end QG.Scalar.Geometry.AuxiliaryPrice

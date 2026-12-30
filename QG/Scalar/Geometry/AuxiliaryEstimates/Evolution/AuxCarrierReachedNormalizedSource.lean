import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformLongitudinalSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedCutoffJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSpatialSource

/-! Coarse order-ten jets pay the transverse forcing in the raw and
normalized lifted longitudinal equations. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxRecDepth 4500
set_option maxHeartbeats 8000000

private theorem hasDerivAt_normalizedLiftedLine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : ℝ) (hQ : Q ≠ 0) (f : Space3 × ℝ → X) (p : Space3 × ℝ)
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r : ℝ => f (p.1 + (r / Q) • axis 2,p.2 + r))
      (Q⁻¹ • fderiv ℝ f p (axis 2,Q)) 0 := by
  let V : Space3 × ℝ := (axis 2,Q)
  have hL : HasDerivAt (fun r : ℝ => p + (r / Q) • V) (Q⁻¹ • V) 0 := by
    simpa only [one_div] using (((hasDerivAt_id' (0 : ℝ)).div_const Q).smul_const V).const_add p
  have hAt : p + ((0 : ℝ) / Q) • V = p := by simp
  have hD := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL hAt.symm
  rw [map_smul] at hD
  convert hD using 1
  funext r
  congr 1
  ext
  · rfl
  · change p.2 + r = p.2 + r / Q * Q
    rw [div_mul_cancel₀ r hQ]

theorem exists_reached_normalizedLongitudinalSource_le_of_orderTen (c : Constants) :
    ∃ δ K C : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 ≤ C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (s n : ℕ), 1 ≤ s →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (z₀ : CylinderL2) (j : ReducedComponent) (p : Space3 × ℝ) {μ L H E : ℝ},
    0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ → 0 ≤ H → 0 ≤ E →
    K * (ε ^ (10 : ℕ))⁻¹ * max H E ≤ L →
    (⇑z₀ =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
    (∀ b : Axis, u (.inr (b.succ,j)) =
      cylinderCutDerivative Q n b (cylinderCut n z₀ + u (.inl j))) →
    let F k := sourceDensity s (configurationSources s n a u k)
    let D (k : ReducedRate) l ξ := cylinderCut n (u (.inr k)) (l,ξ)
    (∀ k, eLpNorm (cylinderRescaledMode ε 5 (F k)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (H * μ ^ 2)) →
    (∀ k, eLpNorm (cylinderRescaledMode ε 5 (D k)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ)) →
    let z q k := realEnvelopeMode (F k) q
    let w (q : Space3 × ℝ) k := (cylinderCutReadout n 0 q.2 q.1 (u (.inr k))).re
    let m (q : Space3 × ℝ) b k :=
      (cylinderCutReadout n 0 q.2 q.1 (cylinderCutDerivative Q n b (u (.inr (k,j))))).re
    let R q := reducedLongitudinalSource c (z q) j (w q) (m q)
    DifferentiableAt ℝ R p ∧ |R p| ≤ C * (L ^ 2 * μ ^ 2) ∧
      |Q⁻¹ * envelopeLiftedD Q R p| ≤ C * (L ^ 2 * μ ^ 2) := by
  obtain ⟨δ₀,C₀,hδ₀,hC₀,hRaw⟩ := exists_abs_reducedLongitudinalSource_le_of_coarse_rates c
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hComm⟩ := exists_abs_deriv_reducedLongitudinalSource_le_of_coarse_rates c
  obtain ⟨δ₂,K₂,hδ₂,hK₂,hDiff⟩ := exists_reached_spatialLongitudinalSource_le_of_orderTen c
  obtain ⟨K₀,hK₀,hJet⟩ := exists_cylinderCutReadout_liftedMixedJets_le_of_orderTen
  obtain ⟨K₁,hK₁,hConf⟩ := exists_realEnvelopeMode_liftedMixedJets_le_of_orderTen
  let K := max K₀ (max K₁ K₂)
  let C := max C₀ C₁
  refine ⟨min δ₀ (min δ₁ δ₂),K,C,lt_min hδ₀ (lt_min hδ₁ hδ₂),
    hK₀.trans (le_max_left _ _),hC₀.trans (le_max_left _ _),?_⟩
  intro ε hε hε₁ Q hQ s n hs a u z₀ j p μ L H E hμ hL hScale hSmall hH hE hPrice hEntry hFlow
    F D hFcap hDcap z w m R
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hL₂ : L ≤ L ^ 2 := by nlinarith
  have hLμ : L * μ ≤ 1 := (mul_le_mul_of_nonneg_right hL₂ hμ).trans hScale
  have hμ₁ : μ ≤ 1 := (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hμ :
    μ ≤ L * μ).trans hLμ
  have hKH {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ K) : k * (ε ^ (10 : ℕ))⁻¹ * H ≤ L :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hk' (by positivity)) (le_max_left H E) hH
      (by positivity)).trans hPrice
  have hKE {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ K) : k * (ε ^ (10 : ℕ))⁻¹ * E ≤ L :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hk' (by positivity)) (le_max_right H E) hE
      (by positivity)).trans hPrice
  have hF₁ (k : ReducedComponent) : modeSourceNorm 1 1 (F k) < (⊤ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 (F k)).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u k))).trans_lt enorm_lt_top
  have hConf' (k : ReducedComponent) :
      |z p k| ≤ L * μ ^ 2 ∧ |Q⁻¹ * envelopeLiftedD Q (fun q => z q k) p| ≤ L * μ ^ 2 := by
    have he : cylinderEnvelopeDifferentiated 1 (![] : Fin 0 → Option Index) (F k) = F k := by
      funext l ξ
      simp [cylinderEnvelopeDifferentiated]
    have h := hConf hε hε₁ Q hQ (f := F k) (sourceDensity_measurable s (configurationSources s n a u k))
      (mul_nonneg hH (sq_nonneg μ)) (hFcap k) ![] (by decide)
    simp only [he] at h
    have hk := hKH hK₁ ((le_max_left _ _).trans (le_max_right _ _))
    have hval : K₁ * (ε ^ (10 : ℕ))⁻¹ * (H * μ ^ 2) ≤ L * μ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk (sq_nonneg μ)
    refine ⟨(h (hF₁ k) p).1.trans hval,?_⟩
    rw [show (fun q => z q k) = realEnvelopeMode (F k) from rfl,
      envelopeLiftedD_realEnvelopeMode Q (F k) (sourceDensity_measurable s _) (hF₁ k),
      abs_mul,abs_of_nonneg (inv_nonneg.mpr hQ₀.le)]
    refine ((mul_le_mul_of_nonneg_left (h (hF₁ k) p).2 (inv_nonneg.mpr hQ₀.le)).trans_eq ?_).trans hval
    field_simp
  have hZd : ContDiff ℝ 1 z := contDiff_pi.mpr fun k =>
    contDiff_realEnvelopeMode 1 (sourceDensity_measurable s _) (hF₁ k)
  let Zd := Q⁻¹ • fderiv ℝ z p (axis 2,Q)
  have hZ : ‖z p‖ ≤ L * μ ^ 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by rw [Real.norm_eq_abs]; exact (hConf' k).1
  have hZder : ‖Zd‖ ≤ L * μ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    have h := ((ContinuousLinearMap.proj k).hasFDerivAt.comp p
      (hZd.differentiable one_ne_zero p).hasFDerivAt).fderiv
    have he : fderiv ℝ z p (axis 2,Q) k = envelopeLiftedD Q (fun q => z q k) p :=
      (congrArg (fun M : Space3 × ℝ →L[ℝ] ℝ => M (axis 2,Q)) h).symm
    simpa only [Zd,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,he] using (hConf' k).2
  have hRate k := hJet hε hε₁ Q hQ n (u (.inr k)) (mul_nonneg hE hμ) (hDcap k) p
  have hRateL : K₀ * (ε ^ (10 : ℕ))⁻¹ * (E * μ) ≤ L * μ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKE hK₀ (le_max_left _ _)) hμ
  have hW k : |w p k| ≤ L * μ := (hRate k).1.1.trans hRateL
  let Wd k := Q⁻¹ * envelopeLiftedD Q (fun q => w q k) p
  have hWd k : |Wd k| ≤ L * μ := (hRate k).1.2.trans hRateL
  let Md b k := Q⁻¹ * envelopeLiftedD Q (fun q => m q b k) p
  have hOrd b k (hb : b ≠ 2) :
      cylinderCutDerivative Q n b (u (.inr (k,j))) = cylinderCutDerivative 0 n b (u (.inr (k,j))) :=
    cylinderCutDerivative_transverse_eq_ordinary Q n b hb _
  have hM b k (hb : b ≠ 2) : |m p b k| ≤ L * μ := by
    change |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n b (u (.inr (k,j))))).re| ≤ _
    rw [hOrd b k hb]
    exact ((hRate (k,j)).2.1 b).1.trans hRateL
  have hMd b k (hb : b ≠ 2) : |Md b k| ≤ L * μ := by
    dsimp only [Md,m]
    rw [hOrd b k hb]
    exact ((hRate (k,j)).2.1 b).2.trans hRateL
  let y := z₀ + u (.inl j)
  have hYcap := (cylinderCut_configuration_rescaled_le s n ε 5 a u z₀ j hEntry).trans (hFcap j)
  have hFlatPrice : K₀ * (ε ^ (10 : ℕ))⁻¹ * (H * μ ^ 2) ≤ L * μ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKH hK₀ (le_max_left _ _)) (sq_nonneg μ)
  have hFlatOp b (hb : b ≠ 2) :
      cylinderCutDerivative Q n b (u (.inr (b.succ,j))) =
        cylinderCutDerivative 0 n b (cylinderCutDerivative 0 n b y) := by
    rw [hFlow b, map_add, cylinderCutDerivative_cut_input, ← map_add]
    rw [cylinderCutDerivative_transverse_eq_ordinary Q n b hb,
      cylinderCutDerivative_transverse_eq_ordinary Q n b hb]
  have hFlat b (hb : b ≠ 2) : |m p b b.succ| ≤ L * μ ^ 2 := by
    dsimp only [m]
    rw [hFlatOp b hb]
    exact ((hJet hε hε₁ Q hQ n y (mul_nonneg hH (sq_nonneg μ)) hYcap p).2.2 b b).1.trans hFlatPrice
  have hFlatD b (hb : b ≠ 2) : |Md b b.succ| ≤ L * μ ^ 2 := by
    dsimp only [Md,m]
    rw [hFlatOp b hb]
    exact ((hJet hε hε₁ Q hQ n y (mul_nonneg hH (sq_nonneg μ)) hYcap p).2.2 b b).2.trans hFlatPrice
  obtain ⟨A,hA,hDiff⟩ := hDiff L (zero_le_one.trans hL)
  have hRdiff : DifferentiableAt ℝ R p := by
    have h := hDiff hε hε₁ Q s n hs a u z₀ j p 0 hμ hL hScale
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hH hE
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right K₁ K₂).trans (le_max_right K₀ _)) (by positivity))
        (hH.trans (le_max_left H E))).trans hPrice)
      hEntry hFlow hFcap hDcap (fun k => by
        simpa only [w,realEnvelopeMode,cylinderCutReadout_apply] using hW k)
    simpa only [R,w,z,m,F,realEnvelopeMode,cylinderCutReadout_apply] using h.1
  have hRaw' := hRaw (z p) j (w p) (m p) hμ hL hμ₁ (hZ.trans_lt
    (hSmall.trans_le (min_le_left _ _))) hZ hW hM hFlat
  let line (r : ℝ) := (p.1 + (r / Q) • axis 2,p.2 + r)
  have hzline := hasDerivAt_normalizedLiftedLine Q hQ₀.ne' z p (hZd.differentiable one_ne_zero p)
  have hwline k : HasDerivAt (fun r => w (line r) k) (Wd k) 0 :=
    hasDerivAt_normalizedLiftedLine Q hQ₀.ne' (fun q => w q k) p
      ((contDiff_cylinderCutReadout_unshifted n 1 _).differentiable one_ne_zero p)
  have hmline b k : HasDerivAt (fun r => m (line r) b k) (Md b k) 0 :=
    hasDerivAt_normalizedLiftedLine Q hQ₀.ne' (fun q => m q b k) p
      ((contDiff_cylinderCutReadout_unshifted n 1 _).differentiable one_ne_zero p)
  have hline : line 0 = p := by simp [line]
  obtain ⟨d,hd,hD⟩ := hComm j 0 (fun r => z (line r)) (fun r => w (line r)) (fun r => m (line r)) Zd Wd Md
    hμ hL hLμ (by rw [hline]; exact hZ.trans_lt (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (by simpa only [hline] using hZ) hZder hzline hwline hmline
    (by simpa only [hline] using hW) hWd (by simpa only [hline] using hM) hMd
    (by simpa only [hline] using hFlatD)
  have hrline := hasDerivAt_normalizedLiftedLine Q hQ₀.ne' R p hRdiff
  have hsame : Q⁻¹ * envelopeLiftedD Q R p = d := hrline.unique hd
  exact ⟨hRdiff,hRaw'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    by rw [hsame]; exact hD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end QG.Scalar.Geometry.AuxiliaryPrice

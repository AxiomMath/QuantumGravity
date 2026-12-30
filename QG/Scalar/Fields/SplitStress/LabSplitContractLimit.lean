import QG.Scalar.Fields.SplitStress.LabSplitContractFlight

/-! Strong weighted convergence and bare same-sign decay of the averaged contraction. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private dominatedL2_tendsto from QG.Scalar.Fields.SplitStress.LabSplitMixedLimit
open private wick_removal_bound from QG.Scalar.Fields.SplitStress.LabSplitWickDom
open private tensor_mem from QG.Boson.PlaneSquare
open private pure_norm_sq_eq_integral from QG.Scalar.Fields.SplitStress.LabSplitPure

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def contractTimeLeg (k : Space3) : ℝ := 1 / (1 + ‖k‖)^6

private theorem contractTimeLeg_integrable : Integrable contractTimeLeg volume := by
  have h := integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 6)
    (by norm_num [Space3, finrank_euclideanSpace_fin])
  refine h.congr (ae_of_all _ fun k => ?_)
  change (1 + ‖k‖) ^ (-(6 : ℝ)) = contractTimeLeg k
  rw [contractTimeLeg, Real.rpow_neg (by positivity), Real.rpow_ofNat, one_div]

private theorem contractTimeLeg_scaled_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ k, contractTimeLeg (ρ • k)) = ρ^(-3 : ℤ) * ∫ k, contractTimeLeg k := by
  rw [Measure.integral_comp_smul_of_nonneg volume contractTimeLeg ρ (hR := hρ.le),
    show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin, smul_eq_mul]
  rfl

private theorem contractTimeLeg_product {ρ : ℝ} (hρ : 0 < ρ) (p : MomentumPair) :
    (1 / (1 + ρ * (‖p.1‖ + ‖p.2‖))^6)^2 ≤
      contractTimeLeg (ρ • p.1) * contractTimeLeg (ρ • p.2) := by
  have h₁ : 0 ≤ ρ * ‖p.1‖ := mul_nonneg hρ.le (norm_nonneg _)
  have h₂ : 0 ≤ ρ * ‖p.2‖ := mul_nonneg hρ.le (norm_nonneg _)
  have hDen : (1 + ρ * ‖p.1‖)^6 * (1 + ρ * ‖p.2‖)^6 ≤
      ((1 + ρ * (‖p.1‖ + ‖p.2‖))^6)^2 := by
    rw [← mul_pow, pow_two ((1 + ρ * (‖p.1‖ + ‖p.2‖))^6), ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul (by rw [mul_add]; linarith) (by rw [mul_add]; linarith) (by positivity)
      (by positivity)
  simp only [contractTimeLeg, norm_smul, Real.norm_of_nonneg hρ.le, div_pow, one_pow,
    div_mul_div_comm, one_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hDen

private theorem contractTime_norm_le {Q : MomentumPair → ℂ} (hQ : MemLp Q 2 volume)
    {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (h : ∀ p : MomentumPair, ‖Q p‖ ≤ A / (1 + ρ * (‖p.1‖ + ‖p.2‖))^6) :
    ‖hQ.toLp Q‖ ≤ (∫ k, contractTimeLeg k) * A * ρ^(-3 : ℤ) := by
  have hJ : 0 ≤ ∫ k, contractTimeLeg k := integral_nonneg (fun k => by unfold contractTimeLeg; positivity)
  let leg (k : Space3) := contractTimeLeg (ρ • k)
  let B (p : MomentumPair) := A^2 * (leg p.1 * leg p.2)
  have hLeg : Integrable leg volume := contractTimeLeg_integrable.comp_smul hρ.ne'
  have hB : Integrable B volume := by
    rw [Measure.volume_eq_prod]
    exact (hLeg.mul_prod hLeg).const_mul _
  have hBound (p : MomentumPair) : ‖Q p‖^2 ≤ B p := by
    calc
      _ ≤ (A / (1 + ρ * (‖p.1‖ + ‖p.2‖))^6)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h p) 2
      _ = A^2 * (1 / (1 + ρ * (‖p.1‖ + ‖p.2‖))^6)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (contractTimeLeg_product hρ p) (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [pure_norm_sq_eq_integral]
  calc
    _ = ∫ p, ‖Q p‖^2 := integral_congr_ae (hQ.coeFn_toLp.mono fun p hp => by rw [hp])
    _ ≤ ∫ p, B p := integral_mono_ae (hQ.integrable_norm_pow (by decide)) hB (ae_of_all _ hBound)
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_const_mul, integral_prod_mul]
      change A^2 * ((∫ k, contractTimeLeg (ρ • k)) * ∫ k, contractTimeLeg (ρ • k)) = _
      rw [contractTimeLeg_scaled_integral hρ]
      ring

private theorem contract_weightedPlane_measurable {Q : MomentumPair → ℂ} (hQ : Measurable Q) :
    Measurable (weightedPlane Q) :=
  (hQ.mul (measurable_removalWeight.comp measurable_fst).complex_ofReal).mul
    (measurable_removalWeight.comp measurable_snd).complex_ofReal

private theorem contract_le_weightedPlane_norm (Q : MomentumPair → ℂ) (p : MomentumPair) :
    ‖Q p‖ ≤ ‖weightedPlane Q p‖ := by
  have h (k : Space3) : 1 ≤ removalWeight k :=
    le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  simp only [weightedPlane, norm_mul, Complex.norm_real, Real.norm_of_nonneg (removalWeight_nonneg _)]
  exact (le_mul_of_one_le_right (norm_nonneg _) (h p.1)).trans
    (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (removalWeight_nonneg _)) (h p.2))

/-- The weighted finite contractions converge strongly and are uniformly
bounded. The bare limit has the inverse-cube bound when the two open
frequencies have the same sign. -/
theorem labSplitContractAverage_limit {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ (ρ : ℝ), 0 < ρ → ∀ (r : Space3) (h : Mat3), h.PosDef →
      (∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16) →
      ∀ (i j : Index) (s t : Spins 3) (e b a : Bool),
        let U := labSplitContractAverage c K h i j s t e b a R ρ r
        let F := fun n => U (labSplitProbeProfile R n)
        let G := U (fun _ => (labSplitFourierNormalization : ℂ))
        (∀ n, Measurable (F n)) ∧ Measurable G ∧ (∀ n, MemLp (F n) 2 volume) ∧
          ∃ (hn : ∀ n, MemLp (weightedPlane (F n)) 2 volume)
            (hf : MemLp (weightedPlane G) 2 volume) (hg : MemLp G 2 volume),
            Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
              (∀ n, ‖(hn n).toLp _‖ ≤ D) ∧ (e = b → ‖hg.toLp _‖ ≤ D * ρ^(-3 : ℤ)) := by
  obtain ⟨A, hA, hMode⟩ := labSplitWickContract_bound (c := c) hC hlog hzero hK
  let P (p : MomentumPair) := shellMajorant 0 p.1 * shellMajorant 0 p.2
  have hP : MemLp P 2 volume := tensor_mem (shellMajorant_mem 0) (shellMajorant_mem 0)
  have hP₀ (p : MomentumPair) : 0 ≤ P p :=
    mul_nonneg (shellMajorant_nonneg 0 _) (shellMajorant_nonneg 0 _)
  let B := 36 * A
  let D₁ := B * ‖hP.toLp P‖
  let D₂ := (∫ k, contractTimeLeg k) * (A * labSplitTimeDecayConstant R)
  let D := max D₁ D₂
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨D, (mul_nonneg hB (norm_nonneg _)).trans (le_max_left D₁ D₂), ?_⟩
  intro ρ hρ r h hh hClose i j s t e b a U F G
  let ω (p : MomentumPair) := labSplitLegSign e * ‖p.1‖ + labSplitLegSign b * ‖p.2‖
  let X (p : MomentumPair) := labSplitCenterFactor R ρ r (-(reflectLeg e p.1) - reflectLeg b p.2)
  have hω : Measurable ω :=
    (measurable_const.mul measurable_fst.norm).add (measurable_const.mul measurable_snd.norm)
  have hX : Measurable X := (labSplitCenterFactor_continuous R ρ r).measurable.comp
    (((reflectLeg e).measurable.comp measurable_fst).neg.sub
      ((reflectLeg b).measurable.comp measurable_snd))
  have hTime : Measurable (fun p : MomentumPair => labSplitTimeFactor R ρ (ω p)) :=
    (labSplitTimeFactor_continuous R hρ).measurable.comp hω
  have hU {g : Space3 → ℂ} (hg : Measurable g) (hb : ∀ k, ‖g k‖ ≤ labSplitFourierNormalization) :
      Measurable (U g) ∧ ∀ p : MomentumPair,
        ‖U g p‖ ≤ ‖labSplitTimeFactor R ρ (ω p)‖ * A ∧
          (U g p ≠ 0 → ‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2) := by
    obtain ⟨hM, hMb⟩ := hMode h hh hClose i j s t e b a g hg hb
    refine ⟨(hTime.mul hX).mul hM, fun p => ?_⟩
    change ‖(labSplitTimeFactor R ρ (ω p) * X p) * labSplitWickContract c K h i j s t e b a g p‖
        ≤ _ ∧ _
    constructor
    · simp only [norm_mul]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (labSplitCenterFactor_norm ..))
        (hMb p).2.2.1 (norm_nonneg _) (norm_nonneg _)
    · intro hn
      apply (hMb p).2.2.2
      intro hz
      apply hn
      change (labSplitTimeFactor R ρ (ω p) * X p) * labSplitWickContract c K h i j s t e b a g p = 0
      rw [hz, mul_zero]
  have hStage (n : ℕ) := hU (labSplitProbeProfile_measurable R n)
    (fun k => labSplitFourierProfile_norm_le R (((n + 1 : ℝ)⁻¹) • k))
  have hNormProfile : 0 ≤ labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  have hLimit := hU measurable_const
    (fun _ => (Complex.norm_real _).trans_le (Real.norm_of_nonneg hNormProfile).le)
  have hPositive₁ : ∀ᵐ p : MomentumPair ∂(volume : Measure MomentumPair), p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne (volume : Measure Space3) 0)
  have hPositive₂ : ∀ᵐ p : MomentumPair ∂(volume : Measure MomentumPair), p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne (volume : Measure Space3) 0)
  have hLeg (k : Space3) (hk : k ≠ 0) (hCap : ‖k‖ ≤ 2) :
      removalWeight k ≤ 6 * shellMajorant 0 k := by
    simpa only [shellMajorant, pow_zero, div_one, ite_eq_left hCap, mul_one_div] using
      wick_removal_bound k (norm_pos_iff.mpr hk) hCap
  have hDominates {g : Space3 → ℂ} (hg : Measurable g) (hb : ∀ k, ‖g k‖ ≤ labSplitFourierNormalization) :
      ∀ᵐ p ∂volume, ‖weightedPlane (U g) p‖ ≤ B * P p := by
    filter_upwards [hPositive₁, hPositive₂] with p hk hl
    by_cases hz : U g p = 0
    · simpa only [weightedPlane, hz, zero_mul, norm_zero] using mul_nonneg hB (hP₀ p)
    obtain ⟨hValue, hSupport⟩ := (hU hg hb).2 p
    obtain ⟨hkCap, hlCap⟩ := hSupport hz
    have hVal : ‖U g p‖ ≤ A :=
      hValue.trans (mul_le_of_le_one_left hA (labSplitTimeFactor_norm_le_one R hρ _))
    simp only [weightedPlane, norm_mul, Complex.norm_real, Real.norm_of_nonneg (removalWeight_nonneg _)]
    calc
      _ ≤ (A * (6 * shellMajorant 0 p.1)) * (6 * shellMajorant 0 p.2) :=
        mul_le_mul (mul_le_mul hVal (hLeg p.1 hk hkCap) (removalWeight_nonneg _) hA)
          (hLeg p.2 hl hlCap) (removalWeight_nonneg _) (by positivity [shellMajorant_nonneg 0 p.1])
      _ = _ := by dsimp only [B, P]; ring
  have hFD (n : ℕ) : ∀ᵐ p ∂volume, ‖weightedPlane (F n) p‖ ≤ B * P p :=
    hDominates (labSplitProbeProfile_measurable R n)
      (fun k => labSplitFourierProfile_norm_le R (((n + 1 : ℝ)⁻¹) • k))
  have hGD : ∀ᵐ p ∂volume, ‖weightedPlane G p‖ ≤ B * P p :=
    hDominates measurable_const (fun _ => (Complex.norm_real _).trans_le (Real.norm_of_nonneg hNormProfile).le)
  have fit {Q : MomentumPair → ℂ} (hQ : Measurable Q) (hDom : ∀ᵐ p ∂volume, ‖Q p‖ ≤ B * P p) :
      ∃ hQ : MemLp Q 2 volume, ‖hQ.toLp Q‖ ≤ D₁ := by
    have hQP : MemLp Q 2 volume := (hP.const_mul B).mono' hQ.aestronglyMeasurable hDom
    refine ⟨hQP, ?_⟩
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hQP.coeFn_toLp, hP.coeFn_toLp, hDom] with p hQQ hPP hp
    rwa [hQQ, hPP, Real.norm_of_nonneg (hP₀ p)]
  choose hn hNorm using fun n => fit (contract_weightedPlane_measurable (hStage n).1) (hFD n)
  obtain ⟨hf, _⟩ := fit (contract_weightedPlane_measurable hLimit.1) hGD
  let hg := hf.mono hLimit.1.aestronglyMeasurable (ae_of_all _ (contract_le_weightedPlane_norm G))
  have hBare (n : ℕ) : MemLp (F n) 2 volume :=
    (hn n).mono (hStage n).1.aestronglyMeasurable (ae_of_all _ (contract_le_weightedPlane_norm (F n)))
  refine ⟨fun n => (hStage n).1, hLimit.1, hBare, hn, hf, hg, ?_,
    fun n => (hNorm n).trans (le_max_left D₁ D₂), ?_⟩
  · have hSq : Integrable (fun p => (2 * (B * P p))^2) volume := by
      have hD := (hP.const_mul B).const_mul 2
      exact (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
    refine dominatedL2_tendsto hSq (fun n => ?_) ?_
    · filter_upwards [(hn n).coeFn_toLp, hf.coeFn_toLp, hFD n, hGD] with p hp hq hN hG
      rw [hp, hq, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hN hG)
    · filter_upwards [ae_all_iff.2 (fun n => (hn n).coeFn_toLp), hf.coeFn_toLp] with p hp hq
      rw [hq]
      have h := labSplitWickContract_tendsto (c := c) hC hlog hzero hK R h hh hClose i j s t e b a p
      have hPoint : Tendsto (fun n => weightedPlane (F n) p) atTop (𝓝 (weightedPlane G p)) :=
        (((h.const_mul (labSplitTimeFactor R ρ (ω p) * X p)).mul_const
          (removalWeight p.1 : ℂ)).mul_const (removalWeight p.2 : ℂ))
      exact hPoint.congr fun n => (hp n).symm
  · intro he
    have hSign : ‖labSplitLegSign e‖ = 1 := by cases e <;> simp [labSplitLegSign]
    have hFreq (p : MomentumPair) : ‖ω p‖ = ‖p.1‖ + ‖p.2‖ := by
      dsimp only [ω]
      rw [← he, ← mul_add, norm_mul, hSign, one_mul,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hDecay := labSplitTimeDecayConstant_nonneg R
    have hSame (p : MomentumPair) : ‖G p‖ ≤
        A * labSplitTimeDecayConstant R / (1 + ρ * (‖p.1‖ + ‖p.2‖))^6 := by
      have ht := labSplitTimeFactor_decay R hρ (ω p)
      rw [hFreq p] at ht
      exact ((hLimit.2 p).1.trans (mul_le_mul_of_nonneg_right ht hA)).trans_eq (by ring)
    exact (contractTime_norm_le hg hρ (mul_nonneg hA hDecay) hSame).trans
      (mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) (by positivity))

end QG.Scalar.Fields

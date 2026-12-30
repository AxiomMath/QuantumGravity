import QG.Scalar.Dynamics.Einstein.Fluctuations.DilatedPlane
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Integration.Propagation.RegisteredComovingDual
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-! Weighted comoving drift for the exact large-kick displacement. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Removal
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private bounded_weight_realSection pairAmp_self_integral
  from QG.Scalar.Integration.Propagation.RegisteredComovingDual
open private tensor tensor_mem tensor_sq from QG.Boson.PlaneSquare
open private integral_mul_le_sqrt from QG.Boson.TripleBound
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private shiftAmp_dilate' from QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondShift
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private response_weightAmp_add response_normAmp_add from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

set_option autoImplicit false

private theorem joint_drift_weight_one_le (m : ℕ) (k : Space3) : 1 ≤ jointLabelWeight m k :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg k))

private theorem joint_drift_weighted_dual (m : ℕ) (w : realFrameSpace) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u d : realFrameSpace,
      frameRep d =ᵐ[volume] weightAmp (jointLabelWeight m) (frameRep u) →
      |⟪w, d⟫_ℝ| ≤ C * ‖u‖) :
    Amplitude (weightAmp (jointLabelWeight m) (configuration w)) ∧
      normAmp (weightAmp (jointLabelWeight m) (configuration w)) ≤ C := by
  classical
  let χ := jointLabelWeight m
  let E (N : ℕ) : Set Space3 := {k | χ k ≤ (N : ℝ)}
  let t (N : ℕ) := (E N).indicator χ
  let f := weightAmp χ (configuration w)
  have hχ : Measurable χ := by unfold χ jointLabelWeight; fun_prop
  have hχ₀ (k : Space3) : 0 ≤ χ k :=
    zero_le_one.trans (joint_drift_weight_one_le m k)
  have hE (N : ℕ) : MeasurableSet (E N) := measurableSet_le hχ measurable_const
  have ht (N : ℕ) : Measurable (t N) := hχ.indicator (hE N)
  have ht_even (N : ℕ) (k : Space3) : t N (-k) = t N k := by
    have hk : χ (-k) = χ k := by simp only [χ, jointLabelWeight, norm_neg]
    by_cases he : k ∈ E N
    · have hneg : -k ∈ E N := by simpa only [E, mem_ofPred_eq, hk] using he
      simp only [t, indicator_of_mem he, indicator_of_mem hneg, hk]
    · have hneg : -k ∉ E N := by simpa only [E, mem_ofPred_eq, hk] using he
      simp only [t, indicator_of_notMem he, indicator_of_notMem hneg]
  have ht_bound (N : ℕ) (k : Space3) : |t N k| ≤ (N : ℝ) := by
    by_cases hk : k ∈ E N
    · simpa only [t, indicator_of_mem hk, abs_of_nonneg (hχ₀ k)] using
        (show χ k ≤ (N : ℝ) from hk)
    · simp only [t, indicator_of_notMem hk, abs_zero, Nat.cast_nonneg]
  have hsq₀ (g : Amp) (k : Space3) : 0 ≤ ScalarModel.sq g k :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htest (N : ℕ) : Integrable ((E N).indicator (ScalarModel.sq f)) ∧
      (∫ k, (E N).indicator (ScalarModel.sq f) k) ≤ C ^ 2 := by
    let g := weightAmp (t N) (frameRep w)
    let b := weightAmp (fun k => t N k ^ 2) (frameRep w)
    have hg : RealSection g :=
      bounded_weight_realSection (frameRep_real w) (ht N) (ht_even N)
        (Nat.cast_nonneg N) (ht_bound N)
    have hb : RealSection b := by
      refine bounded_weight_realSection (frameRep_real w) ((ht N).pow_const 2)
        (fun k => congrArg (fun x : ℝ => x ^ 2) (ht_even N k))
        (sq_nonneg (N : ℝ)) (fun k => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by
        simpa only [abs_of_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg N)] using ht_bound N k)
    let u := realFrameOfAmp g hg
    let d := realFrameOfAmp b hb
    have hu : frameRep u =ᵐ[volume] g := realFrameOfAmp_rep _ _
    have hd : frameRep d =ᵐ[volume] b := realFrameOfAmp_rep _ _
    have hgraph : frameRep d =ᵐ[volume] weightAmp χ (frameRep u) := by
      filter_upwards [hu, hd] with k hku hkd
      rw [hkd]
      funext a
      by_cases hk : k ∈ E N
      · simp only [g, b, weightAmp, hku, t, indicator_of_mem hk, Pi.smul_apply, smul_eq_mul,
          pow_two, Complex.ofReal_mul, mul_assoc]
      · simp [g, b, weightAmp, hku, t, hk]
    have hpair : pairAmp (frameRep w) b = pairAmp g g := by
      apply integral_congr_ae
      refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
      simp only [g, b, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow,
        map_mul, Complex.conj_ofReal]
      ring
    have hinner : ⟪w, d⟫_ℝ = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, realFrame_inner_rep w d, realFrame_inner_rep u u,
        realFrame_pair_congr EventuallyEq.rfl hd, realFrame_pair_congr hu hu, hpair]
    have hnorm : ‖u‖ ≤ C := by
      have htest := h u d hgraph
      rw [hinner, abs_of_nonneg (sq_nonneg _)] at htest
      by_cases hz : ‖u‖ = 0
      · simpa only [hz] using hC
      · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htest)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    have hsq : ScalarModel.sq g = (E N).indicator (ScalarModel.sq f) := by
      funext k
      by_cases hk : k ∈ E N
      · rw [indicator_of_mem hk]
        apply Finset.sum_congr rfl
        intro a _
        have hcfg : ‖configuration w k a‖ = ‖frameRep w k a‖ := by
          by_cases ha : a = sc <;> simp [configuration, undoScalar, ha]
        simp only [f, g, weightAmp, t, indicator_of_mem hk, Pi.smul_apply, norm_smul, hcfg]
      · simp [g, t, hk, weightAmp, ScalarModel.sq]
    refine ⟨?_, ?_⟩
    · rw [← hsq]
      exact integrable_finsetSum _ fun a _ => (hg.1.1 a).integrable_norm_pow (by decide)
    calc
      (∫ k, (E N).indicator (ScalarModel.sq f) k) = ‖u‖ ^ 2 := by
        rw [← hsq, ← pairAmp_self_integral, ← real_inner_self_eq_norm_sq,
          realFrame_inner_rep, realFrame_pair_congr hu hu]
      _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hf_meas (a : Component) : AEStronglyMeasurable (fun k => f k a) volume :=
    hχ.complex_ofReal.aestronglyMeasurable.mul ((config_valid w).1 a).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (ScalarModel.sq f) volume := by
    convert Finset.aestronglyMeasurable_sum Finset.univ
      (fun a _ => (hf_meas a).norm.pow 2) using 1
    funext k
    simp only [ScalarModel.sq, Finset.sum_apply, Pi.pow_apply]
  let F (N : ℕ) (k : Space3) := ENNReal.ofReal ((E N).indicator (ScalarModel.sq f) k)
  have hF (N : ℕ) : AEMeasurable (F N) volume :=
    (hmeas.indicator (hE N)).aemeasurable.ennreal_ofReal
  have hFmono : ∀ᵐ k ∂volume, Monotone (fun N => F N k) := ae_of_all _ fun k i j hij => by
    by_cases hi : k ∈ E i
    · have hj : k ∈ E j := (show χ k ≤ (i : ℝ) from hi).trans (Nat.cast_le.mpr hij)
      simp only [F, indicator_of_mem hi, indicator_of_mem hj, le_refl]
    · simp only [F, indicator_of_notMem hi, ENNReal.ofReal_zero, zero_le]
  have hsup (k : Space3) : (⨆ N, F N k) = ENNReal.ofReal (ScalarModel.sq f k) := by
    apply le_antisymm
    · apply iSup_le
      intro N
      by_cases hk : k ∈ E N <;> simp [F, hk]
    · obtain ⟨N, hN⟩ := exists_nat_gt (χ k)
      have hk : k ∈ E N := hN.le
      exact le_iSup_of_le N (by simp only [F, indicator_of_mem hk, le_refl])
  have hFin : (∫⁻ k, ENNReal.ofReal (ScalarModel.sq f k)) ≤ ENNReal.ofReal (C ^ 2) := by
    simp_rw [← hsup]
    rw [lintegral_iSup' hF hFmono]
    apply iSup_le
    intro N
    have hnonneg : 0 ≤ᵐ[volume] (E N).indicator (ScalarModel.sq f) :=
      ae_of_all _ fun k => by
        by_cases hk : k ∈ E N <;> simp [hk, hsq₀]
    change (∫⁻ k, ENNReal.ofReal ((E N).indicator (ScalarModel.sq f) k)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (htest N).1 hnonneg]
    exact ENNReal.ofReal_le_ofReal (htest N).2
  have hInt : Integrable (ScalarModel.sq f) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas (ae_of_all _ (hsq₀ f))).mp
      (hFin.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (hf_meas a)).2
    refine hInt.mono' ((hf_meas a).norm.pow 2) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun b _ => sq_nonneg ‖f k b‖) (Finset.mem_univ a)
  · filter_upwards [(config_valid w).2] with k hk using screen_smul (χ k : ℂ) hk
  · have hle : (∫ k, ScalarModel.sq f k) ≤ C ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (hsq₀ f))] at hFin
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hFin
    change normAmp f ≤ C
    rw [normAmp, pairAmp_self_integral]
    exact (Real.sqrt_le_iff).2 ⟨hC, hle⟩

private theorem joint_drift_undilated_shift {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (m : ℕ) (hw : Amplitude (weightAmp (jointLabelWeight m) f)) :
    let z := dilate L⁻¹ (frameRep (shift (dilate L f)))
    Amplitude (weightAmp (jointLabelWeight m) z) ∧
      normAmp (weightAmp (jointLabelWeight m) z) ≤ 2 * normAmp (weightAmp (jointLabelWeight m) f) := by
  dsimp only
  have he := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
  rw [shiftAmp_dilate', show dilate L⁻¹ (dilate L (shiftAmp f)) = shiftAmp f by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (shiftAmp f)] at he
  have hW : weightAmp (jointLabelWeight m) (dilate L⁻¹ (frameRep (shift (dilate L f)))) =ᵐ[volume]
      weightAmp (jointLabelWeight m) (frameRep (shift f)) :=
    (he.trans (shift_rep hf).symm).mono fun k hk => by simp only [weightAmp, hk]
  obtain ⟨hValid, hNorm⟩ := weighted_shift_bound (jointLabelWeight m)
    (fun k => by simp [jointLabelWeight]) hf hw
  exact ⟨amplitude_congr hW.symm hValid, (norm_congr hW).trans_le hNorm⟩

private theorem joint_drift_pair_bound (m : ℕ) {F : MomentumPair → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : MemLp F 2 volume)
    (hW : MemLp (jointPlaneCost m F) 2 volume)
    (hPrice : (∫ p, ‖jointPlaneCost m F p‖^2) ≤ C^2)
    (u d v : realFrameSpace)
    (hd : frameRep d =ᵐ[volume] weightAmp (jointLabelWeight m) (frameRep u))
    (a b : Component) :
    ‖∫ p, F p * frameRep d p.1 a * frameRep v p.2 b‖ ≤ C * ‖u‖ * ‖v‖ := by
  let W := jointPlaneCost m F
  let T := tensor (fun k => frameRep u k a) (fun k => frameRep v k b)
  let I (p : MomentumPair) := F p * frameRep d p.1 a * frameRep v p.2 b
  have hT : MemLp T 2 volume := tensor_mem ((frameRep_real u).1.1 a) ((frameRep_real v).1.1 b)
  have hIm : AEStronglyMeasurable I volume :=
    (hF.aestronglyMeasurable.mul (((frameRep_real d).1.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)).mul
      (((frameRep_real v).1.1 b).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hPoint : ∀ᵐ p ∂(volume : Measure MomentumPair), ‖I p‖ ≤ ‖W p‖ * ‖T p‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd] with p hp
    have hNonneg (k : Space3) : 0 ≤ jointLabelWeight m k :=
      zero_le_one.trans (joint_drift_weight_one_le m k)
    simp only [I, W, jointPlaneCost, T, tensor, hp, weightAmp, Pi.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (hNonneg _)]
    calc
      _ = ‖F p‖ * jointLabelWeight m p.1 * (‖frameRep u p.1 a‖ * ‖frameRep v p.2 b‖) := by ring
      _ ≤ ‖F p‖ * jointLabelWeight m p.1 * jointLabelWeight m p.2 *
          (‖frameRep u p.1 a‖ * ‖frameRep v p.2 b‖) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (mul_nonneg (norm_nonneg _) (hNonneg _)) (joint_drift_weight_one_le m _)) (by positivity)
  have hM : Integrable (fun p => ‖W p‖ * ‖T p‖) volume := hW.norm.integrable_mul hT.norm
  have hI := hM.mono' hIm hPoint
  have hT₂ : (∫ p, ‖T p‖^2) ≤ (‖u‖ * ‖v‖)^2 := by
    dsimp only [T]
    rw [tensor_sq, mul_pow]
    refine mul_le_mul ?_ ?_ (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    · rw [← frame_normAmp u]
      exact component_sq_le a (frameRep_real u).1
    · rw [← frame_normAmp v]
      exact component_sq_le b (frameRep_real v).1
  calc
    _ ≤ ∫ p, ‖I p‖ := norm_integral_le_integral_norm I
    _ ≤ ∫ p, ‖W p‖ * ‖T p‖ := integral_mono_ae hI.norm hM hPoint
    _ ≤ Real.sqrt (∫ p, ‖W p‖^2) * Real.sqrt (∫ p, ‖T p‖^2) :=
      integral_mul_le_sqrt hW.norm hT.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ C * (‖u‖ * ‖v‖) :=
      mul_le_mul (by simpa only [Real.sqrt_sq hC] using Real.sqrt_le_sqrt hPrice)
        (by simpa only [Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))] using
          Real.sqrt_le_sqrt hT₂) (Real.sqrt_nonneg _) hC
    _ = _ := by ring

private theorem joint_drift_bare_norm {g : Amp} (hg : Amplitude g) (m : ℕ)
    (hw : Amplitude (weightAmp (jointLabelWeight m) g)) :
    normAmp g ≤ normAmp (weightAmp (jointLabelWeight m) g) := by
  apply normAmp_le_of_component_le hg hw
  intro k i
  change ‖g k i‖ ≤ ‖(jointLabelWeight m k : ℂ) * g k i‖
  have hW := joint_drift_weight_one_le m k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hW)]
  exact le_mul_of_one_le_left (norm_nonneg _) hW

set_option maxHeartbeats 1000000 in
/-- The exact large-kick center carries every fixed polynomial label weight,
with a quadratic correction at an arbitrarily small dilation loss. -/
theorem joint_dilated_center {c : Constants} (A : Shear c) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (jointLabelWeight m) f) →
      Amplitude (weightAmp (jointLabelWeight (2*m+2)) f) →
      let F := responseLargeKickCenterLabel A (zero_lt_one.trans_le hL) f
      Amplitude (weightAmp (jointLabelWeight m) F) ∧
      normAmp (weightAmp (jointLabelWeight m) F) ≤
        normAmp (weightAmp (jointLabelWeight m) f) +
          C * L^ε * normAmp (weightAmp (jointLabelWeight (2*m+2)) f)^2 := by
  classical
  obtain ⟨J, K, hJ, hKm, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  obtain ⟨C, hC, hPlanes⟩ := joint_dilated_plane A.cut hJ hε m
  let T := (Fintype.card (Spins 3) : ℝ)
  have hT : 0 < T := by
    dsimp only [T]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Spins 3))
  have hc : 0 < c.hbar := c.quantum
  have hFactor : 0 ≤ 3 / c.hbar := by positivity
  let B := (3 / c.hbar) * T * (4 * C)
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro L hL f hf hSmall hLarge F
  have hLp := zero_lt_one.trans_le hL
  let U := dilationFrame hLp
  let g := (L : ℂ) • f
  let d := shift (dilate L g)
  let v := U.symm d
  let q := U.symm ((A.form d).drift (-1 / c.hbar))
  let a := dilate L⁻¹ (frameRep d)
  let n := normAmp (weightAmp (jointLabelWeight (2*m+2)) f)
  let V := 2 * (L * n)
  let D := C * (L^ε / L) * V
  let P := (3 / c.hbar) * (T * (D * V))
  have hV : 0 ≤ V := by dsimp only [V]; positivity [show 0 ≤ n from Real.sqrt_nonneg _]
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hg : Amplitude g := amplitude_smul _ hf
  have hgW : Amplitude (weightAmp (jointLabelWeight (2*m+2)) g) := by
    dsimp only [g]
    rw [weighted_amp_smul]
    exact amplitude_smul _ hLarge
  have hgNorm : normAmp (weightAmp (jointLabelWeight (2*m+2)) g) = L * n := by
    dsimp only [g, n]
    rw [weighted_amp_smul, normAmp_smul_eq hLarge, Complex.norm_real, Real.norm_of_nonneg hLp.le]
  have ha : Amplitude a := dilate_valid (inv_pos.mpr hLp) (frameRep_real d).1
  obtain ⟨haW, haNorm⟩ := joint_drift_undilated_shift hLp hg (2*m+2) hgW
  change normAmp (weightAmp (jointLabelWeight (2*m+2)) a) ≤
    2 * normAmp (weightAmp (jointLabelWeight (2*m+2)) g) at haNorm
  rw [hgNorm] at haNorm
  have hvNorm : ‖v‖ ≤ V := by
    rw [show ‖v‖ = ‖d‖ from U.symm.norm_map d]
    refine (shift_bound (dilate_valid hLp hg)).trans ?_
    change 2 * normAmp (dilate L g) ≤ 2 * (L * n)
    rw [show normAmp (dilate L g) = normAmp g by simp only [normAmp, dilate_pair hLp], ← hgNorm]
    exact mul_le_mul_of_nonneg_left (joint_drift_bare_norm hg (2*m+2) hgW) (by norm_num)
  let G (i : Spins 3) := firstLeg (i 0) (rareReturn_dilatedShell L (fun k => K k i)) a
  have hG (i : Spins 3) : MemLp (G i) 2 volume ∧ MemLp (jointPlaneCost m (G i)) 2 volume ∧
      (∫ p, ‖jointPlaneCost m (G i) p‖^2) ≤ D^2 := by
    obtain ⟨hG₀, hG₁, hGN⟩ := hPlanes (hKm i) (fun k => hRatio k i)
      (fun k => hZero k i) hL (i 0) ha haW
    refine ⟨hG₀, hG₁, hGN.trans ?_⟩
    have ha₀ : 0 ≤ normAmp (weightAmp (jointLabelWeight (2*m+2)) a) := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left haNorm (by positivity)) 2
  have hEvalPlane (e : realFrameSpace) :
      A.A d d (U e) = ∑ i : Spins 3,
        (∫ p, G i p * frameRep e p.1 (i 1) * frameRep v p.2 (i 2)).re := by
    calc
      _ = A.A d (U e) (U v) := (A.swap₂ d d (U e)).trans
        (congrArg (A.A d (U e)) (U.apply_symm_apply d).symm)
      _ = _ := by
        rw [hEval, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => congrArg Complex.re
          (rareReturn_dilated_pair_symbol hLp (fun k => K k i) (i 0) (i 1) (i 2) (frameRep d) e v)
  have hInner (e : realFrameSpace) : ⟪q,e⟫_ℝ = (3 / c.hbar) * A.A d d (U e) := by
    calc
      _ = ⟪U q, U e⟫_ℝ := (U.inner_map_map q e).symm
      _ = ⟪(A.form d).drift (-1 / c.hbar), U e⟫_ℝ :=
        congrArg (fun w : realFrameSpace => ⟪w, U e⟫_ℝ) (U.apply_symm_apply _)
      _ = _ := by
        let R : realFrameSpace →L[ℝ] ℝ := (A.form d).L
        change ⟪(-(-1 / c.hbar)) • riesz R, U e⟫_ℝ = _
        calc
          _ = (-(-1 / c.hbar)) * ⟪riesz R, U e⟫_ℝ :=
            real_inner_smul_left (riesz R) (U e) _
          _ = (-(-1 / c.hbar)) * R (U e) :=
            congrArg ((-(-1 / c.hbar)) * ·) (riesz_apply R (U e))
          _ = (-(-1 / c.hbar)) * (3 * A.A d d (U e)) :=
            congrArg ((-(-1 / c.hbar)) * ·) (A.form_L d (U e))
          _ = _ := by ring
  have hTest (u e : realFrameSpace)
      (he : frameRep e =ᵐ[volume] weightAmp (jointLabelWeight m) (frameRep u)) :
      |⟪q,e⟫_ℝ| ≤ P * ‖u‖ := by
    rw [hInner, hEvalPlane, abs_mul, abs_of_nonneg hFactor]
    have hSum :
        |∑ i : Spins 3, (∫ p, G i p * frameRep e p.1 (i 1) * frameRep v p.2 (i 2)).re| ≤
          T * (D * ‖u‖ * V) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Spins 3, D * ‖u‖ * V := by
          refine Finset.sum_le_sum fun i _ => (Complex.abs_re_le_norm _).trans ?_
          have hi := hG i
          exact (joint_drift_pair_bound m hD hi.1 hi.2.1 hi.2.2 u e v he (i 1) (i 2)).trans
            (mul_le_mul_of_nonneg_left hvNorm (by positivity))
        _ = _ := by simp [T, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hSum hFactor).trans_eq (by dsimp only [P]; ring)
  obtain ⟨hqW, hqNorm⟩ := joint_drift_weighted_dual m q (show 0 ≤ P by dsimp only [P]; positivity) hTest
  let W := weightAmp (jointLabelWeight m) (configuration q)
  have hCenter : weightAmp (jointLabelWeight m) F =
      weightAmp (jointLabelWeight m) f + (L⁻¹ : ℂ) • W := by
    change weightAmp (jointLabelWeight m) (f + (L⁻¹ : ℂ) • configuration q) = _
    rw [response_weightAmp_add, weighted_amp_smul]
  have hDriftAmp : Amplitude ((L⁻¹ : ℂ) • W) := amplitude_smul _ hqW
  rw [hCenter]
  refine ⟨amplitude_add hSmall hDriftAmp, (response_normAmp_add hSmall hDriftAmp).trans ?_⟩
  apply add_le_add (le_refl _)
  rw [normAmp_smul_eq hqW, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hLp.le)]
  refine (mul_le_mul_of_nonneg_left hqNorm (inv_nonneg.mpr hLp.le)).trans_eq ?_
  dsimp only [P, D, V, B]
  field_simp [hLp.ne', hc.ne']
  ring

end QG.Scalar.Dynamics.Einstein

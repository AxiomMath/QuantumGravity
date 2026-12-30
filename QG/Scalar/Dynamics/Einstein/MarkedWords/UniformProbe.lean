import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-! Uniform mixed graph bounds for the literal marked probe on the original cut. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Boson.Removal QG.Spectral Recognition
open private clipSpectrum clipSpectrum_nonnegative clipSpectrum_core clipMomentGraph_iff
  clip clipBound clip_le_bound clipInverse_waves clip_scalar_ratios
  from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel
open private J_meas J_pos raw_inverse_ae firstEnergy secondEnergy regularized conjugated
  from QG.Boson.Removal.GraphBounds
open private response_active_majorant responseActive_weight responseMomentPower_pos
  from QG.Scalar.Fields.Probes.Moments.ResponseWeightedNormal
open private response_homogeneous_shear_supported from QG.Scalar.Fields.Probes.Moments.ResponseDilatedShearSuffix
open private response_pairLift_support from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShearSuffix
open private response_plane_unweight from QG.Scalar.Fields.Probes.Moments.ResponseIncomingShear
open private phasedPlane legValue phasedPlane_eval from QG.Boson.Removal.Pair
open private realPlane_memLp realPlane_support from QG.Boson.Removal.Pair.Plane
open private integral_firstLeg firstLeg_support from QG.Boson.Removal.Spin
open private quadratic_difference from QG.Boson.Removal.Quadratic

open private response_moment_two_displacement_on_first response_clipped_weight_valid
  from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentDisplacement
open private response_moment_graph_spectral responseMomentMultiplier_measurable
  from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private response_twist_as_quadratic from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentTwist
open private ResponseCutMixedBound.mono ResponseCutMixedBound.sub
  from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : Hilbert} {c : Constants} {x : Realized c}

private def uniformProbeClipPrice : ℝ := 9 * ((1 + 2 * clipBound) * responseEdgeFactor ^ 2)

/-- The inverse clipped graph realization retains the norm of the active kernel. -/
private theorem uniformProbe_clip_kernel (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    {K : Modes d × Modes e → ℂ}
    (hK : MemLp K 2 ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => symbol K (configuration u) (configuration v))
      (uniformProbeClipPrice * Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e))) := by
  let G := graphInverse (clipSpectrum S)
  let C := 1 + 2 * clipBound
  let D₀ (p : Modes d × Modes e) := ((responseEdgeFactor ^ (d + e) : ℝ) : ℂ) * responseWeightedModes K p
  let D (p : Modes d × Modes e) := (C : ℂ) * D₀ p
  let MT := regularized clip K
  let MU := conjugated clip 1 K
  let MQ : Removal.Kernel d e := fun _ p =>
    K p.1 * ((firstEnergy clip p ^ (1 : ℕ) / secondEnergy clip p ^ (1 : ℕ) - 1 : ℝ) : ℂ)
  let P (n : ℕ) := (Modes d × Modes e) × Modes n
  let μ (n : ℕ) := ((dm d).prod (dm e)).prod (dm n)
  let A (n : ℕ) : P n → ℝ := firstEnergy clip
  let B (n : ℕ) : P n → ℝ := secondEnergy clip
  have hD : MemLp D 2 ((dm d).prod (dm e)) := (hW.const_mul _).const_mul _
  have hA (n : ℕ) (p : P n) : 0 < A n p := J_pos responseRemovalLeg_nonneg _
  have hB (n : ℕ) (p : P n) : 0 < B n p := J_pos responseRemovalLeg_nonneg _
  have hAm (n : ℕ) : Measurable (A n) :=
    (J_meas responseRemovalLeg_measurable _).comp
      ((join_preserving d n).measurable.comp (measurable_fst.fst.prodMk measurable_snd))
  have hBm (n : ℕ) : Measurable (B n) :=
    (J_meas responseRemovalLeg_measurable _).comp
      ((join_preserving e n).measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have hMeas (n : ℕ) {q : P n → ℝ} (hq : Measurable q) :
      AEStronglyMeasurable (fun p => K p.1 * (q p : ℂ)) (μ n) :=
    hK.aestronglyMeasurable.comp_fst.mul
      (Complex.continuous_ofReal.measurable.comp hq).aestronglyMeasurable
  have hb (n : ℕ) {q : P n → ℝ} (hq : ∀ p, |q p| ≤ C / J clip p.2) :
      ∀ᵐ p ∂μ n, ‖K p.1 * (q p : ℂ)‖ ≤ ‖D p.1‖ * weight clip p.1.1 p.2 * weight clip p.1.2 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (response_active_majorant hSupport)] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht := J_pos responseRemovalLeg_nonneg p.2
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine (mul_le_mul_of_nonneg_left (hq p) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hp (div_nonneg hC ht.le)).trans_eq ?_)
    have hn : ‖D p.1‖ = C * ‖D₀ p.1‖ := by
      dsimp only [D]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    have hProd : responseMomentPower d p.2 * responseMomentPower e p.2 = J clip p.2 := by
      unfold responseMomentPower
      rw [← Real.sqrt_mul (pow_nonneg ht.le d), ← pow_add, h, Real.sqrt_sq ht.le]
    change ‖D₀ p.1‖ * _ * _ * (C / J clip p.2) =
      ‖D p.1‖ * weight clip p.1.1 p.2 * weight clip p.1.2 p.2
    rw [hn, ← responseActive_weight, ← responseActive_weight, ← hProd]
    field_simp [(responseMomentPower_pos d p.2).ne', (responseMomentPower_pos e p.2).ne']
  have hd : d ≤ 2 := by omega
  have he : e ≤ 2 := by omega
  have hMT (n : ℕ) : AEStronglyMeasurable (MT n) (μ n) :=
    hMeas n (measurable_const.div (hBm n))
  have hbT (n : ℕ) : ∀ᵐ p ∂μ n, ‖MT n p‖ ≤
      ‖D p.1‖ * weight clip p.1.1 p.2 * weight clip p.1.2 p.2 := hb n fun p => by
    rw [abs_of_nonneg (div_nonneg zero_le_one (hB n p).le)]
    exact (clip_scalar_ratios h p.1.1 p.1.2 p.2).1
  obtain ⟨T, hTn, hT⟩ := bounded_form (M := MT) S hd he responseRemovalLeg_nonneg
    responseRemovalLeg_measurable hD hMT hbT
  obtain ⟨U, hUn, hU⟩ := bounded_form (M := MU) S hd he responseRemovalLeg_nonneg
    responseRemovalLeg_measurable hD
    (fun n => hMeas n (((hAm n).pow_const 1).div ((hBm n).pow_const (1 + 1)))) (fun n =>
      hb n fun p => by
        rw [pow_one, abs_of_nonneg (div_nonneg (hA n p).le (sq_nonneg _))]
        exact (clip_scalar_ratios h p.1.1 p.1.2 p.2).2.1)
  obtain ⟨Q, hQn, hQ⟩ := bounded_form (M := MQ) S hd he responseRemovalLeg_nonneg
    responseRemovalLeg_measurable hD
    (fun n => hMeas n ((((hAm n).pow_const 1).div ((hBm n).pow_const 1)).sub measurable_const))
    (fun n => hb n fun p => by
      simp only [pow_one]
      exact (clip_scalar_ratios h p.1.1 p.1.2 p.2).2.2)
  let M := 9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))
  have hG : ∀ m, IsSelfAdjoint (G m) := graphInverse_self (clipSpectrum_nonnegative S)
  have hAdj (z v : H.E) : ⟪z,G 1 v⟫_ℂ = ⟪G 1 z,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, (hG 1).adjoint_eq]
  have hw := clipInverse_waves S
  have hrawL (n : ℕ) (z : H.E) :=
    (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 1 d n z)
  have hrawR (n : ℕ) (v : H.E) :=
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 1 e n v)
  have hpair (v w : H.E) : ⟪v,T w⟫_ℂ = normal S K v (G 1 w) := by
    rw [hT, Removal.form, Removal.normal]
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [hrawR n w] with p hp
    simp only [G, MT, entry, regularized, hp, pow_one, one_div, Complex.ofReal_inv, secondEnergy]
    ring
  let J₀ := C * responseEdgeFactor ^ 2
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀, C]; positivity
  have hNorm (p : Modes d × Modes e) : ‖D p‖ = J₀ * ‖responseWeightedModes K p‖ := by
    dsimp only [D, D₀, J₀]
    rw [h, norm_mul, norm_mul, Complex.norm_of_nonneg (by dsimp [C]; positivity),
      Complex.norm_of_nonneg (sq_nonneg _), mul_assoc]
  have hPrice : M = uniformProbeClipPrice *
      Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e)) := by
    dsimp only [M, uniformProbeClipPrice]
    simp_rw [hNorm, mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg J₀), Real.sqrt_sq hJ₀]
    dsimp only [J₀, C]
    ring
  rw [← hPrice]
  refine ⟨T, U, Q, hTn, hUn, hQn, ?_, ?_, ?_⟩
  · intro u v w hv
    rw [hpair, hv, normal_coherent S hK (config_valid u) (config_valid v)]
    rfl
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [hAdj, hT, hU]
    unfold Removal.form
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [hrawL n z, hrawR n v] with p hp hq
    simp only [G, MT, MU, regularized, conjugated, hp, hq, map_mul, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, pow_one, firstEnergy, secondEnergy]
    have ha := Complex.ofReal_ne_zero.mpr (hA n p).ne'
    change ((J clip (join p.1.1 p.2) : ℝ) : ℂ) ≠ 0 at ha
    field_simp [ha]
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [inner_sub_right, hAdj z (T v), hAdj z (Q (G 1 v)), hT, hT, hQ]
    have hInts := form_integrable_summable S hd he responseRemovalLeg_nonneg
      responseRemovalLeg_measurable hD hMT hbT
    have hl := hInts z (G 1 v)
    have hr := hInts (G 1 z) v
    unfold Removal.form
    rw [← hl.2.of_norm.tsum_sub hr.2.of_norm]
    apply tsum_congr
    intro n
    rw [← integral_sub (hl.1 n) (hr.1 n)]
    apply integral_congr_ae
    filter_upwards [hrawL n z, hrawR n v] with p hp hq
    simp only [G, MT, MQ, regularized, hp, hq, map_mul, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub,
      pow_one, firstEnergy, secondEnergy]
    have ha := Complex.ofReal_ne_zero.mpr (hA n p).ne'
    have hb := Complex.ofReal_ne_zero.mpr (hB n p).ne'
    change ((J clip (join p.1.1 p.2) : ℝ) : ℂ) ≠ 0 at ha
    change ((J clip (join p.1.2 p.2) : ℝ) : ℂ) ≠ 0 at hb
    field_simp [ha, hb]

private theorem uniformProbe_clip_reflected (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    (r t : Bool) (a b : Component) {F : MomentumPair → ℂ}
    (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) :
    Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => symbol (pairLift h a b (phasedPlane r t a b F))
        (configuration u) (configuration v))
      (uniformProbeClipPrice * Real.sqrt (∫ p, ‖responseWeightedPlane F p‖ ^ 2)) := by
  have hP (p : MomentumPair) (hp : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖) : phasedPlane r t a b F p = 0 := by
    have hp' : 2 < ‖(reflectPair r t p).1‖ ∨ 2 < ‖(reflectPair r t p).2‖ := by
      simpa only [reflectPair_apply, norm_reflectLeg] using hp
    simp only [phasedPlane, realPlane_support hs _ hp', zero_mul]
  obtain ⟨hW, hNorm⟩ := response_weighted_pairLift h r t a b hF
  have hK := pairLift_memLp h a b ((((realPlane_memLp (response_plane_unweight hF hs)).comp_measurePreserving
    (reflectPair_preserving r t)).mul_const (legPhase r a)).mul_const (legPhase t b))
  exact (uniformProbe_clip_kernel S h hK (response_pairLift_support h a b hP) hW).mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNorm) (by unfold uniformProbeClipPrice; positivity))

private theorem uniformProbe_clip_spin (S : Sectors H) (a b : Component) {F : MomentumPair → ℂ}
    (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) :
    let q (u v : realFrameSpace) : ℂ :=
      ((∫ p, F p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ)
    Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => q u u - 2 * q u v + q v v)
      (4 * uniformProbeClipPrice * Real.sqrt (∫ p, ‖responseWeightedPlane F p‖ ^ 2)) := by
  intro q
  have h₂₀ := uniformProbe_clip_reflected S (rfl : 2 + 0 = 2) true true a b hF hs
  have h₁₁ := uniformProbe_clip_reflected S (rfl : 1 + 1 = 2) true false a b hF hs
  have h₀₂ := uniformProbe_clip_reflected S (rfl : 0 + 2 = 2) false false a b hF hs
  have hPlain := response_plane_unweight hF hs
  have e₂₀ (u v : realFrameSpace) : symbol (pairLift (rfl : 2 + 0 = 2) a b (phasedPlane true true a b F))
      (configuration u) (configuration v) = q u u := by
    simp_rw [symbol_pairLift, pairJoin_symm_20]
    simpa [q, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval true true a b hPlain u u
  have e₁₁ (u v : realFrameSpace) : symbol (pairLift (rfl : 1 + 1 = 2) a b (phasedPlane true false a b F))
      (configuration u) (configuration v) = q u v := by
    simp_rw [symbol_pairLift, pairJoin_symm_11]
    simpa [q, legValue, modeProd, Fin.prod_univ_one] using phasedPlane_eval true false a b hPlain u v
  have e₀₂ (u v : realFrameSpace) : symbol (pairLift (rfl : 0 + 2 = 2) a b (phasedPlane false false a b F))
      (configuration u) (configuration v) = q v v := by
    simp_rw [symbol_pairLift, pairJoin_symm_02]
    simpa [q, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval false false a b hPlain v v
  convert (h₂₀.add (h₁₁.smul (-2))).add h₀₂ using 1
  · funext u v
    rw [e₂₀, e₁₁, e₀₂]
    ring
  · simp only [norm_neg, Complex.norm_ofNat]
    ring

private theorem uniformProbe_quadratic_moment (S : Sectors H) (a : Shear c) (B : WhiteBasis) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp responseContractedWeight f) → ∀ t : ℝ,
      ∀ {v y : H.E}, ResponseMomentGraph S 2 v y →
      ∃ q, ResponseMomentGraph S 2 ((a.form (shift f)).quadraticPart.action S B t v) q ∧
        ‖q‖ ≤ Real.exp (C * normAmp (weightAmp responseContractedWeight f) * |t|) * ‖y‖ := by
  obtain ⟨D, hD, hShear⟩ := response_homogeneous_shear_supported c
  obtain ⟨K, hK, hEq, hW⟩ := hShear a
  let P₀ := 4 * uniformProbeClipPrice * Real.sqrt D
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀, uniformProbeClipPrice]; positivity
  refine ⟨3 * (Fintype.card (Spins 3) : ℝ) * P₀, by positivity, ?_⟩
  intro f hf hw t v y hy
  let P := (a.form (shift f)).quadraticPart
  let M := clipSpectrum S
  let q (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ k,
    spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep (shift f)) (frameRep u) (frameRep v) k).re : ℂ)
  let N := normAmp (weightAmp responseContractedWeight f)
  have hEach (i : Spins 3) : Realizes S (graphInverse M) 1
      (fun u v => q i u u - 2 * q i u v + q i v v) (P₀ * N) := by
    have hReal := uniformProbe_clip_spin S (i 1) (i 2) (hW f hf hw i).1
      (firstLeg_support (fun k j => hK k i j) (frameRep (shift f)) (i 0))
    have hi (u v : realFrameSpace) := integral_firstLeg (i 0) (i 1) (i 2)
      (fun k => K k i) (frameRep (shift f)) (frameRep u) (frameRep v)
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hBound := Real.sqrt_le_sqrt (hW f hf hw i).2
    rw [Real.sqrt_mul hD.le, Real.sqrt_sq hN] at hBound
    convert (hReal.mono (B' := P₀ * N) (by
      simpa only [P₀, mul_assoc] using
        mul_le_mul_of_nonneg_left hBound (show 0 ≤ 4 * uniformProbeClipPrice by
          unfold uniformProbeClipPrice; positivity))) using 1
    funext u v
    simp only [q, hi u u, hi u v, hi v v]
  have hSum (u v : realFrameSpace) : ∑ i, q i u v = (a.A (shift f) u v : ℂ) := by
    rw [hEq, Complex.re_sum, Complex.ofReal_sum]
  have hSymbol (u v : realFrameSpace) :
      (P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u) =
      (-3 : ℂ) * ∑ i, (q i u u - 2 * q i u v + q i v v) := by
    simp only [P, WickForm.quadraticPart, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub,
      Shear.form_B, Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hSum]
    have hDiff := quadratic_difference a (shift f) u v
    have hDiff' : (a.A (shift f) (v-u) (v-u) : ℂ) =
        (a.A (shift f) u u : ℂ) - 2 * a.A (shift f) u v + a.A (shift f) v v := by
      exact_mod_cast (show a.A (shift f) (v-u) (v-u) = _ by linarith only [hDiff])
    rw [hDiff']
    ring
  have hR' := (realizes_sum hEach).smul (-3 : ℂ)
  have hE := clipSpectrum_nonnegative S
  obtain ⟨T, _, Q, _, _, hCost, hT, _, hQ⟩ :=
    extend_realization (X := P.stoneSpectrum S B) c.quantum hE (clipSpectrum_core S c.quantum) hR'
      (fun v => by
        obtain ⟨z, hz, hn⟩ := P.coherent_graph S B v
        exact ⟨z, hz, fun u => by rw [hn, hSymbol]⟩)
  have hv := (graphInverse_iff hE 1 v y).mp (by
    simpa only [Nat.cast_one] using (clipMomentGraph_iff S v y).mp hy)
  obtain ⟨z, hz, hzn⟩ := propagate_inverse hE (P.stone_action S B) (P.group S B)
    1 Nat.one_pos T Q hT hQ t y
  rw [← hv] at hz
  refine ⟨z, (clipMomentGraph_iff S _ _).mpr ?_, hzn.trans ?_⟩
  · simpa only [Nat.cast_one] using (graphInverse_iff hE 1 _ _).mpr hz
  · apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg y)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
    simpa only [norm_neg, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc] using hCost


private theorem uniformProbe_clip_norm {f : Amp} (hf : Amplitude f) :
    normAmp (weightAmp responseRemovalLeg f) ≤ clipBound * normAmp f := by
  have hB : 0 ≤ clipBound := by positivity
  rw [← abs_of_nonneg hB, ← normAmp_real_smul _ hf]
  apply normAmp_le_of_component_le (response_clipped_weight_valid hf) (line_valid hf clipBound)
  intro k i
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (responseRemovalLeg_nonneg k), Real.norm_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (clip_le_bound k) (norm_nonneg _)

private theorem uniformProbe_displacement_moment (S : Sectors H) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 1) f) → Amplitude (weightAmp (labelWeight 0) f) →
      ∀ {v z y : H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z → ResponseMomentGraph S 2 v y →
      ∃ q, ResponseMomentGraph S 2 (S.displacement f v) q ∧
        ‖q‖ ≤ ‖y‖ + (C * normAmp (weightAmp (labelWeight 0) f) + clipBound * normAmp f ^ 2) * ‖z‖ := by
  obtain ⟨C, hC, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S 0
  refine ⟨C * clipBound, by positivity, ?_⟩
  intro f hf hf₁ hf₀ v z y hz hy
  let E := (S.fock c.hbar).energy
  let J := inversePower E halfOrder
  let g := Complex.I • weightAmp responseRemovalLeg f
  let a := (pairAmp f (weightAmp responseRemovalLeg f)).re
  have hfq := response_clipped_weight_valid hf
  have hfq₁ := response_clipped_weight_valid hf₁
  have hg : Amplitude g := amplitude_smul _ hfq
  have hgw : Amplitude (weightAmp (labelWeight 0) g) := by
    have he : weightAmp (labelWeight 0) g =
        Complex.I • weightAmp responseRemovalLeg (weightAmp (labelWeight 0) f) := by
      funext k i
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact amplitude_smul _ (response_clipped_weight_valid hf₀)
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  let D := C * normAmp (weightAmp (labelWeight 0) g)
  have hD : 0 ≤ D := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hE := (S.energyScale c.quantum).nonnegative
  have hp : 0 ≤ halfOrder := by norm_num [halfOrder]
  have hex (w : H.E) : ∃ l, Graph X.operator (J w) l ∧ ‖l‖ ≤ D * ‖w‖ := by
    have hw : Graph (E.power halfOrder) (J w) w := (inversePowerGraph hE hp _ _).mpr rfl
    obtain ⟨l, hl, b, hb, hbn⟩ := hLinear 0 le_rfl (by norm_num) hg hgw hX
      (by simpa only [zero_add] using hw)
    rw [← (powerZero E _ _).mp hb] at hbn
    exact ⟨l, hl, hbn⟩
  choose l hl hln using hex
  let T₀ : H.E →ₗ[ℂ] H.E :=
    { toFun := l
      map_add' := fun u v => by
        apply graphUnique (hl (u + v))
        rw [map_add]
        exact graphMem.mpr (X.operator.graph.add_mem (graphMem.mp (hl u)) (graphMem.mp (hl v)))
      map_smul' := fun t u => by
        apply graphUnique (hl (t • u))
        rw [map_smul]
        exact graphMem.mpr (X.operator.graph.smul_mem t (graphMem.mp (hl u))) }
  let T := T₀.mkContinuous D hln
  have hT {u w : H.E} (hw : Graph (E.power halfOrder) u w) : Graph X.operator u (T w) := by
    exact ((inversePowerGraph hE hp _ _).mp hw).symm ▸ hl w
  let U := S.displacement f
  refine ⟨U (y + T z + a • v), ?_, ?_⟩
  · let P (n : ℕ) := E.P (band (powerSymbol 1) n)
    have hP (u : H.E) : Tendsto (fun n => P n u) atTop (𝓝 u) := bandLimit E (powerMeas 1) u
    have hOut : Tendsto (fun n => U (P n y + T (P n z) + a • P n v))
        atTop (𝓝 (U (y + T z + a • v))) :=
      (U.continuous.tendsto _).comp (((hP y).add ((T.continuous.tendsto _).comp (hP z))).add
        ((hP v).const_smul a))
    apply (response_moment_graph_spectral S 2 _ _).mpr
    apply graphLimit (multClosed _ (responseMomentMultiplier_measurable 2))
      ((U.continuous.tendsto _).comp (hP v)) hOut
    exact Eventually.of_forall fun n => (response_moment_graph_spectral S 2 _ _).mp
      (response_moment_two_displacement_on_first S (c := c) hf hf₁ hfq hfq₁ hX
        (cutGraph E (powerMeas 1) v n)
        (response_moment_energy_projection S (bandMeas (powerMeas 1) n) hy)
        (hT (projectionGraph (bandMeas (powerMeas 1) n) (powerMeas halfOrder) hz)))
  · rw [U.norm_map]
    calc
      _ ≤ ‖y‖ + ‖T z‖ + ‖a • v‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖y‖ + D * ‖z‖ + |a| * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (add_le_add le_rfl (hln z))
          (mul_le_mul_of_nonneg_left (powerExpansive hE hp hz) (abs_nonneg _))
      _ ≤ _ := by
        have hWeight : normAmp (weightAmp (labelWeight 0) g) ≤
            clipBound * normAmp (weightAmp (labelWeight 0) f) := by
          have hEq : weightAmp (labelWeight 0) g =
              Complex.I • weightAmp responseRemovalLeg (weightAmp (labelWeight 0) f) := by
            funext k i
            simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hEq, normAmp_smul_eq (response_clipped_weight_valid hf₀), Complex.norm_I, one_mul]
          exact uniformProbe_clip_norm hf₀
        have hA : |a| ≤ clipBound * normAmp f ^ 2 := by
          calc
            _ ≤ normAmp f * normAmp (weightAmp responseRemovalLeg f) :=
              (Complex.abs_re_le_norm _).trans (pair_bound hf hfq)
            _ ≤ normAmp f * (clipBound * normAmp f) :=
              mul_le_mul_of_nonneg_left (uniformProbe_clip_norm hf) (Real.sqrt_nonneg _)
            _ = _ := by ring
        have hD' : D ≤ C * clipBound * normAmp (weightAmp (labelWeight 0) f) := by
          simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left hWeight hC.le
        rw [add_assoc, ← add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hD' hA) (norm_nonneg z))


private theorem uniformProbe_half_of_one (S : Sectors H) (U : Unitary H H)
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ v y : H.E, Graph ((S.fock c.hbar).energy.power 1) v y →
      (S.fock c.hbar).energy.graphBound 1 (U v) (C * ‖y‖)) :
    ∀ {v y : H.E}, Graph ((S.fock c.hbar).energy.power (1/2)) v y →
      (S.fock c.hbar).energy.graphBound (1/2) (U v) (C * ‖y‖) := by
  let E := (S.fock c.hbar).energy
  let T := U.toLinearIsometry.toContinuousLinearMap
  have hE := (S.energyScale c.quantum).nonnegative
  have hT := U.toLinearIsometry.norm_toContinuousLinearMap_le.trans hC
  intro v y hy
  have hi := powerGraphBoundInterpolate E E hE hE zero_le_one zero_le_one
    T (zero_le_one.trans hC) hT h (1/2) (by constructor <;> norm_num)
  simp only [one_mul] at hi
  exact hi v y hy

private theorem uniformProbe_displacement_half (S : Sectors H) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 2) f) →
      ∀ {v z : H.E},
      Graph ((S.fock c.hbar).energy.power (1/2)) v z →
      (S.fock c.hbar).energy.graphBound (1/2) (S.displacement f v)
        (Real.exp (C * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖) := by
  obtain ⟨C, hC, hReal⟩ := response_ordinary_linear_graph (c := c) S 1
  refine ⟨C, hC.le, ?_⟩
  intro f hf hf₂
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  obtain ⟨T, _, Q, _, _, hQn, hT, _, hQ⟩ := hReal hf hf₂ hX
  apply uniformProbe_half_of_one S (S.displacement f)
    (Real.one_le_exp (mul_nonneg hC.le (Real.sqrt_nonneg _)))
  intro v z hz
  obtain ⟨p, hp, hn⟩ := Removal.propagate_inverse hE hX (ordinary_line S hf)
    1 Nat.one_pos T Q hT hQ 1 z
  have hv := (Removal.graphInverse_iff hE 1 v z).mp (by simpa only [Nat.cast_one] using hz)
  rw [one_smul, ← hv] at hp
  refine ⟨p, ?_, ?_⟩
  · simpa only [Nat.cast_one] using (Removal.graphInverse_iff hE 1 _ _).mpr hp
  · rw [abs_one, mul_one] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hQn) (norm_nonneg _))

private theorem uniformProbe_quadratic_half (S : Sectors H) (a : Shear c) (B : WhiteBasis) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      ∀ (t : ℝ) {v z : H.E},
      Graph ((S.fock c.hbar).energy.power (1/2)) v z →
      (S.fock c.hbar).energy.graphBound (1/2) ((a.form (shift f)).quadraticPart.action S B t v)
        (Real.exp (C * normAmp (weightAmp (labelWeight 0) f) * |t|) * ‖z‖) := by
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hControl⟩ := a.quadratic_graphControl S B (S.energyScale c.quantum)
  refine ⟨C 1, (hC 1).le, ?_⟩
  intro f hf hf₀ t
  have hExp : 1 ≤ Real.exp (C 1 * normAmp (weightAmp (labelWeight 0) f) * |t|) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (hC 1).le (Real.sqrt_nonneg _)) (abs_nonneg t))
  apply uniformProbe_half_of_one S _ hExp
  intro v z hz
  simpa only [Nat.cast_one] using (hControl f hf hf₀).action_bound hE 1 t
    (by simpa only [Nat.cast_one] using hz)

private theorem uniformProbe_weight {L : ℝ} (hL : 1 ≤ L) (z : Label)
    (m : ℕ) : let f := responseProbe L (amplitude c.hbar z)
    Amplitude f ∧ Amplitude (weightAmp (labelWeight m) f) ∧
      normAmp (weightAmp (labelWeight m) f) ≤ normAmp (weightAmp (labelWeight m) (amplitude c.hbar z)) := by
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨hf, hw, hn⟩ := response_scaled_label_weight (c := c) z hLp L⁻¹ m
  refine ⟨hf, hw, hn.trans ?_⟩
  have hInv := inv_le_one_of_one_le₀ hL
  have hPow : L^(3/4 : ℝ) ≤ L := by
    nth_rw 2 [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  rw [abs_of_nonneg (inv_nonneg.mpr hLp.le), max_eq_left hInv, max_eq_right hL, one_pow, one_mul]
  have hScale : L⁻¹ * L^(3/4 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hPow (inv_nonneg.mpr hLp.le)).trans_eq (inv_mul_cancel₀ hLp.ne')
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hScale

private theorem uniformProbe_contracted_weight {L : ℝ} (hL : 1 ≤ L) (z : Label) :
    let f₀ := amplitude c.hbar z
    let f := responseProbe L f₀
    Amplitude (weightAmp responseContractedWeight f) ∧
      normAmp (weightAmp responseContractedWeight f) ≤ normAmp (weightAmp responseContractedWeight f₀) := by
  intro f₀ f
  have hLp := zero_lt_one.trans_le hL
  have hw := response_contracted_amplitude_valid (amplitude_valid c.quantum z)
    (weighted_amplitude_valid 0 c.quantum z)
  obtain ⟨hw', hExact⟩ := response_contracted_dilate hLp hw
  have he : f = L⁻¹^2 • (L • dilate L f₀) := by
    change L⁻¹ • dilate L f₀ = _
    rw [smul_smul, pow_two, mul_assoc, inv_mul_cancel₀ hLp.ne', mul_one]
  rw [he, weightAmp_real_smul]
  refine ⟨line_valid hw' _, ?_⟩
  rw [normAmp_real_smul _ hw', abs_of_nonneg (sq_nonneg _), hExact, ← mul_assoc]
  have hPow : L^(23/15 : ℝ) ≤ L^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hScale : L⁻¹^2 * L^(23/15 : ℝ) ≤ 1 := by
    calc
      _ ≤ L⁻¹^2 * L^2 := mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hLp.ne', one_pow]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hScale

/-- The same mixed price works for the literal probe at every scale at least one. -/
theorem response_uniform_literal_probe_mixed_price (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (b : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      let f := responseProbe L (amplitude c.hbar b)
      ∀ {v z y : x.H.E},
        Graph ((S.fock c.hbar).energy.power (1/2)) v z → ResponseMomentGraph S 2 v y →
        ∃ p q, Graph ((S.fock c.hbar).energy.power (1/2)) (x.J.symm (w.W f (x.J v))) p ∧
          ResponseMomentGraph S 2 (x.J.symm (w.W f (x.J v))) q ∧
          ‖p‖ + ‖q‖ ≤ C * (‖z‖ + ‖y‖) := by
  obtain ⟨D, hD, hDispE⟩ := uniformProbe_displacement_half (c := c) S
  obtain ⟨A, hA, hDispM⟩ := uniformProbe_displacement_moment (c := c) S
  obtain ⟨K, hK, hQuadE⟩ := uniformProbe_quadratic_half S a B
  obtain ⟨J, hJ, hQuadM⟩ := uniformProbe_quadratic_moment S a B
  let f₀ := amplitude c.hbar b
  let W (m : ℕ) := normAmp (weightAmp (labelWeight m) f₀)
  let V := normAmp f₀
  let Q := normAmp (weightAmp responseContractedWeight f₀)
  let τ : ℝ := -1 / c.hbar
  let P := Real.exp (D * W 2) + (A * W 0 + clipBound * V^2) + 1
  let T := Real.exp (K * W 0 * |τ|) + Real.exp (J * Q * |τ|)
  have hW (m : ℕ) : 0 ≤ W m := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hP₀ : 0 ≤ A * W 0 + clipBound * V^2 := by positivity [hW 0]
  have hP : 1 ≤ P := le_add_of_nonneg_left (add_nonneg (Real.exp_pos _).le hP₀)
  have hT : 1 ≤ T := (Real.one_le_exp (by positivity [hW 0])).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hC : 1 ≤ P * (P * (T * P)) :=
    one_le_mul_of_one_le_of_one_le hP
      (one_le_mul_of_one_le_of_one_le hP (one_le_mul_of_one_le_of_one_le hT hP))
  refine ⟨_, hC, ?_⟩
  intro L hL f v z y hz hy
  have hLp := zero_lt_one.trans_le hL
  have hf := (uniformProbe_weight (c := c) hL b 0).1
  have hF : normAmp f ≤ V := by
    change normAmp (L⁻¹ • dilate L f₀) ≤ V
    rw [normAmp_real_smul _ (dilate_valid hLp (amplitude_valid c.quantum b)),
      abs_of_nonneg (inv_nonneg.mpr hLp.le)]
    simp only [normAmp, dilate_pair hLp]
    exact mul_le_of_le_one_left hV (inv_le_one_of_one_le₀ hL)
  let G (u : x.H.E) (M : ℝ) := ∃ p q,
    Graph ((S.fock c.hbar).energy.power (1/2)) u p ∧ ResponseMomentGraph S 2 u q ∧
      ‖p‖ + ‖q‖ ≤ M
  have hDisp (r : ℝ) (hr : |r| ≤ 1) {u : x.H.E} {M : ℝ} (hu : G u M) :
      G (S.displacement (r • f) u) (P * M) := by
    obtain ⟨p, q, hp, hq, hN⟩ := hu
    have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) (r • f)) ∧
        normAmp (weightAmp (labelWeight j) (r • f)) ≤ W j := by
      obtain ⟨_, hwj, hnj⟩ := uniformProbe_weight (c := c) hL b j
      rw [weightAmp_real_smul]
      refine ⟨line_valid hwj _, ?_⟩
      rw [normAmp_real_smul _ hwj]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hr).trans hnj
    have hBare : normAmp (r • f) ≤ V := by
      rw [normAmp_real_smul _ hf]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hr).trans hF
    obtain ⟨l, hl, hln⟩ := hDispE (line_valid hf r) (hw 2).1 hp
    obtain ⟨j, hj, hjn⟩ := hDispM (line_valid hf r) (hw 1).1 (hw 0).1 hp hq
    refine ⟨l, j, hl, hj, ?_⟩
    have hEstE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw 2).2 hD)
    have hEstM : A * normAmp (weightAmp (labelWeight 0) (r • f)) + clipBound * normAmp (r • f)^2 ≤
        A * W 0 + clipBound * V^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hw 0).2 hA)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBare 2) (by positivity))
    calc
      _ ≤ Real.exp (D * W 2) * ‖p‖ + (‖q‖ + (A * W 0 + clipBound * V^2) * ‖p‖) :=
        add_le_add (hln.trans (mul_le_mul_of_nonneg_right hEstE (norm_nonneg _)))
          (hjn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hEstM (norm_nonneg _))))
      _ ≤ P * (‖p‖ + ‖q‖) := by
        rw [mul_add, show Real.exp (D * W 2) * ‖p‖ + (‖q‖ + (A * W 0 + clipBound * V^2) * ‖p‖) =
          (Real.exp (D * W 2) + (A * W 0 + clipBound * V^2)) * ‖p‖ + 1 * ‖q‖ by ring]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
      _ ≤ P * M := mul_le_mul_of_nonneg_left hN (zero_le_one.trans hP)
  have hQuad {u : x.H.E} {M : ℝ} (hu : G u M) :
      G ((a.form (shift f)).quadraticPart.action S B τ u) (T * M) := by
    obtain ⟨p, q, hp, hq, hN⟩ := hu
    obtain ⟨_, hw, hWn⟩ := uniformProbe_weight (c := c) hL b 0
    obtain ⟨hwQ, hQn⟩ := uniformProbe_contracted_weight (c := c) hL b
    obtain ⟨l, hl, hln⟩ := hQuadE hf hw τ hp
    obtain ⟨j, hj, hjn⟩ := hQuadM hf hwQ τ hq
    have hEstE : Real.exp (K * normAmp (weightAmp (labelWeight 0) f) * |τ|) ≤ T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWn hK) (abs_nonneg _))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hEstM : Real.exp (J * normAmp (weightAmp responseContractedWeight f) * |τ|) ≤ T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQn hJ) (abs_nonneg _))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    refine ⟨l, j, hl, hj, ?_⟩
    exact (add_le_add (hln.trans (mul_le_mul_of_nonneg_right hEstE (norm_nonneg _)))
      (hjn.trans (mul_le_mul_of_nonneg_right hEstM (norm_nonneg _)))).trans
        ((mul_add T _ _).symm.trans_le (mul_le_mul_of_nonneg_left hN (zero_le_one.trans hT)))
  have hPhase {u : x.H.E} {M : ℝ} (γ : ℂ) (hγ : ‖γ‖ = 1) (hu : G u M) : G (γ • u) M := by
    obtain ⟨p, q, hp, hq, hN⟩ := hu
    refine ⟨γ • p, γ • q, graphMem.mpr (_root_.Submodule.smul_mem _ _ (graphMem.mp hp)),
      (clipMomentGraph_iff S _ _).mpr ?_, ?_⟩
    · exact graphMem.mpr (_root_.Submodule.smul_mem _ _
        (graphMem.mp ((clipMomentGraph_iff S _ _).mp hq)))
    · simpa only [norm_smul, hγ, one_mul] using hN
  have hIn : G v (‖z‖ + ‖y‖) := ⟨z, y, hz, hy, le_rfl⟩
  have hG := hDisp (-(1/2)) (by norm_num) (hQuad (hDisp (1/2) (by norm_num) hIn))
  have hg := line_valid hf (1/2)
  rw [neg_smul, ← S.displacement_symm hg] at hG
  obtain ⟨hTwist, hγ⟩ := response_twist_as_quadratic S a B hf τ v
  have hMixed := hPhase _ hγ hG
  rw [← hTwist] at hMixed
  have hOut := hDisp 1 (by norm_num) hMixed
  rw [one_smul] at hOut
  have hLiteral : x.J.symm (w.W f (x.J v)) = S.displacement f ((a.form (shift f)).action S B τ v) := by
    rw [field_action x a S B hx w hf, x.J.symm_apply_apply, Shear.W_apply]
    rfl
  rw [← hLiteral] at hOut
  obtain ⟨p, q, hp, hq, hn⟩ := hOut
  exact ⟨p, q, hp, hq, by simpa only [mul_assoc] using hn⟩

/-- Both the literal probe and its difference from the identity preserve the
mixed cut graph, with one bound for all scales at least one. -/
theorem response_uniform_probe_mixed (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (b : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v : x.H.E} {M : ℝ}, ResponseCutMixedBound x S v M →
      let U := w.W (responseProbe L (amplitude c.hbar b))
      ResponseCutMixedBound x S (U v) (C * M) ∧ ResponseCutMixedBound x S (U v - v) (C * M) := by
  obtain ⟨D, hD, hProbe⟩ := response_uniform_literal_probe_mixed_price w a S B hx b
  refine ⟨D + 1, by linarith, ?_⟩
  intro L hL v M hv U
  obtain ⟨p, q, hp, hq, hN⟩ := hv
  obtain ⟨p', q', hp', hq', hN'⟩ := hProbe hL hp hq
  rw [x.J.apply_symm_apply] at hp' hq'
  have hOut : ResponseCutMixedBound x S (U v) (D * M) :=
    ⟨p', q', hp', hq', hN'.trans (mul_le_mul_of_nonneg_left hN (zero_le_one.trans hD))⟩
  have hM := (add_nonneg (norm_nonneg p) (norm_nonneg q)).trans hN
  refine ⟨ResponseCutMixedBound.mono hOut
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM),
    ResponseCutMixedBound.mono (ResponseCutMixedBound.sub hOut ⟨p, q, hp, hq, hN⟩) ?_⟩
  rw [add_mul, one_mul]

end QG.Scalar.Fields

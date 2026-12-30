import QG.ScalarModel.BlackHoles.LaunchPair
import QG.Boson.Cut

/-! Dual control of the unbounded frequency multiplier by bounded real-frame tests. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

def clipped (n : ℕ) (k : Space3) : ℝ := min (n : ℝ) ‖k‖

private theorem clipped_meas (n : ℕ) : Measurable (clipped n) :=
  measurable_const.min measurable_norm

private theorem clipped_valid (n : ℕ) {f : Amp} (hf : Amplitude f) :
    Amplitude (weightedAmp f (clipped n)) := by
  refine ⟨fun a => ((hf.1 a).norm.const_mul (n : ℝ)).mono'
    ((clipped_meas n).aestronglyMeasurable.smul (hf.1 a).aestronglyMeasurable)
    (Eventually.of_forall fun k => ?_), ?_⟩
  · change ‖clipped n k • f k a‖ ≤ (n : ℝ) * ‖f k a‖
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ clipped n k from
      le_min (Nat.cast_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  · exact hf.2.mono fun k hk => screen_smul (clipped n k : ℂ) hk

private theorem clipped_real (n : ℕ) {f : Amp} (hf : RealSection f) :
    RealSection (weightedAmp f (clipped n)) := by
  refine ⟨clipped_valid n hf.1, ?_⟩
  filter_upwards [hf.2] with k hk
  funext a
  have ha := congrFun hk a
  change conj (f (-k) a) = f k a at ha
  simp only [realMate, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
    clipped, norm_neg, Complex.conj_ofReal, ha]

/-- The bounded radial multiplier in the real frame space. -/
def clipFrame (n : ℕ) (v : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp (weightedAmp (frameRep v) (clipped n)) (clipped_real n (frameRep_real v))

theorem clipFrame_rep (n : ℕ) (v : realFrameSpace) :
    frameRep (clipFrame n v) =ᵐ[volume] weightedAmp (frameRep v) (clipped n) :=
  realFrameOfAmp_rep _ _

private theorem clipFrame_symmetric (n : ℕ) (w v : realFrameSpace) :
    ⟪w, clipFrame n v⟫_ℝ = ⟪clipFrame n w, v⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep,
    realFrame_pair_congr EventuallyEq.rfl (clipFrame_rep n v),
    realFrame_pair_congr (clipFrame_rep n w) EventuallyEq.rfl]
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- A bound on tested clipped multipliers controls the full physical frequency
norm of the configuration, including when the dual bound is zero. -/
theorem frequency_of_dual (c : Constants) (w : realFrameSpace) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n v, |⟪w, clipFrame n v⟫_ℝ| ≤ B * ‖v‖) :
    Amplitude (weightedAmp (configuration w) (ScalarModel.BH.frequency c)) ∧
      normAmp (weightedAmp (configuration w) (ScalarModel.BH.frequency c)) ≤ c.length * B := by
  let f := frameRep w
  let fcut (n : ℕ) := weightedAmp f (clipped n)
  let full := weightedAmp f (fun k => ‖k‖)
  have hf : Amplitude f := (frameRep_real w).1
  have hc (n : ℕ) : Amplitude (fcut n) := clipped_valid n hf
  have hnorm (n : ℕ) : normAmp (fcut n) ≤ B := by
    have he : normAmp (fcut n) = ‖clipFrame n w‖ := by
      rw [normAmp, ← realFrame_pair_congr (clipFrame_rep n w) (clipFrame_rep n w),
        realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    have hh := h n (clipFrame n w)
    rw [clipFrame_symmetric, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hh
    rcases (norm_nonneg (clipFrame n w)).eq_or_lt with hz | hz
    · rw [← hz]
      exact hb
    · apply (mul_le_mul_iff_left₀ hz).mp
      simpa only [pow_two, mul_comm B] using hh
  have hm : AEStronglyMeasurable (packFrame full) volume := by
    change AEStronglyMeasurable (fun k : Space3 => ‖k‖ • packFrame f k) volume
    exact measurable_norm.aestronglyMeasurable.smul (packFrame_memLp f hf).aestronglyMeasurable
  have hp (n : ℕ) : MemLp (packFrame (fcut n)) 2 volume := packFrame_memLp _ (hc n)
  have hcut (n : ℕ) : eLpNorm (packFrame (fcut n)) 2 volume ≤ ENNReal.ofReal B := by
    rw [← eLpNorm_congr_ae (hp n).coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [ampLp, dite_eq_left (hc n)] using (ampLp_norm (hc n)).trans_le (hnorm n)
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun n : ℕ => packFrame (fcut n) k) atTop
      (𝓝 (packFrame full k)) := by
    refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop ⌈‖k‖⌉₊).mono fun n hn => ?_
    have hnk := (Nat.le_ceil ‖k‖).trans (Nat.cast_le.mpr hn)
    change ‖k‖ • packFrame f k = clipped n k • packFrame f k
    rw [clipped, min_eq_right hnk]
  have hbound : eLpNorm (packFrame full) 2 volume ≤ ENNReal.ofReal B :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hcut)
      (fun n => (hp n).aestronglyMeasurable) hm hlim
  have hmem : MemLp (packFrame full) 2 volume :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hv : Amplitude full :=
    ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp' hmem,
      hf.2.mono fun k hk => screen_smul (‖k‖ : ℂ) hk⟩
  have hn : normAmp full ≤ B := by
    rw [← ampLp_norm hv]
    simp only [ampLp, dite_eq_left hv, Lp.norm_def]
    rw [eLpNorm_congr_ae (packFrame_memLp _ hv).coeFn_toLp]
    simpa only [ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have he : weightedAmp (configuration w) (ScalarModel.BH.frequency c) =
      (c.length : ℂ) • undoScalar full := by
    funext k a
    by_cases ha : a = sc <;>
      simp only [ScalarModel.BH.frequency, configuration, weightedAmp, full, f, undoScalar, ha,
        ite_true, ite_false, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] <;> ring
  rw [he]
  have hu := undo_valid hv
  refine ⟨amplitude_smul _ hu, ?_⟩
  have hl : 0 ≤ c.length := Real.sqrt_nonneg _
  rw [← ampLp_norm (amplitude_smul _ hu), ampLp_smul _ hu, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hl, ampLp_norm hu]
  have hundo : normAmp (undoScalar full) = normAmp full := by
    simp only [normAmp, undo_pair]
  rw [hundo]
  exact mul_le_mul_of_nonneg_left hn hl

end QG.Scalar.Fields

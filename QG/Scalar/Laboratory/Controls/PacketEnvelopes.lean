import QG.Scalar.Laboratory.Controls.HighPackets
import QG.ScalarModel.Laboratory
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Compact Fourier envelopes for the forty labelled scalar packets. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.InstalledSupply

private theorem angular_pos : 0 < 2 * Real.pi := by positivity

private theorem space_dimension : Module.finrank ℝ Space3 = 3 := by simp [Space3]

private theorem envelopeTransform_fourier (f : Space3 → ℂ) (k : Space3) :
    envelopeTransform f k = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [Real.fourier_eq']
  unfold envelopeTransform
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [cis, real_inner_smul_right, smul_eq_mul]
  have h : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, k⟫_ℝ) = -⟪k, x⟫_ℝ := by
    rw [real_inner_comm x k]
    field_simp [Real.pi_ne_zero]
  rw [h, mul_comm Complex.I]

private theorem schwartz_norm_sq (f : SchwartzMap Space3 ℂ) :
    ‖f.toLp 2 volume‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem schwartz_weighted_sq (f : SchwartzMap Space3 ℂ) (m : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ m * ‖f x‖ ^ 2) := by
  let C := (2 : ℝ) ^ (m - 1) * SchwartzMap.seminorm ℝ 0 0 f
  have hint := ((f.integrable.norm.add (f.integrable_pow_mul volume m)).const_mul C)
  refine hint.mono' (by exact
    ((continuous_const.add continuous_norm).pow m |>.mul (f.continuous.norm.pow 2)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  have hsum := add_pow_le (zero_le_one : (0 : ℝ) ≤ 1) (norm_nonneg x) m
  simp only [one_pow] at hsum
  have hbound := SchwartzMap.norm_le_seminorm ℝ f x
  have hnon : 0 ≤ (1 + ‖x‖) ^ m * ‖f x‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnon]
  change (1 + ‖x‖) ^ m * ‖f x‖ ^ 2 ≤ C * (‖f x‖ + ‖x‖ ^ m * ‖f x‖)
  calc
    _ ≤ ((2 : ℝ) ^ (m - 1) * (1 + ‖x‖ ^ m)) *
        (SchwartzMap.seminorm ℝ 0 0 f * ‖f x‖) :=
      mul_le_mul hsum (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
        (sq_nonneg _) (by positivity)
    _ = _ := by dsimp [C]; ring

private def envelopeBump : ContDiffBump (0 : Space3) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def spectralEnvelope : SchwartzMap Space3 ℂ :=
  (envelopeBump.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp envelopeBump.contDiff)

private theorem spectralEnvelope_ne : spectralEnvelope ≠ 0 := by
  intro h
  have he : spectralEnvelope 0 = 1 := by
    change (envelopeBump 0 : ℂ) = 1
    rw [envelopeBump.one_of_mem_closedBall (by simp [envelopeBump])]
    norm_num
  rw [h, zero_apply] at he
  exact zero_ne_one he

private def inverseEnvelope : SchwartzMap Space3 ℂ := 𝓕⁻ spectralEnvelope

private theorem inverseEnvelope_norm_pos : 0 < ‖inverseEnvelope.toLp 2 volume‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hzero : inverseEnvelope = 0 :=
    SchwartzMap.injective_toLp 2 volume (by
      change inverseEnvelope.toLp 2 volume =
        SchwartzMap.toLpCLM ℂ ℂ 2 volume (0 : SchwartzMap Space3 ℂ)
      rw [map_zero]
      exact h)
  have hF := congrArg (𝓕 · : SchwartzMap Space3 ℂ → SchwartzMap Space3 ℂ) hzero
  exact spectralEnvelope_ne (by simpa [inverseEnvelope] using hF)

/-- A common normalized Schwartz envelope with compact momentum support,
at any positive position scale. Its forty copies get their individual
origins and momentum signs from the position leg. -/
def normalizedPacketEnvelope : SchwartzMap Space3 ℂ :=
  ‖inverseEnvelope.toLp 2 volume‖⁻¹ • inverseEnvelope

private theorem normalizedPacketEnvelope_sq :
    (∫ x, ‖normalizedPacketEnvelope x‖ ^ 2) = 1 := by
  let N := ‖inverseEnvelope.toLp 2 volume‖
  have hN : 0 < N := inverseEnvelope_norm_pos
  change (∫ x, ‖(N⁻¹ • inverseEnvelope : SchwartzMap Space3 ℂ) x‖ ^ 2) = 1
  simp_rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
    mul_pow, integral_const_mul, ← schwartz_norm_sq inverseEnvelope]
  change N⁻¹ ^ 2 * N ^ 2 = 1
  rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

private theorem normalizedPacket_fourier :
    𝓕 normalizedPacketEnvelope = ‖inverseEnvelope.toLp 2 volume‖⁻¹ • spectralEnvelope := by
  simp [normalizedPacketEnvelope, inverseEnvelope, FourierTransform.fourier_smul]

private theorem spectralEnvelope_support :
    HasCompactSupport (spectralEnvelope : Space3 → ℂ) :=
  envelopeBump.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)

private theorem normalizedPacket_fourier_compact :
    HasCompactSupport (⇑(𝓕 normalizedPacketEnvelope : SchwartzMap Space3 ℂ)) := by
  rw [normalizedPacket_fourier]
  change HasCompactSupport (fun k : Space3 =>
    ‖inverseEnvelope.toLp 2 volume‖⁻¹ • spectralEnvelope k)
  exact spectralEnvelope_support.smul_left (f := fun _ : Space3 => ‖inverseEnvelope.toLp 2 volume‖⁻¹)

set_option maxHeartbeats 600000 in
private theorem normalizedPacketEnvelope_fourier_support :
    HasCompactSupport (envelopeTransform normalizedPacketEnvelope) := by
  have heq (k : Space3) :
      envelopeTransform normalizedPacketEnvelope k =
        ‖inverseEnvelope.toLp 2 volume‖⁻¹ • spectralEnvelope ((2 * Real.pi)⁻¹ • k) := by
    rw [envelopeTransform_fourier, ← SchwartzMap.fourier_coe, normalizedPacket_fourier, smul_apply]
  rw [show envelopeTransform normalizedPacketEnvelope =
    fun k => ‖inverseEnvelope.toLp 2 volume‖⁻¹ • spectralEnvelope ((2 * Real.pi)⁻¹ • k) from
    funext heq]
  have hscaled : HasCompactSupport (fun k : Space3 => spectralEnvelope ((2 * Real.pi)⁻¹ • k)) :=
    spectralEnvelope_support.comp_smul (inv_ne_zero angular_pos.ne')
  let C := ‖inverseEnvelope.toLp 2 volume‖⁻¹
  exact hscaled.smul_left (f := fun _ : Space3 => C)

def packetEnvelopes (ξ : ℝ) (hξ : 0 < ξ) : Envelopes where
  ξ := ξ
  scale := hξ
  F := fun _ => normalizedPacketEnvelope
  smooth := fun _ => ⟨fun n => normalizedPacketEnvelope.smooth n, normalizedPacketEnvelope.integrable,
    normalizedPacketEnvelope_sq, normalizedPacketEnvelope_fourier_support,
    schwartz_weighted_sq normalizedPacketEnvelope⟩

private theorem envelopeFourier_sq :
    (∫ k, ‖(𝓕 normalizedPacketEnvelope : SchwartzMap Space3 ℂ) k‖ ^ 2) = 1 := by
  rw [← schwartz_norm_sq, SchwartzMap.norm_fourier_toL2_eq, schwartz_norm_sq,
    normalizedPacketEnvelope_sq]

private def packetWidth (c : Constants) (ξ : ℝ) (j : ℕ) : ℝ :=
  physicalS j * c.length / (2 * Real.pi) * ξ

private theorem packetWidth_pos (c : Constants) {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) :
    0 < packetWidth c ξ j := by
  unfold packetWidth physicalS Constants.length
  exact mul_pos (div_pos (mul_pos (by positivity) (Real.sqrt_pos.2
    (mul_pos c.gravity c.quantum))) angular_pos) hξ

private def packetCentre (c : Constants) (j : ℕ) (i : Fin 40) : Space3 :=
  (side i * bandSlot j i / c.length) • axis 2

private def packetPhase (c : Constants) (j : ℕ) (i : Fin 40) (k : Space3) : ℝ :=
  -⟪packetShift j i ((physicalS j * c.length) • k), centres i⟫_ℝ

private theorem normalizedPacket_scalar_apply (c : Constants) {ξ : ℝ} (hξ : 0 < ξ)
    (j : ℕ) (i : Fin 40) (k : Space3) :
    packetAmp c (packetEnvelopes ξ hξ) j i k sc =
      ((packetWidth c ξ j ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        cis (packetPhase c j i k) *
        (𝓕 normalizedPacketEnvelope : SchwartzMap Space3 ℂ)
          (packetWidth c ξ j • (k - packetCentre c j i)) := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hscale : 0 < physicalS j * c.length / (2 * Real.pi) :=
    div_pos (mul_pos hS hL) angular_pos
  have hFactor : ξ ^ (-3 / 2 : ℝ) * ξ ^ (3 : ℕ) = ξ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hξ]
    norm_num
  have hArgument :
      (2 * Real.pi)⁻¹ • (ξ • packetShift j i ((physicalS j * c.length) • k)) =
        packetWidth c ξ j • (k - packetCentre c j i) := by
    unfold packetShift packetWidth packetCentre
    simp only [smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [Real.pi_ne_zero, hL.ne']
  simp only [packetAmp, ite_true]
  rw [positionLeg_transform]
  simp only [packetEnvelopes, packetPhase, Complex.real_smul]
  rw [envelopeTransform_fourier, ← SchwartzMap.fourier_coe, hArgument]
  rw [packetWidth, Real.mul_rpow hscale.le hξ.le, Complex.ofReal_mul]
  push_cast [← hFactor]
  ring

/-- The affine momentum chart cancels the packet normalization exactly
in the physical Lebesgue measure. -/
theorem normalizedPacket_pair (c : Constants) {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (i : Fin 40) :
    let f := packetAmp c (packetEnvelopes ξ hξ) j i
    pairAmp f f = 1 := by
  dsimp only
  let s := packetWidth c ξ j
  have hs : 0 < s := packetWidth_pos c hξ j
  let g : Space3 → ℂ := ⇑(𝓕 normalizedPacketEnvelope : SchwartzMap Space3 ℂ)
  let p := packetCentre c j i
  have hnorm (k : Space3) :
      ‖packetAmp c (packetEnvelopes ξ hξ) j i k sc‖ ^ 2 = s ^ 3 * ‖g (s • (k - p))‖ ^ 2 := by
    rw [normalizedPacket_scalar_apply c hξ]
    change ‖((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cis (packetPhase c j i k) *
      g (s • (k - p))‖ ^ 2 = _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),
      cis, Complex.norm_exp_I_mul_ofReal, mul_one, mul_pow]
    rw [← Real.rpow_mul_natCast hs.le,
      show (3 / 2 : ℝ) * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  have hF (k : Space3) :
      (∑ a, conj (packetAmp c (packetEnvelopes ξ hξ) j i k a) *
        packetAmp c (packetEnvelopes ξ hξ) j i k a) =
        (‖packetAmp c (packetEnvelopes ξ hξ) j i k sc‖ ^ 2 : ℝ) := by
    rw [Fintype.sum_eq_single sc]
    · simpa only [Complex.ofReal_pow] using Complex.conj_mul' (packetAmp c (packetEnvelopes ξ hξ) j i k sc)
    · intro a ha
      simp [packetAmp, ha]
  simp_rw [pairAmp, hF, hnorm, integral_complex_ofReal]
  change ((∫ k, s ^ 3 * ‖g (s • (k - p))‖ ^ 2 : ℝ) : ℂ) = 1
  have hg : (∫ k, ‖g k‖ ^ 2) = 1 := envelopeFourier_sq
  rw [integral_const_mul, integral_sub_right_eq_self (fun k => ‖g (s • k)‖ ^ 2) p,
    Measure.integral_comp_smul_of_nonneg volume (fun k => ‖g k‖ ^ 2) s (hR := hs.le),
    space_dimension, smul_eq_mul, hg, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hs.ne')]
  norm_num

private theorem packetPhase_smooth (c : Constants) (j : ℕ) (i : Fin 40) (n : ℕ) :
    ContDiff ℝ n (packetPhase c j i) := by
  unfold packetPhase
  have h : ContDiff ℝ n (fun k => packetShift j i ((physicalS j * c.length) • k)) := by
    unfold packetShift
    fun_prop
  exact (h.inner ℝ contDiff_const).neg

private theorem normalizedPacket_smooth (c : Constants) {ξ : ℝ} (hξ : 0 < ξ)
    (j : ℕ) (i : Fin 40) (a : Component) (n : ℕ) :
    ContDiff ℝ n (fun k => packetAmp c (packetEnvelopes ξ hξ) j i k a) := by
  by_cases ha : a = sc
  · subst a
    simp_rw [normalizedPacket_scalar_apply c hξ]
    have hPhase : ContDiff ℝ n (fun k => cis (packetPhase c j i k)) := by
      unfold cis
      exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (packetPhase_smooth c j i n))).cexp)
    exact (contDiff_const.mul hPhase).mul
      (((𝓕 normalizedPacketEnvelope : SchwartzMap Space3 ℂ).smooth n).comp (by fun_prop))
  · simpa only [packetAmp, ite_eq_right ha] using (contDiff_const : ContDiff ℝ n (fun _ : Space3 => (0 : ℂ)))

private theorem normalizedPacket_compact (c : Constants) {ξ : ℝ} (hξ : 0 < ξ)
    (j : ℕ) (i : Fin 40) (a : Component) :
    HasCompactSupport (fun k => packetAmp c (packetEnvelopes ξ hξ) j i k a) := by
  by_cases ha : a = sc
  · subst a
    simp_rw [normalizedPacket_scalar_apply c hξ]
    have h := normalizedPacket_fourier_compact.comp_smul (packetWidth_pos c hξ j).ne'
    have htranslated := h.comp_homeomorph (Homeomorph.addRight (-packetCentre c j i))
    have hz : HasCompactSupport (fun k =>
        (𝓕 normalizedPacketEnvelope : SchwartzMap Space3 ℂ)
          (packetWidth c ξ j • (k - packetCentre c j i))) := by
      simpa [Function.comp_def, sub_eq_add_neg] using htranslated
    exact hz.mul_left
  · change HasCompactSupport (fun k => if a = sc then _ else (0 : ℂ))
    simp only [ite_eq_right ha]
    exact HasCompactSupport.zero

private theorem normalizedPacket_amp (c : Constants) {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (i : Fin 40) :
    Amplitude (packetAmp c (packetEnvelopes ξ hξ) j i) := by
  refine ⟨fun a => ((normalizedPacket_smooth c hξ j i a 0).continuous).memLp_of_hasCompactSupport
    (normalizedPacket_compact c hξ j i a), .of_forall fun k => ?_⟩
  simp [Screen, packetAmp, sc, tt]

/-- The normalized physical packet belongs to the smooth annular
amplitude domain whenever its support obeys the high-shell estimate. -/
theorem normalizedPacket_annular {c : Constants} (x : Realized c) {ξ : ℝ} (hξ : 0 < ξ)
    (j : ℕ) (i : Fin 40)
    (h : ∀ k ∈ tsupport (packetAmp c (packetEnvelopes ξ hξ) j i),
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)) :
    Annular (packetAmp c (packetEnvelopes ξ hξ) j i) := by
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let lo := 1 / c.length
  let hi := (2 + bandSlot j i + |(j : ℝ) ^ (-3 : ℤ)|) / c.length
  have hb : 0 < bandSlot j i := by unfold bandSlot carrier; positivity
  have hwidth : lo < hi := (div_lt_div_iff_of_pos_right hL).2 (by linarith [abs_nonneg ((j : ℝ) ^ (-3 : ℤ))])
  refine ⟨normalizedPacket_amp c hξ j i, normalizedPacket_smooth c hξ j i,
    lo, hi, div_pos one_pos hL, hwidth, fun k hk => ?_⟩
  by_contra hne
  have hk' := h k (subset_closure hne)
  apply hk
  refine ⟨(div_le_iff₀ hL).2 ?_, (le_div_iff₀ hL).2 ?_⟩
  · simpa [mul_comm] using (le_max_left _ _).trans hk'.1
  · linarith [(abs_lt.mp hk'.2).2, le_abs_self ((j : ℝ) ^ (-3 : ℤ))]

/-- The Fourier confinement and the position-space second moment are
bounded by the same constant for every positive position scale. -/
theorem packetEnvelopes_confined : ∃ C > (0 : ℝ), ∀ (ξ : ℝ) (hξ : 0 < ξ),
    confined (packetEnvelopes ξ hξ) C := by
  obtain ⟨r, hr⟩ := normalizedPacketEnvelope_fourier_support.isCompact.isBounded.subset_closedBall
    (0 : Space3)
  let F := ∫ x, ‖x‖ ^ 2 * ‖normalizedPacketEnvelope x‖ ^ 2
  refine ⟨max 1 (max (r+1) F), by positivity, fun ξ hξ i => ⟨?_, ?_⟩⟩
  · intro k hk
    have h := hr hk
    have hr' := (le_max_left (r+1) F).trans (le_max_right 1 (max (r+1) F))
    exact Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 h) (by linarith))
  · exact (le_max_right (r+1) F).trans (le_max_right 1 (max (r+1) F))

/-- The concrete normalized packet family fills the entire high part of
the supply contract for any mesh width with an eventual inverse-index
lower bound. The common confinement constant precedes the choice of width. -/
theorem normalizedPacketSupply {c : Constants} (x : Realized c) :
    ∃ C > (0 : ℝ), ∀ (ξ : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j),
      (∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ ξ j) →
      (∀ j, confined (packetEnvelopes (ξ j) (hξ j)) C) ∧
      ∀ᶠ j : ℕ in atTop,
        (∀ i : Fin 40,
          let f := packetAmp c (packetEnvelopes (ξ j) (hξ j)) j i
          Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
            lowEdge x ≤ c.length * ‖k‖ ∧
            |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
            0 < side i * k 2) ∧
        (∀ i l : Fin 40, i ≠ l →
          Disjoint (tsupport (packetAmp c (packetEnvelopes (ξ j) (hξ j)) j i))
            (tsupport (packetAmp c (packetEnvelopes (ξ j) (hξ j)) j l))) := by
  obtain ⟨C, hC, hConfined⟩ := packetEnvelopes_confined
  refine ⟨C, hC, fun ξ hξ hWidth => ⟨fun j => hConfined (ξ j) (hξ j), ?_⟩⟩
  let E := fun j => packetEnvelopes (ξ j) (hξ j)
  have hSupport : ∀ j i, ∀ u ∈ tsupport (envelopeTransform ((E j).F i)), ‖u‖ ≤ C := by
    intro j i u hu
    exact (by simpa [Metric.mem_ball, dist_zero_right] using (hConfined (ξ j) (hξ j) i).1 hu :
      ‖u‖ < C).le
  filter_upwards [eventually_packetAmp_varying_shells x E hC.le hSupport hWidth] with j hs
  refine ⟨fun i => ⟨?_, normalizedPacket_pair c (hξ j) j i, hs.1 i⟩, hs.2⟩
  exact normalizedPacket_annular x (hξ j) j i fun k hk =>
    ⟨(hs.1 i k hk).1, (hs.1 i k hk).2.1⟩

end QG.Scalar.Laboratory

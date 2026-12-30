import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompact
import QG.Scalar.Fields.Operators.Ladders

/-! Canonical normalization and the local oscillator of the compact scalar precursor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open QG.Boson QG.Boson.Labels QG.Recognition QG.Approximation

namespace QG.Scalar.Binding.ReceiptPrecursorCompactPair

open ReceiptPrecursorCompact ReceiptPrecursorAxis PressureExteriorLocalProfiles

private theorem normAmp_scalar {f : Amp} (hf : Amplitude f)
    (ht : ∀ k i j, f k (tt i j) = 0) :
    normAmp f = (eLpNorm (fun k => f k sc) 2 volume).toReal := by
  let g := (hf.1 sc).toLp (fun k => f k sc)
  have h : pairAmp f f = ⟪g, g⟫_ℂ := by
    rw [pairAmp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hf.1 sc).coeFn_toLp] with k hk
    simp only [g, RCLike.inner_apply', hk, Fintype.sum_sum_type]
    change ((∑ a : Axis × Axis, conj (f k (tt a.1 a.2)) * f k (tt a.1 a.2)) +
      ∑ a : Unit, conj (f k (.inr a)) * f k (.inr a)) = _
    simp [ht, sc]
  rw [normAmp, h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp]

/-- The uncorrected imaginary pairing tends rapidly to one in the physical
Lebesgue amplitude norm. -/
def rawPairing (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : ℝ :=
  (pairAmp (amplitude c.hbar (positionLabel c H hθ hR))
    (amplitude c.hbar (momentumLabel c H hθ hR))).im

/-- The pairing estimate uses only the unweighted member of the Fourier-error family. -/
theorem rawPairing_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      |rawPairing c H hθ hR - 1| ≤ C / R ^ j := by
  obtain ⟨C, hC, hCbound⟩ := weighted_errors_rapid c H hθ 0 j
  refine ⟨(C + 2) * C, by positivity, fun R hR hR' hlarge => ?_⟩
  let a := datedAxis c H hR
  let b := Complex.I • a
  let q := amplitude c.hbar (positionLabel c H hθ hR)
  let p := amplitude c.hbar (momentumLabel c H hθ hR)
  let δ := C / R ^ j
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ C := div_le_self hC (one_le_pow₀ hR')
  have ha : Amplitude a := axis_valid H (lowerEdge_pos c hR)
  have hb : Amplitude b := amplitude_smul _ ha
  have hq : Amplitude q := amplitude_valid c.quantum _
  have hp : Amplitude p := amplitude_valid c.quantum _
  have ha₁ : pairAmp a a = 1 := axis_unit H (lowerEdge_pos c hR)
  have hab : pairAmp a b = Complex.I := by rw [pair_smul_right, ha₁, mul_one]
  have haNorm : normAmp a = 1 := by simp [normAmp, ha₁]
  have hbNorm : normAmp b = 1 := by
    rw [← ampLp_norm hb, ampLp_smul _ ha, norm_smul, Complex.norm_I, one_mul,
      ampLp_norm ha, haNorm]
  obtain ⟨⟨_, hδq⟩, ⟨_, hδp⟩⟩ := hCbound R hR hR' hlarge (fun _ => 1)
    measurable_const (by simp) false
  have hqa : normAmp (a - q) ≤ δ := by
    rw [normAmp_scalar (amplitude_sub ha hq) (fun k i j => by
      simp only [Pi.sub_apply, a, q, datedAxis, axis_tensor, (amplitude_tensor_zero c H hθ hR k i j).1,
        sub_zero])]
    apply ENNReal.toReal_le_of_le_ofReal hδ
    simpa [a, q, δ, positionError, infraredWeight] using hδq
  have hpb : normAmp (b - p) ≤ δ := by
    rw [normAmp_scalar (amplitude_sub hb hp) (fun k i j => by
      simp only [Pi.sub_apply, Pi.smul_apply, b, a, p, datedAxis, axis_tensor,
        (amplitude_tensor_zero c H hθ hR k i j).2, smul_zero, sub_zero])]
    apply ENNReal.toReal_le_of_le_ofReal hδ
    simpa [a, b, p, δ, momentumError, infraredWeight, Pi.smul_apply, smul_eq_mul] using hδp
  have hpn : normAmp p ≤ 1 + δ := by
    rw [← ampLp_norm hp]
    have he : ampLp p = ampLp b - ampLp (b - p) := by rw [ampLp_sub hb hp, sub_sub_cancel]
    rw [he]
    exact (norm_sub_le _ _).trans (by rw [ampLp_norm hb, hbNorm, ampLp_norm (amplitude_sub hb hp)]; gcongr)
  have he : pairAmp a b - pairAmp q p = pairAmp a (b - p) + pairAmp (a - q) p := by
    have h₁ : pairAmp a (-p) = -pairAmp a p := by
      rw [← neg_one_smul ℂ p, pair_smul_right, neg_one_mul]
    have h₂ : pairAmp (-q) p = -pairAmp q p := by
      rw [← neg_one_smul ℂ q, pair_smul_left, map_neg, map_one, neg_one_mul]
    rw [sub_eq_add_neg b p, sub_eq_add_neg a q, pair_add_right hb (amplitude_neg hp) ha,
      pair_add_left ha (amplitude_neg hq) hp, h₁, h₂]
    ring
  have hi : |rawPairing c H hθ hR - 1| = |(pairAmp a b - pairAmp q p).im| := by
    rw [Complex.sub_im, hab, Complex.I_im, abs_sub_comm]
    rfl
  rw [hi, he]
  calc
    _ ≤ ‖pairAmp a (b - p) + pairAmp (a - q) p‖ := Complex.abs_im_le_norm _
    _ ≤ ‖pairAmp a (b - p)‖ + ‖pairAmp (a - q) p‖ := norm_add_le _ _
    _ ≤ normAmp a * normAmp (b - p) + normAmp (a - q) * normAmp p :=
      add_le_add (pair_bound ha (amplitude_sub hb hp)) (pair_bound (amplitude_sub ha hq) hp)
    _ ≤ 1 * δ + δ * (1 + δ) := by
      have hn : 0 ≤ normAmp p := Real.sqrt_nonneg _
      rw [haNorm]
      gcongr
    _ ≤ (C + 2) * C / R ^ j := by
      rw [mul_div_assoc]
      change 1 * δ + δ * (1 + δ) ≤ (C + 2) * δ
      nlinarith [mul_le_mul_of_nonneg_left hδ' hδ]

/-- For every fixed positive aperture the actual compact pair is
nondegenerate, and its normalization is uniformly bounded at large `R`. -/
theorem rawPairing_eventually (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ (4 / θ) ^ 5 ≤ R₀ ∧ ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR := by
  obtain ⟨C, hC, h⟩ := rawPairing_rapid c H hθ 1
  let R₀ := max (max 1 ((4 / θ) ^ 5)) (2 * C)
  have h₁ : 1 ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : (4 / θ) ^ 5 ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨R₀, h₁, h₂, fun R hR hlarge => ?_⟩
  have hr : C / R ≤ 1 / 2 := (div_le_iff₀ hR).2 (by
    have := (le_max_right (max 1 ((4 / θ) ^ 5)) (2 * C)).trans hlarge
    linarith)
  have hw := (h R hR (h₁.trans hlarge) (h₂.trans hlarge)).trans (by simpa using hr)
  linarith [abs_le.mp hw]

/-- A unit complex mode and its imaginary quadrature are rescaled by this
factor to give a Weyl skew pairing of one. -/
def weylScale : ℝ := (Real.sqrt 2)⁻¹

/-- The canonical position coordinate, in the `Shift` convention. -/
def canonicalPosition (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : Label :=
  weylScale • positionLabel c H hθ hR

/-- The canonical momentum coordinate includes the inverse raw pairing. -/
def canonicalMomentum (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : Label :=
  (weylScale * (rawPairing c H hθ hR)⁻¹) • momentumLabel c H hθ hR

private theorem pairAmp_self_im (f : Amp) : (pairAmp f f).im = 0 := by
  have h := congrArg Complex.im (pair_conj f f)
  rw [Complex.conj_im] at h
  linarith

private theorem real_smul_amp (t : ℝ) (f : Amp) : t • f = (t : ℂ) • f := by
  funext k i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- The compact pair has Weyl skew pairing exactly one. -/
theorem canonical_shift (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hpair : rawPairing c H hθ hR ≠ 0) :
    Shift (fun _ : Fin 1 => amplitude c.hbar (canonicalPosition c H hθ hR))
      (fun _ : Fin 1 => amplitude c.hbar (canonicalMomentum c H hθ hR)) := by
  refine ⟨fun _ => ⟨amplitude_valid c.quantum _, amplitude_valid c.quantum _⟩, fun i j => ?_⟩
  refine ⟨pairAmp_self_im _, pairAmp_self_im _, ?_⟩
  rw [ite_eq_left (Subsingleton.elim i j)]
  simp only [canonicalPosition, canonicalMomentum, amplitude_smul_label, real_smul_amp, pair_smul_left,
    pair_smul_right, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  change 2 * ((weylScale * (rawPairing c H hθ hR)⁻¹) * (weylScale * rawPairing c H hθ hR)) = 1
  have h : weylScale ^ 2 = (2 : ℝ)⁻¹ := by rw [weylScale, inv_pow, Real.sq_sqrt (by norm_num)]
  rw [show (weylScale * (rawPairing c H hθ hR)⁻¹) * (weylScale * rawPairing c H hθ hR) =
      weylScale ^ 2 * ((rawPairing c H hθ hR) * (rawPairing c H hθ hR)⁻¹) by ring,
    mul_inv_cancel₀ hpair, mul_one, h]
  norm_num

/-- Both scaled Cauchy tests retain the common closed support radius. -/
theorem canonical_data_support (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    let O := Metric.closedBall (0 : Space3) (θ * R * c.length / 2)
    SliceSupport (canonicalPosition c H hθ hR).1 O ∧ SliceSupport (canonicalPosition c H hθ hR).2 O ∧
      SliceSupport (canonicalMomentum c H hθ hR).1 O ∧ SliceSupport (canonicalMomentum c H hθ hR).2 O := by
  obtain ⟨hQ, hP⟩ := data_support c H hθ hR
  simp only [canonicalPosition, canonicalMomentum, positionLabel, momentumLabel, Prod.smul_mk,
    smul_zero, SliceSupport, Prod.fst_zero, Prod.snd_zero]
  refine ⟨⟨?_, fun _ _ => by simp⟩, ⟨by simp, fun _ _ => by simp⟩,
    ⟨by simp, fun _ _ => by simp⟩, ⟨?_, fun _ _ => by simp⟩⟩
  · exact (tsupport_smul_subset_right (fun _ : Space3 => weylScale) _).trans hQ
  · exact (tsupport_smul_subset_right (fun _ : Space3 => weylScale * (rawPairing c H hθ hR)⁻¹) _).trans hP

private theorem infraredWeight_measurable (inverseHalf : Bool) : Measurable (infraredWeight inverseHalf) := by
  cases inverseHalf <;> (unfold infraredWeight; fun_prop)

private theorem weighted_ideal_momentum (c : Constants) (H : Harmonics) (m : ℕ)
    {R : ℝ} (hR : 0 < R) (hR' : 1 ≤ R) (w : Space3 → ℝ) (hw : Measurable w)
    (hwb : ∀ k, |w k| ≤ (1 + ‖k‖) ^ m) (inverseHalf : Bool) :
    let K := (1 + 2 / c.length) ^ (m + 1) * (1 + c.length)
    let f := fun k => (w k * infraredWeight inverseHalf k : ℝ) •
      (Complex.I * datedAxis c H hR k sc)
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ K * R := by
  let η := lowerEdge c R
  let a := datedAxis c H hR
  let f := fun k => (w k * infraredWeight inverseHalf k : ℝ) • (Complex.I * a k sc)
  let K := (1 + 2 / c.length) ^ (m + 1) * (1 + c.length)
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hη : 0 < η := lowerEdge_pos c hR
  have hη₁ : η ≤ c.length⁻¹ := by
    have hp : R ^ (-(4 / 5) : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR' (show (-(4 / 5) : ℝ) ≤ 0 by norm_num)
    simpa [η, lowerEdge] using div_le_div_of_nonneg_right hp hL.le
  have hη₂ : η⁻¹ ≤ c.length * R := by
    rw [show η⁻¹ = c.length * R ^ (4 / 5 : ℝ) by
      dsimp [η, lowerEdge]; rw [Real.rpow_neg hR.le, inv_div, div_inv_eq_mul]]
    exact mul_le_mul_of_nonneg_left (by
      simpa using Real.rpow_le_rpow_of_exponent_le hR' (show (4 / 5 : ℝ) ≤ 1 by norm_num)) hL.le
  have ha : Amplitude a := axis_valid H hη
  have ha₁ : eLpNorm (fun k => a k sc) 2 volume = 1 := by
    have h := normAmp_scalar ha (axis_tensor H hη)
    have hu : normAmp a = 1 := by simp [normAmp, a, datedAxis, axis_unit]
    rw [hu] at h
    rw [← ENNReal.ofReal_toReal (ha.1 sc).eLpNorm_ne_top, ← h, ENNReal.ofReal_one]
  have hf : AEStronglyMeasurable f volume :=
    (hw.mul (infraredWeight_measurable inverseHalf)).aestronglyMeasurable.smul
      ((ha.1 sc).aestronglyMeasurable.const_mul Complex.I)
  have hK : 0 ≤ K * R := by dsimp [K]; positivity
  have hh : ∀ᵐ k ∂volume, ‖f k‖ ≤ (K * R) * ‖a k sc‖ := by
    filter_upwards [] with k
    by_cases hk : k ∈ Function.support a
    · have hkn : η < ‖k‖ ∧ ‖k‖ < 2 * η := by
        simpa only [a, datedAxis, axis_support, Set.mem_ofPred_eq] using hk
      have hnorm : 1 + ‖k‖ ≤ 1 + 2 / c.length := by
        rw [div_eq_mul_inv]
        linarith [hkn.2, hη₁]
      have hinv : 1 + ‖k‖⁻¹ ≤ (1 + c.length) * R := by
        have hh := (inv_le_inv₀ (hη.trans hkn.1) hη).mpr hkn.1.le
        linarith [hh.trans hη₂]
      have hIR : |infraredWeight inverseHalf k| ≤ (1 + ‖k‖) * (1 + ‖k‖⁻¹) := by
        cases inverseHalf
        · simp [infraredWeight, one_le_mul_of_one_le_of_one_le, norm_nonneg]
        · simpa [infraredWeight] using (cauchyWeights_control k).2.1
      simp only [f, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      calc
        _ ≤ ((1 + ‖k‖) ^ m * ((1 + ‖k‖) * (1 + ‖k‖⁻¹))) * ‖a k sc‖ := by gcongr; exact hwb k
        _ = (((1 + ‖k‖) ^ (m + 1)) * (1 + ‖k‖⁻¹)) * ‖a k sc‖ := by rw [pow_succ]; ring
        _ ≤ (((1 + 2 / c.length) ^ (m + 1)) * ((1 + c.length) * R)) * ‖a k sc‖ := by gcongr
        _ = _ := by unfold K; ring
    · have hk' : a k = 0 := Function.notMem_support.mp hk
      simp [f, hk']
  refine ⟨MemLp.of_le_mul (ha.1 sc) hf hh, ?_⟩
  rw [← toReal_eLpNorm]
  apply ENNReal.toReal_le_of_le_ofReal hK
  simpa only [ha₁, mul_one] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hh 2

/-- Both normalized quadratures converge rapidly to the exact normalized
Weyl coordinates, with the same physical Fourier weights and with either
choice of the inverse half-energy. -/
theorem canonical_weighted_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR →
      ∀ w : Space3 → ℝ, Measurable w → (∀ k, |w k| ≤ (1 + ‖k‖) ^ m) → ∀ inverseHalf : Bool,
        let eQ (k : Space3) := (w k * infraredWeight inverseHalf k : ℝ) •
          (weylScale • datedAxis c H hR k sc - amplitude c.hbar (canonicalPosition c H hθ hR) k sc)
        let eP (k : Space3) := (w k * infraredWeight inverseHalf k : ℝ) •
          (weylScale • (Complex.I * datedAxis c H hR k sc) -
            amplitude c.hbar (canonicalMomentum c H hθ hR) k sc)
        (MemLp eQ 2 volume ∧ eLpNorm eQ 2 volume ≤ ENNReal.ofReal (C / R ^ j)) ∧
        (MemLp eP 2 volume ∧ eLpNorm eP 2 volume ≤ ENNReal.ofReal (C / R ^ j)) := by
  obtain ⟨A, hA, hRaw⟩ := weighted_errors_rapid c H hθ m j
  obtain ⟨B, hB, hPair⟩ := rawPairing_rapid c H hθ (j + 1)
  let K := (1 + 2 / c.length) ^ (m + 1) * (1 + c.length)
  let C := 2 * weylScale * (A + B * K)
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs : 0 ≤ weylScale := by unfold weylScale; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun R hR hR' hlarge hpair w hw hwb inverseHalf => ?_⟩
  obtain ⟨⟨hq, hqB⟩, ⟨hp, hpB⟩⟩ := hRaw R hR hR' hlarge w hw hwb inverseHalf
  obtain ⟨hf, hfB⟩ := weighted_ideal_momentum c H m hR hR' w hw hwb inverseHalf
  let s := rawPairing c H hθ hR
  have hsn : 0 < s := lt_of_lt_of_le (by norm_num) hpair
  have ht : 0 ≤ weylScale * s⁻¹ := by positivity
  have htB : weylScale * s⁻¹ ≤ 2 * weylScale := by
    have := (inv_le_inv₀ hsn (by norm_num : 0 < (1 / 2 : ℝ))).mpr hpair
    norm_num at this
    exact (mul_le_mul_of_nonneg_left this hs).trans_eq (mul_comm _ _)
  let v (k : Space3) := w k * infraredWeight inverseHalf k
  let f := fun k => v k • (Complex.I * datedAxis c H hR k sc)
  let q := fun k => v k • positionError c H hθ hR k
  let p := fun k => v k • momentumError c H hθ hR k
  have hf' : MemLp f 2 volume := hf
  have hq' : MemLp q 2 volume := hq
  have hp' : MemLp p 2 volume := hp
  have hqB' : lpNorm q 2 volume ≤ A / R ^ j :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hqB
  have hpB' : lpNorm p 2 volume ≤ A / R ^ j :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hpB
  have hqEq : (fun k => v k • (weylScale • datedAxis c H hR k sc -
      amplitude c.hbar (canonicalPosition c H hθ hR) k sc)) = weylScale • q := by
    funext k
    simp only [q, positionError, canonicalPosition, amplitude_smul_label, Pi.smul_apply,
      Complex.real_smul]
    ring
  have hpEq : (fun k => v k • (weylScale • (Complex.I * datedAxis c H hR k sc) -
      amplitude c.hbar (canonicalMomentum c H hθ hR) k sc)) =
      (weylScale * s⁻¹) • (p + (s - 1) • f) := by
    funext k
    simp only [p, f, momentumError, canonicalMomentum, amplitude_smul_label, Pi.smul_apply,
      Pi.add_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one, ← show s = rawPairing c H hθ hR from rfl]
    field_simp [Complex.ofReal_ne_zero.mpr hsn.ne']
    ring
  have hCp (g : Space3 → ℂ) (hg : MemLp g 2 volume) (hb : lpNorm g 2 volume ≤ C / R ^ j) :
      eLpNorm g 2 volume ≤ ENNReal.ofReal (C / R ^ j) := by
    rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top, toReal_eLpNorm]
    exact ENNReal.ofReal_le_ofReal hb
  dsimp only
  rw [show (fun k => (w k * infraredWeight inverseHalf k : ℝ) •
      (weylScale • datedAxis c H hR k sc - amplitude c.hbar (canonicalPosition c H hθ hR) k sc)) =
      weylScale • q from hqEq,
    show (fun k => (w k * infraredWeight inverseHalf k : ℝ) •
      (weylScale • (Complex.I * datedAxis c H hR k sc) -
        amplitude c.hbar (canonicalMomentum c H hθ hR) k sc)) =
      (weylScale * s⁻¹) • (p + (s - 1) • f) from hpEq]
  constructor
  · have hm := hq'.const_smul weylScale
    refine ⟨hm, hCp _ hm ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hs, div_eq_mul_inv]
    have h : weylScale * A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hs hA, mul_nonneg hs (mul_nonneg hB hK)]
    exact (mul_le_mul_of_nonneg_left hqB' hs).trans (by rw [div_eq_mul_inv, ← mul_assoc]; gcongr)
  · have hm := (hp'.add (hf'.const_smul (s - 1))).const_smul (weylScale * s⁻¹)
    refine ⟨hm, hCp _ hm ?_⟩
    have htail : lpNorm ((s - 1) • f) 2 volume ≤ (B * K) / R ^ j := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
      calc
        _ ≤ (B / R ^ (j + 1)) * (K * R) :=
          mul_le_mul (hPair R hR hR' hlarge) hfB (lpNorm_nonneg ..) (by positivity)
        _ = _ := by rw [pow_succ]; field_simp
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ht]
    have hadd := (lpNorm_add_le (g := (s - 1) • f) hp' (by norm_num)).trans (add_le_add hpB' htail)
    rw [← add_div] at hadd
    exact (mul_le_mul htB hadd (lpNorm_nonneg ..) (by positivity)).trans_eq (by unfold C; ring)

/-- Every fixed real polynomial order and every fixed real decay order are
allowed by the normalized comparison. -/
theorem canonical_weighted_rpow_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ)
    (m j : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR →
      ∀ w : Space3 → ℝ, Measurable w → (∀ k, |w k| ≤ (1 + ‖k‖) ^ m) → ∀ inverseHalf : Bool,
        let eQ (k : Space3) := (w k * infraredWeight inverseHalf k : ℝ) •
          (weylScale • datedAxis c H hR k sc - amplitude c.hbar (canonicalPosition c H hθ hR) k sc)
        let eP (k : Space3) := (w k * infraredWeight inverseHalf k : ℝ) •
          (weylScale • (Complex.I * datedAxis c H hR k sc) -
            amplitude c.hbar (canonicalMomentum c H hθ hR) k sc)
        (MemLp eQ 2 volume ∧ eLpNorm eQ 2 volume ≤ ENNReal.ofReal (C / R ^ j)) ∧
        (MemLp eP 2 volume ∧ eLpNorm eP 2 volume ≤ ENNReal.ofReal (C / R ^ j)) := by
  obtain ⟨C, hC, hbound⟩ := canonical_weighted_rapid c H hθ ⌈m⌉₊ ⌈j⌉₊
  refine ⟨C, hC, fun R hR hR' hlarge hpair w hw hwb inverseHalf => ?_⟩
  have hp (k : Space3) : |w k| ≤ (1 + ‖k‖) ^ ⌈m⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (hwb k).trans (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg k]) (Nat.le_ceil m))
  have hd : R ^ j ≤ R ^ ⌈j⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR' (Nat.le_ceil j)
  have hc := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hR _) hd)
  obtain ⟨⟨hQ, hbQ⟩, ⟨hP, hbP⟩⟩ := hbound R hR hR' hlarge hpair w hw hp inverseHalf
  exact ⟨⟨hQ, hbQ.trans hc⟩, ⟨hP, hbP.trans hc⟩⟩

open QG.Scalar.Fields QG.Canonical.InstalledSupply
open private packet packet_int from QG.Scalar.Fields.Operators.PlaneVacuum

private abbrev OccupationOne := Fin 1 → ℕ

/-- The occupation permutation that exchanges zero and two on one oscillator. -/
def exchange : Equiv.Perm OccupationOne := Equiv.swap 0 (fun _ => 2)

theorem exchange_action : exchange 0 = (fun _ => 2) ∧ exchange (fun _ => 2) = 0 ∧
    ∀ i, i ≠ 0 → i ≠ (fun _ => 2) → exchange i = i :=
  ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _, fun i h₀ h₂ =>
    Equiv.swap_apply_of_ne_of_ne (x := i) h₀ h₂⟩

private theorem exchange_involutive : Function.Involutive exchange := by
  intro i
  exact DFunLike.congr_fun (Equiv.swap_swap (0 : OccupationOne) (fun _ => 2)) i

private theorem column_total {K : Hilbert} (F : Columns K OccupationOne) :
    Total (fun p : OccupationOne × F.rem.E => F.V p.1 p.2) := by
  apply (totalSpan _).mpr
  apply F.total.mono
  apply Submodule.span_mono
  intro u hu
  obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.mp hu
  exact ⟨(i,v), rfl⟩

private theorem column_exchange {K : Hilbert} (F : Columns K OccupationOne) :
    ∃ U : Unitary K K, ∀ i v, U (F.V i v) = F.V (exchange i) v := by
  let E : Equiv.Perm (OccupationOne × F.rem.E) := Equiv.prodCongr exchange (Equiv.refl _)
  have htotal : Total (fun p : OccupationOne × F.rem.E => F.V (exchange p.1) p.2) := by
    apply (totalSpan _).mpr
    change Dense (Submodule.span ℂ (Set.range ((fun p : OccupationOne × F.rem.E => F.V p.1 p.2) ∘ E)) : Set K.E)
    rw [E.surjective.range_comp]
    exact (totalSpan _).mp (column_total F)
  obtain ⟨U, hU⟩ := totalEquiv (column_total F) htotal (Matrix.ext fun p q => by
    rcases p with ⟨i,v⟩
    rcases q with ⟨j,u⟩
    simp only [Matrix.gram_apply]
    by_cases hij : i = j
    · subst j
      rw [(F.V i).inner_map_map, (F.V (exchange i)).inner_map_map]
    · rw [F.orthogonal i j hij, F.orthogonal _ _ (fun h => hij (exchange.injective h))])
  exact ⟨U, fun i v => hU (i,v)⟩

private theorem commutes_apply {K : Hilbert} {D : Op K} {V : Unitary K K}
    (h : Commute D (unitaryOp V)) (v : K.E) : D (V v) = V (D v) :=
  DFunLike.congr_fun h.eq v

private theorem ground_invariant {K : Hilbert} {n : ℕ} (A : PlaneAction K n) (D : Op K)
    (hD : ∀ z, Commute D (unitaryOp (A.W z))) : ∀ v ∈ A.ground, D v ∈ A.ground := by
  have havg (v : K.E) : D (A.average v) = A.average (D v) := by
    change D (∫ z, packet A v z) = ∫ z, packet A (D v) z
    rw [← D.integral_comp_comm (packet_int A v)]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [packet, map_smul, commutes_apply (hD z)])
  apply closure_minimal (s := (LinearMap.range A.average : Set K.E))
    (t := D ⁻¹' (A.ground : Set K.E))
  · rintro _ ⟨v,rfl⟩
    change D (A.average v) ∈ A.ground
    rw [havg]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.average _)
  · exact A.ground_closed.preimage D.continuous

private theorem copy_commutes {K M : Hilbert} {g s : ℕ} (A : PlaneAction K (g + s))
    (B : Resolution g s) (J : M.E ≃ₗᵢ[ℂ] Osc (g + s))
    (ht : Total (QG.Approximation.ket one_pos B J)) (D : Op K)
    (hD : ∀ z, Commute D (unitaryOp (A.W z))) (v : A.spectator.E) :
    let w : A.spectator.E := ⟨D v.val, ground_invariant A D hD _ v.property⟩
    ∀ u, D (A.copy B J v u) = A.copy B J w u := by
  dsimp only
  let w : A.spectator.E := ⟨D v.val, ground_invariant A D hD _ v.property⟩
  have h : D.comp (A.copy B J v) = A.copy B J w := by
    apply onTotal ht
    intro z
    change D (A.copy B J v (QG.Approximation.ket one_pos B J z)) =
      A.copy B J w (QG.Approximation.ket one_pos B J z)
    rw [A.copy_ket B J ht, A.copy_ket B J ht]
    exact commutes_apply (hD (PlaneAction.point B z)) v.val
  exact DFunLike.congr_fun h

private theorem exchange_commutes {K M : Hilbert} (A : PlaneAction K (1 + 0))
    (B : Resolution 1 0) (J : M.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (QG.Approximation.ket one_pos B J)) (U : Unitary K K)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) = (A.columns B J ht).V (exchange i) v)
    (D : Op K) (hD : ∀ z, Commute D (unitaryOp (A.W z))) : Commute (unitaryOp U) D := by
  show (unitaryOp U).comp D = D.comp (unitaryOp U)
  apply onTotal (column_total (A.columns B J ht))
  rintro ⟨i,v⟩
  let w : (A.columns B J ht).rem.E :=
    (⟨D v.val, ground_invariant A D hD _ v.property⟩ : A.spectator.E)
  have h (l : OccupationOne) : D ((A.columns B J ht).V l v) = (A.columns B J ht).V l w :=
    copy_commutes A B J ht D hD v _
  change U (D ((A.columns B J ht).V i v)) = D (U ((A.columns B J ht).V i v))
  rw [h, hU, hU, h]

private theorem support_smul {O : Set Space3} {u : Slice} (hu : SliceSupport u O) (t : ℝ) :
    SliceSupport (t • u) O :=
  ⟨(tsupport_smul_subset_right (fun _ : Space3 => t) _).trans hu.1,
    fun i j => (tsupport_smul_subset_right (fun _ : Space3 => t) _).trans (hu.2 i j)⟩

/-- The actual supported physical Weyl pair has an exact local occupation
involution. Every copy of occupation zero is exchanged with the same
spectator in occupation two, and all other columns are fixed. -/
theorem local_occupation_involution {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hpair : rawPairing c H hθ hR ≠ 0) :
    ∃ F : OscFrame w (Fin 1), ∃ U : Unitary x.H x.H,
      F.q = (fun _ => amplitude c.hbar (canonicalPosition c H hθ hR)) ∧
      F.p = (fun _ => amplitude c.hbar (canonicalMomentum c H hθ hR)) ∧
      unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
      Function.Involutive U ∧ ∀ i v, U (F.V i v) = F.V (exchange i) v := by
  let q := canonicalPosition c H hθ hR
  let p := canonicalMomentum c H hθ hR
  let h := canonical_shift c H hθ hR hpair
  let A := physicalPlane a S b hx w h
  obtain ⟨m, hm⟩ := dense_axes
  let B : Resolution 1 0 := splitResolution m hm 1 0
  let J : (oscillatorSpace 1).E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
  let ht := hermiteKet_total one_pos B J
  let F := A.columns B J ht
  have hlad (i : Fin 1) : ladderAt F (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (amplitude c.hbar q)) (w.Φ (amplitude c.hbar p)) i := by
    apply PlaneAction.ladder
    · simp_rw [PlaneAction.point_q_axis]
      change Stone _ (fun t => w.W (planeAmp _ _ (WithLp.toLp 2 (EuclideanSpace.single i t, 0))))
      simp_rw [planeAmp_q_axis]
      exact w.physical _ (h.1 i).1
    · simp_rw [PlaneAction.point_p_axis]
      change Stone _ (fun t => w.W (planeAmp _ _ (WithLp.toLp 2 (0, EuclideanSpace.single i t))))
      simp_rw [planeAmp_p_axis]
      exact w.physical _ (h.1 i).2
  obtain ⟨U, hU⟩ := column_exchange F
  refine ⟨⟨F, fun _ => amplitude c.hbar q, fun _ => amplitude c.hbar p, h, hlad⟩,
    U, rfl, rfl, ?_, ?_, hU⟩
  · intro D hD
    apply exchange_commutes A B J ht U hU D
    intro z
    obtain ⟨hQ, _, _, hP⟩ := canonical_data_support c H hθ hR
    let ℓ : Label := (z.fst 0 • q.1, z.snd 0 • p.2)
    have hℓ : ℓ = z.fst 0 • q + z.snd 0 • p := by
      simp [ℓ, q, p, canonicalPosition, canonicalMomentum, positionLabel, momentumLabel]
    have hkick : A.W z = x.kick ℓ := by
      change w.W (planeAmp (fun _ => amplitude c.hbar q) (fun _ => amplitude c.hbar p) z) = _
      rw [← w.extend, hℓ, amplitude_add_label, amplitude_smul_label, amplitude_smul_label]
      simp [planeAmp]
    rw [hkick]
    exact hD _ (Or.inl ⟨ℓ, support_smul hQ _, support_smul hP _, rfl⟩)
  · have he : (unitaryOp U).comp (unitaryOp U) = (1 : Op x.H) := by
      apply onTotal (column_total F)
      rintro ⟨i,v⟩
      change U (U (F.V i v)) = F.V i v
      rw [hU, hU, exchange_involutive]
    exact DFunLike.congr_fun he

end QG.Scalar.Binding.ReceiptPrecursorCompactPair

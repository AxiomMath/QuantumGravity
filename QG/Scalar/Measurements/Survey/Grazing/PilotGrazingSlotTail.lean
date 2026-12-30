import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalizedFourier
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

/-! Uniform half-weighted Fourier tails for ordinary grazing slots. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 2000000

open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private exteriorDensity exteriorDensity_nonneg exteriorDensity_sq_shift_integrable
  exteriorDensity_sq_integral from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

private theorem slotTail_decay {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (s : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ f ∈ U, ∀ z, (1 + ‖z‖)^s * ‖faceFlatComplexFourier f z‖ ≤ D := by
  let I := Finset.Iic (s, 0)
  let P := I.sup (schwartzSeminormFamily ℝ Space3 ℂ)
  have hP : Continuous P := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i
  obtain ⟨D, hD⟩ := hU.bddAbove_image (hP.comp grazingComplexFourier.continuous).continuousOn
  refine ⟨2^s * max 0 D, by positivity, fun f hf z => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (s, 0)) (k := s) (n := 0) le_rfl le_rfl (faceFlatComplexFourier f) z
  rw [norm_iteratedFDeriv_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [faceFlatComplexFourier_eq_grazing]
  exact (hD ⟨f, hf, rfl⟩).trans (le_max_right _ _)

private theorem slotTail_sqrt_bound {l : ℝ} (hl : 1 ≤ l) (x ξ : Space3)
    (hξ : ‖ξ‖ ≤ 2*l^2) : Real.sqrt ‖x‖ ≤ 2*l*(1 + ‖l⁻¹ • (x-ξ)‖) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let z := l⁻¹ • (x-ξ)
  have hx : l • z + ξ = x := by
    simp [z, smul_smul, mul_inv_cancel₀ hl₀.ne']
  change Real.sqrt ‖x‖ ≤ 2*l*(1 + ‖z‖)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    ‖x‖ ≤ l * ‖z‖ + 2*l^2 := by
      rw [← hx]
      exact (norm_add_le _ _).trans (by gcongr; rw [norm_smul, Real.norm_of_nonneg hl₀.le])
    _ ≤ l^2 * (‖z‖ + 2) := by
      have h := mul_le_mul_of_nonneg_right (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0))
        (norm_nonneg z)
      nlinarith only [h]
    _ ≤ (2*l*(1 + ‖z‖))^2 := by
      have h : ‖z‖ + 2 ≤ 4*(1 + ‖z‖)^2 := by
        nlinarith only [norm_nonneg z, sq_nonneg ‖z‖]
      calc
        _ ≤ l^2 * (4*(1 + ‖z‖)^2) := mul_le_mul_of_nonneg_left h (sq_nonneg l)
        _ = _ := by ring

private theorem slotTail_separation {K : ℝ} (hK : 0 < K) {p x : Space3}
    (hp₁ : 1/2 ≤ ‖p‖) (hp₂ : ‖p‖ ≤ 2)
    (hx : ‖K⁻¹ • x‖ ∉ Icc (1/4:ℝ) 4) :
    Real.sqrt K / 4 ≤ ‖(Real.sqrt K)⁻¹ • (x-K • p)‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le)] at hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg K))]
  have hs := Real.sqrt_pos.mpr hK
  rw [← div_eq_inv_mul, le_div_iff₀ hs]
  have hEq : Real.sqrt K / 4 * Real.sqrt K = K / 4 := by
    nlinarith only [Real.sq_sqrt hK.le]
  rw [hEq]
  have hp : ‖K • p‖ = K * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg hK.le]
  by_cases hLow : (1/4:ℝ) ≤ K⁻¹ * ‖x‖
  · have hHigh : 4 < K⁻¹ * ‖x‖ := lt_of_not_ge fun h => hx ⟨hLow, h⟩
    have h := (lt_div_iff₀ hK).mp (by simpa only [div_eq_inv_mul] using hHigh)
    have ht := norm_sub_norm_le x (K • p)
    rw [hp] at ht
    linarith only [ht, h, mul_le_mul_of_nonneg_left hp₂ hK.le, hK]
  · have h := (div_lt_iff₀ hK).mp (by simpa only [div_eq_inv_mul] using lt_of_not_ge hLow)
    have ht := norm_sub_norm_le (K • p) x
    rw [hp, norm_sub_rev] at ht
    linarith only [ht, h, mul_le_mul_of_nonneg_left hp₁ hK.le]

/-- The unsymmetrized Fourier branch. -/
private def slotTailBranch (l : ℝ) (N q : ℕ) (y ξ : Space3)
    (f : 𝓢(Space3, ℂ)) (x : Space3) : ℂ :=
  ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N:ℂ)^q * grazingCarrierPhase (-x) y *
    faceFlatComplexFourier f (l⁻¹ • (x-ξ))

private theorem slotTailBranch_continuous (l : ℝ) (N q : ℕ) (y ξ : Space3)
    (f : 𝓢(Space3, ℂ)) : Continuous (slotTailBranch l N q y ξ f) := by
  have hPhase : Continuous (fun x : Space3 => grazingCarrierPhase (-x) y) := by
    unfold grazingCarrierPhase
    fun_prop
  exact (continuous_const.mul hPhase).mul
    ((faceFlatComplexFourier f).continuous.comp
      ((continuous_id.sub (continuous_const (y := ξ))).const_smul l⁻¹))

private theorem slotTailBranch_bound {l D c : ℝ} (hl : 1 ≤ l) (hD : 0 ≤ D)
    (_hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (N q m : ℕ) (y ξ x : Space3)
    (hξ : ‖ξ‖ ≤ 2*l^2) (f : 𝓢(Space3, ℂ))
    (decay : ∀ z, (1 + ‖z‖)^(m+3) * ‖faceFlatComplexFourier f z‖ ≤ D)
    (sep : c ≠ 0 → (l/4)^m ≤ (1 + ‖l⁻¹ • (x-ξ)‖)^m) :
    c * Real.sqrt ‖x‖ * ‖slotTailBranch l N q y ξ f x‖ ≤
      (2*4^m*D) * ((N:ℝ)^q / l^m) * l⁻¹^2 * exteriorDensity (l⁻¹ • (x-ξ)) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  by_cases hc : c = 0
  · simp only [hc, zero_mul]
    exact mul_nonneg (by positivity) (exteriorDensity_nonneg _)
  let z := l⁻¹ • (x-ξ)
  let t := 1 + ‖z‖
  have hSq : 1 + ‖z‖^2 ≤ t^2 := by
    dsimp only [t]
    nlinarith only [norm_nonneg z]
  have hProduct : (c * Real.sqrt ‖x‖ * ‖faceFlatComplexFourier f z‖) *
      ((l/4)^m * (1 + ‖z‖^2)) ≤ 2*l*D := by
    calc
      _ ≤ (1 * (2*l*t) * ‖faceFlatComplexFourier f z‖) * (t^m * t^2) := by
        have hWeight : Real.sqrt ‖x‖ ≤ 2*l*t := slotTail_sqrt_bound hl x ξ hξ
        have hSep : (l/4)^m ≤ t^m := sep hc
        gcongr
      _ = 2*l*(t^(m+3)*‖faceFlatComplexFourier f z‖) := by
        rw [pow_add, show t^3 = t * t^2 by ring]
        ring
      _ ≤ 2*l*D := mul_le_mul_of_nonneg_left (decay z) (by positivity)
  have h := (le_div_iff₀ (show 0 < (l/4)^m * (1 + ‖z‖^2) by positivity)).2 hProduct
  have hlInv : 0 ≤ l⁻¹ ^ 3 := by positivity
  have hN : ‖(N:ℂ)‖ = (N:ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  simp only [slotTailBranch, norm_mul, norm_pow (N:ℂ) q, hN, Complex.norm_real,
    Real.norm_of_nonneg hlInv, phase_norm, mul_one]
  change c * Real.sqrt ‖x‖ * (l⁻¹^3 * (N:ℝ)^q * ‖faceFlatComplexFourier f z‖) ≤ _
  calc
    _ = (l⁻¹^3 * (N:ℝ)^q) * (c * Real.sqrt ‖x‖ * ‖faceFlatComplexFourier f z‖) := by ring
    _ ≤ (l⁻¹^3 * (N:ℝ)^q) * (2*l*D / ((l/4)^m * (1 + ‖z‖^2))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      simp only [exteriorDensity, ← show z = l⁻¹ • (x-ξ) from rfl, div_pow]
      field_simp

private theorem slotTail_weighted {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (q m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (N : ℕ) {K : ℝ}, 1 ≤ Real.sqrt K →
    ∀ (y p : Space3), ‖p‖ ≤ 2 →
    ∀ (H : Axis → Axis → 𝓢(Space3, ℂ)), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H i j)) →
    ∀ (c : Space3 → ℝ), Continuous c → (∀ k, c k ∈ Icc (0:ℝ) 1) →
    (∀ k, c k ≠ 0 →
      (Real.sqrt K/4)^m ≤ (1 + ‖(Real.sqrt K)⁻¹ • (k-K • p)‖)^m ∧
      (Real.sqrt K/4)^m ≤ (1 + ‖(Real.sqrt K)⁻¹ • (-k-K • p)‖)^m) →
    let A := weightedAmp (pilotGrazingSlotSpectrum N q K y p H) (fun k => c k * Real.sqrt ‖k‖)
    Amplitude A ∧ normAmp A ≤ C * ((N:ℝ)^q / (Real.sqrt K)^m) := by
  classical
  obtain ⟨D, hD, decay⟩ := slotTail_decay hU (m+3)
  let I := ∫ z, exteriorDensity z^2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let C₀ := 2*4^m*D
  let C := Real.sqrt ((Fintype.card Component : ℝ) * (2*I*C₀^2))
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro N K hl y p hp H hH hOdd c hContinuous hc sep A
  let l := Real.sqrt K
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hK : 0 ≤ K := by
    by_contra! h
    have hh := Real.sqrt_eq_zero_of_nonpos h.le
    linarith only [hl, hh]
  have hlK : l^2 = K := Real.sq_sqrt hK
  let ξ := K • p
  have hξ : ‖ξ‖ ≤ 2*l^2 := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_of_nonneg hK, hlK, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp hK
  let Z := pilotGrazingSlotSpectrum N q K y p H
  obtain ⟨u, _, hu⟩ := pilotGrazingModulatedSlot hl₀ y p H hOdd ((N:ℂ)^q)
  have hSlice : fourierSlice (u, 0) = Z := by
    funext k a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · change fourierSlice (u, 0) k (tt i j) = _
      simpa only [Z, pilotGrazingSlotSpectrum, Sum.elim_inl, hlK] using (hu k).2 i j
    · exact (hu k).1
  let T := (N:ℝ)^q / l^m
  let M := C₀ * T * l⁻¹^2
  have hM : 0 ≤ M := by dsimp [M, C₀, T]; positivity
  let r (x : Space3) := exteriorDensity (l⁻¹ • (x-ξ))
  let r' (x : Space3) := exteriorDensity (l⁻¹ • (x- -ξ))
  have hr (x : Space3) : r (-x) = r' x := by
    have hNeg : -x-ξ = -(x- -ξ) := by abel
    simp only [r, r', exteriorDensity, hNeg, smul_neg, norm_neg]
  let G (k : Space3) := M^2 * (r k^2 + r' k^2)
  have hG : Integrable G := ((exteriorDensity_sq_shift_integrable ξ (inv_pos.mpr hl₀)).add
    (exteriorDensity_sq_shift_integrable (-ξ) (inv_pos.mpr hl₀))).const_mul _
  have hGI : (∫ k, G k) ≤ (2*I*C₀^2) * T^2 := by
    dsimp only [G, r, r']
    rw [integral_const_mul, integral_add
      (exteriorDensity_sq_shift_integrable ξ (inv_pos.mpr hl₀))
      (exteriorDensity_sq_shift_integrable (-ξ) (inv_pos.mpr hl₀)),
      exteriorDensity_sq_integral ξ (inv_pos.mpr hl₀),
      exteriorDensity_sq_integral (-ξ) (inv_pos.mpr hl₀)]
    change M^2 * (((l⁻¹)^3)⁻¹ * I + ((l⁻¹)^3)⁻¹ * I) ≤ _
    have hSimplify : M^2 * (((l⁻¹)^3)⁻¹ * I + ((l⁻¹)^3)⁻¹ * I) =
        ((2*I*C₀^2) * T^2) * l⁻¹ := by
      dsimp only [M]
      field_simp; ring
    rw [hSimplify]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hl)
  have hApply (k : Space3) (i j : Axis) :
      A k (tt i j) = ((c k * Real.sqrt ‖k‖ : ℝ) : ℂ) *
        ((slotTailBranch l N q y ξ (H i j) k + conj (slotTailBranch l N q y ξ (H i j) (-k)))/2) := by
    simp only [A, weightedAmp, Pi.smul_apply, Complex.real_smul, pilotGrazingSlotSpectrum,
      tt, Sum.elim_inl, slotTailBranch, l, ξ]
  have hContinuousA (a : Component) : Continuous fun k => A k a := by
    rcases a with ⟨i,j⟩ | ⟨⟩
    · change Continuous fun k => A k (tt i j)
      simp_rw [hApply]
      have hBranch := slotTailBranch_continuous l N q y ξ (H i j)
      exact (Complex.continuous_ofReal.comp (hContinuous.mul (Real.continuous_sqrt.comp continuous_norm))).mul
        ((hBranch.add (Complex.continuous_conj.comp (hBranch.comp continuous_neg))).div_const _)
    · change Continuous fun k => A k sc
      simpa only [A, weightedAmp, pilotGrazingSlotSpectrum, sc, Sum.elim_inr, Pi.smul_apply,
        smul_zero] using (continuous_const : Continuous fun _ : Space3 => (0:ℂ))
  have hPoint (k : Space3) (a : Component) : ‖A k a‖^2 ≤ G k := by
    rcases a with ⟨i,j⟩ | ⟨⟩
    · have hPlus := slotTailBranch_bound hl hD (hc k).1 (hc k).2 N q m y ξ k hξ
        (H i j) (decay _ (hH i j)) (fun h => (sep k h).1)
      have hMinus := slotTailBranch_bound hl hD (hc k).1 (hc k).2 N q m y ξ (-k) hξ
        (H i j) (decay _ (hH i j)) (fun h => (sep k h).2)
      change _ ≤ M * r k at hPlus
      rw [norm_neg] at hMinus
      change _ ≤ M * r (-k) at hMinus
      rw [hr] at hMinus
      change ‖A k (tt i j)‖^2 ≤ _
      rw [hApply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hc k).1 (Real.sqrt_nonneg _)), norm_div,
        show ‖(2:ℂ)‖ = 2 from by norm_num]
      have hSum := norm_add_le (slotTailBranch l N q y ξ (H i j) k)
        (conj (slotTailBranch l N q y ξ (H i j) (-k)))
      rw [Complex.norm_conj] at hSum
      have hBound : c k * Real.sqrt ‖k‖ *
          (‖slotTailBranch l N q y ξ (H i j) k +
            conj (slotTailBranch l N q y ξ (H i j) (-k))‖ / 2) ≤
          (M * r k + M * r' k) / 2 := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (mul_le_mul_of_nonneg_left hSum (by have := (hc k).1; positivity)).trans
          (by rw [mul_add]; exact add_le_add hPlus hMinus)
      refine (pow_le_pow_left₀ (by have := (hc k).1; positivity) hBound 2).trans ?_
      dsimp only [G]
      nlinarith only [sq_nonneg (M * r k - M * r' k), sq_nonneg (M * r k), sq_nonneg (M * r' k)]
    · change ‖A k sc‖^2 ≤ _
      simp only [A, weightedAmp, pilotGrazingSlotSpectrum, sc, Sum.elim_inr, Pi.smul_apply,
        smul_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      dsimp only [G]
      positivity
  have hInt (a : Component) : Integrable (fun k => ‖A k a‖^2) := by
    refine hG.mono' ((hContinuousA a).norm.pow 2).aestronglyMeasurable (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPoint k a
  have hAmp : Amplitude A := by
    refine ⟨fun a => (memLp_two_iff_integrable_sq_norm
      (hContinuousA a).aestronglyMeasurable).2 (hInt a), .of_forall fun k => ?_⟩
    have hZ : Screen k (Z k) := hSlice ▸ fourierSlice_screen (u, 0) k
    exact (by simpa only [A, Z, weightedAmp, Complex.coe_smul] using
      screen_smul ((c k * Real.sqrt ‖k‖ : ℝ) : ℂ) hZ)
  refine ⟨hAmp, le_of_sq_le_sq ?_ (by dsimp [C, T]; positivity)⟩
  have hNorm : normAmp A ^ 2 = ∫ k, sq A k := by
    have hp : (pairAmp A A).re = ∫ k, sq A k := by
      simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        integral_complex_ofReal, Complex.ofReal_re]
    rw [normAmp, hp]
    exact Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hNorm]
  change (∫ k, sq A k) ≤ (C*T)^2
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ (Fintype.card Component : ℝ) * (2*I*C₀^2) by positivity)]
  calc
    _ = ∑ a : Component, ∫ k, ‖A k a‖^2 := by
      unfold ScalarModel.sq
      rw [integral_finsetSum _ fun a _ => hInt a]
    _ ≤ ∑ _ : Component, (2*I*C₀^2) * T^2 :=
      Finset.sum_le_sum fun a _ => (integral_mono (hInt a) hG (fun k => hPoint k a)).trans hGI
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem pilotGrazingSlotTail {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (q d : ℕ) (χ : Space3 → ℝ) (hχ : Continuous χ)
    (hχ₀ : ∀ k, χ k ∈ Icc (0:ℝ) 1) (hχ₁ : ∀ k, ‖k‖ ∈ Icc (1/4:ℝ) 4 → χ k = 1) :
    ∀ᶠ N : ℕ in atTop, ∀ {K : ℝ}, (N:ℝ)^2 ≤ K →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ (H : Axis → Axis → 𝓢(Space3, ℂ)), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H i j)) →
    let Z := pilotGrazingSlotSpectrum N q K y p H
    let A := weightedAmp Z (fun k => Real.sqrt ‖k‖)
    let B := weightedAmp A (fun k => χ (K⁻¹ • k))
    Amplitude A ∧ Amplitude B ∧ normAmp (A - B) ≤ ((N:ℝ)⁻¹)^d := by
  obtain ⟨C, hC, hWeighted⟩ := slotTail_weighted hU q (q+d+1)
  obtain ⟨_, _, hFull⟩ := slotTail_weighted hU q 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 C)
  filter_upwards [eventually_ge_atTop n] with N hN
  intro K hK y p hp₁ hp₂ H hH hOdd Z A B
  have hN₁ : 1 ≤ (N:ℝ) :=
    (le_max_left 1 C).trans (hn.le.trans (Nat.cast_le.mpr hN))
  have hNC : C ≤ (N:ℝ) :=
    (le_max_right 1 C).trans (hn.le.trans (Nat.cast_le.mpr hN))
  have hN₀ : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hScale : (N:ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq hN₀.le]
    exact Real.sqrt_le_sqrt hK
  have hl := hN₁.trans hScale
  let b (k : Space3) := χ (K⁻¹ • k)
  have hb : Continuous b := hχ.comp (continuous_id.const_smul K⁻¹)
  have hA : Amplitude A := by
    simpa only [A, Z, one_mul] using
      (hFull N hl y p hp₂ H hH hOdd (fun _ => 1) continuous_const
        (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => by simp)).1
  have hB : Amplitude B := by
    have h := (hFull N hl y p hp₂ H hH hOdd b hb (fun k => hχ₀ _) (fun _ _ => by simp)).1
    have hEq : B = weightedAmp Z (fun k => b k * Real.sqrt ‖k‖) := by
      funext k
      simp only [B, A, b, weightedAmp, smul_smul]
    rw [hEq]
    exact h
  let c (k : Space3) := 1 - b k
  have hc : ∀ k, c k ∈ Icc (0:ℝ) 1 := fun k =>
    ⟨sub_nonneg.mpr (hχ₀ _).2, sub_le_self _ (hχ₀ _).1⟩
  have hSep (k : Space3) (hk : c k ≠ 0) : ‖K⁻¹ • k‖ ∉ Icc (1/4:ℝ) 4 := fun h =>
    hk (sub_eq_zero.mpr (hχ₁ _ h).symm)
  have hTail := (hWeighted N hl y p hp₂ H hH hOdd c (continuous_const.sub hb) hc
    (fun k hk => by
      have hNeg : ‖K⁻¹ • (-k)‖ ∉ Icc (1/4:ℝ) 4 := by simpa only [smul_neg, norm_neg] using hSep k hk
      have hPos := slotTail_separation hK₀ hp₁ hp₂ (hSep k hk)
      have hNeg' := slotTail_separation hK₀ hp₁ hp₂ hNeg
      exact ⟨pow_le_pow_left₀ (by positivity) (by linarith only [hPos]) _,
        pow_le_pow_left₀ (by positivity) (by linarith only [hNeg']) _⟩)).2
  have hDifference : A - B = weightedAmp Z (fun k => c k * Real.sqrt ‖k‖) := by
    funext k
    change Real.sqrt ‖k‖ • Z k - b k • (Real.sqrt ‖k‖ • Z k) = (c k * Real.sqrt ‖k‖) • Z k
    dsimp only [c]
    rw [← smul_smul, sub_smul, one_smul]
  refine ⟨hA, hB, ?_⟩
  rw [hDifference]
  refine hTail.trans ?_
  calc
    C * ((N:ℝ)^q / (Real.sqrt K)^(q+d+1)) ≤
        (N:ℝ) * ((N:ℝ)^q / (N:ℝ)^(q+d+1)) := by gcongr
    _ = ((N:ℝ)⁻¹)^d := by
      rw [pow_add, pow_add, pow_one, inv_pow]
      field_simp

end QG.Scalar.Measurements.Stations

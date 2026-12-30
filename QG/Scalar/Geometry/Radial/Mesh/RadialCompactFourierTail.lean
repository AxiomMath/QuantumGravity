import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler

/-! Common higher Fourier bounds from the physical slice decay estimates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (decay)
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private integrable_complex_gradient_weight integral_fourier_phase sliceProfile
  from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalEnergy physicalEnergy_eq from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private position_contDiff_orders velocity_contDiff_orders
  from QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem bracket_ge_one (x : Space3) : 1 ≤ ScalarModel.bracket x := by
  unfold ScalarModel.bracket
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

private theorem norm_le_bracket (x : Space3) : ‖x‖ ≤ ScalarModel.bracket x := by
  unfold ScalarModel.bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem spatialDerivative_smooth {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : List Axis) : ContDiff ℝ ∞ (spatialDerivative f a) := by
  induction a with
  | nil => exact hf
  | cons i a ha =>
    change ContDiff ℝ ∞ (fun x => fderiv ℝ (spatialDerivative f a) x (axis i))
    exact (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem fourier_partialD_real {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f)
    (h₀ : Integrable (fun x => (f x : ℂ)))
    (h₁ : ∀ i : Axis, Integrable (partialD f i))
    (h₂ : ∀ i : Axis, Integrable (fun x => ‖x‖ * ‖partialD f i x‖))
    (i : Axis) (k : Space3) :
    𝓕 (fun x => (partialD f i x : ℂ)) k =
      ((2 * Real.pi * ⟪k, axis i⟫_ℝ : ℝ) : ℂ) * Complex.I * 𝓕 (fun x => (f x : ℂ)) k := by
  let g (x : Space3) : ℂ := f x
  have hGrad := (integrable_complex_gradient_weight hf h₁ h₂).1
  have hDiff := (Complex.ofRealCLM.contDiff.comp hf).differentiable one_ne_zero
  have hEq (x : Space3) : ((partialD f i x : ℝ) : ℂ) = fderiv ℝ g x (axis i) := by
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ f) x (axis i)
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rfl
  simp only [hEq]
  let Q (x : Space3) := fderiv ℝ g x (axis i)
  have hG : Integrable (fderiv ℝ g) := hGrad
  have hQval : 𝓕 Q k = (𝓕 (fderiv ℝ g) k) (axis i) := by
    rw [Real.fourier_eq' Q k, Real.fourier_eq' (fderiv ℝ g) k,
      ContinuousLinearMap.integral_apply (integral_fourier_phase hG k) (axis i)]
    rfl
  change 𝓕 Q k = _
  rw [hQval, Real.fourier_fderiv (f := g) h₀ hDiff hG, VectorFourier.fourierSMulRight_apply]
  simp only [neg_apply, neg_smul, smul_neg, neg_neg, Complex.real_smul,
    Complex.ofReal_mul]
  rw [smul_eq_mul]
  have hInner : innerSL ℝ k (axis i) = ⟪k, axis i⟫_ℝ := rfl
  rw [hInner]
  change (2 * (Real.pi : ℂ) * Complex.I) * ((⟪k, axis i⟫_ℝ : ℂ) * 𝓕 g k) =
    ((2 : ℝ) : ℂ) * Real.pi * (⟪k, axis i⟫_ℝ : ℂ) * Complex.I * 𝓕 g k
  push_cast
  ring

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- All spatial words on the physical scalar velocity and the three
configuration gradient profiles share an integrated envelope per order.
The first spatial weight is for the integration-by-parts step. -/
private theorem compact_profile_spatial_decay (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ q : Option Axis, ∀ a : List Axis, a.length = n →
      ∀ x : Space3, |spatialDerivative (sliceProfile (A.y t) q) a x| ≤
        B / ScalarModel.bracket x ^ (4 + n) := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary I hI n
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary I hI (n+1)
  let B := |B₀ 0| + |B₁ 0|
  have hB₀ : B₀ 0 ≤ B := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hB₁ : B₁ 0 ≤ B := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨B, by dsimp [B]; positivity, fun t ht q a ha x => ?_⟩
  have hb : 0 < ScalarModel.bracket x := zero_lt_one.trans_le (bracket_ge_one x)
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  cases q with
  | none =>
    exact (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg hb.le _))).trans
      (((h₀ t ht).1 x a ha).trans hB₀)
  | some j =>
    have hAppend : spatialDerivative (sliceProfile (A.y t) (some j)) a =
        spatialDerivative (position (A.y t) sc) (a ++ [j]) := by
      simp only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [hAppend, show 4+n = 3+(n+1) by omega]
    exact (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (pow_nonneg hb.le _))).trans
      (((h₁ t ht).1 x (a ++ [j]) (by simp [ha])).trans hB₁)

private theorem profile_smooth {y : Amp} (hy : SmoothEnergy y) (q : Option Axis) :
    ContDiff ℝ ∞ (sliceProfile y q) := by
  cases q with
  | none => exact contDiff_infty.mpr (velocity_contDiff_orders hy sc)
  | some i =>
    simpa only [sliceProfile, spatialDerivative, List.foldr_cons, List.foldr_nil] using
      spatialDerivative_smooth (contDiff_infty.mpr (position_contDiff_orders hy sc)) [i]

private theorem profile_word_fourier (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ t ∈ I, ∀ q : Option Axis,
      ∀ (n : ℕ) (i : Axis) (k : Space3),
        (2 * Real.pi * |⟪k, axis i⟫_ℝ|) ^ n *
          ‖𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ)) k‖ ≤ C n := by
  choose B hB hb using fun n => compact_profile_spatial_decay A hI n
  let C (n : ℕ) := B n * ∫ x, radialDecayWeight x
  refine ⟨C, fun n => mul_nonneg (hB n) (integral_nonneg fun x => by
    unfold radialDecayWeight ScalarModel.bracket; positivity), fun t ht q n i k => ?_⟩
  let f := sliceProfile (A.y t) q
  let F (a : List Axis) (x : Space3) : ℂ := spatialDerivative f a x
  have hs := profile_smooth (A.lift t).2.1 q
  have hb₀ (a : List Axis) (x : Space3) : ‖F a x‖ ≤ B a.length * radialDecayWeight x := by
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_eq_abs, radialDecayWeight, ← div_eq_mul_inv]
    exact (hb a.length t ht q a rfl x).trans
      (div_le_div_of_nonneg_left (hB _) (by unfold ScalarModel.bracket; positivity)
        (pow_le_pow_right₀ (bracket_ge_one x) (by omega)))
  have hi (a : List Axis) : Integrable (F a) :=
    (radialDecayWeight_integrable.const_mul (B a.length)).mono'
      (Complex.ofRealCLM.continuous.comp (spatialDerivative_smooth hs a).continuous).aestronglyMeasurable
      (.of_forall (hb₀ a))
  have hWeighted (a : List Axis) (j : Axis) :
      Integrable (fun x => ‖x‖ * ‖partialD (spatialDerivative f a) j x‖) := by
    refine (radialDecayWeight_integrable.const_mul (B (j :: a).length)).mono'
      (continuous_norm.mul (spatialDerivative_smooth hs (j :: a)).continuous.norm).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖x‖ * |spatialDerivative f (j :: a) x| ≤ _
    calc
      _ ≤ ScalarModel.bracket x * (B (j :: a).length / ScalarModel.bracket x ^ (4 + (j :: a).length)) :=
        mul_le_mul (norm_le_bracket x) (hb _ t ht q (j :: a) rfl x) (abs_nonneg _) ((zero_lt_one.trans_le (bracket_ge_one x)).le)
      _ ≤ ScalarModel.bracket x * (B (j :: a).length / ScalarModel.bracket x ^ 5) := by
        have hLen : 5 ≤ 4 + (j :: a).length := by
          simp only [List.length_cons]
          omega
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (hB _) (pow_pos (zero_lt_one.trans_le (bracket_ge_one x)) _)
            (pow_le_pow_right₀ (bracket_ge_one x) hLen))
          (zero_lt_one.trans_le (bracket_ge_one x)).le
      _ = B (j :: a).length * radialDecayWeight x := by
        unfold radialDecayWeight
        have hx := (zero_lt_one.trans_le (bracket_ge_one x)).ne'
        field_simp [hx]
  let M : ℂ := ((2 * Real.pi * ⟪k, axis i⟫_ℝ : ℝ) : ℂ) * Complex.I
  have hRec (a : List Axis) : 𝓕 (F (i :: a)) k = M * 𝓕 (F a) k := by
    exact fourier_partialD_real (contDiff_infty.mp (spatialDerivative_smooth hs a) 1) (hi a)
      (fun j => Complex.reCLM.integrable_comp (hi (j :: a))) (hWeighted a) i k
  have hWord (m : ℕ) : 𝓕 (F (List.replicate m i)) k = M ^ m * 𝓕 (F []) k := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [List.replicate_succ, hRec, hm, pow_succ']
      exact (mul_assoc M (M ^ m) _).symm
  have hN : ‖M‖ = 2 * Real.pi * |⟪k, axis i⟫_ℝ| := by
    rw [show M = (2 * (Real.pi : ℂ) * (⟪k, axis i⟫_ℝ : ℂ)) * Complex.I by
      simp [M]]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, abs_of_pos Real.pi_pos]
  have he := congrArg norm (hWord n)
  rw [norm_mul, norm_pow, hN] at he
  change _ * ‖𝓕 (F []) k‖ ≤ _
  rw [← he]
  have hBound : (∫ x, ‖F (List.replicate n i) x‖) ≤ C n := by
    dsimp only [C]
    rw [← integral_const_mul]
    apply integral_mono (hi _).norm (radialDecayWeight_integrable.const_mul _)
    intro x
    simpa only [List.length_replicate] using hb₀ (List.replicate n i) x
  exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans hBound

private theorem norm_le_three_axis (k : Space3) :
    ∃ i : Axis, ‖k‖ ≤ 3 * |⟪k, axis i⟫_ℝ| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset Axis)
    (fun i => |k i|) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  rw [show ⟪k, axis i⟫_ℝ = k i by simp [axis, EuclideanSpace.inner_single_right]]
  calc
    ‖k‖ = ‖∑ j, k j • axis j‖ := congrArg norm (QG.Geometry.axis_sum k).symm
    _ ≤ ∑ j, ‖k j • axis j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, |k i| := Finset.sum_le_sum fun j _ => by
      simpa only [norm_smul, Real.norm_eq_abs, show ∀ j : Axis, ‖axis j‖ = 1 by
        intro l; simp [axis, PiLp.norm_single], mul_one] using hi j (Finset.mem_univ j)
    _ = _ := by simp [Axis]

private theorem compact_physicalEnergy_frequency_bound (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ t ∈ I, ∀ n (k : Space3),
      ‖k‖ ^ n * ‖physicalEnergy (A.y t) k‖ ≤ C n := by
  obtain ⟨B, hB, hWord⟩ := profile_word_fourier A hI
  let c := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  let D (n : ℕ) := ‖c‖ * ((3 * angularUnit / (2 * Real.pi)) ^ n * B n)
  have hScalePos : 0 ≤ 3 * angularUnit / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (by norm_num) angularUnit_pos.le) (by positivity)
  have hD (n : ℕ) : 0 ≤ D n :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hScalePos n) (hB n))
  refine ⟨fun n => ‖Complex.I / (Real.sqrt 2 : ℂ)‖ * (D n + ∑ _ : Axis, D n),
    fun n => mul_nonneg (norm_nonneg _) (add_nonneg (hD n)
      (Finset.sum_nonneg fun _ _ => hD n)), fun t ht n k => ?_⟩
  have hForward (q : Option Axis) :
      ‖k‖ ^ n * ‖physicalForward (sliceProfile (A.y t) q) k‖ ≤ D n := by
    let w := angularUnit⁻¹ • k
    let L : ℝ := 3 * angularUnit / (2 * Real.pi)
    obtain ⟨i, hi⟩ := norm_le_three_axis w
    have hwu : ‖w‖ = angularUnit⁻¹ * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr angularUnit_pos.le)]
    have hwk : ‖k‖ = angularUnit * ‖w‖ := by
      rw [hwu, ← mul_assoc, mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
    have hL : 0 ≤ L := hScalePos
    have hScale : ‖k‖ ≤ L * (2 * Real.pi * |⟪w, axis i⟫_ℝ|) := by
      rw [hwk]
      refine (mul_le_mul_of_nonneg_left hi angularUnit_pos.le).trans_eq ?_
      dsimp only [L]
      field_simp
    rw [physicalForward, norm_smul, mul_left_comm]
    change ‖c‖ * (_ * _) ≤ ‖c‖ * (L ^ n * B n)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      _ ≤ (L * (2 * Real.pi * |⟪w, axis i⟫_ℝ|)) ^ n *
          ‖𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ)) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hScale n) (norm_nonneg _)
      _ ≤ L ^ n * B n := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hWord t ht q n i w) (pow_nonneg hL n)
  have hFlux (i : Axis) : ‖(QG.Scalar.Geometry.Dirichlet.fluxWeight i k : ℂ)‖ ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hkn
    · simp [QG.Scalar.Geometry.Dirichlet.fluxWeight]
    rw [Complex.norm_real, Real.norm_eq_abs, QG.Scalar.Geometry.Dirichlet.fluxWeight,
      abs_div, abs_of_nonneg (norm_nonneg k)]
    exact (div_le_iff₀ (norm_pos_iff.mpr hkn)).2 (by
      simpa only [one_mul, ← Real.norm_eq_abs] using PiLp.norm_apply_le k i)
  rw [physicalEnergy, norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add (hForward none) ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_left_comm]
  exact (mul_le_of_le_one_left (by positivity) (hFlux i)).trans (hForward (some i))

/-- The physical decay controls the Fourier energy `xNorm p` uniformly
on compact continuation date sets, at every finite order. -/
theorem continuation_compact_xNorm_bound (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) (p : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ I, xNorm p (A.y t) ≤ B := by
  obtain ⟨C, hC, hFrequency⟩ := compact_physicalEnergy_frequency_bound A hI
  let n := p + 4
  let D := 2 ^ n * (C 0 + C n)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (add_nonneg (hC 0) (hC n))
  have hW : MemLp radialDecayWeight 2 (volume : Measure Space3) := by
    apply (memLp_two_iff_integrable_sq radialDecayWeight_integrable.aestronglyMeasurable).2
    refine radialDecayWeight_integrable.mono'
      ((radialDecayWeight_integrable.aestronglyMeasurable).pow 2) (.of_forall fun k => ?_)
    have h₀ : 0 ≤ radialDecayWeight k := by unfold radialDecayWeight ScalarModel.bracket; positivity
    have h₁ : radialDecayWeight k ≤ 1 := inv_le_one_of_one_le₀
      (one_le_pow₀ (bracket_ge_one k))
    rw [Real.norm_of_nonneg (sq_nonneg _), _root_.sq]
    exact mul_le_of_le_one_left h₀ h₁
  refine ⟨D * lpNorm radialDecayWeight 2 volume, mul_nonneg hD lpNorm_nonneg, fun t ht => ?_⟩
  let Y := xWeight p (A.y t)
  have hY : Amplitude Y := (A.lift t).2.1 p
  have hScalar : Y =ᵐ[volume] scalar Y := by
    filter_upwards [(A.lift t).1] with k hk
    funext b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · change bracket k ^ p • A.y t k (tt i j) = 0
      rw [hk i j, smul_zero]
    · rfl
  have hMaj := hW.const_smul D
  have hPoint : ∀ᵐ k ∂volume, ‖Y k sc‖ ≤ ‖(D • radialDecayWeight) k‖ := by
    filter_upwards [physicalEnergy_eq A t] with k hk
    have hb : 0 < bracket k := zero_lt_one.trans_le (bracket_ge_one k)
    have hBound (v : ℝ) (hv : 0 ≤ v) (hbv : bracket k ≤ 2 * v)
        (hE : v ^ n * ‖physicalEnergy (A.y t) k‖ ≤ C 0 + C n) :
        bracket k ^ n * ‖physicalEnergy (A.y t) k‖ ≤ D := by
      calc
        _ ≤ (2 * v) ^ n * ‖physicalEnergy (A.y t) k‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbv n) (norm_nonneg _)
        _ ≤ D := by
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left hE (by positivity)
    have hLarge : bracket k ^ n * ‖physicalEnergy (A.y t) k‖ ≤ D := by
      by_cases hs : ‖k‖ ≤ 1
      · apply hBound 1 zero_le_one
        · unfold bracket
          apply (Real.sqrt_le_iff).2
          constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg k)]
        · rw [one_pow, one_mul]
          have he := hFrequency t ht 0 k
          simp only [pow_zero, one_mul] at he
          exact he.trans (le_add_of_nonneg_right (hC n))
      · have hs' := le_of_not_ge hs
        apply hBound ‖k‖ (norm_nonneg _)
        · unfold bracket
          apply (Real.sqrt_le_iff).2
          constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs' (norm_nonneg k)]
        · exact (hFrequency t ht n k).trans (le_add_of_nonneg_left (hC 0))
    change ‖bracket k ^ p • A.y t k sc‖ ≤ ‖D • radialDecayWeight k‖
    rw [← hk, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hb.le _),
      Real.norm_of_nonneg hD, Real.norm_of_nonneg (by unfold radialDecayWeight; positivity),
      radialDecayWeight, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hb _)).2
    convert hLarge using 1
    dsimp only [n]
    rw [pow_add]
    ring
  have hLp : lpNorm (fun k => Y k sc) 2 volume ≤ lpNorm (D • radialDecayWeight) 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toNNReal_mono hMaj.eLpNorm_ne_top (eLpNorm_mono_ae (hY.1 sc).aestronglyMeasurable hPoint)
  change normAmp Y ≤ _
  rw [normAmp_congr hScalar, normAmp_scalar_eq_lpNorm hY]
  exact hLp.trans_eq (by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hD])

end QG.Scalar.Geometry

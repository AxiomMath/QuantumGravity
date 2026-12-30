import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
import QG.Scalar.Geometry.Dirichlet.DilationFourierEnvelope

/-! Uniform finite moments of the dilation quotient of the physical scalar spectrum. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Integration
open QG.ScalarModel QG.Canonical.BH QG.Scalar.Geometry
open private radialDecayWeight radialDecayWeight_integrable profile_fourier_euler_of_decay
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private bracket_ge_one norm_le_bracket spatialDerivative_smooth fourier_partialD_real
  compact_profile_spatial_decay profile_smooth norm_le_three_axis
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile physicalEnergy flux_on_ray
  from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem radial_moment_secant {F : ℝ → ℂ} {C : ℝ}
    (hF : ∀ u ∈ Icc (1 : ℝ) 2, ‖F u‖ ≤ C ∧
      ∃ d, HasDerivAt F d u ∧ ‖u • d‖ ≤ C)
    (m : ℕ) {L : ℝ} (hL : 1 < L) (h₂ : L ≤ 2) :
    ‖L ^ 2 • F L - L ^ m • F 1‖ ≤
      ((6 + (m : ℝ) * 2 ^ (m - 1)) * C) * (L - 1) := by
  let G (u : ℝ) : ℂ := u ^ 2 • F u - u ^ m • F 1
  let D (u : ℝ) : ℂ := u ^ 2 • deriv F u + (2 * u) • F u -
    ((m : ℝ) * u ^ (m - 1)) • F 1
  have hOne : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have hD (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2) :
      HasDerivWithinAt G (D u) (Icc (1 : ℝ) 2) u ∧
        ‖D u‖ ≤ (6 + (m : ℝ) * 2 ^ (m - 1)) * C := by
    obtain ⟨hFu, d, hd, hdB⟩ := hF u hu
    have h₀ : 0 ≤ u := zero_le_one.trans hu.1
    refine ⟨?_, ?_⟩
    · dsimp only [G, D]
      rw [hd.deriv]
      simpa only [Pi.sub_def, Pi.smul_apply', Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (((hasDerivAt_pow 2 u).smul hd).sub
          ((hasDerivAt_pow m u).smul_const (F 1))).hasDerivWithinAt
    · have hEuler : ‖u ^ 2 • deriv F u‖ ≤ 2 * C := by
        rw [hd.deriv, pow_two, ← smul_smul, norm_smul, Real.norm_of_nonneg h₀]
        exact mul_le_mul hu.2 hdB (norm_nonneg _) (by norm_num)
      have hValue : ‖(2 * u) • F u‖ ≤ 4 * C := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith [hu.2]) hFu (norm_nonneg _) (by norm_num)
      have hBase : ‖((m : ℝ) * u ^ (m - 1)) • F 1‖ ≤ (m : ℝ) * 2 ^ (m - 1) * C := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hu.2 _) (by positivity))
          (hF 1 hOne).1 (norm_nonneg _) (by positivity)
      dsimp only [D]
      calc
        _ ≤ (‖u ^ 2 • deriv F u‖ + ‖(2 * u) • F u‖) +
            ‖((m : ℝ) * u ^ (m - 1)) • F 1‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ (2 * C + 4 * C) + (m : ℝ) * 2 ^ (m - 1) * C :=
          add_le_add (add_le_add hEuler hValue) hBase
        _ = _ := by ring
  have hMean := (convex_Icc (1 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hD u hu).1) (fun u hu => (hD u hu).2) hOne ⟨hL.le, h₂⟩
  simpa only [G, one_pow, one_smul, sub_self, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hL.le)]
    using hMean

private def axisFourierFactor (i : Axis) (k : Space3) : ℂ :=
  ((2 * Real.pi * ⟪k, axis i⟫_ℝ : ℝ) : ℂ) * Complex.I

private theorem axisFourierFactor_norm (i : Axis) (k : Space3) :
    ‖axisFourierFactor i k‖ = 2 * Real.pi * |⟪k, axis i⟫_ℝ| := by
  rw [axisFourierFactor, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private theorem axisFourierFactor_smul (i : Axis) (s : ℝ) (k : Space3) :
    axisFourierFactor i (s • k) = (s : ℂ) * axisFourierFactor i k := by
  rw [axisFourierFactor, axisFourierFactor, real_inner_smul_left]
  push_cast
  ring

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem compact_profile_word_transform (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {t : ℝ} (ht : t ∈ K) (q : Option Axis)
    (i : Axis) (m : ℕ) (k : Space3) :
    𝓕 (fun x => (spatialDerivative (sliceProfile (A.y t) q) (List.replicate m i) x : ℂ)) k =
      axisFourierFactor i k ^ m * 𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ)) k := by
  choose B hB hb using fun n => compact_profile_spatial_decay A hK n
  let f := sliceProfile (A.y t) q
  let F (a : List Axis) (x : Space3) : ℂ := spatialDerivative f a x
  have hs := profile_smooth (A.lift t).2.1 q
  have hi (a : List Axis) : Integrable (F a) := by
    refine (radialDecayWeight_integrable.const_mul (B a.length)).mono'
      (Complex.ofRealCLM.continuous.comp (spatialDerivative_smooth hs a).continuous).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [show ‖F a x‖ = |spatialDerivative f a x| by simp [F], radialDecayWeight, ← div_eq_mul_inv]
    exact (hb a.length t ht q a rfl x).trans
      (div_le_div_of_nonneg_left (hB _) (by unfold ScalarModel.bracket; positivity)
        (pow_le_pow_right₀ (bracket_ge_one x) (by omega)))
  have hWeighted (a : List Axis) (j : Axis) :
      Integrable (fun x => ‖x‖ * ‖partialD (spatialDerivative f a) j x‖) := by
    refine (radialDecayWeight_integrable.const_mul (B (j :: a).length)).mono'
      (continuous_norm.mul (spatialDerivative_smooth hs (j :: a)).continuous.norm).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖x‖ * |spatialDerivative f (j :: a) x| ≤ _
    have hx := zero_lt_one.trans_le (bracket_ge_one x)
    calc
      _ ≤ ScalarModel.bracket x * (B (j :: a).length / ScalarModel.bracket x ^ (4 + (j :: a).length)) :=
        mul_le_mul (norm_le_bracket x) (hb _ t ht q (j :: a) rfl x) (abs_nonneg _) hx.le
      _ ≤ ScalarModel.bracket x * (B (j :: a).length / ScalarModel.bracket x ^ 5) := by
        have hLen : 5 ≤ 4 + (j :: a).length := by simp only [List.length_cons]; omega
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (hB _) (pow_pos hx _)
            (pow_le_pow_right₀ (bracket_ge_one x) hLen)) hx.le
      _ = B (j :: a).length * radialDecayWeight x := by
        unfold radialDecayWeight
        field_simp [hx.ne']
  have hStep (a : List Axis) : 𝓕 (F (i :: a)) k = axisFourierFactor i k * 𝓕 (F a) k :=
    fourier_partialD_real (contDiff_infty.mp (spatialDerivative_smooth hs a) 1) (hi a)
      (fun j => Complex.reCLM.integrable_comp (hi (j :: a))) (hWeighted a) i k
  change 𝓕 (F (List.replicate m i)) k = _ * 𝓕 (F []) k
  induction m with
  | zero => simp
  | succ m hm =>
    rw [List.replicate_succ, hStep, hm, pow_succ', mul_assoc]

private theorem compact_profile_word_euler (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (q : Option Axis) (i : Axis) (v : Space3), ‖v‖ = 1 →
      ∀ r > (0 : ℝ),
        let F (u : ℝ) := 𝓕
          (fun x => (spatialDerivative (sliceProfile (A.y t) q) (List.replicate m i) x : ℂ)) (u • v)
        ‖F r‖ ≤ C ∧ ∃ d, HasDerivAt F d r ∧ ‖r • d‖ ≤ C := by
  obtain ⟨B₀, hB₀, h₀⟩ := compact_profile_spatial_decay A hK m
  obtain ⟨B₁, hB₁, h₁⟩ := compact_profile_spatial_decay A hK (m + 1)
  let B := B₀ + B₁
  have hB : 0 ≤ B := add_nonneg hB₀ hB₁
  refine ⟨(B + 3 * B) * ∫ x, radialDecayWeight x,
    mul_nonneg (by positivity) (integral_nonneg fun x => by unfold radialDecayWeight; positivity),
    fun t ht q i v hv r hr => ?_⟩
  let f := sliceProfile (A.y t) q
  let w := List.replicate m i
  have hLen : w.length = m := List.length_replicate
  have hSmooth := spatialDerivative_smooth (profile_smooth (A.lift t).2.1 q) w
  apply profile_fourier_euler_of_decay (contDiff_infty.mp hSmooth 1) hB _ _ hv hr
  · intro x
    have hx := zero_lt_one.trans_le (bracket_ge_one x)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one x)
      (show 4 ≤ 4 + m by omega))
      (abs_nonneg (spatialDerivative f w x))).trans ?_
    exact ((le_div_iff₀ (pow_pos hx _)).mp (h₀ t ht q w hLen x)).trans
      (le_add_of_nonneg_right hB₁)
  · intro x j
    change |spatialDerivative f (j :: w) x| * ScalarModel.bracket x ^ 5 ≤ _
    have hx := zero_lt_one.trans_le (bracket_ge_one x)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one x)
      (show 5 ≤ 4 + (m + 1) by omega)) (abs_nonneg _)).trans ?_
    exact ((le_div_iff₀ (pow_pos hx _)).mp (h₁ t ht q (j :: w) (by simp [hLen]) x)).trans
      (le_add_of_nonneg_left hB₀)

private theorem compact_profile_fourier_dilation_moment (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (q : Option Axis) (i : Axis) (k : Space3), k ≠ 0 →
      ∀ L : ℝ, 1 < L → L ≤ 2 →
        ‖axisFourierFactor i k‖ ^ m *
          ‖dilationSpectrumQuotient (𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ))) L k‖ ≤ C := by
  obtain ⟨C, hC, hEuler⟩ := compact_profile_word_euler A hK m
  let D := (6 + (m : ℝ) * 2 ^ (m - 1)) * C
  refine ⟨D, by unfold D; positivity, fun t ht q i k hk L hL h₂ => ?_⟩
  let S := 𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ))
  let W := 𝓕 (fun x => (spatialDerivative (sliceProfile (A.y t) q) (List.replicate m i) x : ℂ))
  let R := ‖k‖
  let v : Space3 := R⁻¹ • k
  have hR : 0 < R := norm_pos_iff.mpr hk
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
  have hkr : R • v = k := smul_inv_smul₀ hR.ne' k
  let F (u : ℝ) := W (u • k)
  have hF (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2) :
      ‖F u‖ ≤ C ∧ ∃ d, HasDerivAt F d u ∧ ‖u • d‖ ≤ C := by
    have hu₀ := zero_lt_one.trans_le hu.1
    obtain ⟨hb, d, hd, hdB⟩ := hEuler t ht q i v hv (R * u) (mul_pos hR hu₀)
    have hArg (s : ℝ) : (R * s) • v = s • k := by rw [mul_comm, mul_smul, hkr]
    change ‖W ((R * u) • v)‖ ≤ C at hb
    refine ⟨by simpa only [F, hArg u] using hb, R • d, ?_, ?_⟩
    · have hd' := hd.scomp u ((hasDerivAt_id' u).const_mul R)
      simpa only [F, W, Function.comp_def, id_eq, mul_one, hArg] using hd'
    · rwa [smul_smul, mul_comm u R]
  have hMean := radial_moment_secant hF m hL h₂
  have hWord (z : Space3) : W z = axisFourierFactor i z ^ m * S z :=
    compact_profile_word_transform A hK ht q i m z
  have hEq : L ^ 2 • F L - L ^ m • F 1 =
      ((L : ℂ) ^ m * axisFourierFactor i k ^ m) * ((L : ℂ) ^ 2 * S (L • k) - S k) := by
    simp only [F, one_smul, hWord, axisFourierFactor_smul, Complex.real_smul, Complex.ofReal_pow,
      Complex.ofReal_one, one_pow, mul_pow]
    ring
  have hLp : 0 < L := zero_lt_one.trans hL
  have hDiv : 0 < L - 1 := sub_pos.mpr hL
  have hNorm := congrArg norm hEq
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hLp.le, mul_assoc] at hNorm
  have hNum :
      ‖axisFourierFactor i k‖ ^ m * ‖(L : ℂ) ^ 2 * S (L • k) - S k‖ ≤ D * (L - 1) :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL.le)).trans (hNorm ▸ hMean)
  change ‖axisFourierFactor i k‖ ^ m * ‖dilationSpectrumQuotient S L k‖ ≤ D
  rw [dilationSpectrumQuotient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDiv.le),
    mul_left_comm, ← div_eq_inv_mul]
  exact (div_le_iff₀ hDiv).mpr hNum

private theorem physicalForward_dilation_quotient (f : Space3 → ℝ) (L : ℝ) (k : Space3) :
    dilationSpectrumQuotient (physicalForward f) L k =
      (angularFactor⁻¹ * (angularUnit ^ 3)⁻¹) •
        dilationSpectrumQuotient (𝓕 (fun x => (f x : ℂ))) L (angularUnit⁻¹ • k) := by
  have hScale : angularUnit⁻¹ • (L • k) = L • (angularUnit⁻¹ • k) := by
    rw [smul_smul, smul_smul, mul_comm]
  simp only [dilationSpectrumQuotient, physicalForward, hScale, Complex.real_smul]
  ring

private theorem physicalEnergy_dilation_quotient (y : Amp) {L : ℝ} (hL : 0 < L) (k : Space3) :
    dilationSpectrumQuotient (physicalEnergy y) L k =
      (Complex.I / (Real.sqrt 2 : ℂ)) *
        (dilationSpectrumQuotient (physicalForward (sliceProfile y none)) L k -
          ∑ i : Axis, (Dirichlet.fluxWeight i k : ℂ) *
            dilationSpectrumQuotient (physicalForward (sliceProfile y (some i))) L k) := by
  simp only [dilationSpectrumQuotient, physicalEnergy, flux_on_ray _ _ hL, Complex.real_smul,
    Fin.sum_univ_three]
  ring

/-- Each finite frequency power of the physical scalar dilation quotient has
a pointwise uniform bound on the compact continuation dates and dilations
`1 < L ≤ 2`, away from the zero frequency. The Fourier transforms use
Lebesgue measure. -/
theorem continuation_compact_physicalEnergy_dilation_moment (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ L : ℝ, 1 < L → L ≤ 2 →
      ∀ k : Space3, k ≠ 0 →
        ‖k‖ ^ m * ‖dilationSpectrumQuotient (physicalEnergy (A.y t)) L k‖ ≤ C := by
  obtain ⟨C, hC, hWord⟩ := compact_profile_fourier_dilation_moment A hK m
  let c := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  let b : ℝ := 3 * angularUnit / (2 * Real.pi)
  let D := ‖c‖ * (b ^ m * C)
  have hb : 0 ≤ b :=
    div_nonneg (mul_nonneg (by norm_num) angularUnit_pos.le) (by positivity)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hb _) hC)
  refine ⟨‖Complex.I / (Real.sqrt 2 : ℂ)‖ * (D + ∑ _ : Axis, D),
    mul_nonneg (norm_nonneg _) (add_nonneg hD (Finset.sum_nonneg fun _ _ => hD)),
    fun t ht L hL h₂ k hk => ?_⟩
  let w := angularUnit⁻¹ • k
  have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero angularUnit_pos.ne') hk
  obtain ⟨i, hi⟩ := norm_le_three_axis w
  have hwk : ‖k‖ = angularUnit * ‖w‖ := by
    rw [show ‖w‖ = angularUnit⁻¹ * ‖k‖ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr angularUnit_pos.le)],
      ← mul_assoc, mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
  have hScale : ‖k‖ ≤ b * ‖axisFourierFactor i w‖ := by
    rw [hwk, axisFourierFactor_norm]
    refine (mul_le_mul_of_nonneg_left hi angularUnit_pos.le).trans_eq ?_
    dsimp only [b]
    field_simp
  have hForward (q : Option Axis) :
      ‖k‖ ^ m * ‖dilationSpectrumQuotient (physicalForward (sliceProfile (A.y t) q)) L k‖ ≤ D := by
    rw [physicalForward_dilation_quotient, norm_smul, mul_left_comm]
    change ‖c‖ * (_ * _) ≤ ‖c‖ * (b ^ m * C)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      _ ≤ (b * ‖axisFourierFactor i w‖) ^ m *
          ‖dilationSpectrumQuotient (𝓕 (fun x => (sliceProfile (A.y t) q x : ℂ))) L w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hScale m) (norm_nonneg _)
      _ ≤ b ^ m * C := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hWord t ht q i w hw L hL h₂) (pow_nonneg hb _)
  have hFlux (j : Axis) : ‖(Dirichlet.fluxWeight j k : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, Dirichlet.fluxWeight, abs_div,
      abs_of_nonneg (norm_nonneg k)]
    exact (div_le_iff₀ (norm_pos_iff.mpr hk)).2 (by
      simpa only [one_mul, ← Real.norm_eq_abs] using PiLp.norm_apply_le k j)
  rw [physicalEnergy_dilation_quotient _ (zero_lt_one.trans hL), norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add (hForward none) ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, mul_left_comm]
  exact (mul_le_of_le_one_left (by positivity) (hFlux j)).trans (hForward (some j))

end QG.Scalar.Integration

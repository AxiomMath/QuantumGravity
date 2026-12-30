import QG.Scalar.Laboratory.Dials.LabCircleFourierPropagation

/-! The addressed Fourier lift has a uniform bound on the original
translated branch columns, with the exact pulse normalization. -/

noncomputable section
open AddCircle MeasureTheory Set
open scoped InnerProductSpace Interval ENNReal
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency)

open private clockFrequencyIndex clockPulse_zero from QG.Scalar.Laboratory.Dials.LabCircleWeight
open private labCircleProfile_zero labCircleProfile_support from QG.Scalar.Laboratory.Dials.LabCircleFourierProfile
open private labCircleLiftColumn_fourierLp labCircleFourierCoeff_rows_le
  from QG.Scalar.Laboratory.Dials.LabCirclePotentialRows

local instance labLiftNormPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem labLift_Lp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp x.H.E 2 μ) : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (ae_of_all _ fun z =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm)

set_option maxHeartbeats 3500000 in
private theorem labCircleProfileLp_norm_sq_le {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (a : Icc (-S) (4*S)) {v : ℝ → x.H.E}
    (hv : Continuous v) {R : ℝ} (hV : ∀ θ, |θ| ≤ C.Δ → ‖v θ‖ ≤ R) :
    ‖labCircleProfileLp P hS hv a‖ ^ 2 ≤ R ^ 2 / 16 := by
  have hψ : Continuous C.ψ := (C.pulse.1 0).continuous
  have hc : HasCompactSupport C.ψ := by
    apply HasCompactSupport.intro' (isCompact_Icc (a := (-8 : ℝ)) (b := 8)) isClosed_Icc
    exact fun u hu => clockPulse_zero C (fun h => hu (Ioc_subset_Icc_self h))
  have hNorm : Continuous (fun z : ℝ => ‖C.ψ z‖ ^ 2) := hψ.norm.pow 2
  have hiψ : Integrable (fun z => ‖C.ψ z‖ ^ 2) volume := by
    apply hNorm.integrable_of_hasCompactSupport
    change HasCompactSupport ((fun z : ℂ => ‖z‖ ^ 2) ∘ C.ψ)
    exact hc.comp_left (by simp)
  let G := labCircleProfileMap P hS hv a
  let F := labCircleProfile P v a
  have hG : (fun z => (labCircleProfileLp P hS hv a) z) =ᵐ[@haarAddCircle 16 _] G :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle G
  have hF (z : ℝ) : ‖F z‖ ^ 2 ≤ ‖C.ψ (z + (-1-(a:ℝ)/S))‖ ^ 2 * R ^ 2 := by
    by_cases h : |z - (a : ℝ)/S| ≤ C.Δ
    · change ‖C.ψ (-1+(z-a/S)) • P.U (z-a/S) a (v (z-a/S))‖ ^ 2 ≤ _
      rw [norm_smul, LinearIsometryEquiv.norm_map, mul_pow,
        show -1 + (z - (a:ℝ)/S) = z + (-1-(a:ℝ)/S) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hV _ h) 2) (sq_nonneg _)
    · have hz : z ∉ Ioo ((a : ℝ)/S-C.Δ) ((a : ℝ)/S+C.Δ) := fun hz =>
        h (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      rw [show F z = 0 from labCircleProfile_zero P v hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hBound : (∫ z in (-8:ℝ)..8, ‖F z‖ ^ 2) ≤ R ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · calc
        _ ≤ ∫ z, ‖C.ψ (z + (-1-(a:ℝ)/S))‖ ^ 2 * R ^ 2 := by
          apply integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
          · exact (hiψ.comp_add_right _).mul_const _
          · exact ae_of_all _ hF
        _ = _ := by
          rw [integral_mul_const, integral_add_right_eq_self (fun z : ℝ => ‖C.ψ z‖ ^ 2),
            C.pulse.2.2, one_mul]
    · intro z hz
      have hSpan := labCircleProfile_support P hS a.property
      have hn : z ∉ Ioo ((a:ℝ)/S-C.Δ) ((a:ℝ)/S+C.Δ) :=
        fun h => hz ⟨hSpan.1.trans h.1, (h.2.trans hSpan.2).le⟩
      simp [F, labCircleProfile_zero P v hn]
  have hAE : (fun z => ‖labCircleProfileLp P hS hv a z‖ ^ 2) =ᵐ[@haarAddCircle 16 _]
      (fun z => ‖G z‖ ^ 2) := hG.fun_comp fun z => ‖z‖ ^ 2
  rw [labLift_Lp_norm_sq, integral_congr_ae hAE, integral_haarAddCircle]
  change (16 : ℝ)⁻¹ • ∫ z, ‖liftIoc (16 : ℝ) (-8) F z‖ ^ 2 ≤ _
  simp_rw [← liftIoc_comp_apply (g := fun z : x.H.E => ‖z‖ ^ 2)]
  rw [integral_liftIoc_eq_intervalIntegral]
  norm_num [smul_eq_mul]
  linarith

/-- Bessel's inequality bounds the actual finite-band lift uniformly in
the number of addressed modes and the stock dimension once the pulse
weight is bounded below. The input bound is on the real pulse support. -/
theorem labCircleLiftPacket_norm_le {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (a : Icc (-S) (4*S)) {v : ℝ → x.H.E}
    (hv : Continuous v) {R : ℝ} (hR : 0 ≤ R) (hV : ∀ θ, |θ| ≤ C.Δ → ‖v θ‖ ≤ R)
    {r : ℕ} (B : DialBank x r) (s : Preset) (hw : 0 < C.weight r) :
    ‖liftPacket B C s a (fun θ => P.U θ a (v θ))‖ ≤ R / C.weight r := by
  let f := labCircleProfileLp P hS hv a
  have hf : ‖f‖ ≤ R/4 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R/4)]
    exact (labCircleProfileLp_norm_sq_le P hS a hv hV).trans_eq (by ring)
  change ‖∑ k, B.V s k (labCircleLiftColumn C k a (fun θ => P.U θ a (v θ)))‖ ≤ _
  simp_rw [labCircleLiftColumn_fourierLp P hS hv a, ← Complex.coe_smul, map_smul]
  rw [← Finset.smul_sum, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (4/C.weight r) * (R/4) := mul_le_mul_of_nonneg_left
      ((labCircleFourierCoeff_rows_le B (labDialProjection_contract B) s f).trans hf) (by positivity)
    _ = _ := by ring

/-- The same Haar normalization controls the entire omitted column sum.
The estimate is uniform in the Fourier frequency count, the stock and
the dates whenever the envelope bounds hold on the pulse support. -/
theorem labCircleLiftPacket_tail_le {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (a : Icc (-S) (4*S))
    {r : ℕ} (B : DialBank x r) (s : Preset) (hw : 0 < C.weight r)
    (v : ℕ → ℝ → x.H.E) (hv : ∀ i, Continuous (v i)) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hV : ∀ i θ, |θ| ≤ C.Δ → ‖v i θ‖ ≤ d i)
    (F : Finset ℕ) :
    (∑' i : {i // i ∉ F}, ENNReal.ofReal
      (‖liftPacket B C s a (fun θ => P.U θ a (v i θ))‖ ^ 2)) ≤
      ENNReal.ofReal ((C.weight r)⁻¹ ^ 2) *
        ∑' i : {i // i ∉ F}, ENNReal.ofReal (d i ^ 2) := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have he := labCircleLiftPacket_norm_le P hS a (hv i) (hd i) (hV i) B s hw
  apply (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) he 2)).trans_eq
  rw [div_eq_mul_inv, mul_comm (d i), mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

end QG.Scalar.Laboratory

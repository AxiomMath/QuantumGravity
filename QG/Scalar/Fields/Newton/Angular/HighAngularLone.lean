import QG.Scalar.Fields.Newton.Angular.HighConeAngle
import QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import QG.Boson.PlaneSquare

/-! Componentwise integrability and L¹ bounds for a frequency-limited cone. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private volume_cone_ball_le from QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
open private high_cone_norm_smul_direction high_cone_direction_norm
  from QG.Scalar.Fields.Newton.Angular.HighConeAngle

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private def angularCap (ν : Space3) (T t : ℝ) : Set Space3 :=
  (ball 0 T \ {0}) ∩ {k | highConeAngle ν k < t}

private theorem angularCap_measurable (ν : Space3) (T t : ℝ) :
    MeasurableSet (angularCap ν T t) :=
  (measurableSet_ball.diff (measurableSet_singleton _)).inter
    (measurableSet_lt (high_cone_angle_measurable ν) measurable_const)

private theorem angularCap_sqrt_volume {ν : Space3} (hν : ‖ν‖ = 1) {T t : ℝ}
    (hT : 0 < T) (ht : 0 < t) :
    Real.sqrt (volume.real (angularCap ν T t)) ≤
      Real.sqrt (64 * volume.real (ball (0 : Space3) T)) * t := by
  let Q := ball (0 : Space3) T
  have hvol : (volume : Measure Space3) (angularCap ν T t) ≤
      ENNReal.ofReal (64 * t ^ 2) * volume Q := by
    by_cases hsmall : 2 * t ≤ 1
    · let v : Angle := ⟨ν, mem_sphere_zero_iff_norm.mpr hν⟩
      let cone := Ioo (0 : ℝ) 1 • (Subtype.val '' ball v (2 * t))
      have hsub : angularCap ν T t ⊆ T • cone := by
        intro k hk
        have hk₀ : k ≠ 0 := by simpa using hk.1.2
        have hkT : ‖k‖ < T := by
          simpa only [mem_ball, dist_zero_right] using hk.1.1
        let dir : Angle := ⟨unitDirection k, mem_sphere_zero_iff_norm.mpr
          (high_cone_direction_norm hk₀)⟩
        have hdir : dir ∈ ball v (2 * t) := by
          rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
          change ‖unitDirection k - ν‖ < 2 * t
          rw [norm_sub_rev]
          have hchord : ‖ν - unitDirection k‖ < t * Real.sqrt 2 :=
            (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hk.2
          calc
            _ < t * Real.sqrt 2 := hchord
            _ ≤ t * 2 := mul_le_mul_of_nonneg_left
              (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) ht.le
            _ = _ := mul_comm _ _
        have hRadius : ‖k‖ / T ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (norm_pos_iff.mpr hk₀) hT, (div_lt_one hT).mpr hkT⟩
        have hcone : (‖k‖ / T) • unitDirection k ∈ cone :=
          smul_mem_smul hRadius (mem_image_of_mem Subtype.val hdir)
        have hscaled : T • ((‖k‖ / T) • unitDirection k) ∈ T • cone :=
          smul_mem_smul_set hcone
        rwa [smul_smul, show T * (‖k‖ / T) = ‖k‖ by field_simp [hT.ne'],
          high_cone_norm_smul_direction] at hscaled
      calc
        _ ≤ (volume : Measure Space3) (T • cone) := measure_mono hsub
        _ = ENNReal.ofReal (T ^ 3) * volume cone := by
          rw [Measure.addHaar_smul_of_nonneg volume hT.le, finrank_euclideanSpace_fin]
        _ ≤ ENNReal.ofReal (T ^ 3) *
            (ENNReal.ofReal (16 * (2 * t) ^ 2) * volume (ball (0 : Space3) 1)) :=
          by gcongr; exact volume_cone_ball_le v (by positivity) hsmall
        _ = _ := by
          rw [show 16 * (2 * t) ^ 2 = 64 * t ^ 2 by ring,
            show Q = ball 0 T from rfl, Measure.addHaar_ball_of_pos volume _ hT,
            finrank_euclideanSpace_fin]
          ac_rfl
    · have ht' : 1 ≤ 64 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
      calc
        _ ≤ volume Q := measure_mono (inter_subset_left.trans sdiff_subset)
        _ = 1 * volume Q := (one_mul _).symm
        _ ≤ _ := by
          have hscale : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (64 * t ^ 2) := by
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht'
          gcongr
  have hfin : ENNReal.ofReal (64 * t ^ 2) * (volume : Measure Space3) Q ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  calc
    _ ≤ Real.sqrt (64 * t ^ 2 * volume.real Q) := Real.sqrt_le_sqrt hreal
    _ = _ := by
      have hQ : 0 ≤ 64 * volume.real Q := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      rw [show 64 * t ^ 2 * volume.real Q = (64 * volume.real Q) * t ^ 2 by ring,
        Real.sqrt_mul hQ, Real.sqrt_sq ht.le]

private theorem component_set_lone {f : Amp} (hf : Amplitude f) (i : Component)
    {S : Set Space3} (hfin : volume S ≠ ⊤) :
    IntegrableOn (fun k => ‖f k i‖) S ∧
      (∫ k in S, ‖f k i‖) ≤ Real.sqrt (volume.real S) * normAmp f := by
  let : IsFiniteMeasure ((volume : Measure Space3).restrict S) :=
    ⟨by simpa [Measure.restrict_apply] using lt_top_iff_ne_top.mpr hfin⟩
  have hTwo := (hf.1 i).norm.restrict S
  refine ⟨hTwo.integrable (by norm_num), ?_⟩
  have hCS := integral_mul_le_sqrt_integral_sq_mul hTwo (memLp_const (1 : ℝ))
    (fun _ => norm_nonneg _) (fun _ => zero_le_one)
  have hEnergy : (∫ k in S, ‖f k i‖ ^ 2) ≤ normAmp f ^ 2 :=
    (setIntegral_le_integral ((hf.1 i).norm.integrable_sq) (.of_forall fun _ => sq_nonneg _)).trans
      (component_sq_le i hf)
  calc
    _ ≤ Real.sqrt (∫ k in S, ‖f k i‖ ^ 2) * Real.sqrt (volume.real S) := by
      simpa only [Pi.one_apply, mul_one, one_pow, integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, univ_inter] using hCS
    _ ≤ normAmp f * Real.sqrt (volume.real S) := by
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEnergy |>.trans_eq ?_) (Real.sqrt_nonneg _)
      exact Real.sqrt_sq (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

/-- A bandlimited amplitude with angular norm of order `u ^ 5` has
componentwise L¹ norm of order `u ^ 4` in Cartesian Fourier volume. -/
theorem high_angular_lone (R B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : Space3} {f : Amp} {u : ℝ}, ‖ν‖ = 1 → Amplitude f →
      (∀ᵐ k ∂volume, R < ‖k‖ → f k = 0) → 0 < u → u ≤ 1 → normAmp f ≤ B →
      normAmp (weightAmp (highConeAngle ν) f) ≤ B * u ^ 5 →
      ∀ i, Integrable (fun k => ‖f k i‖) ∧ (∫ k, ‖f k i‖) ≤ C * u ^ 4 := by
  let T := max 1 (R + 1)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hRT : R < T := (lt_add_of_pos_right R zero_lt_one).trans_le (le_max_right _ _)
  let Q := ball (0 : Space3) T
  let D := Q \ {0}
  let K := Real.sqrt (64 * volume.real Q) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hQK : Real.sqrt (volume.real Q) ≤ K := by
    have hQ₀ : 0 ≤ volume.real Q := ENNReal.toReal_nonneg
    calc
      _ ≤ Real.sqrt (64 * volume.real Q) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  refine ⟨6 * K * (|B| + 1), by positivity, ?_⟩
  intro ν f u hν hf hsupp hu hu₁ hB hWeighted i
  have hB₀ : 0 ≤ B := (Real.sqrt_nonneg _ : 0 ≤ normAmp f).trans hB
  let g (k : Space3) := ‖f k i‖
  let W := weightAmp (highConeAngle ν) f
  have hW : Amplitude W := high_cone_angle_valid hν hf
  have hD : MeasurableSet D := measurableSet_ball.diff (measurableSet_singleton _)
  have hFin {S : Set Space3} (hS : S ⊆ Q) : volume S ≠ ⊤ :=
    ne_of_lt ((measure_mono hS).trans_lt measure_ball_lt_top)
  have hOn : IntegrableOn g D := (component_set_lone hf i (hFin sdiff_subset)).1
  have hAE : D.indicator g =ᵐ[volume] g := by
    filter_upwards [hsupp, (volume : Measure Space3).ae_ne (0 : Space3)] with k hk hk₀
    by_cases hkT : ‖k‖ < T
    · exact indicator_of_mem (show k ∈ D from
        ⟨by simpa only [Q, mem_ball, dist_zero_right] using hkT, by simpa using hk₀⟩) _
    · have hkR := hRT.trans_le (le_of_not_gt hkT)
      have hNot : k ∉ D := fun hmem => hkT (by
        simpa only [Q, mem_ball, dist_zero_right] using hmem.1)
      rw [indicator_of_notMem hNot]
      simp only [g, hk hkR, Pi.zero_apply, norm_zero]
  have hg : Integrable g := (hOn.integrable_indicator hD).congr hAE
  have hEq : (∫ k, g k) = ∫ k in D, g k :=
    (integral_congr_ae hAE).symm.trans (integral_indicator hD)
  refine ⟨hg, ?_⟩
  change (∫ k, g k) ≤ _
  rw [hEq]
  let cap := angularCap ν T
  let I (S : Set Space3) := ∫ k in S, g k
  have hCap (t : ℝ) : cap t ⊆ D := inter_subset_left
  have hCapQ (t : ℝ) : cap t ⊆ Q := (hCap t).trans sdiff_subset
  have hCapMeas (t : ℝ) := angularCap_measurable ν T t
  have hCapK {t : ℝ} (ht : 0 < t) : Real.sqrt (volume.real (cap t)) ≤ K * t :=
    (angularCap_sqrt_volume hν hT ht).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le)
  have hSqrtMono {S U : Set Space3} (hSU : S ⊆ U) (hUQ : U ⊆ Q) :
      Real.sqrt (volume.real S) ≤ Real.sqrt (volume.real U) :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono (hFin hUQ) (measure_mono hSU))
  have hOuter {S : Set Space3} (hS : MeasurableSet S) (hSQ : S ⊆ Q)
      {a : ℝ} (ha : 0 < a) (haS : ∀ k ∈ S, a ≤ highConeAngle ν k) :
      I S ≤ (Real.sqrt (volume.real S) * (B * u ^ 5)) / a := by
    obtain ⟨hWOn, hWBound⟩ := component_set_lone hW i (hFin hSQ)
    have hDom (k : Space3) (hk : k ∈ S) : g k ≤ a⁻¹ * ‖W k i‖ := by
      have hAngle₀ := ha.le.trans (haS k hk)
      have hNorm : ‖W k i‖ = highConeAngle ν k * g k := by
        simp only [W, g, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hAngle₀]
      rw [hNorm, ← div_eq_inv_mul]
      exact (le_div_iff₀ ha).mpr (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (haS k hk) (norm_nonneg _))
    calc
      _ ≤ ∫ k in S, a⁻¹ * ‖W k i‖ :=
        setIntegral_mono_on hg.integrableOn (hWOn.const_mul _) hS hDom
      _ = a⁻¹ * (∫ k in S, ‖W k i‖) := integral_const_mul _ _
      _ ≤ a⁻¹ * (Real.sqrt (volume.real S) * (B * u ^ 5)) :=
        mul_le_mul_of_nonneg_left (hWBound.trans
          (mul_le_mul_of_nonneg_left hWeighted (Real.sqrt_nonneg _))) (inv_nonneg.mpr ha.le)
      _ = _ := (div_eq_inv_mul _ _).symm
  have hCore : I (cap (u ^ 4)) ≤ K * B * u ^ 4 := calc
    _ ≤ Real.sqrt (volume.real (cap (u ^ 4))) * normAmp f :=
      (component_set_lone hf i (hFin (hCapQ _))).2
    _ ≤ (K * u ^ 4) * B :=
      mul_le_mul (hCapK (pow_pos hu _)) hB (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring
  have hStep (n : ℕ) : I (cap (u ^ n)) ≤ I (cap (u ^ (n + 1))) + K * B * u ^ 4 := by
    let outer := cap (u ^ n)
    let inner := cap (u ^ (n + 1))
    let band := outer \ inner
    have hSub : inner ⊆ outer := by
      intro k hk
      refine ⟨hk.1, ?_⟩
      change highConeAngle ν k < u ^ n
      have hAngle : highConeAngle ν k < u ^ (n + 1) := hk.2
      refine hAngle.trans_le ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hu.le _) hu₁
    have hLower (k : Space3) (hk : k ∈ band) : u ^ (n + 1) ≤ highConeAngle ν k :=
      le_of_not_gt (fun h => hk.2 ⟨hk.1.1, h⟩)
    have hBand : I band ≤ K * B * u ^ 4 := calc
      _ ≤ (Real.sqrt (volume.real band) * (B * u ^ 5)) / u ^ (n + 1) :=
        hOuter ((hCapMeas _).diff (hCapMeas _)) (sdiff_subset.trans (hCapQ _)) (pow_pos hu _) hLower
      _ ≤ ((K * u ^ n) * (B * u ^ 5)) / u ^ (n + 1) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((hSqrtMono sdiff_subset (hCapQ _)).trans (hCapK (pow_pos hu _))) (by positivity)) (by positivity)
      _ = _ := by
        rw [pow_succ u n]
        apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hu.ne') hu.ne')).mpr
        ring
    have hDiff : I band = I outer - I inner :=
      setIntegral_sdiff (hCapMeas _) hg.integrableOn hSub
    linarith only [hBand, hDiff]
  have hTail : I D ≤ I (cap 1) + K * B * u ^ 4 := by
    let tail := D \ cap 1
    have hLower (k : Space3) (hk : k ∈ tail) : 1 ≤ highConeAngle ν k :=
      le_of_not_gt (fun h => hk.2 ⟨hk.1, h⟩)
    have hTailBound : I tail ≤ K * B * u ^ 4 := calc
      _ ≤ (Real.sqrt (volume.real tail) * (B * u ^ 5)) / 1 :=
        hOuter (hD.diff (hCapMeas 1)) (sdiff_subset.trans sdiff_subset) one_pos hLower
      _ ≤ K * (B * u ^ 5) := by
        rw [div_one]
        exact mul_le_mul_of_nonneg_right
          ((hSqrtMono (sdiff_subset.trans sdiff_subset) Subset.rfl).trans hQK) (by positivity)
      _ = (K * B * u ^ 4) * u := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu₁
    have hDiff : I tail = I D - I (cap 1) := setIntegral_sdiff (hCapMeas 1) hOn (hCap 1)
    linarith only [hTailBound, hDiff]
  have hStep₀ : I (cap 1) ≤ I (cap (u ^ 1)) + K * B * u ^ 4 :=
    by simpa only [pow_zero, Nat.zero_add] using hStep 0
  calc
    I D ≤ 6 * (K * B * u ^ 4) := by linarith only [hTail, hStep₀, hStep 1, hStep 2, hStep 3, hCore]
    _ = (6 * K * B) * u ^ 4 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) (by positivity)

end QG.Scalar.Fields

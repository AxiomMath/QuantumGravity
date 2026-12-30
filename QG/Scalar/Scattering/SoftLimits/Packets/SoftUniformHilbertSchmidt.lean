import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestEnergyMeasure

/-! The original marked transition has a boost-uniform squared Hilbert--Schmidt bound. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem uniform_original_ratio_abs_le_one (t ρ : ℝ) : |ratio t ρ| ≤ 1 := by
  have step01 (z : ℝ) : 0 ≤ step z ∧ step z ≤ 1 := by
    constructor
    · simpa only [step_zero _ (min_le_right z 1)] using step_mono (min_le_left z 1)
    · simpa only [step_one _ (le_max_right z 2)] using step_mono (le_max_left z 2)
  have h1 := step01 (ρ / t^6)
  have h2 := step01 (2 * ρ / t^4)
  rw [ratio, abs_of_nonneg (mul_nonneg h1.1 (sub_nonneg.mpr h2.2))]
  exact (mul_le_of_le_one_right h1.1 (sub_le_self _ h2.1)).trans h1.2

/-- The squared marked coefficient integrated over the exact three-body
fibre at any future timelike total, with no boost factor. -/
theorem lintegral_originalMark_at_total_uniform (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (p : Shell 2) {P : Four} (hP : ‖P.2‖ < P.1)
    (hp : total p = P) (ht : invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2))
    (i j : Axis) :
    let m := invariantMass P
    let t := m / c.mass
    let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / Real.sqrt 3
    (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * (originalMark A c p (markedTripleAtTotal P k n) 2 i j)^2)
        ∂phaseTwo) ≤
      (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) := by
  intro m t B
  let lo := m * t^6
  let hi := m * t^4
  let U := (restSoftEnergy P) ⁻¹' Icc lo hi
  let κ (k : Space3) (n : Angle) := originalMark A c p (markedTripleAtTotal P k n) 2 i j
  let G (k : Space3) := ENNReal.ofReal (legMeasure k / (restSoftEnergy P k)^2)
  let b := ENNReal.ofReal (B^2) * phaseTwo univ
  have hU : MeasurableSet U := by
    have h : Measurable (restSoftEnergy P) := by unfold restSoftEnergy minkowski nullVec; fun_prop
    exact h measurableSet_Icc
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have ht₀ : 0 < t := ht.1
  have ht₁ : t < 1 := ht.2.trans (by norm_num)
  have hlo : 0 < lo := mul_pos hm (pow_pos ht₀ _)
  have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht₀.le ht₁.le (by decide : 4 ≤ 6)) hm.le
  have hp' : ‖(total p).2‖ < (total p).1 := hp ▸ hP
  have hv := vertex_pos c
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : b ≠ ⊤ := by
    have : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    unfold b
    finiteness
  have hrho (k : Space3) :
      -minkowski P (nullVec k) / (invariantMass P)^2 = restSoftEnergy P k / m := by
    unfold restSoftEnergy m
    rw [div_div, pow_two]
  have hslot (k : Space3) (n : Angle) : markedTripleAtTotal P k n 2 = k := rfl
  have hbound (k : Space3) (hk : k ∈ U) (hkd : k ∈ threeBodySoftDomain P) (n : Angle) :
      |κ k n| ≤ B / restSoftEnergy P k := by
    have hk' : k ≠ 0 := by
      intro h
      have hmem : lo ≤ restSoftEnergy P k := hk.1
      simp only [h, restSoftEnergy, minkowski, nullVec, norm_zero, mul_zero, inner_zero_right,
        neg_zero, zero_add, zero_div] at hmem
      exact hlo.not_ge hmem
    have hkn : markedTripleAtTotal P k n 2 ≠ 0 := by rw [hslot]; exact hk'
    have hq : markedTripleAtTotal P k n (2 + 1) ≠ 0 := by
      change boostedRestPair (P - nullVec k) n 0 ≠ 0
      rw [boostedRestPair_eq_pairAtTotal _ hkd]
      let v := boostAngle (P - nullVec k) hkd n
      change pairRadius (P - nullVec k) v • v.val ≠ 0
      have hv₁ : ‖v.val‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using v.property
      exact smul_ne_zero (pairRadius_pos hkd v).ne' (norm_ne_zero_iff.mp (by rw [hv₁]; norm_num))
    have hkd' : ‖(total p - nullVec (markedTripleAtTotal P k n 2)).2‖ <
        (total p - nullVec (markedTripleAtTotal P k n 2)).1 := by
      rw [hp, hslot]
      exact hkd
    have h := abs_originalMark_le_restEnergy A c p (markedTripleAtTotal P k n) 2 i j
      hp' hkn hq hkd'
    dsimp only at h
    rw [hslot, hp] at h
    change |κ k n| ≤ _ at h
    refine h.trans ?_
    change (|A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / restSoftEnergy P k) * |A.ratio t (restSoftEnergy P k / m)| /
      Real.sqrt 3 ≤ B / restSoftEnergy P k
    rw [show (|A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / restSoftEnergy P k) * |A.ratio t (restSoftEnergy P k / m)| /
      Real.sqrt 3 =
        (B / restSoftEnergy P k) * |A.ratio t (restSoftEnergy P k / m)| by unfold B; ring, hA]
    exact mul_le_of_le_one_right (div_nonneg hB (hlo.trans_le hk.1).le)
      (uniform_original_ratio_abs_le_one _ _)
  have hz (k : Space3) (hk : k ∉ U) (n : Angle) : κ k n = 0 := by
    have hzero : A.ratio t (restSoftEnergy P k / m) = 0 := by
      by_contra h
      have hmem := (A.windows.2.2.2 t ht).1 (subset_tsupport _ h)
      apply hk
      exact ⟨by simpa only [lo, mul_comm m] using (le_div_iff₀ hm).mp hmem.1,
        by simpa only [hi, mul_comm m] using (div_le_iff₀ hm).mp hmem.2⟩
    unfold κ originalMark
    dsimp only
    rw [hslot, hp, hrho, show A.ratio (invariantMass P / c.mass) (restSoftEnergy P k / m) = 0
      from hzero, mul_zero, zero_div]
  have hlog : Real.log (hi / lo) = 2 * |Real.log t| := by
    have he : hi / lo = (t ^ 2)⁻¹ := by unfold hi lo; field_simp [hm.ne', ht₀.ne']
    rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg ht₀ ht₁)]
    ring
  rw [← hlog]
  calc
    _ ≤ ∫⁻ k in threeBodySoftDomain P, b * U.indicator G k := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P)] with k hkd
      change (∫⁻ n : Angle, ENNReal.ofReal (legMeasure k * κ k n^2) ∂phaseTwo) ≤ b * U.indicator G k
      by_cases hk : k ∈ U
      · have hl : 0 ≤ legMeasure k := by unfold legMeasure; positivity
        rw [indicator_of_mem hk]
        calc
          _ ≤ ∫⁻ _ : Angle, ENNReal.ofReal (legMeasure k * (B / restSoftEnergy P k)^2) ∂phaseTwo := by
            apply lintegral_mono
            intro n
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ hl
            rw [← sq_abs (κ k n)]
            exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hB (hlo.trans_le hk.1).le)).mpr (hbound k hk hkd n)
          _ = _ := by
            rw [lintegral_const, div_pow, show legMeasure k * (B^2 / (restSoftEnergy P k)^2) =
              B^2 * (legMeasure k / (restSoftEnergy P k)^2) by ring, ENNReal.ofReal_mul (sq_nonneg B)]
            unfold b G
            ac_rfl
      · rw [indicator_of_notMem hk, mul_zero]
        simp_rw [hz k hk, zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
          lintegral_zero, le_refl]
    _ ≤ ∫⁻ k : Space3, b * U.indicator G k := by
      have h := lintegral_mono_set (μ := (volume : Measure Space3)) (f := fun k => b * U.indicator G k)
        (subset_univ (threeBodySoftDomain P))
      simpa only [Measure.restrict_univ] using h
    _ = _ := by
      rw [lintegral_const_mul' b _ hb, lintegral_indicator hU]
      exact congrArg (b * ·) (lintegral_restSoftEnergy_inv_sq P hP hlo hhi)

theorem originalMarkComponentSquare_le_uniform (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) {P : Four} (hP : ‖P.2‖ < P.1)
    (ht : invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2)) (i j : Axis) :
    originalMarkComponentSquare A c P i j ≤ originalMarkSquareBound A c (invariantMass P) (invariantMass P) := by
  unfold originalMarkComponentSquare originalMarkSquareBound
  let t := invariantMass P / c.mass
  let B := |A.ceiling t| * ((c.vertex * invariantMass P)^2 * (1 + |Real.log t|) / 2) *
    (2 * c.vertex * invariantMass P) / Real.sqrt 3
  calc
    _ ≤ ∫⁻ _ : Angle, (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) ∂phaseTwo := by
      apply lintegral_mono
      intro u
      exact lintegral_originalMark_at_total_uniform A c hA (boostedRestPair P u) hP
        (total_boostedRestPair P hP u) ht i j
    _ = _ := by
      dsimp only
      rw [lintegral_const, show (phaseTwo univ)^2 = phaseTwo univ * phaseTwo univ by exact pow_two _]
      unfold B t
      ac_rfl

/-- Sum the squared integral over the nine screen entries of one marked branch. -/
theorem sum_originalMarkComponentSquare_le_uniform (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) {P : Four} (hP : ‖P.2‖ < P.1)
    (ht : invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2)) :
    (∑ i : Axis, ∑ j : Axis, originalMarkComponentSquare A c P i j) ≤
      9 * originalMarkSquareBound A c (invariantMass P) (invariantMass P) := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    originalMarkComponentSquare_le_uniform A c hA hP ht i j).trans ?_
  simp [Axis, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  norm_num

end QG.Scalar.Scattering

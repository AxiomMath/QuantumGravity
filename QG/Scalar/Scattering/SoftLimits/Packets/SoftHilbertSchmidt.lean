import QG.Scalar.Scattering.SoftLimits.Packets.SoftMassIntegral
import QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable

/-! Squared integral of the marked transition on the common-total pair and triple fibres. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

/-- Energy of the marked momentum in the rest frame of the common total. -/
def restSoftEnergy (P : Four) (k : Space3) : ℝ :=
  -minkowski P (nullVec k) / invariantMass P

private theorem measurable_restSoftEnergy (P : Four) : Measurable (restSoftEnergy P) := by
  unfold restSoftEnergy minkowski nullVec
  fun_prop

private theorem restSoftEnergy_smul (P : Four) {r : ℝ} (hr : 0 ≤ r) (k : Space3) :
    restSoftEnergy P (r • k) = r * restSoftEnergy P k := by
  unfold restSoftEnergy minkowski nullVec
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg hr, real_inner_smul_right]
  ring

private theorem restSoftEnergy_pos (P : Four) (hP : ‖P.2‖ < P.1) {k : Space3} (hk : k ≠ 0) :
    0 < restSoftEnergy P k := by
  have h := real_inner_le_norm P.2 k
  have hlt := mul_lt_mul_of_pos_right hP (norm_pos_iff.mpr hk)
  unfold restSoftEnergy minkowski nullVec
  exact div_pos (by dsimp only; linarith) (invariantMass_pos_of_future P hP)

private theorem restSoftEnergy_zero (P : Four) : restSoftEnergy P 0 = 0 := by
  simp [restSoftEnergy, minkowski, nullVec]

/-- In lab polar coordinates every direction rescales the two ends of the
soft band by the same positive Doppler factor. The logarithm is independent
of that factor, with no restriction on the boost. -/
theorem lintegral_restSoftEnergy_inverseSquare (P : Four) (hP : ‖P.2‖ < P.1)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    (∫⁻ k in (restSoftEnergy P) ⁻¹' Icc lo hi, ENNReal.ofReal (legMeasure k / ‖k‖^2)) =
      solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2)) := by
  let C := (2 * Real.pi)^3 * 2
  let J (r : ℝ) := ENNReal.ofReal (C⁻¹ * r⁻¹)
  let K (k : Space3) := ENNReal.ofReal (legMeasure k / ‖k‖^2)
  let U := (restSoftEnergy P) ⁻¹' Icc lo hi
  have hK : Measurable K := by unfold K legMeasure; fun_prop
  have hU : MeasurableSet U := (measurable_restSoftEnergy P) measurableSet_Icc
  have hC : 0 < C := by unfold C; positivity
  rw [← lintegral_indicator hU, lintegral_momentum_polar (hK.indicator hU)]
  calc
    _ = ∫⁻ _ : Angle, ENNReal.ofReal (Real.log (hi / lo) / C) ∂solid := by
      refine lintegral_congr fun n => ?_
      have hn : ‖n.val‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using n.property
      let d := restSoftEnergy P n.val
      have hd : 0 < d := restSoftEnergy_pos P hP (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
      have hlo' : 0 < lo / d := div_pos hlo hd
      have hhi' : lo / d ≤ hi / d := div_le_div_of_nonneg_right hhi hd.le
      have hsub : Icc (lo / d) (hi / d) ⊆ Ioi (0 : ℝ) := fun _ hr => hlo'.trans_le hr.1
      calc
        _ = ∫⁻ r in Icc (lo / d) (hi / d), J r := by
          rw [← show (volume.restrict (Ioi (0 : ℝ))).restrict (Icc (lo / d) (hi / d)) =
            volume.restrict (Icc (lo / d) (hi / d)) by
              rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub],
            ← lintegral_indicator measurableSet_Icc]
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
          have hr' : 0 < r := hr
          have hnorm : ‖r • n.val‖ = r := by
            rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr'.le]
          have hiff : r • n.val ∈ U ↔ r ∈ Icc (lo / d) (hi / d) := by
            change restSoftEnergy P (r • n.val) ∈ Icc lo hi ↔ _
            rw [restSoftEnergy_smul P hr'.le]
            change (lo ≤ r * d ∧ r * d ≤ hi) ↔ (lo / d ≤ r ∧ r ≤ hi / d)
            rw [div_le_iff₀ hd, le_div_iff₀ hd]
          by_cases h : r ∈ Icc (lo / d) (hi / d)
          · rw [indicator_of_mem h, indicator_of_mem (hiff.mpr h),
                ← ENNReal.ofReal_mul (sq_nonneg r)]
            unfold J legMeasure C
            rw [hnorm]
            congr 1
            field_simp [hr'.ne', Real.pi_ne_zero]
          · rw [indicator_of_notMem h, indicator_of_notMem (fun hk => h (hiff.mp hk)), mul_zero]
        _ = _ := by
          have hI : IntegrableOn (fun r : ℝ => C⁻¹ * r⁻¹) (Icc (lo / d) (hi / d)) := by
            apply ContinuousOn.integrableOn_compact isCompact_Icc
            exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => (hlo'.trans_le hr.1).ne')
          have he : hi / d / (lo / d) = hi / lo := by
            field_simp [hlo.ne', hd.ne']
          rw [← ofReal_integral_eq_lintegral_ofReal hI, integral_const_mul,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hhi',
            integral_inv_of_pos hlo' (hlo'.trans_le hhi'), he, mul_comm, ← div_eq_mul_inv]
          filter_upwards [ae_restrict_mem (measurableSet_Icc (a := lo / d) (b := hi / d))] with r hr
          exact mul_nonneg (inv_nonneg.mpr hC.le) (inv_nonneg.mpr (hlo'.trans_le hr.1).le)
    _ = _ := by rw [lintegral_const, mul_comm]

private theorem original_ratio_abs_le_one (t ρ : ℝ) : |ratio t ρ| ≤ 1 := by
  have step01 (z : ℝ) : 0 ≤ step z ∧ step z ≤ 1 := by
    constructor
    · simpa only [step_zero _ (min_le_right z 1)] using step_mono (min_le_left z 1)
    · simpa only [step_one _ (le_max_right z 2)] using step_mono (le_max_left z 2)
  have h1 := step01 (ρ / t^6)
  have h2 := step01 (2 * ρ / t^4)
  rw [ratio, abs_of_nonneg (mul_nonneg h1.1 (sub_nonneg.mpr h2.2))]
  exact (mul_le_of_le_one_right h1.1 (sub_le_self _ h2.1)).trans h1.2

/-- Ordered outgoing hard pair and its separately measured third leg. -/
def markedTripleAtTotal (P : Four) (k : Space3) (n : Angle) : Shell 3 :=
  let q := boostedRestPair (P - nullVec k) n
  ![q 0, q 1, k]

/-- The squared marked coefficient integrated over the exact three-body
fibre at any future timelike total. Only the displayed total-energy factor
depends on the spatial boost. -/
theorem lintegral_originalMark_at_total (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (p : Shell 2) {P : Four} (hP : ‖P.2‖ < P.1)
    (hp : total p = P) (ht : invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2))
    (i j : Axis) :
    let m := invariantMass P
    let t := m / c.mass
    let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * P.1) / Real.sqrt 3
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
  let G (k : Space3) := ENNReal.ofReal (legMeasure k / ‖k‖^2)
  let b := ENNReal.ofReal (B^2) * phaseTwo univ
  have hU : MeasurableSet U := (measurable_restSoftEnergy P) measurableSet_Icc
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have ht₀ : 0 < t := ht.1
  have ht₁ : t < 1 := ht.2.trans (by norm_num)
  have hlo : 0 < lo := mul_pos hm (pow_pos ht₀ _)
  have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht₀.le ht₁.le (by decide : 4 ≤ 6)) hm.le
  have hp' : ‖(total p).2‖ < (total p).1 := hp ▸ hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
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
  have hbound (k : Space3) (hk : k ∈ U) (n : Angle) : |κ k n| ≤ B / ‖k‖ := by
    have hk' : k ≠ 0 := by
      intro h
      have hmem : lo ≤ restSoftEnergy P k := hk.1
      rw [h, restSoftEnergy_zero] at hmem
      exact hlo.not_ge hmem
    have hkn : markedTripleAtTotal P k n 2 ≠ 0 := by rw [hslot]; exact hk'
    have h := abs_originalMark_le A c p (markedTripleAtTotal P k n) 2 i j hp' hkn
    dsimp only at h
    rw [hslot, hp, hrho] at h
    change |κ k n| ≤ _ at h
    refine h.trans ?_
    change (|A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * P.1) / ‖k‖) * |A.ratio t (restSoftEnergy P k / m)| /
      Real.sqrt 3 ≤ B / ‖k‖
    rw [show (|A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * P.1) / ‖k‖) * |A.ratio t (restSoftEnergy P k / m)| /
      Real.sqrt 3 = (B / ‖k‖) * |A.ratio t (restSoftEnergy P k / m)| by unfold B; ring, hA]
    exact mul_le_of_le_one_right (div_nonneg hB (norm_nonneg _)) (original_ratio_abs_le_one _ _)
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
  refine (lintegral_mono_set (subset_univ (threeBodySoftDomain P))).trans ?_
  rw [Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ k : Space3, b * U.indicator G k := by
      apply lintegral_mono
      intro k
      change (∫⁻ n : Angle, ENNReal.ofReal (legMeasure k * κ k n^2) ∂phaseTwo) ≤ b * U.indicator G k
      by_cases hk : k ∈ U
      · have hl : 0 ≤ legMeasure k := by unfold legMeasure; positivity
        rw [indicator_of_mem hk]
        calc
          _ ≤ ∫⁻ _ : Angle, ENNReal.ofReal (legMeasure k * (B / ‖k‖)^2) ∂phaseTwo := by
            apply lintegral_mono
            intro n
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ hl
            rw [← sq_abs (κ k n)]
            exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hB (norm_nonneg _))).mpr (hbound k hk n)
          _ = _ := by
            rw [lintegral_const, div_pow, show legMeasure k * (B^2 / ‖k‖^2) =
              B^2 * (legMeasure k / ‖k‖^2) by ring, ENNReal.ofReal_mul (sq_nonneg B)]
            unfold b G
            ac_rfl
      · rw [indicator_of_notMem hk, mul_zero]
        simp_rw [hz k hk, zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
          lintegral_zero, le_refl]
    _ = _ := by
      rw [lintegral_const_mul' b _ hb, lintegral_indicator hU]
      exact congrArg (b * ·) (lintegral_restSoftEnergy_inverseSquare P hP hlo hhi)

/-- Squared Hilbert--Schmidt integral of one matrix component on the
common-total pair and marked triple fibres. -/
def originalMarkComponentSquare (A : CollisionData) (c : Constants)
    (P : Four) (i j : Axis) : ℝ≥0∞ :=
  ∫⁻ u : Angle, ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
    ENNReal.ofReal (legMeasure k *
      (originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j)^2)
      ∂phaseTwo ∂volume ∂phaseTwo

/-- The common-total squared Hilbert--Schmidt majorant for one ordered mark,
with the two factors of the canonical angular measure. -/
def originalMarkSquareBound (A : CollisionData) (c : Constants)
    (m E : ℝ) : ℝ≥0∞ :=
  let t := m / c.mass
  let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
    (2 * c.vertex * E) / Real.sqrt 3
  ENNReal.ofReal (B^2) * (phaseTwo univ)^2 * solid univ *
    ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))

theorem originalMarkComponentSquare_le (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) {P : Four} (hP : ‖P.2‖ < P.1)
    (ht : invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2)) (i j : Axis) :
    originalMarkComponentSquare A c P i j ≤ originalMarkSquareBound A c (invariantMass P) P.1 := by
  unfold originalMarkComponentSquare originalMarkSquareBound
  let t := invariantMass P / c.mass
  let B := |A.ceiling t| * ((c.vertex * invariantMass P)^2 * (1 + |Real.log t|) / 2) *
    (2 * c.vertex * P.1) / Real.sqrt 3
  calc
    _ ≤ ∫⁻ _ : Angle, (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) ∂phaseTwo := by
      apply lintegral_mono
      intro u
      exact lintegral_originalMark_at_total A c hA (boostedRestPair P u) hP
        (total_boostedRestPair P hP u) ht i j
    _ = _ := by
      dsimp only
      rw [lintegral_const, show (phaseTwo univ)^2 = phaseTwo univ * phaseTwo univ by exact pow_two _]
      unfold B t
      ac_rfl

/-- Sum the squared integral over the nine screen entries of one marked branch. -/
theorem sum_originalMarkComponentSquare_le (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) {P : Four} (hP : ‖P.2‖ < P.1)
    (ht : invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2)) :
    (∑ i : Axis, ∑ j : Axis, originalMarkComponentSquare A c P i j) ≤
      9 * originalMarkSquareBound A c (invariantMass P) P.1 := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    originalMarkComponentSquare_le A c hA hP ht i j).trans ?_
  simp [Axis, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  norm_num

/-- The squared bound changes by exactly the squared boost factor. -/
theorem originalMarkSquareBound_boost (A : CollisionData) (c : Constants)
    {m E : ℝ} (hm : 0 < m) :
    originalMarkSquareBound A c m E =
      ENNReal.ofReal ((E / m)^2) * originalMarkSquareBound A c m m := by
  unfold originalMarkSquareBound
  dsimp only
  rw [show (|A.ceiling (m / c.mass)| *
      ((c.vertex * m)^2 * (1 + |Real.log (m / c.mass)|) / 2) *
      (2 * c.vertex * E) / Real.sqrt 3)^2 =
    (E / m)^2 * (|A.ceiling (m / c.mass)| *
      ((c.vertex * m)^2 * (1 + |Real.log (m / c.mass)|) / 2) *
      (2 * c.vertex * m) / Real.sqrt 3)^2 by
        rw [← mul_pow]
        congr 1
        field_simp [hm.ne'],
    ENNReal.ofReal_mul (sq_nonneg (E / m))]
  simp only [mul_assoc, mul_left_comm, mul_comm]

end QG.Scalar.Scattering

import QG.Scalar.Scattering.SoftLimits.Packets.SoftReference
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContrast
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles
import QG.Scalar.Scattering.PhaseSpace.ThreeBodySpectral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A single inverse soft energy gives a logarithmic squared kernel bound
in the exact three-body fibre measure. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

def softEnergyBand (lo hi : ℝ) : Set Space3 := {k | ‖k‖ ∈ Icc lo hi}

theorem measurableSet_softEnergyBand (lo hi : ℝ) : MeasurableSet (softEnergyBand lo hi) :=
  measurableSet_Icc.preimage continuous_norm.measurable

theorem lintegral_softInverseSquare {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    (∫⁻ k in softEnergyBand lo hi, ENNReal.ofReal (legMeasure k / ‖k‖^2)) =
      solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2)) := by
  let C := (2 * Real.pi)^3 * 2
  let J (r : ℝ) := ENNReal.ofReal (C⁻¹ * r⁻¹)
  let K (k : Space3) := ENNReal.ofReal (legMeasure k / ‖k‖^2)
  have hK : Measurable K := by unfold K legMeasure; fun_prop
  have hband := measurableSet_softEnergyBand lo hi
  have hrad (n : Angle) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) *
        (softEnergyBand lo hi).indicator K (r • n.val)) =
        ∫⁻ r in Icc lo hi, J r := by
    have hn : ‖n.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using n.property
    have hsub : Icc lo hi ⊆ Ioi (0 : ℝ) := fun _ hr => hlo.trans_le hr.1
    rw [← show (volume.restrict (Ioi (0 : ℝ))).restrict (Icc lo hi) =
      volume.restrict (Icc lo hi) by
        rw [Measure.restrict_restrict measurableSet_Icc,
          inter_eq_left.mpr hsub],
      ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    have hr' : 0 < r := hr
    have hnorm : ‖r • n.val‖ = r := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr'.le]
    have hiff : r • n.val ∈ softEnergyBand lo hi ↔ r ∈ Icc lo hi := by
      change ‖r • n.val‖ ∈ Icc lo hi ↔ _
      rw [hnorm]
    by_cases h : r ∈ Icc lo hi
    · rw [indicator_of_mem h, indicator_of_mem (hiff.mpr h), ← ENNReal.ofReal_mul (sq_nonneg r)]
      unfold J legMeasure C
      rw [hnorm]
      congr 1
      field_simp [hr'.ne', Real.pi_ne_zero]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hk => h (hiff.mp hk)), mul_zero]
  have hC : 0 < C := by unfold C; positivity
  have hI : IntegrableOn (fun r : ℝ => C⁻¹ * r⁻¹) (Icc lo hi) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => (hlo.trans_le hr.1).ne')
  have hint : (∫⁻ r in Icc lo hi, J r) =
      ENNReal.ofReal (Real.log (hi / lo) / C) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hhi, integral_inv_of_pos hlo (hlo.trans_le hhi),
      mul_comm, ← div_eq_mul_inv]
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := lo) (b := hi))] with r hr
    exact mul_nonneg (inv_nonneg.mpr hC.le) (inv_nonneg.mpr (hlo.trans_le hr.1).le)
  change (∫⁻ k in softEnergyBand lo hi, K k) = _
  rw [← lintegral_indicator hband, lintegral_momentum_polar (hK.indicator hband)]
  simp_rw [hrad, hint, lintegral_const]
  exact mul_comm _ _

/-- An inverse-soft-energy bound supported on a radial band gives an exact
logarithmic majorant after integrating the hard-pair directions. -/
theorem lintegral_softBand_bound {lo hi B : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (K : Space3 → Angle → ℝ)
    (hbound : ∀ k ∈ softEnergyBand lo hi, ∀ n, |K k n| ≤ B / ‖k‖)
    (hsupport : ∀ k ∉ softEnergyBand lo hi, ∀ n, K k n = 0) (hB : 0 ≤ B) :
    (∫⁻ k : Space3, ∫⁻ n : Angle, ENNReal.ofReal (legMeasure k * K k n ^ 2) ∂phaseTwo) ≤
      (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2))) := by
  let G (k : Space3) := ENNReal.ofReal (legMeasure k / ‖k‖^2)
  let b := ENNReal.ofReal (B^2) * phaseTwo univ
  have hb : b ≠ ⊤ := by
    have : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    unfold b
    finiteness
  calc
    _ ≤ ∫⁻ k : Space3, b * (softEnergyBand lo hi).indicator G k := by
      apply lintegral_mono
      intro k
      change (∫⁻ n : Angle, ENNReal.ofReal (legMeasure k * K k n^2) ∂phaseTwo) ≤
        b * (softEnergyBand lo hi).indicator G k
      by_cases hk : k ∈ softEnergyBand lo hi
      · have hr : 0 < ‖k‖ := hlo.trans_le hk.1
        have hl : 0 ≤ legMeasure k := by unfold legMeasure; positivity
        rw [indicator_of_mem hk]
        calc
          _ ≤ ∫⁻ _ : Angle, ENNReal.ofReal (legMeasure k * (B / ‖k‖)^2) ∂phaseTwo := by
            apply lintegral_mono
            intro n
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ hl
            rw [← sq_abs (K k n)]
            exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hB hr.le)).mpr (hbound k hk n)
          _ = _ := by
            rw [lintegral_const, div_pow, show legMeasure k * (B^2 / ‖k‖^2) =
              B^2 * (legMeasure k / ‖k‖^2) by ring,
              ENNReal.ofReal_mul (sq_nonneg B)]
            unfold b G
            ac_rfl
      · rw [indicator_of_notMem hk, mul_zero]
        simp_rw [hsupport k hk, zero_pow (by decide : 2 ≠ 0),
          mul_zero, ENNReal.ofReal_zero, lintegral_zero, le_refl]
    _ = _ := by
      rw [lintegral_const_mul' b _ hb, lintegral_indicator (measurableSet_softEnergyBand lo hi)]
      exact congrArg (b * ·) (lintegral_softInverseSquare hlo hhi)

private theorem cutoff_ratio_abs_le_one (t ρ : ℝ) : |ratio t ρ| ≤ 1 := by
  have step01 (z : ℝ) : 0 ≤ step z ∧ step z ≤ 1 := by
    constructor
    · simpa only [step_zero _ (min_le_right z 1)] using step_mono (min_le_left z 1)
    · simpa only [step_one _ (le_max_right z 2)] using step_mono (le_max_left z 2)
  have h1 := step01 (ρ / t^6)
  have h2 := step01 (2 * ρ / t^4)
  rw [ratio, abs_of_nonneg (mul_nonneg h1.1 (sub_nonneg.mpr h2.2))]
  exact (mul_le_of_le_one_right h1.1 (sub_le_self _ h2.1)).trans h1.2

/-- At fixed rest energy and hard-pair angle, put the observed soft particle
in the final slot of the selected three-body branch. -/
def markedRestTriple (m : ℝ) (k : Space3) (n : Angle) : Shell 3 :=
  let p := boostedRestPair ((m, 0) - nullVec k) n
  ![p 0, p 1, k]

/-- The squared reference mark integrated over the exact rest-frame
three-body fibre has only the logarithmic soft-energy factor. -/
theorem lintegral_originalMark_at_rest (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (p : Shell 2) {m : ℝ} (hm : 0 < m)
    (hp : total p = (m, 0)) (ht : m / c.mass ∈ Ioo (0 : ℝ) (1/2)) (i j : Axis) :
    let t := m / c.mass
    let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / Real.sqrt 3
    (∫⁻ k in threeBodySoftDomain (m, 0), ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * (originalMark A c p (markedRestTriple m k n) 2 i j)^2)
        ∂phaseTwo) ≤
      (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) := by
  intro t B
  let lo := m * t^6
  let hi := m * t^4
  let κ (k : Space3) (n : Angle) := originalMark A c p (markedRestTriple m k n) 2 i j
  have ht₀ : 0 < t := ht.1
  have ht₁ : t < 1 := ht.2.trans (by norm_num)
  have hlo : 0 < lo := mul_pos hm (pow_pos ht₀ _)
  have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht₀.le ht₁.le (by decide : 4 ≤ 6)) hm.le
  have hP : ‖(total p).2‖ < (total p).1 := by simpa only [hp, norm_zero] using hm
  have hmass : invariantMass (total p) = m := hp ▸ invariantMass_at_rest hm
  have hrho (k : Space3) :
      -minkowski (total p) (nullVec k) / (invariantMass (total p))^2 = ‖k‖ / m := by
    rw [hmass, hp]
    simp only [minkowski, nullVec, inner_zero_left, neg_add_rev, neg_zero, zero_add]
    field_simp [hm.ne']
  have hslot (k : Space3) (n : Angle) : markedRestTriple m k n 2 = k := rfl
  have hB : 0 ≤ B := by
    have := vertex_pos c
    unfold B
    positivity
  have hb (k : Space3) (hk : k ∈ softEnergyBand lo hi) (n : Angle) :
      |κ k n| ≤ B / ‖k‖ := by
    have hr : 0 < ‖k‖ := hlo.trans_le hk.1
    have hkn : markedRestTriple m k n 2 ≠ 0 := by
      rw [hslot]
      exact norm_pos_iff.mp hr
    have h := abs_originalMark_le A c p (markedRestTriple m k n) 2 i j hP hkn
    dsimp only at h
    rw [hslot, hrho, hmass, hp] at h
    change |κ k n| ≤ _ at h
    refine h.trans ?_
    change (|A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / ‖k‖) * |A.ratio t (‖k‖ / m)| / Real.sqrt 3 ≤ B / ‖k‖
    rw [show (|A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / ‖k‖) * |A.ratio t (‖k‖ / m)| / Real.sqrt 3 =
        (B / ‖k‖) * |A.ratio t (‖k‖ / m)| by unfold B; ring]
    rw [hA]
    exact mul_le_of_le_one_right (div_nonneg hB hr.le) (cutoff_ratio_abs_le_one _ _)
  have hz (k : Space3) (hk : k ∉ softEnergyBand lo hi) (n : Angle) : κ k n = 0 := by
    have hzero : A.ratio t (‖k‖ / m) = 0 := by
      by_contra h
      have hmem := (A.windows.2.2.2 t ht).1 (subset_tsupport _ h)
      apply hk
      exact ⟨by simpa only [lo, mul_comm m] using (le_div_iff₀ hm).mp hmem.1,
        by simpa only [hi, mul_comm m] using (div_le_iff₀ hm).mp hmem.2⟩
    unfold κ originalMark
    dsimp only
    rw [hslot, hrho, hmass]
    rw [show A.ratio (m / c.mass) (‖k‖ / m) = 0 from hzero, mul_zero, zero_div]
  have hlog : Real.log (hi / lo) = 2 * |Real.log t| := by
    have he : hi / lo = (t ^ 2)⁻¹ := by unfold hi lo; field_simp [hm.ne', ht₀.ne']
    rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg ht₀ ht₁)]
    ring
  rw [← hlog]
  refine (lintegral_mono_set (subset_univ (threeBodySoftDomain (m, 0)))).trans ?_
  rw [Measure.restrict_univ]
  exact lintegral_softBand_bound hlo hhi κ hb hz hB

end QG.Scalar.Scattering

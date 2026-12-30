import QG.Scalar.Measurements.Area.Exterior.Coordinates
import QG.Scalar.Measurements.Area.Exterior.RadialProjection
import QG.Scalar.Measurements.Area.LowBlock.Bands
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Size of the physical moment vector before the radial inversion. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Removal QG.Scalar.Laboratory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open Exterior (radialMoment radialMoment_ae whiteRadialEquiv)
open private infraredSet infraredSet_measurable infraredSet_measure_lt_top
  from QG.Scalar.Measurements.Area.Exterior.RadialProjection
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

theorem radialMoment_norm_le {a : ℝ} (ha : 0 ≤ a) (s : ℕ) : ‖radialMoment a s‖ ≤ a^(s+1) := by
  have hset := infraredSet_measurable a
  have hfinite := (infraredSet_measure_lt_top a).ne
  have hmeasure : areaRadialMeasure (infraredSet a) ≤ ENNReal.ofReal a := by
    have emb := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
    rw [Measure.comap_apply _ emb.injective emb.measurableSet_image' _ hset]
    refine (measure_mono (t := Icc (0 : ℝ) a) ?_).trans_eq ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p.property.le,hp⟩
    · rw [Real.volume_Icc,sub_zero]
  have hreal : areaRadialMeasure.real (infraredSet a) ≤ a :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure).trans_eq (ENNReal.toReal_ofReal ha)
  let f := indicatorConstLp (μ := areaRadialMeasure) 2 hset hfinite (a^s*Real.sqrt a)
  calc
    _ ≤ ‖f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [radialMoment_ae a s,indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hset)
        (hμs := hfinite) (c := a^s*Real.sqrt a)] with p hp hf
      change f p = _ at hf
      rw [hp,hf]
      by_cases hpa : p.val ≤ a
      · rw [ite_eq_left hpa,indicator_of_mem (show p ∈ infraredSet a from hpa),
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg p.property.le _) (Real.sqrt_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha _) (Real.sqrt_nonneg _))]
        exact mul_le_mul (pow_le_pow_left₀ p.property.le hpa _) (Real.sqrt_le_sqrt hpa)
          (Real.sqrt_nonneg _) (pow_nonneg ha _)
      · simp [hpa]
    _ = (a^s*Real.sqrt a)*Real.sqrt (areaRadialMeasure.real (infraredSet a)) := by
      dsimp only [f]
      rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
        Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow (areaRadialMeasure.real (infraredSet a))]
      norm_num
    _ ≤ (a^s*Real.sqrt a)*Real.sqrt a := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreal) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt ha, pow_succ]

theorem mixedNormalization_positive (c : Constants) : 0 < mixedNormalization c := by
  have hk := QG.Geometry.kappa_pos c
  have hh := c.quantum
  unfold mixedNormalization
  positivity

private theorem shellTarget_inner_bound {a : ℝ} (ha : 0 ≤ a) (s : ℕ) (j : ModeIndex)
    (y : realFrameSpace) (hy : ‖y‖ ≤ 1) :
    |⟪radialMoment a s,whiteRadialEquiv y j⟫_ℝ| ≤ a^(s+1) := by
  have hr : ‖whiteRadialEquiv y j‖ ≤ 1 :=
    (lp.norm_apply_le_norm (by norm_num) _ _).trans ((whiteRadialEquiv.norm_map y).trans_le hy)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (radialMoment_norm_le ha s) hr
    (norm_nonneg _) (pow_nonneg ha _)).trans_eq (mul_one _))

def shellTarget (c : Constants) (a t : ℝ) (m : ℕ) (j : ModeIndex) (y : realFrameSpace) :
    EuclideanSpace ℝ (Fin (m+1)) := WithLp.toLp 2 (fun s =>
      ⟪radialMoment a (s : ℕ),whiteRadialEquiv y j⟫_ℝ / (-2*mixedNormalization c*t^((s : ℕ)+2)))

theorem shellTarget_apply (c : Constants) (a t : ℝ) (m : ℕ) (j : ModeIndex) (y : realFrameSpace)
    (s : Fin (m+1)) (ht : 0 < t) :
    (-2*mixedNormalization c*t^((s : ℕ)+2)) * shellTarget c a t m j y s =
      ⟪radialMoment a (s : ℕ),whiteRadialEquiv y j⟫_ℝ := by
  have hN := mixedNormalization_positive c
  change _ * (_ / _) = _
  field_simp [hN.ne',ht.ne']

def shellTargetExponent (c : Constants) (a R : ℝ) (m : ℕ) : ℝ :=
  (2*mixedNormalization c)⁻¹ + ((m : ℝ)+1) + ((m : ℝ)+1)*a + ((m : ℝ)+2)*(R+Real.sqrt R)

theorem shellTarget_norm_le (c : Constants) {a R t L : ℝ} {cut : ShearCut} (b : BandScale cut L R t)
    (ha : 1 ≤ a) (m : ℕ) (j : ModeIndex) (y : realFrameSpace) (hy : ‖y‖ ≤ 1) :
    ‖shellTarget c a t m j y‖ ≤ Real.exp (shellTargetExponent c a R m) := by
  have hN := mixedNormalization_positive c
  let N := (2*mixedNormalization c)⁻¹
  have hN₀ : 0 ≤ N := by unfold N; positivity
  let Z := N * a^(m+1) * Real.exp (((m : ℝ)+2)*(R+Real.sqrt R))
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hcoord (s : Fin (m+1)) : |shellTarget c a t m j y s| ≤ Z := by
    have htt : t⁻¹ ≤ Real.exp (R+Real.sqrt R) := by
      rw [← Real.exp_log b.pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith [b.lo])
    have hlog : 0 ≤ R+Real.sqrt R := by positivity [b.Rpos]
    have hpow : (t⁻¹)^((s : ℕ)+2) ≤ Real.exp (((m : ℝ)+2)*(R+Real.sqrt R)) := by
      refine (pow_le_pow_left₀ (inv_nonneg.mpr b.pos.le) htt _).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_right (Nat.le_of_lt_succ s.isLt) 2)) hlog
    have hnum := (shellTarget_inner_bound (zero_le_one.trans ha) (s : ℕ) j y hy).trans
      (pow_le_pow_right₀ ha (Nat.add_le_add_right (Nat.le_of_lt_succ s.isLt) 1))
    change |(_ : ℝ)/(-2*mixedNormalization c*t^((s : ℕ)+2))| ≤ Z
    rw [abs_div, abs_of_nonpos (show -2*mixedNormalization c*t^((s : ℕ)+2) ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg b.pos.le _)),
      show -(-2*mixedNormalization c*t^((s : ℕ)+2)) =
        (2*mixedNormalization c)*t^((s : ℕ)+2) by ring,
      div_eq_mul_inv, mul_inv, ← inv_pow]
    change _ * (N * (t⁻¹)^((s : ℕ)+2)) ≤ Z
    rw [mul_left_comm]
    dsimp only [Z]
    rw [mul_assoc N]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hnum hpow (pow_nonneg (inv_nonneg.mpr b.pos.le) _)
        (pow_nonneg (zero_le_one.trans ha) _)) hN₀
  have hnorm : ‖shellTarget c a t m j y‖ ≤ ((m : ℝ)+1)*Z := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin (m+1), Z^2 := Finset.sum_le_sum fun s _ => by
        rw [← sq_abs (shellTarget c a t m j y s)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord s) _
      _ = ((m : ℝ)+1)*Z^2 := by simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (by positivity : 0 ≤ (m : ℝ)*((m : ℝ)+1)) (sq_nonneg Z)
        nlinarith
  have h_exp (u : ℝ) : u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
  have hA : a^(m+1) ≤ Real.exp (((m : ℝ)+1)*a) := by
    rw [← Nat.cast_succ,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans ha) (h_exp _) _
  refine hnorm.trans ?_
  unfold Z shellTargetExponent
  calc
    _ ≤ Real.exp ((m : ℝ)+1) * (Real.exp N * Real.exp (((m : ℝ)+1)*a) *
        Real.exp (((m : ℝ)+2)*(R+Real.sqrt R))) := by
      gcongr
      all_goals exact h_exp _
    _ = _ := by simp only [← Real.exp_add]; congr 1; unfold N; ring

end QG.Scalar.Measurements.Area.LowBlock

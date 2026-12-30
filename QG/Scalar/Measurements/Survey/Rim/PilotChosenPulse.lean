import QG.ScalarModel.PilotSignals
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Algebra.Group.ForwardDiff

/-! The literal unit-time rim pulse made from 49 translated unit bumps. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ContDiff Interval fwdDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Stations (probeShape)

set_option autoImplicit false

private def baseBump : ContDiffBump (0 : ℝ) :=
  ⟨1/400, 1/200, by norm_num, by norm_num⟩

private def pieceCenter (j : Fin 49) : ℝ := ((j.val : ℝ) + 1) / 50

def pilotChosenPulse_piece (j : Fin 49) (t : ℝ) : ℝ :=
  baseBump.normed volume (t - pieceCenter j)

def pilotChosenPulse_weight (j : Fin 49) : ℝ :=
  (-1 : ℝ)^(48-j.val) * (48 : ℕ).choose j.val

theorem pilotChosenPulse_piece_smooth (j : Fin 49) : ContDiff ℝ ∞ (pilotChosenPulse_piece j) := by
  exact (baseBump.contDiff_normed (μ := volume) (n := ⊤)).comp
    (contDiff_id.sub (contDiff_const (c := pieceCenter j)))

private theorem piece_support_le (j : Fin 49) {t : ℝ} (ht : t ∈ tsupport (pilotChosenPulse_piece j)) :
    |t - pieceCenter j| ≤ 1/200 := by
  have hsubset : tsupport (pilotChosenPulse_piece j) ⊆ Metric.closedBall (pieceCenter j) (1/200) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro s hs
    have hn : s - pieceCenter j ∈ Function.support (baseBump.normed (volume : Measure ℝ)) := hs
    rw [baseBump.support_normed_eq] at hn
    exact (Metric.mem_closedBall.mpr (by
      simpa [Real.dist_eq, baseBump] using (Metric.mem_ball.mp hn).le))
  simpa only [Metric.mem_closedBall, Real.dist_eq] using hsubset ht

theorem pilotChosenPulse_piece_support (j : Fin 49) : tsupport (pilotChosenPulse_piece j) ⊆ Ioo 0 1 := by
  intro t ht
  have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hj1 : (j.val : ℝ) ≤ 48 := by exact_mod_cast (show j.val ≤ 48 by omega)
  obtain ⟨hl, hu⟩ := abs_le.mp (piece_support_le j ht)
  change 0 < t ∧ t < 1
  unfold pieceCenter at hl hu
  exact ⟨by linarith, by linarith⟩

theorem pilotChosenPulse_piece_apart : Pairwise fun j k => Disjoint (tsupport (pilotChosenPulse_piece j)) (tsupport (pilotChosenPulse_piece k)) := by
  intro j k hjk
  have apart (i l : Fin 49) (hil : i < l) : Disjoint (tsupport (pilotChosenPulse_piece i)) (tsupport (pilotChosenPulse_piece l)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    have hstep : (i.val : ℝ) + 1 ≤ l.val := by
      exact_mod_cast (show i.val+1 ≤ l.val from hil)
    have ht' := (abs_le.mp (piece_support_le i ht)).2
    have hu' := (abs_le.mp (piece_support_le l hu)).1
    unfold pieceCenter at ht' hu'
    linarith
  exact (lt_or_gt_of_ne hjk).elim (apart j k) (fun h => (apart k j h).symm)

theorem pilotChosenPulse_piece_unit (j : Fin 49) : (∫ t in (0 : ℝ)..1, pilotChosenPulse_piece j t) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      exact image_eq_zero_of_notMem_tsupport fun hm => ht (Ioo_subset_Ioc_self (pilotChosenPulse_piece_support j hm)))]
  unfold pilotChosenPulse_piece
  rw [integral_sub_right_eq_self]
  exact baseBump.integral_normed

theorem pilotChosenPulse_piece_nonneg (j : Fin 49) (t : ℝ) : 0 ≤ pilotChosenPulse_piece j t :=
  baseBump.nonneg_normed (t-pieceCenter j)

theorem pilotChosenPulse_weight_formula (j : Fin 49) :
    pilotChosenPulse_weight j = (-1 : ℝ)^j.val * (48 : ℕ).choose j.val := by
  unfold pilotChosenPulse_weight
  rw [neg_one_pow_eq_pow_mod_two (48-j.val), neg_one_pow_eq_pow_mod_two j.val]
  congr 2
  have hj := j.isLt
  omega

/-- The fixed signed unit-time pulse. -/
def pilotChosenPulse (t : ℝ) : ℝ :=
  ∑ j : Fin 49, pilotChosenPulse_weight j * pilotChosenPulse_piece j t

private theorem pulse_support : tsupport pilotChosenPulse ⊆ Ioo 0 1 := by
  have hsubset : Function.support pilotChosenPulse ⊆ ⋃ j : Fin 49, tsupport (pilotChosenPulse_piece j) := by
    intro t ht
    by_contra h
    apply ht
    have hzero (j : Fin 49) : pilotChosenPulse_piece j t = 0 := image_eq_zero_of_notMem_tsupport
      (fun hj => h (mem_iUnion.mpr ⟨j, hj⟩))
    simp only [pilotChosenPulse, hzero, mul_zero, Finset.sum_const_zero]
  exact (closure_minimal hsubset (isClosed_iUnion_of_finite fun _ => isClosed_closure)).trans
    (iUnion_subset pilotChosenPulse_piece_support)

private theorem piece_center_mem : pieceCenter 0 ∈ tsupport (pilotChosenPulse_piece 0) := by
  apply subset_closure (s := Function.support (pilotChosenPulse_piece 0))
  change baseBump.normed volume (pieceCenter 0 - pieceCenter 0) ≠ 0
  rw [sub_self, ← Function.mem_support, baseBump.support_normed_eq]
  simp [baseBump]

private theorem pulse_nonzero : pilotChosenPulse ≠ 0 := by
  intro h
  have hpoint := congrFun h (pieceCenter 0)
  have hzero (j : Fin 49) (hj : j ≠ 0) : pilotChosenPulse_piece j (pieceCenter 0) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun ht => disjoint_left.mp (pilotChosenPulse_piece_apart hj) ht piece_center_mem)
  rw [pilotChosenPulse, Finset.sum_eq_single (0 : Fin 49)
    (fun j _ hj => by simp [hzero j hj]) (by simp)] at hpoint
  have hw : pilotChosenPulse_weight 0 = 1 := by norm_num [pilotChosenPulse_weight]
  rw [hw, one_mul] at hpoint
  have hbase : pilotChosenPulse_piece 0 (pieceCenter 0) ≠ 0 := by
    change baseBump.normed volume (pieceCenter 0 - _) ≠ 0
    rw [sub_self, ← Function.mem_support, baseBump.support_normed_eq]
    simp [baseBump]
  exact hbase hpoint

private theorem pieceMoment_integrable (j : Fin 49) (m : ℕ) :
    Integrable (fun t => pilotChosenPulse_piece j t * t^m) volume := by
  have hs : HasCompactSupport (pilotChosenPulse_piece j) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ((pilotChosenPulse_piece_support j).trans Ioo_subset_Icc_self)
  exact ((pilotChosenPulse_piece_smooth j).continuous.mul (continuous_id.pow m)).integrable_of_hasCompactSupport
    hs.mul_right

private theorem translateMoment_integrable (j : Fin 49) (m : ℕ) :
    Integrable (fun t => baseBump.normed volume t * (t + pieceCenter j)^m) volume := by
  have h : Continuous (fun t => baseBump.normed volume t * (t + pieceCenter j)^m) :=
    baseBump.continuous_normed.mul ((continuous_id.add continuous_const).pow m)
  exact h.integrable_of_hasCompactSupport baseBump.hasCompactSupport_normed.mul_right

private theorem pieceMoment_translate (j : Fin 49) (m : ℕ) :
    (∫ t, pilotChosenPulse_piece j t * t^m) =
      ∫ t, baseBump.normed volume t * (t + pieceCenter j)^m := by
  rw [← integral_sub_right_eq_self (fun t => baseBump.normed volume t * (t+pieceCenter j)^m)
    (pieceCenter j)]
  simp [pilotChosenPulse_piece]

private theorem weightedPowers_zero (m : ℕ) (hm : m < 48) (t : ℝ) :
    (∑ j : Fin 49, pilotChosenPulse_weight j * (t + pieceCenter j)^m) = 0 := by
  have hd := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hm) (50*t+1)
  rw [fwdDiff_iter_eq_sum_shift] at hd
  have hz : (∑ j : Fin 49, pilotChosenPulse_weight j * (50*t+1+(j.val : ℝ))^m) = 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ j ∈ Finset.range 49, (-1 : ℝ)^(48-j) * (48 : ℕ).choose j *
          (50*t+1+(j : ℝ))^m := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [dite_eq_left (Finset.mem_range.mp hj)]
        rfl
      _ = 0 := by
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, zsmul_eq_mul, nsmul_eq_mul, mul_one, Pi.zero_apply] using hd
  have hshift (j : Fin 49) : t + pieceCenter j = (50*t+1+(j.val : ℝ))/50 := by
    unfold pieceCenter
    ring
  simp_rw [hshift, div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div, hz, zero_div]

private theorem pulse_moments (m : ℕ) (hm : m ≤ 47) :
    (∫ t, pilotChosenPulse t * t^m) = 0 := by
  simp only [pilotChosenPulse, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, pieceMoment_translate, ← integral_const_mul]
    rw [← integral_finsetSum]
    · have hpoint (t : ℝ) : (∑ j : Fin 49, pilotChosenPulse_weight j *
          (baseBump.normed volume t * (t + pieceCenter j)^m)) = 0 := by
        simp_rw [show ∀ a b c : ℝ, a*(b*c) = b*(a*c) by intros; ring,
          ← Finset.mul_sum, weightedPowers_zero m (by omega) t, mul_zero]
      simp [hpoint]
    · exact fun j _ => (translateMoment_integrable j m).const_mul _
  · exact fun j _ => (pieceMoment_integrable j m).const_mul _

theorem pilotChosenPulse_shape : probeShape pilotChosenPulse :=
  ⟨contDiff_infty.mp (ContDiff.sum fun j _ => contDiff_const.mul (pilotChosenPulse_piece_smooth j)),
    pulse_support, pulse_nonzero, pulse_moments⟩

/-- A nonzero smooth pulse supported strictly inside the interval has
a strictly positive squared primitive moment. -/
theorem pilotProbeShape_primitive_pos {h : ℝ → ℝ} (hs : probeShape h) :
    0 < ∫ t in (0 : ℝ)..1, (∫ v in (0 : ℝ)..t, h v)^2 := by
  let Q (t : ℝ) := ∫ v in (0 : ℝ)..t, h v
  have hh := (hs.1 0).continuous
  have hDer (t : ℝ) : HasDerivAt Q (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
      hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have hCont : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hDer t).continuousAt
  have hnonzero : ∃ t ∈ Icc (0 : ℝ) 1, Q t ≠ 0 := by
    by_contra! hz
    apply hs.2.2.1
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have he : Q =ᶠ[nhds t] (fun _ => 0) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact hz u (Ioo_subset_Icc_self hu)
      exact (hDer t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)
    · exact image_eq_zero_of_notMem_tsupport fun hm => ht (hs.2.1 hm)
  obtain ⟨t, ht, hq⟩ := hnonzero
  exact intervalIntegral.integral_pos zero_lt_one (hCont.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hq⟩

end QG.Scalar.Measurements.Stations

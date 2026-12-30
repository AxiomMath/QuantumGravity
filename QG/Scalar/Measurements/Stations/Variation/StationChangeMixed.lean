import QG.Scalar.Measurements.Stations.Variation.StationChangeCurl

/-! The mixed metric read and its finite Bessel bound. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private QG.Scalar.Laboratory.oddEnergy_weight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

def stationChangeMixed (H : Harmonics) (m : ModeIndex) (h : Metric3) (r : ℝ) : ℝ :=
  (∫ n : Angle, ∑ j : Axis, (∑ i : Axis, h (r • n.val) i j * n.val i) *
    oddCurl (H.atMode m) n.val j ∂solid) / angular m

/-- The radial contraction gives continuous odd mixed coefficients. The
finite norm of their reconstruction is bounded by the full metric norm. -/
theorem stationChange_mixed (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (h : Metric3)
    (hc : ∀ i j, Continuous (fun x => h x i j)) :
    (∀ m ∈ S, Continuous (stationChangeMixed H m h)) ∧
    ∀ r : ℝ, (∑ m ∈ S, angular m * (stationChangeMixed H m h r)^2) ≤
      ∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid := by
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let f (r : ℝ) (n : Angle) (j : Axis) := ∑ i : Axis, h (r • n.val) i j * n.val i
  let C (m : ModeIndex) (n : Angle) (j : Axis) := oddCurl (H.atMode m) n.val j
  have hInt {g : Angle → ℝ} (hg : Continuous g) : Integrable g solid :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC (m : ModeIndex) (hm : m ∈ S) (j : Axis) : Continuous (fun n => C m n j) :=
    continuous_iff_continuousAt.mpr fun n =>
      (QG.Scalar.Laboratory.oddEnergy_weight_smooth H (hS m hm) n j).continuousAt.comp
        continuous_subtype_val.continuousAt
  have hSite : Continuous (fun q : ℝ × Angle => q.1 • q.2.val) :=
    continuous_fst.smul continuous_snd.subtype_val
  have hf (j : Axis) : Continuous (fun q : ℝ × Angle => f q.1 q.2 j) :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((hc i j).comp hSite).mul
        ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp continuous_snd.subtype_val)
  constructor
  · intro m hm
    have hJoint : Continuous (fun q : ℝ × Angle => ∑ j : Axis, f q.1 q.2 j * C m q.2 j) :=
      continuous_finsetSum Finset.univ fun j _ => (hf j).mul ((hC m hm j).comp continuous_snd)
    have hRead := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun (r : ℝ) (n : Angle) => ∑ j : Axis, f r n j * C m n j) hJoint isCompact_univ
    change Continuous (fun r : ℝ => (∫ n : Angle, ∑ j : Axis, f r n j * C m n j ∂solid) / angular m)
    simpa only [setIntegral_univ] using hRead.div_const (angular m)
  · intro r
    let a (m : ModeIndex) := stationChangeMixed H m h r
    let P (n : Angle) (j : Axis) := ∑ m ∈ S, a m * C m n j
    have hAtR (j : Axis) : Continuous (fun n : Angle => f r n j) :=
      (hf j).comp ((continuous_const : Continuous (fun _ : Angle => r)).prodMk continuous_id)
    have hP (j : Axis) : Continuous (fun n : Angle => P n j) :=
      continuous_finsetSum S fun m hm => continuous_const.mul (hC m hm j)
    have hRead (m : ModeIndex) (hm : m ∈ S) :
        (∫ n : Angle, ∑ j : Axis, f r n j * C m n j ∂solid) = a m * angular m := by
      have hDegree := m.high (by simp [hS m hm])
      have hmPos : (0:ℝ) < m.degree := by exact_mod_cast (by omega : 0 < m.degree)
      have hAngular : 0 < angular m := by unfold angular; positivity
      exact (div_mul_cancel₀ _ hAngular.ne').symm
    have hProjection :
        (∫ n : Angle, ∑ j : Axis, f r n j * P n j ∂solid) = ∑ m ∈ S, angular m * (a m)^2 := by
      have hExpand (n : Angle) :
          (∑ j : Axis, f r n j * P n j) = ∑ m ∈ S, a m * ∑ j : Axis, f r n j * C m n j := by
        simp only [P, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      have hPairInt (m : ModeIndex) (hm : m ∈ S) :
          Integrable (fun n => a m * ∑ j : Axis, f r n j * C m n j) solid :=
        hInt (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
          (hAtR j).mul (hC m hm j)))
      rw [integral_congr_ae (.of_forall hExpand), integral_finsetSum S hPairInt]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [integral_const_mul, hRead m hm]
      ring
    have hNorm : (∫ n : Angle, ∑ j : Axis, (P n j)^2 ∂solid) = ∑ m ∈ S, angular m * (a m)^2 :=
      stationChange_curl H S hS a
    have hSquare (n : Angle) :
        (∑ j : Axis, (f r n j - P n j)^2) =
          (∑ j : Axis, (f r n j)^2) - 2 * (∑ j : Axis, f r n j * P n j) +
            ∑ j : Axis, (P n j)^2 := by
      calc
        _ = ∑ j : Axis, ((f r n j)^2 - 2 * (f r n j * P n j) + (P n j)^2) :=
          Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    have hFF : Integrable (fun n => ∑ j : Axis, (f r n j)^2) solid :=
      hInt (continuous_finsetSum Finset.univ fun j _ => (hAtR j).pow 2)
    have hPP : Integrable (fun n => ∑ j : Axis, (P n j)^2) solid :=
      hInt (continuous_finsetSum Finset.univ fun j _ => (hP j).pow 2)
    have hFP : Integrable (fun n => 2 * (∑ j : Axis, f r n j * P n j)) solid :=
      hInt (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ => (hAtR j).mul (hP j)))
    have hDiff : Integrable (fun n => (∑ j : Axis, (f r n j)^2) -
        2 * (∑ j : Axis, f r n j * P n j)) solid :=
      hFF.sub hFP
    have hNonneg : 0 ≤ ∫ n : Angle, ∑ j : Axis, (f r n j - P n j)^2 ∂solid :=
      integral_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg (f r n j - P n j)
    rw [integral_congr_ae (.of_forall hSquare), integral_add hDiff hPP, integral_sub hFF hFP,
      integral_const_mul, hProjection, hNorm] at hNonneg
    have hBessel : (∑ m ∈ S, angular m * (a m)^2) ≤ ∫ n : Angle, ∑ j : Axis, (f r n j)^2 ∂solid := by
      linarith only [hNonneg]
    refine hBessel.trans (integral_mono hFF ?_ ?_)
    · have hEntry (i j : Axis) : Continuous (fun n : Angle => h (r • n.val) i j) :=
        (hc i j).comp ((continuous_const : Continuous (fun _ : Angle => r)).smul continuous_subtype_val)
      exact hInt (continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => (hEntry i j).mul (hEntry i j))
    · intro n
      have hUnit : (∑ i : Axis, (n.val i)^2) = 1 := by
        have hSq : ‖n.val‖^2 = (1:ℝ)^2 :=
          congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp n.property)
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hSq
        simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hSq
      calc
        _ ≤ ∑ j : Axis, ∑ i : Axis, (h (r • n.val) i j)^2 :=
          Finset.sum_le_sum fun j _ => by
            simpa only [f, hUnit, mul_one] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => h (r • n.val) i j) (fun i => n.val i)
        _ = _ := by rw [Finset.sum_comm]; simp only [dot3, pow_two]

end QG.Scalar.Measurements.Stations

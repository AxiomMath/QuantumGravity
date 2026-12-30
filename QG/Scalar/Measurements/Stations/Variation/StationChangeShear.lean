import QG.Scalar.Measurements.Stations.Variation.StationChangeTensor

/-! The odd shear read and its finite Bessel bound. -/

noncomputable section

open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private integrable_solid_continuous from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
open private projection_tensor_den_pos
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjectionShear
open private dot3_finsetSum_right from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private oddEnergy_tensorWeight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

private theorem stationChangeShear_dot_continuous {α : Type*} [TopologicalSpace α]
    {f g : α → Mat3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => dot3 (f x) (g x) := by
  unfold dot3
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hg))

def stationChangeShear (H : Harmonics) (m : ModeIndex) (h : Metric3) (r : ℝ) : ℝ :=
  (∫ n : Angle, dot3 (h (r • n.val)) (oddHarmonic (H.atMode m) n.val) ∂solid) /
    (2 * angular m * (angular m - 2))

/-- The odd shear coefficients are continuous in the radius. The squared
norm of their finite reconstruction is bounded by the tensor's squared norm. -/
theorem stationChange_shear (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (h : Metric3)
    (hc : ∀ i j, Continuous (fun x => h x i j)) :
    (∀ m ∈ S, Continuous (stationChangeShear H m h)) ∧
    ∀ r : ℝ, (∑ m ∈ S, 2 * angular m * (angular m - 2) * (stationChangeShear H m h r)^2) ≤
      ∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid := by
  let Z (m : ModeIndex) (n : Angle) := oddHarmonic (H.atMode m) n.val
  have hZ (m : ModeIndex) : Continuous (Z m) :=
    continuous_pi fun i => continuous_pi fun j => continuous_iff_continuousAt.mpr fun n =>
      (oddEnergy_tensorWeight_smooth H m n i j).continuousAt.comp continuous_subtype_val.continuousAt
  have hh : Continuous h := continuous_pi fun i => continuous_pi fun j => hc i j
  constructor
  · intro m _
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hSite : Continuous (fun q : ℝ × Angle => q.1 • q.2.val) :=
      continuous_fst.smul continuous_snd.subtype_val
    have hInt := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun (r : ℝ) (n : Angle) => dot3 (h (r • n.val)) (Z m n))
      (stationChangeShear_dot_continuous (hh.comp hSite) ((hZ m).comp continuous_snd)) isCompact_univ
    change Continuous (fun r : ℝ =>
      (∫ n : Angle, dot3 (h (r • n.val)) (Z m n) ∂solid) / (2 * angular m * (angular m - 2)))
    simpa only [setIntegral_univ] using
      hInt.div_const (2 * angular m * (angular m - 2))
  · intro r
    let f (n : Angle) := h (r • n.val)
    let a (m : ModeIndex) := stationChangeShear H m h r
    let weight (m : ModeIndex) := 2 * angular m * (angular m - 2)
    let P (n : Angle) := ∑ m ∈ S, a m • Z m n
    have hSphere : Continuous (fun n : Angle => r • n.val) :=
      (continuous_const : Continuous (fun _ : Angle => r)).smul continuous_subtype_val
    have hf : Continuous f := hh.comp hSphere
    have hP : Continuous P :=
      continuous_finsetSum S fun m _ =>
        (continuous_const : Continuous (fun _ : Angle => a m)).smul (hZ m)
    have hRead (m : ModeIndex) (hm : m ∈ S) :
        (∫ n : Angle, dot3 (f n) (Z m n) ∂solid) = a m * weight m := by
      have hDen : weight m ≠ 0 := by
        dsimp [weight]
        rw [mul_assoc]
        exact mul_ne_zero (by norm_num) (projection_tensor_den_pos (m.high (by simp [hS m hm]))).ne'
      exact (div_mul_cancel₀ _ hDen).symm
    have hProjection :
        (∫ n : Angle, dot3 (f n) (P n) ∂solid) = ∑ m ∈ S, weight m * (a m)^2 := by
      have hScale (n : Angle) (m : ModeIndex) :
          dot3 (f n) (a m • Z m n) = a m * dot3 (f n) (Z m n) := by
        simpa only [one_smul, one_mul] using
          QG.Scalar.Barriers.dot3_scale 1 (a m) (f n) (Z m n)
      have hInt (m : ModeIndex) : Integrable (fun n => a m * dot3 (f n) (Z m n)) solid :=
        integrable_solid_continuous
          (continuous_const.mul (stationChangeShear_dot_continuous hf (hZ m)))
      simp_rw [P, dot3_finsetSum_right, hScale]
      rw [integral_finsetSum S (fun m _ => hInt m)]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [integral_const_mul, hRead m hm]
      ring
    have hNorm :
        (∫ n : Angle, dot3 (P n) (P n) ∂solid) = ∑ m ∈ S, weight m * (a m)^2 := by
      simpa only [P, Z, weight, dot3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pow_two] using
        stationChange_tensor H S hS a
    have hNonneg : 0 ≤ ∫ n : Angle, dot3 (f n - P n) (f n - P n) ∂solid :=
      integral_nonneg fun n => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg ((f n - P n) i j)
    have hSquare (n : Angle) : dot3 (f n - P n) (f n - P n) =
        dot3 (f n) (f n) - 2 * dot3 (f n) (P n) + dot3 (P n) (P n) := by
      rw [QG.Geometry.dot3_sub_left, QG.Geometry.dot3_comm (f n) (f n - P n),
        QG.Geometry.dot3_comm (P n) (f n - P n), QG.Geometry.dot3_sub_left,
        QG.Geometry.dot3_sub_left, QG.Geometry.dot3_comm (P n) (f n)]
      ring
    have hFF := integrable_solid_continuous (stationChangeShear_dot_continuous hf hf)
    have hFP := integrable_solid_continuous (stationChangeShear_dot_continuous hf hP)
    have hPP := integrable_solid_continuous (stationChangeShear_dot_continuous hP hP)
    have hTwice : Integrable (fun n => 2 * dot3 (f n) (P n)) solid := hFP.const_mul 2
    have hDiff : Integrable (fun n => dot3 (f n) (f n) - 2 * dot3 (f n) (P n)) solid :=
      hFF.sub hTwice
    rw [integral_congr_ae (.of_forall hSquare), integral_add hDiff hPP,
      integral_sub hFF hTwice, integral_const_mul, hProjection, hNorm] at hNonneg
    change (∑ m ∈ S, weight m * (a m)^2) ≤ ∫ n : Angle, dot3 (f n) (f n) ∂solid
    linarith only [hNonneg]

end QG.Scalar.Measurements.Stations

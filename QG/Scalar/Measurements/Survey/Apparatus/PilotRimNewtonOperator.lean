import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSecondNewton
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! The literal Newton shell operator on the compact radial source
interval. Its sup norm bound remains valid at the central observation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

/-- This expression extends continuously to the coincident central shell.
For nonnegative radii it is the source radius times the Newton shell weight. -/
def rimShellKernel (r s : ℝ) : ℝ := s ^ 2 / max |r| |s|

theorem rimShellKernel_nonneg_le (r s : ℝ) :
    0 ≤ rimShellKernel r s ∧ rimShellKernel r s ≤ |s| := by
  have hmax : 0 ≤ max |r| |s| := (abs_nonneg s).trans (le_max_right _ _)
  refine ⟨div_nonneg (sq_nonneg _) hmax, ?_⟩
  rcases hmax.eq_or_lt with h | h
  · simp [rimShellKernel, ← h]
  · rw [rimShellKernel, div_le_iff₀ h, ← sq_abs s, pow_two]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

theorem rimShellKernel_continuous : Continuous (Function.uncurry rimShellKernel) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : ContinuousAt (fun q : ℝ × ℝ => max |q.1| |q.2|) p := by fun_prop
  by_cases hp : max |p.1| |p.2| = 0
  · have hs : p.2 = 0 :=
      abs_eq_zero.mp (le_antisymm (hp ▸ le_max_right |p.1| |p.2|) (abs_nonneg _))
    change Tendsto (Function.uncurry rimShellKernel) (𝓝 p) (𝓝 (rimShellKernel p.1 p.2))
    rw [rimShellKernel, hp, div_zero]
    refine squeeze_zero_norm (a := fun q : ℝ × ℝ => |q.2|) (fun q => ?_) ?_
    · change ‖rimShellKernel q.1 q.2‖ ≤ |q.2|
      rw [Real.norm_of_nonneg (rimShellKernel_nonneg_le _ _).1]
      exact (rimShellKernel_nonneg_le _ _).2
    · simpa only [hs, abs_zero] using
        (continuous_snd.abs.continuousAt : ContinuousAt (fun q : ℝ × ℝ => |q.2|) p).tendsto
  · exact (continuous_snd.pow 2).continuousAt.div h hp

theorem rimShellKernel_zero (s : ℝ) (hs : 0 ≤ s) :
    rimShellKernel 0 s = s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h, rimShellKernel]
  · simp [rimShellKernel, abs_of_pos h, h.le, pow_two, h.ne']

theorem rimShellKernel_eq {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    rimShellKernel r s = min 1 (s/r) * s := by
  rw [rimShellKernel, abs_of_pos hr, abs_of_nonneg hs]
  rcases le_total s r with h | h
  · rw [max_eq_left h, min_eq_right (by rwa [div_le_one hr])]
    ring
  · rw [max_eq_right h, min_eq_left (by rwa [one_le_div hr]), one_mul]
    exact (div_eq_iff (hr.trans_le h).ne').mpr (sq s)

/-- The Newton shell transform of a continuous radial density on its
compact support ball, with the original Lebesgue shell measure. -/
def rimNewtonOperator {R : ℝ} (hR : 0 ≤ R) :
    C(Icc (0 : ℝ) R, ℝ) →L[ℝ] C(Icc (0 : ℝ) R, ℝ) := by
  let P := projIcc (0 : ℝ) R hR
  let f (u : C(Icc (0 : ℝ) R, ℝ)) (r : ℝ) :=
    ∫ s in Icc (0 : ℝ) R, rimShellKernel r s * u (P s)
  have hInt (u : C(Icc (0 : ℝ) R, ℝ)) (r : ℝ) :
      IntegrableOn (fun s => rimShellKernel r s * u (P s)) (Icc (0 : ℝ) R) := by
    apply Continuous.integrableOn_Icc
    exact ((rimShellKernel_continuous.comp (continuous_const.prodMk continuous_id))).mul
      (u.continuous.comp continuous_projIcc)
  have hf (u : C(Icc (0 : ℝ) R, ℝ)) : Continuous (f u) := by
    refine continuous_parametric_integral_of_continuous (μ := volume) ?_ isCompact_Icc
    exact rimShellKernel_continuous.mul (u.continuous.comp (continuous_projIcc.comp continuous_snd))
  let T : C(Icc (0 : ℝ) R, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) R, ℝ) :=
    { toFun := fun u => ⟨f u ∘ Subtype.val, (hf u).comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext r
        change f (u+v) r = f u r + f v r
        simp only [f, ContinuousMap.add_apply, mul_add]
        exact integral_add (hInt u r) (hInt v r)
      map_smul' := by
        intro a u
        ext r
        change f (a • u) r = a * f u r
        simp only [f, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ a]
        exact integral_const_mul _ _ }
  refine T.mkContinuous (R ^ 2) fun u => (ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_
  have h : ‖f u r‖ ≤ R * ‖u‖ * volume.real (Icc (0 : ℝ) R) := by
    apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    intro s hs
    rw [norm_mul, Real.norm_of_nonneg (rimShellKernel_nonneg_le _ _).1]
    exact mul_le_mul ((rimShellKernel_nonneg_le _ _).2.trans
      (by rw [abs_of_nonneg hs.1]; exact hs.2)) (u.norm_coe_le_norm _) (norm_nonneg _) hR
  rw [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hR] at h
  exact h.trans_eq (by ring)

theorem rimNewtonOperator_apply {R : ℝ} (hR : 0 ≤ R) (f : C(Icc (0 : ℝ) R, ℝ))
    (r : Icc (0 : ℝ) R) :
    rimNewtonOperator hR f r = ∫ s in Icc (0 : ℝ) R, rimShellKernel r s * f (projIcc 0 R hR s) :=
  rfl


open QG.ScalarModel QG.ScalarModel.Null QG.Canonical

open private completionProfile_continuous completionProfile_compact from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

/-- The literal compact radial source of the prescribed completion in the
sup-norm chart. The map varies smoothly in shape on the full real line. -/
def rimNewtonSource (χ : Test) (R c : ℝ) : C(Icc (0 : ℝ) R, ℝ) :=
  let r : C(Icc (0 : ℝ) R, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  let f : C(Icc (0 : ℝ) R, ℝ) :=
    ⟨completionProfile χ ∘ Subtype.val,(completionProfile_continuous χ).comp continuous_subtype_val⟩
  (1 - c • r^2)^2 * f^2

theorem rimNewtonSource_apply (χ : Test) (R c : ℝ) (s : Icc (0 : ℝ) R) :
    rimNewtonSource χ R c s = radialSource χ c s := rfl

theorem rimNewtonSource_contDiff (χ : Test) (R : ℝ) :
    ContDiff ℝ ∞ (rimNewtonSource χ R) := by unfold rimNewtonSource; fun_prop

private theorem rimNewtonIntegral_support {R : ℝ} (f : ℝ → ℝ)
    (hf : ∀ s > R, f s = 0) (r : ℝ) :
    (∫ s in Icc (0 : ℝ) R, rimShellKernel r s * f s) =
      ∫ s in Ioi (0 : ℝ), rimShellKernel r s * f s := by
  rw [integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hs => hs.1)
  intro s hs
  rw [hf s (lt_of_not_ge (fun h => hs.2 ⟨hs.1,h⟩)), mul_zero]

private theorem rimNewtonIntegral_at_zero (f : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), rimShellKernel 0 s * f s) =
      ∫ s in Ioi (0 : ℝ), s * f s := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [rimShellKernel_zero s (le_of_lt hs)]

private theorem rimNewtonIntegral_at_pos {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), rimShellKernel r s * f s) =
      ∫ s in Ioi (0 : ℝ), min 1 (s/r) * (s * f s) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [rimShellKernel_eq hr (le_of_lt hs), mul_assoc]

/-- The first potential of the fixed completion is the literal
Newton integral on the whole support radius, including the centre. -/
theorem rimNewtonOperator_first {χ : Test} {R : ℝ} (hR : 0 ≤ R)
    (hSupp : ∀ s > R, completionProfile χ s = 0)
    (c : ℝ) (r : Icc (0 : ℝ) R) :
    rimNewtonOperator hR (rimNewtonSource χ R c) r = radialNewton χ c r := by
  rw [rimNewtonOperator_apply]
  calc
    _ = ∫ s in Icc (0 : ℝ) R, rimShellKernel (r : ℝ) s * radialSource χ c s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      dsimp only
      rw [projIcc_of_mem hR hs, rimNewtonSource_apply]
    _ = ∫ s in Ioi (0 : ℝ), rimShellKernel (r : ℝ) s * radialSource χ c s :=
      rimNewtonIntegral_support _ (fun s hs => by simp [radialSource, hSupp s hs]) _
    _ = radialNewton χ c r := by
      rcases r.2.1.eq_or_lt with h | h
      · rw [← h, radialNewton, ite_eq_left rfl, newtonCentre, rimNewtonIntegral_at_zero]
      · rw [radialNewton, ite_eq_right h.ne', rimNewtonIntegral_at_pos h]

/-- The second potential uses the product of the source and the first
reading on that same compact support. -/
theorem rimNewtonOperator_second {χ : Test} {R : ℝ} (hR : 0 ≤ R)
    (hSupp : ∀ s > R, completionProfile χ s = 0)
    (c : ℝ) (r : Icc (0 : ℝ) R) :
    let F := rimNewtonSource χ R c
    rimNewtonOperator hR (F * rimNewtonOperator hR F) r = secondRadialNewton χ c r := by
  intro F
  rw [rimNewtonOperator_apply]
  calc
    _ = ∫ s in Icc (0 : ℝ) R,
        rimShellKernel (r : ℝ) s * (radialSource χ c s * radialNewton χ c s) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      dsimp only
      rw [projIcc_of_mem hR hs, ContinuousMap.mul_apply]
      change _ * (rimNewtonSource χ R c ⟨s,hs⟩ *
        rimNewtonOperator hR (rimNewtonSource χ R c) ⟨s,hs⟩) = _
      rw [rimNewtonSource_apply, rimNewtonOperator_first hR hSupp]
    _ = ∫ s in Ioi (0 : ℝ),
        rimShellKernel (r : ℝ) s * (radialSource χ c s * radialNewton χ c s) :=
      rimNewtonIntegral_support _ (fun s hs => by simp [radialSource, hSupp s hs]) _
    _ = secondRadialNewton χ c r := by
      rcases r.2.1.eq_or_lt with h | h
      · rw [← h, secondRadialNewton, ite_eq_left rfl, secondNewtonCentre, rimNewtonIntegral_at_zero]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s _
        ring
      · rw [secondRadialNewton, ite_eq_right h.ne', rimNewtonIntegral_at_pos h]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s _
        ring

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin

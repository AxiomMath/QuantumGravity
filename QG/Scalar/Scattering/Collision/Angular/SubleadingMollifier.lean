import QG.Scalar.Scattering.Collision.Angular.SubleadingMollifierCap
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornTransport

/-! Bounded radial kernels from a rotation-invariant form on even angular tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding SubleadingMollifier

open private planeCosine planeDirection outgoingOrthonormal axis_inner born_axis_norm
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornTransport

private local instance : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

local notation "Test" => C(Angle, ℂ)
local notation "Form" => Test →L⋆[ℂ] Test →L[ℂ] ℂ

/-- The action on directions of a proper spatial rotation. -/
def subleadingAngleRotation (R : VacancyRotation) : C(Angle, Angle) :=
  ⟨angleIsometry R.val, (R.val.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem cap_rotation (n : ℕ) (R : VacancyRotation) (a : Angle) :
    (cap n (angleIsometry R.val a)).comp (subleadingAngleRotation R) = cap n a := by
  ext b
  change (capWeight n (subleadingAngle (angleIsometry R.val a) (angleIsometry R.val b)) : ℂ) =
    (capWeight n (subleadingAngle a b) : ℂ)
  unfold subleadingAngle
  rw [show (angleIsometry R.val a).val = R.val a.val from rfl,
    show (angleIsometry R.val b).val = R.val b.val from rfl, R.val.inner_map_map]

private def pole : Angle := ⟨axis 2, by simp [axis]⟩

private def planeAngle (r : ℝ) : Angle :=
  ⟨planeDirection r, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (outgoingOrthonormal r).norm_eq_one 2⟩

private theorem continuous_planeAngle : Continuous planeAngle := by
  unfold planeAngle
  apply Continuous.subtype_mk
  unfold planeDirection
  have hc : Continuous planeCosine := by
    unfold planeCosine MixedRestBornJet.diameter
    exact (by fun_prop : Continuous (fun r : ℝ => 1-r^2)).div (by fun_prop)
      (fun r => by positivity)
  have hs : Continuous (fun r : ℝ => 2*r/MixedRestBornJet.diameter r) := by
    unfold MixedRestBornJet.diameter
    exact (by fun_prop : Continuous (fun r : ℝ => 2*r)).div (by fun_prop)
      (fun r => by positivity)
  exact (hs.smul continuous_const).add (hc.smul continuous_const)

private def parameter (r : ℝ) : ℝ := Real.sqrt (r / (1-r))

private def radialKernel (B : Form) (n : ℕ) (r : ℝ) : ℂ :=
  B (cap n pole) (cap n (planeAngle (parameter r)))

private theorem measurable_radialKernel (B : Form) (n : ℕ) :
    Measurable (radialKernel B n) := by
  have hp : Measurable parameter := by unfold parameter; fun_prop
  exact (B (cap n pole)).continuous.measurable.comp
    ((continuous_cap n).measurable.comp (continuous_planeAngle.measurable.comp hp))

private theorem planeParameter_eq {a b : Angle} {t : ℝ} (ht : 0 < t) (R : VacancyRotation)
    (ha : R.val (axis 2) = b.val) (hb : R.val (planeDirection t) = a.val)
    (hr : subleadingAngle b a ∈ Ioo (0 : ℝ) 1) :
    t = parameter (subleadingAngle b a) := by
  let r := subleadingAngle b a
  have hcos : planeCosine t = 1 - 2*r := by
    have hInner : ⟪b.val, a.val⟫_ℝ = planeCosine t := by
      rw [← ha, ← hb, R.val.inner_map_map]
      unfold planeDirection
      simp [inner_add_right, real_inner_smul_right, axis_inner, born_axis_norm]
    unfold r subleadingAngle
    rw [hInner]
    ring
  have hrat : t^2 = r / (1-r) := by
    have hr' : 0 < 1-r := sub_pos.mpr hr.2
    have hd : 0 < MixedRestBornJet.diameter t := by
      unfold MixedRestBornJet.diameter
      positivity
    have hprod := (div_eq_iff hd.ne').mp hcos
    unfold MixedRestBornJet.diameter at hprod
    apply (eq_div_iff hr'.ne').mpr
    nlinarith only [hprod]
  rw [show parameter (subleadingAngle b a) = Real.sqrt (r/(1-r)) from rfl,
    ← hrat, Real.sqrt_sq ht.le]

private theorem radialKernel_eq (B : Form)
    (hrot : ∀ (R : VacancyRotation) (u v : Test), symmetricAngle u → symmetricAngle v →
      B (v.comp (subleadingAngleRotation R)) (u.comp (subleadingAngleRotation R)) = B v u)
    (n : ℕ) (b a : Angle) (hr : subleadingAngle b a ∈ Ioo (0 : ℝ) 1) :
    radialKernel B n (subleadingAngle b a) = B (cap n b) (cap n a) := by
  have hlo' := hr.1
  have hhi' := hr.2
  unfold subleadingAngle at hlo' hhi'
  have hlo : -1 < ⟪b.val, a.val⟫_ℝ := by linarith
  have hhi : ⟪b.val, a.val⟫_ℝ < 1 := by linarith
  obtain ⟨t, F, ht, hB, hA⟩ := mixedRestBorn_exists_common_plane b a hlo hhi
  have ht' := planeParameter_eq ht F.rotation hB hA hr
  have hb : angleIsometry F.rotation.val pole = b := Subtype.ext hB
  have ha : angleIsometry F.rotation.val (planeAngle t) = a := Subtype.ext hA
  rw [radialKernel, ← ht']
  calc
    _ = B ((cap n b).comp (subleadingAngleRotation F.rotation))
        ((cap n a).comp (subleadingAngleRotation F.rotation)) := by
          rw [← hb, ← ha, cap_rotation, cap_rotation]
    _ = _ := hrot F.rotation _ _ (symmetric_cap n _) (symmetric_cap n _)

private theorem ae_regular_transfer (b : Angle) :
    ∀ᵐ a ∂phaseTwo, subleadingAngle b a ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable (subleadingAngle b) := by unfold subleadingAngle; fun_prop
  apply (ae_map_iff hm.aemeasurable measurableSet_Ioo).mp
  rw [subleadingAngle_map]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

private theorem smoothed_form_integral (B : Form) (n : ℕ) (u v : Test) :
    B (smooth n v) (smooth n u) =
      ∫ b, ∫ a, conj (v b) * B (cap n b) (cap n a) * u a ∂phaseTwo ∂phaseTwo := by
  let L := (ContinuousLinearMap.apply ℂ ℂ (smooth n u)).comp B
  have hL := L.integral_comp_commSL (by intro r z; simp [Algebra.smul_def]) (integrable_smooth_column n v)
  change (∫ b, B (v b • cap n b) (smooth n u) ∂phaseTwo) = B (smooth n v) (smooth n u) at hL
  rw [← hL]
  apply integral_congr_ae
  filter_upwards with b
  rw [map_smulₛₗ, smul_apply, smul_eq_mul,
    show starRingEnd ℂ (v b) = conj (v b) from rfl]
  rw [show B (cap n b) (smooth n u) = ∫ a, B (cap n b) (u a • cap n a) ∂phaseTwo from
    ((B (cap n b)).integral_comp_comm (integrable_smooth_column n u)).symm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [map_smul, smul_eq_mul]
  ring

/-- The even angular form is the limit of bounded measurable radial kernels,
with the same product of angular (L^1) norms as in the original bound. -/
theorem exists_subleadingMollifier (B : Form) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ u v : Test, symmetricAngle u → symmetricAngle v →
      ‖B v u‖ ≤ C * (∫ b, ‖v b‖ ∂phaseTwo) * (∫ a, ‖u a‖ ∂phaseTwo))
    (hrot : ∀ (R : VacancyRotation) (u v : Test), symmetricAngle u → symmetricAngle v →
      B (v.comp (subleadingAngleRotation R)) (u.comp (subleadingAngleRotation R)) = B v u) :
    ∃ f : ℕ → ℝ → ℂ, (∀ n, Measurable (f n)) ∧ (∀ n r, ‖f n r‖ ≤ C) ∧
      ∀ u v : Test, symmetricAngle u → symmetricAngle v →
        Tendsto (fun n => ∫ b, ∫ a, conj (v b) * f n (subleadingAngle b a) * u a
          ∂phaseTwo ∂phaseTwo) atTop (𝓝 (B v u)) := by
  refine ⟨radialKernel B, measurable_radialKernel B, ?_, ?_⟩
  · intro n r
    simpa only [radialKernel, norm_cap_integral, mul_one] using
      hbound (cap n (planeAngle (parameter r))) (cap n pole) (symmetric_cap n _) (symmetric_cap n _)
  · intro u v hu hv
    have hApp : Continuous (fun q : Test × Test => B q.1 q.2) :=
      (B.continuous.comp continuous_fst).clm_apply continuous_snd
    have h := (hApp.tendsto (v,u)).comp ((tendsto_smooth v hv).prodMk_nhds (tendsto_smooth u hu))
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change B (smooth n v) (smooth n u) = _
    rw [smoothed_form_integral]
    apply integral_congr_ae
    filter_upwards with b
    apply integral_congr_ae
    filter_upwards [ae_regular_transfer b] with a ha
    rw [radialKernel_eq B hrot n b a ha]

end QG.Scalar.Scattering

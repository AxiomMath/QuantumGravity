import QG.Scalar.Scattering.Shifts.HardShiftEnergyDensity
import QG.Scalar.Scattering.Shifts.HardShiftAngular
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Two directional bounds for the energy and angular sampling density.
The reverse estimate integrates the normalized cap at a fixed outgoing
energy, so the width remains fixed during each angular integral. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftSchurPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem hardShift_angular_continuous (τ : ℝ) (u : Angle) :
    Continuous (angular τ u.val) := by
  unfold angular
  apply Continuous.div_const
  apply (expNegInvGlue.contDiff (n := 0)).continuous.comp
  change Continuous fun v : Angle => 1 - (1 - ⟪u.val,v.val⟫_ℝ) / τ^2
  fun_prop

theorem hardShift_angular_lintegral (τ : ℝ) (u : Angle) :
    ∫⁻ v, ENNReal.ofReal (angular τ u.val v) ∂phaseTwo = 1 := by
  have hcont := hardShift_angular_continuous τ u
  have hint := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseTwo)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hardShift_angular_nonneg τ u.val)),
    angular_normalized τ u.val (mem_sphere_zero_iff_norm.mp u.property), ENNReal.ofReal_one]

theorem hardShift_angular_reverse_lintegral (τ : ℝ) (u : Angle) :
    ∫⁻ v : Angle, ENNReal.ofReal (angular τ v.val u) ∂phaseTwo = 1 := by
  simp_rw [fun v : Angle => hardShift_angular_symm τ v u]
  exact hardShift_angular_lintegral τ u

theorem hardShiftEnergyDensity_lintegral (base : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ e : ℝ, hardShiftEnergyDensity base s e = 1 := by
  have hj : Integrable jitter := by
    have hc : Continuous jitterBump :=
      (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)
    have hsup : HasCompactSupport jitter := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (-1/2 : ℝ)) (b := 1/2))
      intro x hx
      apply hardShift_jitter_eq_zero
      by_contra! h
      exact hx ⟨by linarith only [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
    exact (hc.div_const _).integrable_of_hasCompactSupport hsup
  have h := hardShiftEnergyDensity_pushforward base hs (F := fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [← h, ← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hardShift_jitter_nonneg),
    jitter_normalized, ENNReal.ofReal_one]

/-- The reverse energy–angle integral on a slab. Here `e` is the
outgoing active energy and `t` the sampled incoming energy. `L` bounds
the logarithmic jitter divisor on the slab. -/
theorem hardShift_sampling_column_bound {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (s : Set ℝ) (hs : MeasurableSet s) (ℓ : ℝ → ℝ) (β : ℝ → Angle → ℝ)
    (hℓ : ∀ e ∈ s, 1 ≤ ℓ e ∧ ℓ e ≤ L)
    (hβ : ∀ e ∈ s, ∀ u, |β e u - e| ≤ 2 * r) (t : ℝ) (v : Angle) :
    ∫⁻ e in s, ∫⁻ u : Angle,
        hardShiftEnergyDensity (β e u) (r / ℓ e) t *
          ENNReal.ofReal (angular (r/e) u.val v) ∂phaseTwo ≤
      ENNReal.ofReal (hardShiftJitterBound * L * 6) := by
  let D := hardShiftJitterBound * L / r
  let I := Icc (t - 3*r) (t + 3*r)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hardShiftJitterBound_nonneg hL.le) hr.le
  have hinner (e : ℝ) (he : e ∈ s) :
      (∫⁻ u : Angle, hardShiftEnergyDensity (β e u) (r / ℓ e) t *
        ENNReal.ofReal (angular (r/e) u.val v) ∂phaseTwo) ≤
        I.indicator (fun _ => ENNReal.ofReal D) e := by
    obtain ⟨hl₁, hlL⟩ := hℓ e he
    have hl : 0 < ℓ e := zero_lt_one.trans_le hl₁
    have hp : 0 < r / ℓ e := div_pos hr hl
    by_cases hI : e ∈ I
    · rw [indicator_of_mem hI]
      have hbnd (u : Angle) : hardShiftEnergyDensity (β e u) (r / ℓ e) t ≤ ENNReal.ofReal D := by
        refine (hardShiftEnergyDensity_le hp).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hr.le
        exact mul_le_mul_of_nonneg_left hlL hardShiftJitterBound_nonneg
      calc
        _ ≤ ∫⁻ u : Angle, ENNReal.ofReal D * ENNReal.ofReal (angular (r/e) u.val v) ∂phaseTwo :=
          lintegral_mono fun u => mul_le_mul_left (hbnd u) _
        _ = _ := by
          simp_rw [fun u : Angle => hardShift_angular_symm (r/e) u v]
          have hmeas : Measurable (fun u : Angle => ENNReal.ofReal (angular (r/e) v.val u)) :=
            ENNReal.measurable_ofReal.comp (hardShift_angular_continuous (r/e) v).measurable
          rw [lintegral_const_mul _ hmeas, hardShift_angular_lintegral, mul_one]
    · rw [indicator_of_notMem hI]
      have hdist : 3*r < |t-e| := by
        apply lt_of_not_ge
        intro hah
        obtain ⟨hl', hu'⟩ := abs_le.mp hah
        exact hI ⟨by linarith only [hu'], by linarith only [hl']⟩
      have hzero (u : Angle) : hardShiftEnergyDensity (β e u) (r / ℓ e) t = 0 := by
        apply hardShiftEnergyDensity_eq_zero hp
        have htri := abs_sub_le t (β e u) e
        have hnear := hβ e he u
        have hslope : r / ℓ e ≤ r := (div_le_iff₀ hl).mpr (by nlinarith only [hr, hl₁])
        linarith only [hdist, htri, hnear, hslope, hr]
      simp only [hzero, zero_mul, lintegral_zero, le_refl]
  calc
    _ ≤ ∫⁻ e in s, I.indicator (fun _ => ENNReal.ofReal D) e :=
      lintegral_mono_ae ((ae_restrict_iff' hs).mpr (ae_of_all _ hinner))
    _ ≤ ∫⁻ e : ℝ, I.indicator (fun _ => ENNReal.ofReal D) e := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, ← ENNReal.ofReal_mul hD]
      congr 1
      dsimp only [D, I]
      field_simp
      ring

end QG.Scalar.Scattering

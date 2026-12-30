import QG.Scalar.Scattering.Shifts.HardShiftSpectatorRepresentative
import QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound
import QG.Scalar.Scattering.Shifts.HardShiftCartesianBound

/-! The marked section satisfies the same uniform Cartesian price on
the full active/spectator product. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator
open private fullSectorLIntegral_le from QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound

variable {c : Constants} {x : Realized c}

private theorem measurable_cartesian_joint {X : Type*} [MeasurableSpace X] {r : ℕ}
    {U : X → Sector r} (i : Spins r) (hU : Measurable (fun z : X × Shell r => U z.1 z.2 i)) :
    Measurable (fun z : X × Shell r => cartesian c (U z.1) z.2 i) := by
  have hm : Measurable (fun z : X × Shell r => (z.1,c.hbar • z.2)) := by
    fun_prop
  have hj : Measurable (fun z : X × Shell r => (jac c (c.hbar • z.2) : ℂ)) := by
    unfold jac
    fun_prop
  exact (hU.comp hm).div hj

theorem hardShiftFreeMarked_spectator_sq_le {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass)
    (n : ℕ) (u : x.H.E) (a : Spins n)
    (U : Shell n → Sector 2)
    (hU : ∀ i, Measurable (fun z : Shell n × Shell 2 => U z.1 z.2 i))
    (hS : ∀ k p, SpinScreened p (U k p))
    (hE : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k a =ᵐ[volume] U k)
    (i : Spins 3) (t : ℝ) :
    let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
    let f : Shell n × Shell 3 → ℂ := fun z =>
      cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i
    MemLp f 2 μ ∧ (∫ z, ‖f z‖^2 ∂μ) ≤ (hardShiftSectionPrice c D).toReal * ‖u‖^2 := by
  intro μ f
  have hm : Measurable f :=
    measurable_cartesian_joint (c := c) (U := fun k => hardShiftFreeMarked c B D t (U k)) i
      (measurable_hardShiftFreeMarked_joint c B D t hU i)
  let P := hardShiftSectionPrice c D
  let F (k : Shell n) := ∫⁻ p, ∑ j : Spins 2, ENNReal.ofReal (‖cartesian c (U k) p j‖^2)
  have hFj (j : Spins 2) : Measurable (fun z : Shell n × Shell 2 =>
      ENNReal.ofReal (‖cartesian c (U z.1) z.2 j‖^2)) :=
    ((measurable_cartesian_joint (c := c) (U := U) j (hU j)).norm.pow_const 2).ennreal_ofReal
  have hF : Measurable F := (Finset.measurable_sum _ fun j _ => hFj j).lintegral_prod_right'
  have hInput : (∫⁻ k, F k) ≤ ENNReal.ofReal (‖u‖^2) := by
    calc
      _ = ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
          ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x u k a) p j‖^2) := by
        apply lintegral_congr_ae
        filter_upwards [hE] with k hk
        apply lintegral_congr_ae
        filter_upwards [hardShift_cartesian_congr c hk] with p hp
        rw [hp, ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
      _ ≤ ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
          ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x u k b) p j‖^2) :=
        Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
          ENNReal.ofReal (∑ j : Spins 2, ‖cartesian c (spectator x u k b) p j‖^2))
          (fun _ _ => bot_le) (Finset.mem_univ a)
      _ = _ := lintegral_cartesian_spectator_norm 2 n u
      _ ≤ _ := fullSectorLIntegral_le (2+n) u
  have hbnd : (∫⁻ z, ENNReal.ofReal (‖f z‖^2) ∂μ) ≤ P * ENNReal.ofReal (‖u‖^2) := by
    rw [lintegral_prod _ (hm.norm.pow_const 2).ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ k, P * F k := lintegral_mono fun k =>
        hardShiftFreeMarked_cartesian_component_sq_le c hB hsmall hD hDc
          (fun j => (hU j).comp (measurable_const.prodMk measurable_id)) (hS k) i t
      _ = P * ∫⁻ k, F k := lintegral_const_mul P hF
      _ ≤ _ := mul_le_mul_right hInput P
  have hP := hardShiftSectionPrice_lt_top c D
  have hp : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using
      hbnd.trans_lt (ENNReal.mul_lt_top hP ENNReal.ofReal_lt_top)
  refine ⟨hp, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hp.integrable_norm_pow (by decide))
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hP.ne]
  exact hbnd

end QG.Scalar.Scattering

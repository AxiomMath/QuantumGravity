import QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm

/-! The forward free limit of the marked section in the full spectator
product measure. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator
open private fullSectorLIntegral_le from QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian

variable {c : Constants} {x : Realized c}

theorem hardShiftFreeMarked_spectator_sq_tendsto {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass/2) (hD : 0 < D) (hDc : D ≤ c.mass)
    (n : ℕ) (u : x.H.E) (a : Spins n)
    (U : Shell n → Sector 2)
    (hU : ∀ i, Measurable (fun z : Shell n × Shell 2 => U z.1 z.2 i))
    (hS : ∀ k p, SpinScreened p (U k p))
    (hE : ∀ᵐ k : Shell n ∂volume, spectator (r := 2) x u k a =ᵐ[volume] U k)
    (i : Spins 3) :
    let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
    Tendsto (fun t : ℝ => ∫ z, ‖cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i‖^2 ∂μ)
      (cocompact ℝ) (𝓝 0) := by
  intro μ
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
  let P := hardShiftSectionPrice c D
  let G (t : ℝ) (z : Shell n × Shell 3) :=
    ENNReal.ofReal (‖cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i‖^2)
  let H (t : ℝ) (k : Shell n) := ∫⁻ p : Shell 3, G t (k,p)
  have hG (t : ℝ) : Measurable (G t) :=
    ((measurable_cartesian_joint (c := c) (U := fun k => hardShiftFreeMarked c B D t (U k)) i
      (measurable_hardShiftFreeMarked_joint c B D t hU i)).norm.pow_const 2).ennreal_ofReal
  have hU' (k : Shell n) (j : Spins 2) : Measurable (fun p => U k p j) :=
    (hU j).comp (measurable_const.prodMk measurable_id)
  have hMajorant : (∫⁻ k, P * F k) < ⊤ := by
    rw [lintegral_const_mul P hF]
    exact ENNReal.mul_lt_top (hardShiftSectionPrice_lt_top c D) (hInput.trans_lt ENNReal.ofReal_lt_top)
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hlim := tendsto_lintegral_filter_of_dominated_convergence
    (l := cocompact ℝ) (f := fun _ : Shell n => 0) (P * F ·) (F := H)
    (Eventually.of_forall fun t => (hG t).lintegral_prod_right')
    (Eventually.of_forall fun t => ae_of_all _ fun k =>
      hardShiftFreeMarked_cartesian_component_sq_le c hB hsmall hD hDc (hU' k) (hS k) i t)
    hMajorant.ne
  have hf : ∀ᵐ k ∂(volume : Measure (Shell n)), F k < ⊤ :=
    ae_lt_top hF (hInput.trans_lt ENNReal.ofReal_lt_top).ne
  have h0 : Tendsto (fun t => ∫⁻ k, H t k) (cocompact ℝ) (𝓝 0) := by
    rw [lintegral_zero] at hlim
    apply hlim
    filter_upwards [hf] with k hk
    apply hardShiftFreeMarked_cartesian_sq_tendsto c hB hsmall hD hDc (hU' k) (hS k) _ i
    rw [lintegral_hardShiftCartesian_spinSq c (hU' k)]
    have hP : spectralNormalization < ⊤ := ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top hP hk
  have he (t : ℝ) : (∫ z, ‖cartesian c (hardShiftFreeMarked c B D t (U z.1)) z.2 i‖^2 ∂μ) =
      (∫⁻ k, H t k).toReal := by
    rw [← lintegral_prod _ (hG t).aemeasurable]
    let J := (hardShiftFreeMarked_spectator_sq_le hB hsmall hD hDc n u a U hU hS hE i t).1
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (J.aestronglyMeasurable.norm.pow 2)
  simp_rw [he]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0

end QG.Scalar.Scattering

import QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorLimit

/-! A dual bound that tends to zero for each fixed incoming spectator
column, uniformly over the outgoing tests. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private lowerClock_shiftPair_free forward_conj_neg forward_conj_mul from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem hardShift_forward_norm (t e : ℝ) : ‖forward c.hbar t e‖ = 1 := by
  unfold forward
  rw [neg_mul, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem hardShift_time_marked_memLp {n : ℕ} (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) (S : Shell n → Sector 2) (i : Spins 3)
    (hS : ∀ i, Measurable (fun z : Shell n × Shell 2 => S z.1 z.2 i))
    (hG : MemLp (fun z : Shell n × Shell 3 =>
      cartesian c (hardShiftFreeMarked c B c.mass t (S z.1)) z.2 i)
      2 ((volume : Measure (Shell n)).prod volume)) :
    ∀ᵐ k : Shell n ∂volume, MemLp
      (fun p => cartesian c (marked (hardShiftData c hB hsmall) (hardShiftFreeMultiply c t (S k))) p i)
      2 volume := by
  let G (z : Shell n × Shell 3) := cartesian c (hardShiftFreeMarked c B c.mass t (S z.1)) z.2 i
  let M (z : Shell n × Shell 3) :=
    cartesian c (marked (hardShiftData c hB hsmall) (hardShiftFreeMultiply c t (S z.1))) z.2 i
  let W (p : Shell 3) := forward c.hbar t (total (c.hbar • p)).1
  have he (z : Shell n × Shell 3) : M z = W z.2 * G z := by
    simp only [M,G,W,hardShiftFreeMarked_eq_conjugate c hB hsmall,cartesian,hardShiftFreeMultiply,mul_div_assoc]
    rw [← mul_assoc, ← forward_conj_neg]
    rw [mul_comm (forward c.hbar t _), forward_conj_mul, one_mul]
  have hW : Measurable W := by
    unfold W forward total nullVec
    fun_prop
  have hGM : Measurable G := measurable_cartesian_joint
    (U := fun k => hardShiftFreeMarked c B c.mass t (S k)) i
    (measurable_hardShiftFreeMarked_joint c B c.mass t hS i)
  have hM : Measurable M := by
    rw [show M = (fun z => W z.2 * G z) from funext he]
    exact (hW.comp measurable_snd).mul hGM
  have hML : MemLp M 2 ((volume : Measure (Shell n)).prod volume) :=
    hG.congr_norm hM.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [he, norm_mul, hardShift_forward_norm, one_mul])
  filter_upwards [(hML.integrable_norm_pow (by decide)).prod_right_ae] with k hk
  exact (memLp_two_iff_integrable_sq_norm
    ((hM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr hk

private theorem hardShift_shiftIntegral_timed_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u : x.H.E) (a : Spins n) :
    ∃ m : ℝ → ℝ, (∀ t, 0 ≤ m t) ∧ Tendsto m (cocompact ℝ) (𝓝 0) ∧
      ∀ t (v : x.H.E),
        ‖∫ k : Shell n, LowerClock.shiftPair (hardShiftData c hB hsmall)
          (spectator x (x.F.free t u) k a) (spectator x (x.F.free t v) k a)‖ ≤ m t * ‖v‖ := by
  obtain ⟨S,hS,hScreen,hE⟩ := exists_hardShiftSpectator_representative n u a
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  let G (t : ℝ) (i : Spins 3) (z : Shell n × Shell 3) :=
    cartesian c (hardShiftFreeMarked c B c.mass t (S z.1)) z.2 i
  let m (t : ℝ) := Real.sqrt 3 * ∑ i : Spins 3, Real.sqrt (∫ z, ‖G t i z‖^2 ∂μ)
  have hG (t : ℝ) (i : Spins 3) : MemLp (G t i) 2 μ :=
    (hardShiftFreeMarked_spectator_sq_le hB hsmall (planck_pos c) le_rfl n u a S hS hScreen hE i t).1
  refine ⟨m, fun t => by dsimp [m]; positivity, ?_, ?_⟩
  · have hlim (i : Spins 3) : Tendsto (fun t => Real.sqrt (∫ z, ‖G t i z‖^2 ∂μ))
        (cocompact ℝ) (𝓝 0) := by
      simpa only [Function.comp_def, G, μ, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
          (hardShiftFreeMarked_spectator_sq_tendsto hB hsmall
            (planck_pos c) le_rfl n u a S hS hScreen hE i)
    have h := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
    simpa only [Finset.sum_const_zero, Function.comp_apply, mul_zero] using tendsto_const_nhds.mul h
  intro t v
  let F (i : Spins 3) (z : Shell n × Shell 3) := cartesian c (spectator x v z.1 a) z.2 i
  let J (z : Shell n × Shell 3) := ∑ i : Spins 3, conj (F i z) * G t i z
  have hF (i : Spins 3) : MemLp (F i) 2 μ :=
    (wave_append_cartesian_memLp v (Fin.append i a)).ae_eq
      ((cartesian_spectator_eq v a).mono fun _ hz => (congrFun hz i).symm)
  have hJcomp (i : Spins 3) : Integrable (fun z => conj (F i z) * G t i z) μ :=
    (hF i).star.integrable_mul (hG t i)
  have hJnorm (i : Spins 3) : Integrable (fun z => ‖conj (F i z) * G t i z‖) μ := (hJcomp i).norm
  have hJ : Integrable J μ := integrable_finsetSum _ fun i _ => hJcomp i
  have hM := ae_all_iff.mpr (fun i : Spins 3 =>
    hardShift_time_marked_memLp hB hsmall t S i hS (hG t i))
  have hPair := lowerClock_shiftPair_free hB hsmall n u v a t S hE hM
  simp only [sectorInner] at hPair
  rw [integral_congr_ae hPair, integral_const_mul, ← integral_prod J hJ, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hbound (i : Spins 3) :
      (∫ z, ‖conj (F i z) * G t i z‖ ∂μ) ≤ Real.sqrt (∫ z, ‖G t i z‖^2 ∂μ) * ‖v‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    refine (integral_mul_le_sqrt_integral_sq_mul (hF i).norm (hG t i).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (lowerClock_rawSpectator_sqrtIntegral_le v a i) (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt 3 * ∫ z, ‖J z‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm J) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 3 * ∫ z, ∑ i : Spins 3, ‖conj (F i z) * G t i z‖ ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact integral_mono hJ.norm (integrable_finsetSum _ fun i _ => hJnorm i) (fun z => norm_sum_le _ _)
    _ ≤ Real.sqrt 3 * ∑ i : Spins 3, Real.sqrt (∫ z, ‖G t i z‖^2 ∂μ) * ‖v‖ := by
      rw [integral_finsetSum _ (fun i _ => hJnorm i)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbound i) (Real.sqrt_nonneg _)
    _ = _ := by simp only [m, Finset.sum_mul, mul_assoc]

end QG.Scalar.Scattering

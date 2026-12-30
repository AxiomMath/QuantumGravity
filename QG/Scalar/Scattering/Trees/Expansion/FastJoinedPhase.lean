import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.PhaseSpace.PairPhaseSpace
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

/-! Absolute continuity and oscillatory decay for the energy of a joined pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

private def joinedEnergy (P k : Space3) : ℝ := ‖k‖ + ‖P - k‖

private theorem measurable_joinedEnergy (P : Space3) : Measurable (joinedEnergy P) := by
  unfold joinedEnergy
  fun_prop

private theorem ae_joinedEnergy_gt (P : Space3) : ∀ᵐ k : Space3 ∂volume,
    ‖P‖ < joinedEnergy P k := by
  simpa only [pairTimelike, mem_ofPred_eq, total, Fin.sum_univ_two, delayCartesianPair,
    Matrix.cons_val_zero, Matrix.cons_val_one, nullVec, Prod.fst_add, Prod.snd_add,
    add_sub_cancel, joinedEnergy] using delayCartesianPair_ae_timelike_at P

private theorem joinedEnergy_polar_preimage_null (P : Space3) (n : Angle)
    {N : Set ℝ} (hN : MeasurableSet N) (hnull : volume N = 0) :
    volume {r : ℝ | 0 < r ∧ ‖P‖ < joinedEnergy P (r • n.val) ∧
      joinedEnergy P (r • n.val) ∈ N} = 0 := by
  let E (r : ℝ) := r + ‖P - r • n.val‖
  let T := Ioi (0 : ℝ) ∩ (E ⁻¹' Ioi ‖P‖ ∩ E ⁻¹' N)
  have hE : Measurable E := by unfold E; fun_prop
  have hT : MeasurableSet T :=
    measurableSet_Ioi.inter ((hE measurableSet_Ioi).inter (hE hN))
  have hnorm : ‖n.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  have hpolar {r : ℝ} (hr : 0 < r) : joinedEnergy P (r • n.val) = E r := by
    simp only [joinedEnergy, E, norm_smul, hnorm, mul_one, Real.norm_of_nonneg hr.le]
  have hset : {r : ℝ | 0 < r ∧ ‖P‖ < joinedEnergy P (r • n.val) ∧
      joinedEnergy P (r • n.val) ∈ N} = T := by
    ext r
    change (_ ∧ _ ∧ _) ↔ 0 < r ∧ ‖P‖ < E r ∧ E r ∈ N
    exact and_congr_right fun hr => by rw [hpolar hr]
  rw [hset]
  have hroot (r : ℝ) (hr : r ∈ T) : r = pairRadius (E r, P) n :=
    pairRadius_unique (P := (E r, P)) hr.2.1 n rfl
  have hinj : InjOn E T := by
    intro r hr s hs he
    rw [hroot r hr, hroot s hs, he]
  let D (r : ℝ) := (E r - ⟪P, n.val⟫_ℝ) / (E r - r)
  have hD (r : ℝ) (hr : r ∈ T) : HasDerivWithinAt E (D r) T r := by
    have h := hasDerivAt_pairEnergy (P := (E r, P)) hr.2.1 n
    rw [← hroot r hr] at h
    exact h.hasDerivWithinAt
  have hDpos (r : ℝ) (hr : r ∈ T) : 0 < D r := by
    have hlt := pairRadius_lt (P := (E r, P)) hr.2.1 n
    rw [← hroot r hr] at hlt
    exact div_pos (pair_energy_gap_pos (P := (E r, P)) hr.2.1 n) (sub_pos.mpr hlt)
  have hImage : volume (E '' T) = 0 := by
    apply measure_mono_null _ hnull
    rintro _ ⟨r, hr, rfl⟩
    exact hr.2.2
  have hIntegral : (∫⁻ r in T, ENNReal.ofReal |D r|) = 0 := by
    simpa only [lintegral_const, mul_one, one_mul, Measure.restrict_apply_univ, hImage] using
      (lintegral_image_eq_lintegral_abs_deriv_mul hT hD hinj (fun _ => 1)).symm
  have hm : Measurable (fun r => ENNReal.ofReal |D r|) := by
    unfold D E
    fun_prop
  have hzero := (lintegral_eq_zero_iff hm).mp hIntegral
  have hfalse : ∀ᵐ r ∂(volume : Measure ℝ).restrict T, False := by
    filter_upwards [ae_restrict_mem hT, hzero] with r hr hz
    exact (ENNReal.ofReal_pos.mpr ((hDpos r hr).trans_le (le_abs_self _))).ne' hz
  simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse

/-- At every spatial sum, the joined pair energy pushes Cartesian volume
forward to a measure absolutely continuous with respect to real volume. -/
theorem fastJoined_ac (P : Space3) :
    (volume : Measure Space3).map (fun k => ‖k‖ + ‖P - k‖) ≪ (volume : Measure ℝ) := by
  change (volume : Measure Space3).map (joinedEnergy P) ≪ _
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hnull
  let A := {k : Space3 | ‖P‖ < joinedEnergy P k ∧ joinedEnergy P k ∈ N}
  have hA : MeasurableSet A :=
    ((measurable_joinedEnergy P) measurableSet_Ioi).inter ((measurable_joinedEnergy P) hN)
  have hpre : joinedEnergy P ⁻¹' N =ᵐ[(volume : Measure Space3)] A := by
    filter_upwards [ae_joinedEnergy_gt P] with k hk
    simp only [mem_preimage, A, mem_ofPred_eq, hk, true_and]
  rw [Measure.map_apply (measurable_joinedEnergy P) hN, measure_congr hpre]
  let G := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hG : Measurable G := measurable_const.indicator hA
  have hInt : (∫⁻ k, G k) = (volume : Measure Space3) A := by
    simp only [G, lintegral_indicator hA, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [← hInt, lintegral_momentum_polar hG]
  calc
    _ = ∫⁻ _ : Angle, 0 ∂solid := by
      refine lintegral_congr fun n => ?_
      have hrad : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)), r • n.val ∉ A := by
        rw [ae_iff]
        simp only [not_not]
        let K (r : ℝ) := r • n.val
        change (volume : Measure ℝ).restrict (Ioi 0) (K ⁻¹' A) = 0
        have hK : Measurable K := measurable_id.smul measurable_const
        rw [Measure.restrict_apply (hK hA), inter_comm]
        exact joinedEnergy_polar_preimage_null P n hN hnull
      rw [← lintegral_zero]
      refine lintegral_congr_ae (hrad.mono fun r hr => ?_)
      simp only [G, indicator_of_notMem hr, mul_zero]
    _ = 0 := lintegral_zero

private theorem joinedPhase_norm (v : ℝ) : ‖cis v‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal v

/-- Joined pair oscillations vanish at both time ends for amplitudes converging
in product L¹, with an arbitrary measurable outer phase at each index. -/
theorem fastJoined_limit {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {P : X → Space3} (hP : Measurable P) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (cocompact ℝ)) {a : ℕ → X → ℝ} (ha : ∀ n, Measurable (a n))
    {f : ℕ → X × Space3 → ℂ} {g : X × Space3 → ℂ}
    (hf : ∀ n, Integrable (f n) (μ.prod volume)) (hg : Integrable g (μ.prod volume))
    (hfg : Tendsto (fun n => ∫ z, ‖f n z - g z‖ ∂μ.prod volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, cis (t n * (‖z.2‖ + ‖P z.1 - z.2‖) + a n z.1) * f n z
      ∂μ.prod volume) atTop (𝓝 0) := by
  let U (n : ℕ) (z : X × Space3) := cis (t n * joinedEnergy (P z.1) z.2 + a n z.1)
  have hUm (n : ℕ) : Measurable (U n) := by
    have he : Measurable (fun z : X × Space3 => joinedEnergy (P z.1) z.2) :=
      measurable_snd.norm.add (((hP.comp measurable_fst).sub measurable_snd).norm)
    exact (show Continuous cis by unfold cis; fun_prop).measurable.comp
      ((he.const_mul (t n)).add ((ha n).comp measurable_fst))
  have hU (n : ℕ) (z : X × Space3) : ‖U n z‖ = 1 := joinedPhase_norm _
  have hi (n : ℕ) {u : X × Space3 → ℂ} (hu : Integrable u (μ.prod volume)) :
      Integrable (fun z => U n z * u z) (μ.prod volume) :=
    hu.bdd_mul (hUm n).aestronglyMeasurable (Eventually.of_forall fun z => (hU n z).le)
  have htneg : Tendsto (fun n => -t n) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff] at ht ⊢
    change Tendsto (fun n => ‖t n‖) atTop atTop at ht
    change Tendsto (fun n => ‖-t n‖) atTop atTop
    simpa only [norm_neg] using ht
  let B (n : ℕ) (x : X) := ∫ k : Space3, U n (x, k) * g (x, k)
  have hfactor (n : ℕ) (x : X) :
      B n x = cis (a n x) * ∫ k : Space3, g (x, k) * cis (-(-t n * joinedEnergy (P x) k)) := by
    dsimp only [B]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun k => by
      simp only [U, neg_mul, neg_neg, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 0) := by
    filter_upwards [hg.prod_right_ae] with x hx
    have h := (fieldOrbit_tendsto_of_ac (measurable_joinedEnergy (P x))
      (fastJoined_ac (P x)) (fun k => g (x, k)) hx).comp htneg
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_apply, hfactor, norm_mul, joinedPhase_norm, one_mul] using
      tendsto_zero_iff_norm_tendsto_zero.mp h
  have hfixed : Tendsto (fun n => ∫ z, U n z * g z ∂μ.prod volume) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℂ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => ∫ k : Space3, ‖g (x, k)‖)
        (Eventually.of_forall fun n => (hi n hg).aestronglyMeasurable.integral_prod_right')
        (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
        hg.integral_norm_prod_left hpoint
      simpa only [B, norm_mul, hU, one_mul] using
        norm_integral_le_integral_norm (fun k : Space3 => U n (x, k) * g (x, k))
    rw [integral_zero] at hlim
    exact hlim.congr fun n => (integral_prod _ (hi n hg)).symm
  let R (n : ℕ) := ∫ z, U n z * f n z ∂μ.prod volume
  let S (n : ℕ) := ∫ z, U n z * g z ∂μ.prod volume
  have herror : Tendsto (fun n => R n - S n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hfg
    dsimp only [R, S]
    rw [← integral_sub (hi n (hf n)) (hi n hg)]
    simpa only [← mul_sub, norm_mul, hU, one_mul] using
      norm_integral_le_integral_norm (μ := μ.prod (volume : Measure Space3))
        (fun z => U n z * f n z - U n z * g z)
  change Tendsto S atTop (𝓝 0) at hfixed
  change Tendsto R atTop (𝓝 0)
  simpa only [sub_add_cancel, zero_add] using herror.add hfixed

end QG.Scalar.Scattering

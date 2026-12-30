import QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Scalar.Scattering.Shifts.HardShiftGateWeight
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

/-! The gated shift entry is an absolutely integrable product pairing
on the active three-body and spectator shells. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem cut_cartesian_spectator_cap (B : ℝ) (N n : ℕ) (v : x.H.E) (a : Spins n) :
    ∀ᵐ z : Shell n × Shell 3 ∂(volume : Measure (Shell n)).prod volume,
      gateActiveCap c B n < energy (c.hbar • z.2) →
        cartesian c (spectator x (LowerClock.cut x B N v) z.1 a) z.2 = 0 := by
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  have hs : Measure.QuasiMeasurePreserving (fun z : Shell n × Shell 3 => (z.1,c.hbar • z.2)) μ μ :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (MeasurePreserving.id _).quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul _ c.quantum.ne')
  filter_upwards [cartesian_spectator_eq (r := 3) (LowerClock.cut x B N v) a,
    ae_all_iff.mpr (fun i : Spins 3 => hs.ae
      (cut_append_activeEnergy_support (r := 3) (n := n) (by decide) B N v (Fin.append i a)))]
    with z hz hcap hD
  rw [hz]
  funext i
  simpa only [inv_smul_smul₀ c.quantum.ne', Pi.zero_apply] using hcap i hD

private theorem hardShiftFreeMarked_zero_eq (hB : 0 < B) (hsmall : B ≤ c.mass/2) (u : Sector 2) :
    hardShiftFreeMarked c B c.mass 0 u = marked (hardShiftData c hB hsmall) u := by
  rw [hardShiftFreeMarked_eq_conjugate c hB hsmall]
  have h {n : ℕ} (v : Sector n) : hardShiftFreeMultiply c 0 v = v := by
    ext k i
    simp [hardShiftFreeMultiply, forward]
  rw [neg_zero, h, h]

private theorem hardShiftFreeMarked_cap_eq (hB : 0 < B) (hsmall : B ≤ c.mass / 2) {D : ℝ}
    (hD : D ≤ c.mass) (u : Sector 2) (z : Shell 3) (hz : energy (c.hbar • z) ≤ D) :
    cartesian c (hardShiftFreeMarked c B D 0 u) z =
      cartesian c (marked (hardShiftData c hB hsmall) u) z := by
  rw [← hardShiftFreeMarked_zero_eq hB hsmall]
  funext i
  unfold cartesian hardShiftFreeMarked
  simp only [hz, hz.trans hD, and_true]

private theorem lowerClock_shiftGated_integral (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (N n : ℕ) (u v : x.H.E) (a : Spins n) :
    let U := LowerClock.cut x B N u
    let V := LowerClock.cut x B N v
    let f (k : Shell n) := LowerClock.shiftPair (hardShiftData c hB hsmall)
      (spectator x U k a) (spectator x V k a)
    Integrable f volume ∧ ‖∫ k, f k‖ ≤
      Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
      Real.sqrt (hardShiftSectionPrice c (gateActiveCap c B n)).toReal * ‖U‖ * ‖V‖ := by
  intro U V f
  let d := hardShiftData c hB hsmall
  let D := gateActiveCap c B n
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  have hD := gateActiveCap_pos (c := c) hB n
  have hDc : D ≤ c.mass := (gateActiveCap_le n).trans (by linarith [planck_pos c])
  obtain ⟨S, hS, hscreen, hE⟩ := exists_hardShiftSpectator_representative n U a
  let F (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (spectator x V z.1 a) z.2 i
  let G (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (hardShiftFreeMarked c B D 0 (S z.1)) z.2 i
  let M (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (marked d (S z.1)) z.2 i
  let J (z : Shell n × Shell 3) := ∑ i : Spins 3, conj (F z i) * G z i
  have hF (i : Spins 3) : MemLp (fun z => F z i) 2 μ :=
    (wave_append_cartesian_memLp V (Fin.append i a)).ae_eq
      ((cartesian_spectator_eq V a).mono fun _ hz => (congrFun hz i).symm)
  have hG (i : Spins 3) := hardShiftFreeMarked_spectator_sq_le hB hsmall hD hDc n U a S hS hscreen hE i 0
  have hM (i : Spins 3) : MemLp (fun z => M z i) 2 μ := by
    have h := (hardShiftFreeMarked_spectator_sq_le hB hsmall (planck_pos c) le_rfl
      n U a S hS hscreen hE i 0).1
    simpa only [hardShiftFreeMarked_zero_eq hB hsmall] using h
  have hJcomp (i : Spins 3) : Integrable (fun z => conj (F z i) * G z i) μ :=
    (hF i).star.integrable_mul (hG i).1
  have hJnorm (i : Spins 3) : Integrable (fun z => ‖conj (F z i) * G z i‖) μ :=
    (hJcomp i).norm
  have hJ : Integrable J μ :=
    integrable_finsetSum _ fun i _ => hJcomp i
  have hEq : (fun z => ∑ i : Spins 3, conj (F z i) * M z i) =ᵐ[μ] J := by
    filter_upwards [cut_cartesian_spectator_cap B N n v a] with z hz
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : energy (c.hbar • z.2) ≤ D
    · rw [show G z i = M z i from congrFun (hardShiftFreeMarked_cap_eq hB hsmall hDc (S z.1) z.2 he) i]
    · change ∀ _ : D < energy (c.hbar • z.2), _ at hz
      have hzero : F z i = 0 := by
        change cartesian c (spectator x ((LowerClock.cut x B N) v) z.1 a) z.2 i = 0
        rw [hz (lt_of_not_ge he), Pi.zero_apply]
      simp only [hzero, map_zero, zero_mul]
  have hInner : f =ᵐ[volume] (fun k => (Real.sqrt 3 : ℂ) * ∫ p : Shell 3, J (k,p)) := by
    have hMs (i : Spins 3) : Measurable (fun z => M z i) := by
      simp only [M, d, ← hardShiftFreeMarked_zero_eq hB hsmall]
      exact measurable_cartesian_joint (U := fun k => hardShiftFreeMarked c B c.mass 0 (S k)) i
        (measurable_hardShiftFreeMarked_joint c B c.mass 0 hS i)
    have hFiber (i : Spins 3) :
        ∀ᵐ k : Shell n ∂volume, MemLp (fun p : Shell 3 => M (k,p) i) 2 volume := by
      filter_upwards [((hM i).integrable_norm_pow (by decide)).prod_right_ae] with k hk
      exact (memLp_two_iff_integrable_sq_norm
        ((hMs i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hk
    have hD' := (ae_all_iff.mpr hFiber).and (Measure.ae_ae_of_ae_prod hEq)
    filter_upwards [hE, spectator_cartesian_symmetric 3 n V a, hD'] with k hk hv hm
    have he := hardShift_cartesian_congr c
      (marked_congr d ((withDensity_absolutelyContinuous _ _).ae_le hk))
    change sectorInner (cartesian c (spectator x V k a))
      (cartesian c (raise d (spectator x U k a))) = _
    rw [hardShift_cartesian_raise, sectorInner_const_smul_right,
      Boson.sectorInner_congr EventuallyEq.rfl (symmetrize_ae_congr he),
      sectorInner_symmetrize_right hv hm.1]
    unfold sectorInner
    rw [integral_congr_ae hm.2]
  have hbound (i : Spins 3) :
      (∫ z, ‖conj (F z i) * G z i‖ ∂μ) ≤
        Real.sqrt (hardShiftSectionPrice c D).toReal * ‖U‖ * ‖V‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    refine (integral_mul_le_sqrt_integral_sq_mul (hF i).norm (hG i).1.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
    have hG' := (Real.sqrt_le_sqrt (hG i).2).trans_eq
      (Real.sqrt_mul ENNReal.toReal_nonneg _ |>.trans (by rw [Real.sqrt_sq (norm_nonneg _)]))
    rw [mul_comm (Real.sqrt _)]
    exact mul_le_mul hG' (lowerClock_rawSpectator_sqrtIntegral_le V a i)
      (Real.sqrt_nonneg _) (by positivity)
  refine ⟨(hJ.integral_prod_left.const_mul _).congr hInner.symm, ?_⟩
  rw [integral_congr_ae hInner, integral_const_mul, ← integral_prod J hJ, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt 3 * ∫ z, ‖J z‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm J) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 3 * ∫ z, ∑ i : Spins 3, ‖conj (F z i) * G z i‖ ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact integral_mono hJ.norm
        (integrable_finsetSum _ fun i _ => hJnorm i)
        (fun z => norm_sum_le _ _)
    _ ≤ Real.sqrt 3 * (∑ _i : Spins 3,
        Real.sqrt (hardShiftSectionPrice c D).toReal * ‖U‖ * ‖V‖) := by
      rw [integral_finsetSum _ (fun i _ => hJnorm i)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbound i) (Real.sqrt_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem lowerClock_shiftGated_sections_bound (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (N n : ℕ) (u v : x.H.E) :
    let U := LowerClock.cut x B N u
    let V := LowerClock.cut x B N v
    let d := hardShiftData c hB hsmall
    RadialForms.Sections x (LowerClock.shiftPair d)
      (fun a b => Domain d a ∧ SymmetricSector (cartesian c b)) n U V ∧
    ‖RadialForms.lifted x (LowerClock.shiftPair d) n U V‖ ≤
      (Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ)) *
        (RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
          Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n))) * ‖U‖ * ‖V‖ := by
  intro U V d
  refine ⟨fun a => ⟨lowerClock_shiftDomain hB hsmall n U V a,
    (lowerClock_shiftGated_integral hB hsmall N n u v a).1⟩, ?_⟩
  unfold RadialForms.lifted
  have hP : 0 ≤ RadialForms.coefficient 2 3 n := by unfold RadialForms.coefficient; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP]
  calc
    _ ≤ RadialForms.coefficient 2 3 n *
        ∑ a : Spins n, ‖∫ k, LowerClock.shiftPair d (spectator x U k a) (spectator x V k a)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hP
    _ ≤ RadialForms.coefficient 2 3 n *
        ∑ _a : Spins n, Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
          Real.sqrt (hardShiftSectionPrice c (gateActiveCap c B n)).toReal * ‖U‖ * ‖V‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        (lowerClock_shiftGated_integral hB hsmall N n u v a).2) hP
    _ = (Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ)) *
        (RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
          Real.sqrt (hardShiftSectionPrice c (gateActiveCap c B n)).toReal) * ‖U‖ * ‖V‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hc : (1 : ℝ) ≤ Fintype.card (Spins 3) := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Spins 3))
      have he : (hardShiftSectionPrice c (gateActiveCap c B n)).toReal ≤
          hardShiftCartesianPrice c (gateActiveCap c B n) := by
        unfold hardShiftCartesianPrice
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg hc
      gcongr

end QG.Scalar.Scattering

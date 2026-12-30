import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSpectator
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport

/-! Sharp fixed-count estimates for the exact gated shift from the
Cartesian pairing on the physical carrier. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Canonical.HardShift

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private hardShiftFreeMarked_zero_eq hardShiftFreeMarked_cap_eq
  from QG.Scalar.Scattering.Shifts.HardShiftGatedPairing
open private rareReturn_freeTotal_energy_nonneg rareReturn_freeTotal_energy_append
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSpectator

variable {c : Constants} {x : Realized c} {B : ℝ}

private def rareReturn_shiftPrice (c : Constants) (D : ℝ) :=
  (D/2) * (1 + |Real.log (D/c.mass)|)

private theorem rareReturn_shiftPrice_nonneg (c : Constants) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ rareReturn_shiftPrice c D := by unfold rareReturn_shiftPrice; positivity

private theorem rareReturn_cut_bounded_of_bounded (N : ℕ) {D : ℝ} {v : x.H.E}
    (hv : boundedEnergy x D v) : boundedEnergy x D (LowerClock.cut x B N v) := by
  apply (boundedEnergy_iff D _).mpr
  intro m
  filter_upwards [LowerClock.cut_wave x B N m v, (boundedEnergy_iff D _).mp hv m]
    with k hk h kD
  simp only [hk, h kD, ite_self]

private theorem rareReturn_shiftIntegral_sharp (c : Constants) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x : Realized c} {B D : ℝ}, (hB : 0 < B) → (hsmall : B ≤ c.mass / 2) →
      0 < D → D ≤ c.mass → ∀ (n : ℕ) (u v : x.H.E) (a : Spins n), boundedEnergy x D v →
        ‖∫ k, LowerClock.shiftPair (hardShiftData c hB hsmall)
            (spectator x u k a) (spectator x v k a)‖ ≤
          K * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖ := by
  obtain ⟨C,hC,hProduct⟩ := rareReturn_hardShift_spectator_homogeneous c
  let K := Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) * Real.sqrt C
  refine ⟨K, by positivity, ?_⟩
  intro x B D hB hsmall hD hDc n u v a hv
  let d := hardShiftData c hB hsmall
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  obtain ⟨S,hS,hScreen,hAE⟩ := exists_hardShiftSpectator_representative n u a
  let E (z : Shell n × Shell 3) := (freeTotal c.hbar (Fin.append z.2 z.1)).1
  let F (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (spectator x v z.1 a) z.2 i
  let M (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (marked d (S z.1)) z.2 i
  let G (z : Shell n × Shell 3) (i : Spins 3) :=
    if E z ≤ D then cartesian c (hardShiftFreeMarked c B D 0 (S z.1)) z.2 i else 0
  let J (z : Shell n × Shell 3) := ∑ i : Spins 3, conj (F z i) * G z i
  have hF (i : Spins 3) : MemLp (fun z => F z i) 2 μ :=
    (wave_append_cartesian_memLp v (Fin.append i a)).ae_eq
      ((cartesian_spectator_eq v a).mono fun _ hz => (congrFun hz i).symm)
  have hG (i : Spins 3) : MemLp (fun z => G z i) 2 μ ∧
      (∫ z, ‖G z i‖^2 ∂μ) ≤ (C * (rareReturn_shiftPrice c D)^2) * ‖u‖^2 := by
    simpa only [G, E, Real.rpow_zero, Complex.ofReal_one, one_mul, mul_zero,
      rareReturn_shiftPrice, mul_pow] using
      hProduct hB hsmall hD hDc (q := 0) le_rfl n u a S hS hScreen hAE i 0
  have hM (i : Spins 3) : MemLp (fun z => M z i) 2 μ := by
    have h := (hardShiftFreeMarked_spectator_sq_le hB hsmall (planck_pos c) le_rfl
      n u a S hS hScreen hAE i 0).1
    simpa only [M, d, hardShiftFreeMarked_zero_eq hB hsmall] using h
  have hJcomp (i : Spins 3) : Integrable (fun z => conj (F z i) * G z i) μ :=
    (hF i).star.integrable_mul (hG i).1
  have hJ : Integrable J μ := integrable_finsetSum _ fun i _ => hJcomp i
  have hEq : (fun z => ∑ i : Spins 3, conj (F z i) * M z i) =ᵐ[μ] J := by
    have hv' := (fin_append_volume_preserving (V := Space3) 3 n).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (Shell n))) (ν := volume))
    filter_upwards [cartesian_spectator_eq (r := 3) v a,
      hv'.quasiMeasurePreserving.ae ((boundedEnergy_iff D v).mp hv (3+n))] with z hz hvz
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : E z ≤ D
    · have ha : energy (c.hbar • z.2) ≤ D := by
        change (total (c.hbar • z.2)).1 ≤ D
        rw [← freeTotal_eq_total]
        exact (le_add_of_nonneg_right (rareReturn_freeTotal_energy_nonneg z.1)).trans
          ((rareReturn_freeTotal_energy_append z.2 z.1).ge.trans he)
      rw [show G z i = M z i by
        unfold G M d
        rw [ite_eq_left he, hardShiftFreeMarked_cap_eq hB hsmall hDc (S z.1) z.2 ha]]
    · have hz' := hvz (lt_of_not_ge he)
      have hf : F z i = 0 := by
        change cartesian c (spectator x v z.1 a) z.2 i = 0
        rw [hz]
        exact congrFun hz' (Fin.append i a)
      simp only [hf, map_zero, zero_mul]
  have hInner : (fun k => LowerClock.shiftPair d (spectator x u k a) (spectator x v k a))
      =ᵐ[volume] (fun k => (Real.sqrt 3 : ℂ) * ∫ p : Shell 3, J (k,p)) := by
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
    filter_upwards [hAE, spectator_cartesian_symmetric 3 n v a, hD'] with k hk hvk hm
    have he := hardShift_cartesian_congr c
      (marked_congr d ((withDensity_absolutelyContinuous _ _).ae_le hk))
    change sectorInner (cartesian c (spectator x v k a))
      (cartesian c (raise d (spectator x u k a))) = _
    rw [hardShift_cartesian_raise, sectorInner_const_smul_right,
      Boson.sectorInner_congr EventuallyEq.rfl (symmetrize_ae_congr he),
      sectorInner_symmetrize_right hvk hm.1]
    unfold sectorInner
    rw [integral_congr_ae hm.2]
  have hbound (i : Spins 3) :
      (∫ z, ‖conj (F z i) * G z i‖ ∂μ) ≤
        Real.sqrt C * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    refine (integral_mul_le_sqrt_integral_sq_mul (hF i).norm (hG i).1.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
    have hp := rareReturn_shiftPrice_nonneg c hD.le
    have hG' := (Real.sqrt_le_sqrt (hG i).2).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg hC (sq_nonneg _)), Real.sqrt_mul hC,
        Real.sqrt_sq hp, Real.sqrt_sq (norm_nonneg _)])
    rw [mul_comm (Real.sqrt _)]
    exact mul_le_mul hG' (lowerClock_rawSpectator_sqrtIntegral_le v a i)
      (Real.sqrt_nonneg _) (by positivity)
  rw [integral_congr_ae hInner, integral_const_mul, ← integral_prod J hJ, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt 3 * ∫ z, ‖J z‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm J) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 3 * ∫ z, ∑ i : Spins 3, ‖conj (F z i) * G z i‖ ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact integral_mono hJ.norm
        (integrable_finsetSum _ fun i _ => (hJcomp i).norm) (fun z => norm_sum_le _ _)
    _ ≤ Real.sqrt 3 * (∑ _i : Spins 3,
        Real.sqrt C * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖) := by
      rw [integral_finsetSum _ (fun i _ => (hJcomp i).norm)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbound i) (Real.sqrt_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [K]; ring

end QG.Scalar.Fields

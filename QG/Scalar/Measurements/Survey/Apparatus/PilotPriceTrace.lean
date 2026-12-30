import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Both positive power integrals on the actual chronological prefix. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record)
open private prefixWeight_columns from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private reached_continuous from QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong
open private pullOp_eq_oneKraus oneKraus_comp_mul from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record}

private theorem pilot_read_abs (ρ : State x.H) (j : Fin (T.arms i r).P) (t : ℝ) (B : Op x.H) :
    |(ρ.read (pilotPowerPrefix T i r j t B)).re| ≤ PilotAdmission.prefixWeight T ρ i r * ‖B‖ := by
  let U := sectorUnitary T i r j t
  let V := unitaryOp U * T.prior r i
  unfold pilotPowerPrefix
  rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
  change |(ρ.read (sandwich V B)).re| ≤ _
  have hRead := Complex.hasSum_re (sandwichSum ρ V B)
  have hMass := (prefixWeight_columns (T := T) ρ i r).mul_right ‖B‖
  have hBound (n : ℕ) :
      |(⟪V (ρ.vec n), B (V (ρ.vec n))⟫_ℂ).re| ≤ ‖T.prior r i (ρ.vec n)‖ ^ 2 * ‖B‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [mul_comm]
    simpa only [V, mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map] using
      diagonalBound (T := B) le_rfl (V (ρ.vec n))
  exact abs_le.mpr ⟨neg_le.mp (hasSum_le (fun n => (neg_le_abs _).trans (hBound n)) hRead.neg hMass),
    hasSum_le (fun n => (le_abs_self _).trans (hBound n)) hRead hMass⟩

private theorem switchTrace_zero {K : Hilbert} {s d : ℝ} (h : s ≤ d) :
    SwitchTrace (0 : ℝ → Op K) s d := by
  refine ⟨h, ⟨rfl, rfl⟩, Eventually.of_forall (differentiable_const _), ?_, ?_, ?_⟩
  · exact Eventually.of_forall (fun t => by change IsSelfAdjoint (deriv (fun _ : ℝ => (0 : Op K)) t); simp)
  · change IntervalIntegrable (deriv (fun _ : ℝ => (0 : Op K))) volume s d
    simp
  · intro t _
    change (0 : Op K) - 0 = ∫ u in s..t, deriv (fun _ : ℝ => (0 : Op K)) u
    simp

private theorem pilot_switchTrace (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (i : Fin 6) (r : NativePilot.Prefix T i) (j : Fin (T.arms i r.val).P) :
    let a := T.arms i r.val
    SwitchTrace (pilotDrive T i r.val j) (L * a.start) (L * a.stop) := by
  by_cases ha : T.authorized i r.val
  · simpa only [pilotDrive, ite_eq_left ha] using traces i r ha j
  · rw [pilotDrive, ite_eq_right ha]
    exact switchTrace_zero (mul_le_mul_of_nonneg_left (T.arms i r.val).forward.le hL.le)

private theorem posPart_selfAdjointPart_continuous {K : Hilbert} :
    Continuous (fun A : Op K => ((selfAdjointPart ℝ A : selfAdjoint (Op K)) : Op K)⁺) := by
  let sa (A : Op K) : Op K := (selfAdjointPart ℝ A : selfAdjoint (Op K))
  have hSa : Continuous sa := continuous_subtype_val.comp (continuous_selfAdjointPart ℝ (Op K))
  apply continuous_iff_continuousAt.mpr
  intro A
  have hNorm : ∀ᶠ B in 𝓝 A, ‖sa B‖ < ‖sa A‖ + 1 :=
    (hSa.norm.continuousAt (x := A)).eventually_lt continuousAt_const (lt_add_one _)
  have hs (B : Op K) : IsSelfAdjoint (sa B) := (selfAdjointPart ℝ B).property
  have hSpec : ∀ᶠ B in 𝓝 A, quasispectrum ℝ (sa B) ⊆ Metric.closedBall 0 (‖sa A‖ + 1) := by
    filter_upwards [hNorm] with B hB z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le _ hz (hs B)).trans hB.le
  simpa only [CFC.posPart_def] using
    hSa.continuousAt.cfcₙ (isCompact_closedBall (0 : ℝ) (‖sa A‖ + 1)) (fun z : ℝ => z⁺)
      hSpec (Eventually.of_forall hs) continuous_posPart.continuousOn (by simp)

private theorem pilot_read_measurable (ρ : State x.H) (j : Fin (T.arms i r).P)
    (G : ℝ → Op x.H)
    (hG : AEStronglyMeasurable G (volume.restrict (Icc (L * (T.arms i r).start) (L * (T.arms i r).stop))))
    (hTime : L * (T.arms i r).start ≤ L * (T.arms i r).stop) :
    AEMeasurable (fun t => ρ.read (pilotPowerPrefix T i r j t (G t)))
      (volume.restrict (Icc (L * (T.arms i r).start) (L * (T.arms i r).stop))) := by
  let a := T.arms i r
  let I := Icc (L * a.start) (L * a.stop)
  let u (n : ℕ) (t : ℝ) := sectorUnitary T i r j t (T.prior r i (ρ.vec n))
  have hCont (n : ℕ) : ContinuousOn (u n) I := by
    by_cases ha : T.authorized i r
    · simpa only [u, sectorUnitary, ite_eq_left ha] using
        reached_continuous hTime (a.flight j) (T.prior r i (ρ.vec n))
    · simp only [u, sectorUnitary, ite_eq_right ha]
      change ContinuousOn (fun t : ℝ =>
        (x.C.D.S.act (.wait (t - L * a.start))) (T.prior r i (ρ.vec n))) I
      exact ((waitContinuous x.C (T.prior r i (ρ.vec n))).comp
        (continuous_id.sub continuous_const : Continuous fun t : ℝ => t - L * a.start)).continuousOn
  have hMeas (n : ℕ) : AEStronglyMeasurable (u n) (volume.restrict I) := by
    refine (((continuousOn_iff_continuous_domRestrict.mp (hCont n)).comp
      (continuous_projIcc (h := hTime))).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact congrArg (u n) (congrArg Subtype.val (projIcc_of_mem _ ht))
  have hTsum : AEMeasurable (fun t => ∑' n, ⟪u n t, G t (u n t)⟫_ℂ) (volume.restrict I) := by
    apply AEMeasurable.tsum
    intro n
    have hc : Continuous (fun z : Op x.H × x.H.E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ((hMeas n).inner (hc.comp_aestronglyMeasurable (hG.prodMk (hMeas n)))).aemeasurable
  refine hTsum.congr (Eventually.of_forall fun t => ?_)
  change _ = ρ.read (pilotPowerPrefix T i r j t (G t))
  unfold pilotPowerPrefix
  rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
  exact (sandwichSum ρ (unitaryOp (sectorUnitary T i r j t) * T.prior r i) (G t)).tsum_eq

/-- Actual switch traces give both positive power integrals for every
input on each original prefix, with the zero drive after a veto. -/
theorem pilotPowerTrace_of_switch (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (i : Fin 6) (r : NativePilot.Prefix T i) (j : Fin (T.arms i r.val).P) :
    let a := T.arms i r.val
    PowerTrace (pilotDrive T i r.val j) (pilotPowerPrefix T i r.val j)
      (L * a.start) (L * a.stop) := by
  let a := T.arms i r.val
  let I := Icc (L * a.start) (L * a.stop)
  let V := pilotDrive T i r.val j
  have tr : SwitchTrace V (L * a.start) (L * a.stop) := pilot_switchTrace traces hL i r j
  have hIntegrable : IntegrableOn (deriv V) I :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le tr.ordered).mp tr.finite
  have hPos : AEStronglyMeasurable (fun t => (deriv V t)⁺) (volume.restrict I) := by
    refine (posPart_selfAdjointPart_continuous.comp_aestronglyMeasurable
      hIntegrable.aestronglyMeasurable).congr ?_
    exact tr.symmetric.mono fun t ht => congrArg (fun A : Op x.H => A⁺) (ht.coe_selfAdjointPart_apply ℝ)
  refine ⟨tr, fun ρ => ?_, fun ρ => ?_⟩
  · have hm := (pilot_read_measurable ρ j (deriv V) hIntegrable.aestronglyMeasurable tr.ordered).re
    have hMajor := hIntegrable.norm.const_mul (PilotAdmission.prefixWeight T ρ i r.val)
    apply Integrable.mono hMajor (aemeasurable_const.max hm).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le (norm_nonneg _) (((le_abs_self _).trans (pilot_read_abs ρ j t _)).trans (le_abs_self _))
  · have hm := (pilot_read_measurable ρ j (fun t => (deriv V t)⁺) hPos tr.ordered).re
    have hp := (prefixWeight_columns (T := T) ρ i r.val).nonneg fun _ => sq_nonneg _
    have hMajor := hIntegrable.norm.const_mul (PilotAdmission.prefixWeight T ρ i r.val)
    apply Integrable.mono hMajor hm.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hp (norm_nonneg _))]
      exact (pilot_read_abs ρ j t _).trans (mul_le_mul_of_nonneg_left (operatorPower_norm V t) hp)

end QG.Scalar.Laboratory.NativePilotAdmission

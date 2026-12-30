import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The finite unit-rest shape measure for every occupation with at least two legs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem measurable_snoc_fixed {n : ℕ} (k : Space3) :
    Measurable (fun p : Shell n => (Fin.snoc p k : Shell (n+1))) :=
  (measurable_shell_snoc n).comp (measurable_id.prodMk measurable_const)

/-- The measure represented by the fixed-total occupation integral. -/
def occupationFibreMeasure : (n : ℕ) → Four → Measure (Shell (2+n))
  | 0, P => if P ∈ futureCone then Measure.map (boostedRestPair P) phaseTwo else 0
  | n+1, P => occupationLegMeasure.bind fun k =>
    Measure.map (fun p => Fin.snoc p k) (occupationFibreMeasure n (P - nullVec k))

theorem lintegral_occupationFibreMeasure (n : ℕ) (P : Four)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationFibreMeasure n P) = occupationFibreIntegral n P F := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreMeasure, occupationFibreIntegral, hP, ite_true]
      have hpair : Measurable (boostedRestPair P) := by
        change Measurable ((fun z : Four × Angle => boostedRestPair z.1 z.2) ∘
          (fun u : Angle => (P, u)))
        exact measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
      exact lintegral_map (μ := phaseTwo) hF hpair
    · simp [occupationFibreMeasure, occupationFibreIntegral, hP]
  | succ n ih =>
    let K (k : Space3) : Measure (Shell (2+n+1)) :=
      Measure.map (fun p : Shell (2+n) => Fin.snoc p k) (occupationFibreMeasure n (P - nullVec k))
    have hK : Measurable K := by
      refine Measure.measurable_of_measurable_coe K fun S hS => ?_
      have hsub : Measurable (fun k : Space3 => P - nullVec k) := by unfold nullVec; fun_prop
      have hsnoc : Measurable (fun z : Space3 × Shell (2+n) =>
          (Fin.snoc z.2 z.1 : Shell (2+n+1))) :=
        (measurable_shell_snoc (2+n)).comp (measurable_snd.prodMk measurable_fst)
      have htest : Measurable (fun z : Space3 × Shell (2+n) =>
          (S.indicator 1 : Shell (2+n+1) → ℝ≥0∞) (Fin.snoc z.2 z.1)) :=
        (measurable_one.indicator hS).comp hsnoc
      convert measurable_occupationFibreIntegral_param n hsub htest using 1
      funext k
      calc
        K k S = ∫⁻ p, S.indicator 1 p ∂K k := (lintegral_indicator_one hS).symm
        _ = _ := (lintegral_map (measurable_one.indicator hS) (measurable_snoc_fixed k)).trans
          (ih _ ((measurable_one.indicator hS).comp (measurable_snoc_fixed k)))
    change (∫⁻ p, F p ∂occupationLegMeasure.bind K) =
      ∫⁻ k, occupationFibreIntegral n (P - nullVec k) (fun p => F (Fin.snoc p k))
        ∂occupationLegMeasure
    rw [Measure.lintegral_bind hK.aemeasurable hF.aemeasurable]
    refine lintegral_congr fun k => ?_
    exact (lintegral_map hF (measurable_snoc_fixed k)).trans
      (ih _ (hF.comp (measurable_snoc_fixed k)))

theorem measurable_occupationFibreMeasure (n : ℕ) : Measurable (occupationFibreMeasure n) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hS' : Measurable (S.indicator 1 : Shell (2+n) → ℝ≥0∞) := measurable_one.indicator hS
  simpa only [← lintegral_occupationFibreMeasure n _ hS', lintegral_indicator_one hS] using
    measurable_occupationFibreIntegral n hS'

theorem ae_occupationFibreMeasure_total (n : ℕ) (P : Four) :
    ∀ᵐ p ∂occupationFibreMeasure n P, total p = P := by
  have ht : Measurable (total (n := 2+n)) := by unfold total nullVec; fun_prop
  let S : Set (Shell (2+n)) := {p | total p ≠ P}
  have hS : MeasurableSet S := (ht (measurableSet_singleton P)).compl
  rw [ae_iff]
  change occupationFibreMeasure n P S = 0
  rw [← lintegral_indicator_one hS,
    lintegral_occupationFibreMeasure n P (measurable_one.indicator hS)]
  exact occupationFibreIntegral_eq_zero_of_eq_zero_on_total n P
    (fun p hp => indicator_of_notMem (fun h : total p ≠ P => h hp) _)

/-- The canonical shape measure on the unit-mass rest fibre. -/
def occupationRestMeasure (n : ℕ) : Measure (Shell (2+n)) :=
  occupationFibreMeasure n (1, 0)

theorem lintegral_occupationRestMeasure (n : ℕ) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationRestMeasure n) = occupationFibreIntegral n (1, 0) F :=
  lintegral_occupationFibreMeasure n (1, 0) hF

theorem ae_occupationRestMeasure_total (n : ℕ) :
    ∀ᵐ p ∂occupationRestMeasure n, total p = (1, 0) :=
  ae_occupationFibreMeasure_total n (1, 0)

private def unitEnergyLegs : Set Space3 := {k | ‖k‖ ≤ 1}

private theorem measurableSet_unitEnergyLegs : MeasurableSet unitEnergyLegs :=
  measurableSet_le continuous_norm.measurable measurable_const

private theorem occupationLegMeasure_unitEnergyLegs_lt_top :
    occupationLegMeasure unitEnergyLegs < ⊤ := by
  let C : ℝ := (2 * Real.pi)^3 * 2
  have hC : 0 < C := by unfold C; positivity
  let D : ℝ≥0∞ := ENNReal.ofReal C⁻¹
  let W (k : Space3) := ENNReal.ofReal (legMeasure k)
  have hW : Measurable W := measurable_occupationLegWeight
  rw [occupationLegMeasure, withDensity_apply _ measurableSet_unitEnergyLegs,
    ← lintegral_indicator measurableSet_unitEnergyLegs,
    lintegral_momentum_polar (hW.indicator measurableSet_unitEnergyLegs)]
  calc
    _ ≤ ∫⁻ _ : Angle, D ∂solid := by
      apply lintegral_mono
      intro u
      have hu : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
      calc
        _ ≤ ∫⁻ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun _ => D) r := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
          have hr' : 0 < r := hr
          have hnorm : ‖r • u.val‖ = r := by
            rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr'.le]
          have hiff : r • u.val ∈ unitEnergyLegs ↔ r ≤ 1 := by
            change ‖r • u.val‖ ≤ 1 ↔ r ≤ 1
            rw [hnorm]
          by_cases hh : r ≤ 1
          · rw [indicator_of_mem (hiff.mpr hh), indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr, hh⟩)]
            change ENNReal.ofReal (r ^ 2) * W (r • u.val) ≤ D
            rw [← ENNReal.ofReal_mul (sq_nonneg r)]
            apply ENNReal.ofReal_le_ofReal
            change r ^ 2 * ((C * ‖r • u.val‖)⁻¹) ≤ C⁻¹
            rw [hnorm, show r ^ 2 * (C * r)⁻¹ = r * C⁻¹ by field_simp]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hC.le)
          · rw [indicator_of_notMem (fun h => hh (hiff.mp h)), mul_zero]
            exact zero_le
        _ = D := by
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (fun _ h => h.1), lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Ioc]
          simp
    _ < ⊤ := by
      rw [lintegral_const]
      have : IsFiniteMeasure solid := by unfold solid; infer_instance
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem occupationFibreIntegral_one_le_of_energy (n : ℕ) (P : Four) (hP : P.1 ≤ 1) :
    occupationFibreIntegral n P (fun _ => 1) ≤
      phaseTwo univ * (occupationLegMeasure unitEnergyLegs)^n := by
  induction n generalizing P with
  | zero =>
    by_cases h : P ∈ futureCone <;> simp [occupationFibreIntegral, h]
  | succ n ih =>
    let B := phaseTwo univ * (occupationLegMeasure unitEnergyLegs)^n
    calc
      _ ≤ ∫⁻ k, unitEnergyLegs.indicator (fun _ => B) k ∂occupationLegMeasure := by
        simp only [occupationFibreIntegral]
        apply lintegral_mono
        intro k
        by_cases hk : k ∈ unitEnergyLegs
        · rw [indicator_of_mem hk]
          exact ih _ ((sub_le_self _ (norm_nonneg k)).trans hP)
        · have hsub : P - nullVec k ∉ futureCone := by
            change ¬ ‖P.2 - k‖ < P.1 - ‖k‖
            exact not_lt_of_ge ((sub_nonpos.mpr (hP.trans (lt_of_not_ge hk).le)).trans (norm_nonneg _))
          change occupationFibreIntegral n (P - nullVec k) (fun _ => 1) ≤
            unitEnergyLegs.indicator (fun _ => B) k
          rw [indicator_of_notMem hk, occupationFibreIntegral_eq_zero_outside n hsub]
      _ = _ := by
        rw [lintegral_indicator measurableSet_unitEnergyLegs, lintegral_const,
          Measure.restrict_apply_univ, pow_succ, ← mul_assoc]

private instance finite_phaseTwo : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

instance finite_occupationRestMeasure (n : ℕ) : IsFiniteMeasure (occupationRestMeasure n) := by
  constructor
  rw [← lintegral_one]
  have hone : Measurable (fun _ : Shell (2+n) => (1 : ℝ≥0∞)) := measurable_const
  rw [lintegral_occupationRestMeasure n hone]
  exact (occupationFibreIntegral_one_le_of_energy n (1, 0) le_rfl).trans_lt
    (ENNReal.mul_lt_top (measure_lt_top _ _)
      (ENNReal.pow_lt_top occupationLegMeasure_unitEnergyLegs_lt_top))

private theorem occupationFibreIntegral_eq_zero_of_zero_on_nonzero_legs (n : ℕ) (P : Four)
    {F : Shell (2+n) → ℝ≥0∞} (hF : ∀ p, (∀ i, p i ≠ 0) → F p = 0) :
    occupationFibreIntegral n P F = 0 := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, hP, ite_true]
      simpa only [lintegral_zero] using
        (lintegral_congr (μ := phaseTwo) fun u => hF _ (massShell_boostedRestPair P hP u).1)
    · simp [occupationFibreIntegral, hP]
  | succ n ih =>
    have hnz : ∀ᵐ k : Space3 ∂occupationLegMeasure, k ≠ 0 := by
      unfold occupationLegMeasure
      exact Measure.ae_ne _ _
    simp only [occupationFibreIntegral]
    have hzero : ∀ᵐ k ∂occupationLegMeasure,
        occupationFibreIntegral n (P - nullVec k) (fun p => F (Fin.snoc p k)) = 0 := by
      filter_upwards [hnz] with k hk
      refine ih _ (fun p hp => hF _ ?_)
      intro i
      cases i using Fin.lastCases
      · simpa only [Fin.snoc_last] using hk
      · simpa only [Fin.snoc_castSucc] using hp _
    simpa only [lintegral_zero] using lintegral_congr_ae hzero

theorem ae_occupationRestMeasure_massShell (n : ℕ) :
    ∀ᵐ p ∂occupationRestMeasure n, massShell p := by
  let S : Set (Shell (2+n)) := {p | ¬ ∀ i, p i ≠ 0}
  have hS : MeasurableSet S := by
    have hgood : MeasurableSet {p : Shell (2+n) | ∀ i, p i ≠ 0} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
    exact hgood.compl
  have hnz : ∀ᵐ p ∂occupationRestMeasure n, ∀ i, p i ≠ 0 := by
    rw [ae_iff]
    change occupationRestMeasure n S = 0
    rw [← lintegral_indicator_one hS, lintegral_occupationRestMeasure n (measurable_one.indicator hS)]
    exact occupationFibreIntegral_eq_zero_of_zero_on_nonzero_legs n (1, 0)
      (fun p hp => indicator_of_notMem (fun h : ¬ ∀ i, p i ≠ 0 => h hp) _)
  filter_upwards [hnz, ae_occupationRestMeasure_total n] with p hp ht
  refine ⟨hp, ?_⟩
  rw [ht, invariantMass_rest 1 zero_le_one]
  exact zero_lt_one

end QG.Scalar.Scattering

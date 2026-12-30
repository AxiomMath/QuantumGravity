import QG.Scalar.Measurements.Area.Resolvent.Effective
import QG.Scalar.Measurements.Area.Resolvent.Logit
import QG.Scalar.Measurements.Area.Resolvent.Tail
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes

/-! The angular displacement has every absolute moment and its ordinary relative
integral is the exact radial modular cost. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff SchwartzMap ENNReal

namespace QG.Scalar.Measurements.Area.Resolvent

open private graphBound graphBound_pos graphWeight_le angular_sq_integrable angular_plancherel
  angular_derivative_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private test_measurable from QG.Scalar.Measurements.Area.Resolvent.Effective
open private density_measurable measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

private def testSchwartz (f : AreaMonopoleLogitTest) : 𝓢(ℝ, ℂ) :=
  (f.2.1.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.2.2)

private def testDerivative (f : AreaMonopoleLogitTest) : ℕ → 𝓢(ℝ, ℂ)
  | 0 => testSchwartz f
  | k + 1 => SchwartzMap.derivCLM ℂ ℂ (testDerivative f k)

private theorem iteratedDeriv_smooth_test (f : AreaMonopoleLogitTest) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f.1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using f.2.2
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)

private theorem testDerivative_apply (f : AreaMonopoleLogitTest) (k : ℕ) :
    (testDerivative f k : ℝ → ℂ) = fun p => ((iteratedDeriv k f.1 p : ℝ) : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [testDerivative, SchwartzMap.derivCLM_apply, ih, iteratedDeriv_succ]
    exact (((iteratedDeriv_smooth_test f k).differentiable (by simp) p).hasDerivAt.ofReal_comp).deriv

private theorem testDerivative_transform_sq (f : AreaMonopoleLogitTest) (k : ℕ) (p : ℝ) :
    ‖areaMonopoleLogitTransform (testDerivative f k) p‖^2 =
      (p^2)^k * ‖transform1 f.1 p‖^2 := by
  induction k with
  | zero =>
    rw [testDerivative, pow_zero, one_mul]
    rw [show areaMonopoleLogitTransform (testSchwartz f) p = transform1 f.1 p from
      areaMonopoleLogitTransform_ofReal (f.2.2.continuous.integrable_of_hasCompactSupport f.2.1) p]
  | succ k ih =>
    rw [testDerivative, ← angular_derivative_sq, ih, pow_succ]
    ring

/-- One absolute frequency moment of a compact logit test is controlled by
four square integrals of its logit derivatives. -/
private theorem testMoment_le_derivative_integrals (c : Constants) (f : AreaMonopoleLogitTest)
    (k : ℕ) :
    (∫ p, ‖transform1 f.1 p‖^2 * |2 * Real.pi * p|^k ∂areaMonopoleLogitMeasure c) ≤
      (graphBound c * |2 * Real.pi|^k) *
        (((∫ u, (iteratedDeriv 0 f.1 u)^2) + ∫ u, (iteratedDeriv 1 f.1 u)^2) +
          ((∫ u, (iteratedDeriv k f.1 u)^2) + ∫ u, (iteratedDeriv (k+1) f.1 u)^2)) := by
  let w := areaMonopoleLogitWeight c
  let V (n : ℕ) (p : ℝ) := ‖areaMonopoleLogitTransform (testDerivative f n) p‖^2
  let A := graphBound c * |2 * Real.pi|^k
  let D (p : ℝ) := A * ((V 0 p + V 1 p) + (V k p + V (k+1) p))
  let g (p : ℝ) := ‖transform1 f.1 p‖^2 * |2 * Real.pi * p|^k
  have hg : Integrable g (areaMonopoleLogitMeasure c) :=
    (areaMonopoleLogitTest_integrable_moment c f k).congr
      ((areaMonopoleLogitTestFrequency_ae c f).mono fun p hp => by simp only [g, hp])
  have hwg : Integrable (fun p => w p * g p) := by
    rw [areaMonopoleLogitMeasure, integrable_withDensity_iff_integrable_smul'
      (density_measurable c) (by simp)] at hg
    simpa only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul] using hg
  have hV (n : ℕ) : Integrable (V n) := angular_sq_integrable _
  have hD : Integrable D := (((hV 0).add (hV 1)).add ((hV k).add (hV (k+1)))).const_mul A
  have hVD (n : ℕ) : (∫ p, V n p) = ∫ u, (iteratedDeriv n f.1 u)^2 := by
    unfold V
    rw [angular_plancherel]
    simp_rw [testDerivative_apply f n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∫ p, w p * g p := by
      rw [areaMonopoleLogitMeasure, integral_withDensity_eq_integral_toReal_smul
        (density_measurable c) (by simp)]
      simp only [g, w, ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul]
    _ ≤ ∫ p, D p := by
      apply integral_mono hwg hD
      intro p
      have hw : w p ≤ graphBound c * (1 + p^2) :=
        (le_add_of_nonneg_right (areaMonopoleLogitWeight_pos c (-p)).le).trans (graphWeight_le c p)
      have hp : |p|^k ≤ 1 + (p^2)^k := by
        have he : (|p|^k)^2 = (p^2)^k := by rw [← pow_mul, mul_comm, pow_mul, sq_abs]
        rw [← he]
        nlinarith [sq_nonneg (|p|^k - 1)]
      calc
        _ ≤ (graphBound c * (1 + p^2)) *
            (‖transform1 f.1 p‖^2 * (|2 * Real.pi|^k * (1 + (p^2)^k))) := by
          dsimp only [g]
          rw [abs_mul, mul_pow]
          exact mul_le_mul hw (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp (by positivity)) (sq_nonneg _))
            (by positivity) ((areaMonopoleLogitWeight_pos c p).le.trans hw)
        _ = D p := by
          simp only [D, A, V, testDerivative_transform_sq, pow_zero, pow_one, pow_succ _ k]
          ring
    _ = _ := by
      change (∫ p, A * ((V 0 p + V 1 p) + (V k p + V (k+1) p))) = _
      rw [integral_const_mul]
      have hAdd : (∫ p, (V 0 p + V 1 p) + (V k p + V (k+1) p)) =
          (∫ p, V 0 p + V 1 p) + ∫ p, V k p + V (k+1) p := by
        simpa only [Pi.add_apply] using integral_add ((hV 0).add (hV 1)) ((hV k).add (hV (k+1)))
      rw [hAdd, integral_add (hV 0) (hV 1), integral_add (hV k) (hV (k+1))]
      simp_rw [hVD]
      rfl

/-- All fixed absolute frequency moments are summable over the original angular modes. -/
theorem modeLogitTest_moment_summable (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (k : ℕ) :
    Summable (fun j => ∫ p, ‖transform1 (modeLogitTest hY j).1 p‖^2 *
      |2 * Real.pi * p|^k ∂areaMonopoleLogitMeasure c) := by
  have hs := modeLogitTest_derivative_summable hY
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => by positivity)
    (fun j => testMoment_le_derivative_integrals c (modeLogitTest hY j) k)
    ((((hs 0).add (hs 1)).add ((hs k).add (hs (k+1)))).mul_left (graphBound c * |2 * Real.pi|^k))

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

local instance : Countable Species :=
  Function.Injective.countable (f := fun s : Species =>
    match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance : Countable ModeIndex := Countable.of_equiv _ QG.Scalar.Barriers.modeEquiv

/-- The same scalar representative realizes the literal angular density,
the exact ordinary cost on the positive resolvent axis, and all ordinary upper tails.
The tail constants may depend on the data of the chosen displacement and on the order. -/
theorem exists_modeLogitDisplacement (B : FlatInverse e H I) (t : ℝ)
    {Y : Profile} (hY : smoothList Y I.range) :
    ∃ u : areaMonopolePhysicalLogitRealSpan B t,
      (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
        (u : AreaMonopoleOneBody B t) p‖^2) =ᵐ[volume] angularLogitDensity (modeLogitTest hY) ∧
      (∀ k : ℕ, Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
        (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^k) (areaMonopoleLogitMeasure c)) ∧
      (∫ s in Ioi (0 : ℝ), (areaMonopoleFockPrimalSupremum B t u s - 1/(1+s))/s) =
        (2 * Real.pi / c.hbar) * modular I Y ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U →
        IntegrableOn (fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)) (Ioi U) ∧
        (∫ r in Ioi U, areaMonopoleFockPrimalSupremum B t u (Real.exp r)) ≤ C * (2/U)^k) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 2 ≤ U →
        ‖x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o -
          areaMonopoleFockDualTrial B t u (Real.exp U) x.F.o‖ ≤ C * (2/(U-1))^k) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U →
        IntegrableOn (fun s => |(areaMonopoleFockPrimalSupremum B t u s - 1/(1+s))/s|)
          (Ioi (Real.exp U)) ∧
        (∫ s in Ioi (Real.exp U), |(areaMonopoleFockPrimalSupremum B t u s - 1/(1+s))/s|) ≤
          C * (2/U)^k) := by
  let f := modeLogitTest hY
  let μ := areaMonopoleLogitMeasure c
  let q (p : ℝ) := 2 * Real.pi * p
  let ρ (j : ModeIndex) (p : ℝ) := ‖transform1 (f j).1 p‖^2
  have hq : Measurable q := by unfold q; fun_prop
  have hρ (j : ModeIndex) : Measurable (ρ j) := (test_measurable (f j)).norm.pow_const 2
  have hMomentFamily (k : ℕ) (j : ModeIndex) : Integrable (fun p => ρ j p * |q p|^k) μ :=
    (areaMonopoleLogitTest_integrable_moment c (f j) k).congr
      ((areaMonopoleLogitTestFrequency_ae c (f j)).mono fun p hp => by simp only [ρ, q, hp])
  obtain ⟨u, hu⟩ := exists_effective_logit_displacement B t f (by
    simpa only [pow_zero, mul_one] using modeLogitTest_moment_summable c hY 0)
  let v := (areaMonopoleLogitPhysicalEquiv B t).symm (u : AreaMonopoleOneBody B t)
  have hDensity : (fun p => ‖v p‖^2) =ᵐ[volume] angularLogitDensity f :=
    hu.mono fun p hp => by
      change v p = ((Real.sqrt (angularLogitDensity f p)) : ℂ) at hp
      change ‖v p‖^2 = angularLogitDensity f p
      rw [hp, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (show 0 ≤ angularLogitDensity f p from tsum_nonneg fun _ => sq_nonneg _)
  have hρv := (measure_ac_volume c).ae_eq hDensity
  have hMoment (k : ℕ) : Integrable (fun p => ‖v p‖^2 * |q p|^k) μ := by
    have h := (integrable_density_sum (μ := μ) (fun j => (hρ j).mul (hq.abs.pow_const k))
      (fun j p => mul_nonneg (sq_nonneg ‖transform1 (f j).1 p‖) (pow_nonneg (abs_nonneg _) k))
      (hMomentFamily k) (modeLogitTest_moment_summable c hY k)).2
    refine h.congr (hρv.mono fun p hp => ?_)
    change ‖v p‖^2 = angularLogitDensity f p at hp
    change (∑' j, ρ j p * |q p|^k) = ‖v p‖^2 * |q p|^k
    rw [hp, angularLogitDensity, ← tsum_mul_right]
  refine ⟨u, hDensity, hMoment, ?_,
    fun k => ordinaryPrimal_tail B t u k (hMoment (k+1)),
    fun k => ordinaryDual_column_tail B t u k (hMoment (2*k+1)),
    fun k => ordinaryEntropy_relative_tail B t u k (hMoment (k+1))⟩
  let F (j : ModeIndex) (p : ℝ) := ρ j p * q p
  have hFNorm (j : ModeIndex) (p : ℝ) : ‖F j p‖ = ρ j p * |q p|^1 := by
    change ‖ρ j p * q p‖ = _
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, pow_one]
  have hFS : Summable (fun j => ∫ p, ‖F j p‖ ∂μ) := by
    simp_rw [hFNorm]
    exact modeLogitTest_moment_summable c hY 1
  have hF (j : ModeIndex) : Integrable (F j) μ :=
    (areaMonopoleLogitTest_firstMoment c (f j)).1.congr
      ((areaMonopoleLogitTestFrequency_ae c (f j)).mono fun p hp => by simp only [F, ρ, q, hp])
  have hvNorm (p : ℝ) : ‖‖v p‖^2 * q p‖ = ‖v p‖^2 * |q p|^1 := by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, pow_one]
  have hv : Integrable (fun p => ‖v p‖^2 * q p) μ := by
    have hm : AEStronglyMeasurable (fun p => ‖v p‖^2 * q p) μ :=
      ((Lp.aestronglyMeasurable v).norm.pow 2).mul hq.aestronglyMeasurable
    apply (integrable_norm_iff hm).mp
    exact (hMoment 1).congr (ae_of_all _ fun p => (hvNorm p).symm)
  rw [areaResolvent_relativeIntegral_compact, areaMonopoleFockOrdinaryEntropy_eq_firstMoment B t u hv]
  calc
    (∫ p, ‖v p‖^2 * q p ∂μ) = ∫ p, ∑' j, F j p ∂μ := by
      apply integral_congr_ae
      filter_upwards [hρv] with p hp
      change ‖v p‖^2 = angularLogitDensity f p at hp
      change ‖v p‖^2 * q p = ∑' j, ρ j p * q p
      rw [hp, angularLogitDensity, ← tsum_mul_right]
    _ = ∑' j, ∫ p, F j p ∂μ := (integral_tsum_of_summable_integral_norm hF hFS).symm
    _ = _ := by
      have hRow (j : ModeIndex) : (∫ p, F j p ∂μ) =
          (2 * Real.pi / c.hbar) * ∫ u, |deriv (f j).1 u|^2 := by
        rw [← (areaMonopoleLogitTest_firstMoment c (f j)).2]
        exact integral_congr_ae ((areaMonopoleLogitTestFrequency_ae c (f j)).mono
          fun p hp => by simp only [F, ρ, q, hp])
      simp_rw [hRow, tsum_mul_left]
      rw [(modeLogitTest_dirichlet_sum hY).2]

end QG.Scalar.Measurements.Area.Resolvent

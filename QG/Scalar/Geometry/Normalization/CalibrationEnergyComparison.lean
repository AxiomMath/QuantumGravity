import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedEnergy
import QG.Cutoffs.Trial
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Transferring actual graph remainders to the normal-state energy reading. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration Recognition

private theorem sum_normSq {H : Hilbert} (a : lp (fun _ : ℕ => H.E) 2) :
    (∑' i, ‖a i‖ ^ 2) = ‖a‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) a).symm

variable {H : Hilbert}

/-- A uniform per-column remainder with a square-summable graph bound
controls the whole operator output of a normal density. -/
theorem operatorRemainder_norm_le
    (output fitted budget : lp (fun _ : ℕ => H.E) 2) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖output i - fitted i‖ ≤ ε * ‖budget i‖) :
    ‖output - fitted‖ ≤ ε * ‖budget‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg _))
  rw [← sum_normSq, mul_pow, ← sum_normSq, ← tsum_mul_left]
  have hsum (f : lp (fun _ : ℕ => H.E) 2) : Summable fun i => ‖f i‖ ^ 2 :=
    by simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 f.property
  apply Summable.tsum_le_tsum _ (hsum (output - fitted))
    ((hsum budget).mul_left (ε ^ 2))
  intro i
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- The pointwise expansion may use a scale-dependent higher graph budget.
The `R` factor converts the raw operator error to the calibration scale. -/
theorem scaled_operatorRemainder_tendsto_zero
    (output fitted budget : ℝ → lp (fun _ : ℕ => H.E) 2) (ε : ℝ → ℝ)
    (h : ∀ᶠ R in atTop, 0 ≤ ε R ∧
      ∀ i, ‖output R i - fitted R i‖ ≤ ε R * ‖budget R i‖)
    (hlim : Tendsto (fun R => R * (ε R * ‖budget R‖)) atTop (𝓝 0)) :
    Tendsto (fun R => R * ‖output R - fitted R‖) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact mul_nonneg hR (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ), h] with R hR hRemainder
    exact mul_le_mul_of_nonneg_left
      (operatorRemainder_norm_le (output R) (fitted R) (budget R) hRemainder.1 hRemainder.2) hR

/-- Cauchy–Schwarz transfers an error in the operator output to its
expectation over all density columns. -/
theorem operatorMoment_approximation (E : Spectrum H) (ρ : State H)
    (output expected : lp (fun _ : ℕ => H.E) 2)
    (hgraph : ∀ i, Graph E.operator (ρ.vec i) (output i))
    (hpositive : E.nonnegative) :
    Integrable id (Measure.sum fun i => E.law (ρ.vec i)) ∧
      |(∫ e, e ∂(Measure.sum fun i => E.law (ρ.vec i))) -
        (∑' i, ⟪ρ.vec i, expected i⟫_ℂ).re| ≤ ‖output - expected‖ := by
  let input : lp (fun _ : ℕ => H.E) 2 :=
    ⟨ρ.vec, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
      (by simpa using ρ.trace_one.summable)⟩
  have hnorm : ‖input‖ = 1 := by
    have hs := (sum_normSq input).symm.trans ρ.trace_one.tsum_eq
    nlinarith [norm_nonneg input]
  have hI : Integrable (fun e : ℝ => e) (Measure.sum fun i => E.law (ρ.vec i)) := by
    rw [integrable_sum_measure_iff]
    refine ⟨fun i => QG.Spectral.firstMoment (hgraph i), ?_⟩
    refine ((lp.summable_inner (𝕜 := ℂ) input output).map Complex.reCLM Complex.reCLM.continuous).congr fun i => ?_
    change (⟪ρ.vec i, output i⟫_ℂ).re = _
    exact (QG.Spectral.operatorPair (hgraph i)).trans
      (integral_congr_ae ((positiveAE hpositive (ρ.vec i)).mono fun e he =>
        (Real.norm_of_nonneg he).symm))
  refine ⟨hI, ?_⟩
  rw [integral_sum_measure hI]
  simp_rw [← QG.Spectral.operatorPair (hgraph _)]
  change |(∑' i, (⟪input i, output i⟫_ℂ).re) - (∑' i, ⟪input i, expected i⟫_ℂ).re| ≤ _
  rw [show (∑' i, (⟪input i, output i⟫_ℂ).re) = (∑' i, ⟪input i, output i⟫_ℂ).re from
      (Complex.reCLM.map_tsum (lp.summable_inner (𝕜 := ℂ) input output)).symm]
  rw [← lp.inner_eq_tsum, ← lp.inner_eq_tsum, ← Complex.sub_re, ← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans (by simpa only [hnorm, one_mul] using
    (norm_inner_le_norm (𝕜 := ℂ) input (output - expected)))


/-- The loaded and fresh normalized operator expansions can be compared before
taking the limit. The load has the opposite sign in the contract's error. -/
theorem calibration_energyError_of_operator_expansion
    {c : Constants} {x : Realized c} {w : Field x}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (T : Control p w A a n)
    (loaded fittedLoaded : ℝ → lp (fun _ : ℕ => x.H.E) 2)
    (reference fittedReference : ℝ → x.H.E)
    (hgraph : ∀ᶠ R in atTop,
      (∀ i, Graph x.D.energy.operator ((T.ρ R).vec i) (loaded R i)) ∧
      Graph x.D.energy.operator (fresh w R (A.y a)) (reference R))
    (hloaded : Tendsto (fun R => R * ‖loaded R - fittedLoaded R‖) atTop (𝓝 0))
    (hfresh : Tendsto (fun R => R * ‖reference R - fittedReference R‖) atTop (𝓝 0))
    (hfit : Tendsto (fun R => R *
      ((∑' i, ⟪(T.ρ R).vec i, fittedLoaded R i⟫_ℂ).re -
        (⟪fresh w R (A.y a), fittedReference R⟫_ℂ).re)) atTop
      (𝓝 (c.mass * (multiplier T.diff T.mass * T.mass.energy (A.y a) +
        T.diff.contract T.mass.hessian / 2))))
    (hbranch : 0 < T.mass.energy (A.y a) ∨ ∀ i, T.diff.weight i = 0) :
    (∀ᶠ R in atTop, Integrable id (moments (T.ρ R) x.D.energy) ∧
      fresh w R (A.y a) ∈ x.D.energy.root.domain) ∧
      Tendsto (energyError T) atTop (𝓝 0) := by
  have hpositive : x.D.energy.nonnegative := by
    apply QG.Spectral.operatorNonnegative
    intro u v h
    rw [QG.Spectral.operatorPair h, realized_energy_law x u]
    have hp := (QG.Boson.freeOrbit x.F c.quantum).positive
    exact integral_nonneg_of_ae (positiveAE hp (x.energyMap u))
  let approx (R : ℝ) := R *
    ((⟪fresh w R (A.y a), fittedReference R⟫_ℂ).re -
      (∑' i, ⟪(T.ρ R).vec i, fittedLoaded R i⟫_ℂ).re)
  have hcancel : multiplier T.diff T.mass * T.mass.energy (A.y a) +
      T.diff.contract T.mass.hessian / 2 = 0 := by
    rcases hbranch with hp | hz
    · exact energyCancellation T.diff T.mass hp
    · simp [blank T.diff T.mass hz, Difference.contract, hz]
  have hap : Tendsto approx atTop (𝓝 0) := by
    rw [hcancel, mul_zero] at hfit
    have hn := hfit.neg
    rw [neg_zero] at hn
    convert hn using 1
    ext R
    dsimp only [approx]
    ring
  refine ⟨hgraph.mono fun R h => ⟨(operatorMoment_approximation x.D.energy (T.ρ R)
    (loaded R) (fittedLoaded R) h.1 hpositive).1,
      QG.Spectral.operatorToRoot hpositive h.2.choose⟩, ?_⟩
  have hdiff : Tendsto (fun R => energyError T R - approx R) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [add_zero] using hfresh.add hloaded)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hgraph] with R hR h
    have hl := (operatorMoment_approximation x.D.energy (T.ρ R)
      (loaded R) (fittedLoaded R) h.1 hpositive).2
    let u := fresh w R (A.y a)
    have hu : ‖u‖ = 1 := by
      rw [show u = w.W (R • dilate (length c R) (toAmp units (A.y a))) x.o from rfl,
        LinearIsometryEquiv.norm_map]
      exact QG.Cutoffs.vacuumNorm x.D
    have hf : |(rawMean x.D.energy u) - (⟪u, fittedReference R⟫_ℂ).re| ≤
        ‖reference R - fittedReference R‖ := by
      change |(∫ e, e ∂x.D.energy.law u) - (⟪u, fittedReference R⟫_ℂ).re| ≤ _
      rw [← QG.Spectral.operatorPair h.2, ← Complex.sub_re, ← inner_sub_right]
      exact (Complex.abs_re_le_norm _).trans (by simpa only [hu, one_mul] using
        (norm_inner_le_norm (𝕜 := ℂ) u (reference R - fittedReference R)))
    let F := firstMoment (moments (T.ρ R) x.D.energy) id
    let G := (∑' i, ⟪(T.ρ R).vec i, fittedLoaded R i⟫_ℂ).re
    change |F - G| ≤ _ at hl
    let B := rawMean x.D.energy u
    let C := (⟪u, fittedReference R⟫_ℂ).re
    change |B - C| ≤ _ at hf
    rw [Real.norm_eq_abs]
    change |R * (B - F) - R * (C - G)| ≤ _
    rw [show R * (B - F) - R * (C - G) = R * ((B - C) - (F - G)) by ring,
      abs_mul, abs_of_nonneg hR, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hf hl)) hR
  simpa only [sub_add_cancel, add_zero] using hdiff.add hap

end QG.Scalar.Geometry.PriorGaussian

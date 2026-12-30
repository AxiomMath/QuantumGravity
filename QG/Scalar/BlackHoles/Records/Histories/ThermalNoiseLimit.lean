import QG.Scalar.BlackHoles.Records.Histories.ThermalNoiseGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Integral covariance and the weak limit for the transported stopped noise. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical Topology Interval RealInnerProductSpace Matrix

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

private theorem noisePeriod_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

private theorem covarianceModal_summable (d : Mesh) (F : Barrier) (A B : ℝ)
    {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : a ≤ x) (i : ModeIndex) :
    Summable (thermalProjectedCovarianceModal d F A B x i) := by
  obtain ⟨C, hC, ρ, hρ, h⟩ := thermalProjectedCovarianceModal_decay d ha A B
  have hg := (summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left (C * ρ)
  exact hg.of_nonneg_of_le (fun j => (h F i j hx).1) (fun j => by
    rw [mul_assoc, mul_comm ρ, ← pow_succ]
    exact (h F i j hx).2)

private theorem covarianceRate_continuousOn (d : Mesh) (F : Barrier) (A B : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn (thermalProjectedCovarianceRate d F A B) (Ici a) := by
  obtain ⟨C, hC, ρ, hρ, h⟩ := thermalProjectedCovarianceModal_decay d ha A B
  unfold thermalProjectedCovarianceRate
  refine ContinuousOn.div_const (continuousOn_finsetSum _ fun i _ => ?_) _
  refine continuousOn_tsum (u := fun j : ℕ => (C * ρ) * ρ ^ j)
    (fun j => (thermalProjectedCovarianceModal_continuousOn d F A B i j).mono
      (fun _ hx => ha.trans_le hx))
    ((summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left _) ?_
  intro j x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (h F i j hx).1]
  rw [mul_assoc, mul_comm ρ, ← pow_succ]
  exact (h F i j hx).2

private theorem covarianceRate_expand (d : Mesh) (F : Barrier) (A B : ℝ)
    {x : ℝ} (hx : 0 < x) :
    thermalProjectedCovarianceRate d F A B x =
      (A ^ 2 - A * B) * thermalProjectedCovarianceRate d F 1 0 x +
      (B ^ 2 - A * B) * thermalProjectedCovarianceRate d F 0 1 x +
      (A * B) * thermalProjectedCovarianceRate d F 1 1 x := by
  unfold thermalProjectedCovarianceRate
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := fun a b => thermalProjectedCovarianceModal d F a b x i
  have hs (a b : ℝ) : Summable (f a b) := covarianceModal_summable d F a b hx le_rfl i
  change (∑' j, f A B j) = _
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((hs 1 0).mul_left _).tsum_add ((hs 0 1).mul_left _),
    ← (((hs 1 0).mul_left _).add ((hs 0 1).mul_left _)).tsum_add ((hs 1 1).mul_left _)]
  congr 1
  funext j
  dsimp only [f, thermalProjectedCovarianceModal]
  ring

/-- The covariance rate evaluated at a starting mass, with the tested row
transported from a possibly different completion mass to the terminal mass. -/
def thermalNoiseCovarianceKernel (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    (terminal completion start : ℝ) : ℝ :=
  thermalProjectedCovarianceRate d F
    (row 0 * (drift d F terminal / drift d F completion) +
      row 1 * ((production d F completion - production d F terminal) / drift d F completion))
    (row 1) start

private theorem covarianceKernel_continuousOn (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => thermalNoiseCovarianceKernel d F row p.1 p.2.1 p.2.2)
      (Ici a ×ˢ Ici a ×ˢ Ici a) := by
  let s := Ici a ×ˢ Ici a ×ˢ Ici a
  have hx (p : ℝ × ℝ × ℝ) (hp : p ∈ s) : 0 < p.1 := ha.trans_le hp.1
  have hy (p : ℝ × ℝ × ℝ) (hp : p ∈ s) : 0 < p.2.1 := ha.trans_le hp.2.1
  have hdx := (drift_continuousOn d F).comp continuous_fst.continuousOn hx
  have hdy := (drift_continuousOn d F).comp
    (continuous_fst.comp continuous_snd).continuousOn hy
  have hpx := (production_continuousOn d F).comp continuous_fst.continuousOn hx
  have hpy := (production_continuousOn d F).comp
    (continuous_fst.comp continuous_snd).continuousOn hy
  have hn (p : ℝ × ℝ × ℝ) (hp : p ∈ s) : drift d F p.2.1 ≠ 0 := (drift_pos d F (hy p hp)).ne'
  let A := fun p : ℝ × ℝ × ℝ => row 0 * (drift d F p.1 / drift d F p.2.1) +
    row 1 * ((production d F p.2.1 - production d F p.1) / drift d F p.2.1)
  have hA : ContinuousOn A s := (continuousOn_const.mul (hdx.div hdy hn)).add
    (continuousOn_const.mul ((hpy.sub hpx).div hdy hn))
  have hV (u v : ℝ) :
      ContinuousOn (fun p : ℝ × ℝ × ℝ => thermalProjectedCovarianceRate d F u v p.2.2) s :=
    (covarianceRate_continuousOn d F u v ha).comp
      (continuous_snd.comp continuous_snd).continuousOn (fun _ hp => hp.2.2)
  have hB : ContinuousOn (fun _ : ℝ × ℝ × ℝ => row 1) s := continuousOn_const
  have hAB := hA.mul hB
  refine ((((hA.pow 2).sub hAB).mul (hV 1 0)).add
    (((hB.pow 2).sub hAB).mul (hV 0 1))).add (hAB.mul (hV 1 1)) |>.congr ?_
  intro p hp
  exact covarianceRate_expand d F (A p) (row 1) (ha.trans_le hp.2.2)

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem covarianceKernel_round (row : Fin 2 → ℝ) (y : ℝ)
    (r : Fin t.rounds) :
    thermalProjectedCovarianceRate d F (thermalNoiseRoundTransportRow t row y r 0)
      (thermalNoiseRoundTransportRow t row y r 1) (thermalNoiseRoundReferenceMass t r) =
    thermalNoiseCovarianceKernel d F row (t.flow y)
      (t.flow (thermalPrefixDate t (t.slots * (r.val + 1))))
      (t.flow (thermalPrefixDate t (t.slots * r.val))) := by
  simp [thermalNoiseCovarianceKernel, thermalNoiseRoundTransportRow, thermalNoiseTransport,
    thermalNoiseRoundReferenceMass, Fin.sum_univ_two]

/-- The projected covariance of the thermal noise transported to the terminal
date, integrated over the actual live schedule. -/
def thermalNoiseCovarianceIntegral (row : Fin 2 → ℝ) (terminal : ℝ) : ℝ :=
  ∫ z in (120 : ℝ)..terminal,
    thermalNoiseCovarianceKernel d F row (t.flow terminal) (t.flow z) (t.flow z)


/-- The complete-round covariance sums converge to the projected covariance
integrals uniformly over live prefixes with bounded initial mass and a
quadratic round count, at fixed mesh, barrier and tested direction. -/
theorem thermalNoiseDeterministicVariance_integral_uniform (d : Mesh) (F : Barrier)
    {M H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (row : Fin 2 → ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {n : ℕ} (hn : n ≤ t.rounds), thermalPrefixDate t (t.slots * n) ≤ t.endDate →
      let y := thermalPrefixDate t (t.slots * n)
      let V := thermalNoiseRoundTransportRow t row y
      |thermalNoiseDeterministicVariance t hn (fun r => V r 0) (fun r => V r 1)
        (thermalNoiseRoundReferenceMass t) - thermalNoiseCovarianceIntegral t row y| ≤ ε := by
  let K := fun p : ℝ × ℝ × ℝ =>
    thermalNoiseCovarianceKernel d F row p.1 p.2.1 p.2.2
  let S : Set (ℝ × ℝ × ℝ) := Icc d.θ M ×ˢ Icc d.θ M ×ˢ Icc d.θ M
  have hθ := d.positive.2.2.2.1.1
  have hK : ContinuousOn K S := (covarianceKernel_continuousOn d F row hθ).mono
    (fun _ hp => ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩)
  let η := ε / (H * τ₀ d)
  have hτ := noisePeriod_pos d
  have hη : 0 < η := div_pos hε (mul_pos hH hτ)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hK)
    η hη
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((drift_continuousOn d F).mono (show Icc d.θ M ⊆ Ioi 0 from fun _ hx => hθ.trans_le hx.1))
  let C := max C₀ 1
  have hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C := fun x hx =>
    (show |drift d F x| ≤ C₀ by simpa only [Real.norm_eq_abs] using hC₀ x hx).trans (le_max_left C₀ 1)
  have hCpos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall : ∀ᶠ R : ℝ in atTop, C * (τ₀ d / R ^ 2) < δ := by
    apply (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))).eventually_lt (g := fun _ => δ)
        tendsto_const_nhds
    simpa using hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with R hR hstep
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround n hn hdate
  let T (r : ℕ) := thermalPrefixDate t (t.slots * r)
  let y := T n
  let step := τ₀ d / R ^ 2
  have hstep₀ : 0 ≤ step := div_nonneg hτ.le (sq_nonneg R)
  have hmono : Monotone T := fun _ _ h =>
    thermalPrefixDate_monotone t hR (Nat.mul_le_mul_left _ h)
  have htime (r : ℕ) (hr : r ≤ n) : T r ∈ Icc 120 t.endDate :=
    thermalPrefixDate_mem t hR (Nat.mul_le_mul_left _ hr) hdate
  have hT₀ : T 0 = 120 := by simp [T, thermalPrefixDate]
  let f (z : ℝ) := K (t.flow y, t.flow z, t.flow z)
  have hflow : ContinuousOn t.flow (Icc 120 t.endDate) :=
    fun z hz => (t.solution.2.2.2 z hz).2.continuousWithinAt
  have hf : ContinuousOn f (Icc 120 t.endDate) :=
    hK.comp (continuousOn_const.prodMk (hflow.prodMk hflow)) (fun z hz =>
      ⟨scheduleFlow_mem_massInterval t hcap (htime n le_rfl),
        scheduleFlow_mem_massInterval t hcap hz, scheduleFlow_mem_massInterval t hcap hz⟩)
  have hi (r : ℕ) (hr : r < n) : IntervalIntegrable f volume (T r) (T (r + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hmono (Nat.le_succ r))]
    exact hf.mono (Icc_subset_Icc (htime r hr.le).1 (htime _ (Nat.succ_le_of_lt hr)).2)
  have herr (r : ℕ) (hr : r < n) :
      |step * K (t.flow y, t.flow (T (r + 1)), t.flow (T r)) -
         (∫ z in T r..T (r + 1), f z)| ≤ η * step := by
    let k := K (t.flow y, t.flow (T (r + 1)), t.flow (T r))
    have ha := htime r hr.le
    have hb := htime _ (Nat.succ_le_of_lt hr)
    have hab := hmono (Nat.le_succ r)
    have hd : T (r + 1) - T r = step := thermalPrefixDate_step t r
    have hpoint (z : ℝ) (hz : z ∈ Ι (T r) (T (r + 1))) : ‖k - f z‖ ≤ η := by
      rw [uIoc_of_le hab] at hz
      have hc : z ∈ Icc 120 t.endDate := ⟨ha.1.trans hz.1.le, hz.2.trans hb.2⟩
      have hp₁ : (t.flow y, t.flow (T (r + 1)), t.flow (T r)) ∈ S :=
        ⟨scheduleFlow_mem_massInterval t hcap (htime n le_rfl),
          scheduleFlow_mem_massInterval t hcap hb, scheduleFlow_mem_massInterval t hcap ha⟩
      have hp₂ : (t.flow y, t.flow z, t.flow z) ∈ S :=
        ⟨scheduleFlow_mem_massInterval t hcap (htime n le_rfl),
          scheduleFlow_mem_massInterval t hcap hc, scheduleFlow_mem_massInterval t hcap hc⟩
      have hdist : dist (t.flow y, t.flow (T (r + 1)), t.flow (T r))
          (t.flow y, t.flow z, t.flow z) < δ := by
        simp only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq]
        refine ⟨hδ, ?_, ?_⟩
        · have hh := scheduleFlow_abs_sub_le t hcap hC hc hb
          rw [abs_of_nonneg (sub_nonneg.mpr hz.2)] at hh
          exact (hh.trans (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hCpos.le)).trans_lt hstep
        · rw [abs_sub_comm (t.flow (T r)) (t.flow z)]
          have hh := scheduleFlow_abs_sub_le t hcap hC ha hc
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)] at hh
          exact (hh.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hCpos.le)).trans_lt hstep
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hmod _ hp₁ _ hp₂ hdist).le
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi r hr),
      intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab), hd, mul_comm η step] at hbnd
    exact hbnd.trans_eq (mul_comm step η)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := T) hi
  have hcov :
      thermalNoiseDeterministicVariance t hn
        (fun r => thermalNoiseRoundTransportRow t row y r 0)
        (fun r => thermalNoiseRoundTransportRow t row y r 1)
        (thermalNoiseRoundReferenceMass t) =
      ∑ r ∈ Finset.range n, step * K (t.flow y, t.flow (T (r + 1)), t.flow (T r)) := by
    unfold thermalNoiseDeterministicVariance
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [covarianceKernel_round]
    simp only [Fin.val_castLE, step, T, K]
    ring
  change |_ - thermalNoiseCovarianceIntegral t row y| ≤ ε
  rw [hcov, thermalNoiseCovarianceIntegral, ← hT₀]
  change |_ - (∫ z in T 0..T n, f z)| ≤ ε
  rw [← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Finset.range n, η * step :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
        herr r (Finset.mem_range.mp hr))
    _ = η * τ₀ d * ((n : ℝ) / R ^ 2) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, step]
      ring
    _ ≤ η * τ₀ d * H := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hη.le hτ.le)
      exact (div_le_iff₀ (sq_pos_of_pos hR)).mpr ((Nat.cast_le.mpr hn).trans hround)
    _ = ε := by dsimp only [η]; field_simp


def thermalNoiseCovarianceMassDensity (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    (terminal x : ℝ) : ℝ :=
  thermalNoiseCovarianceKernel d F row (max d.θ terminal) (max d.θ x) (max d.θ x) /
    drift d F (max d.θ x)

theorem thermalNoiseCovarianceMassDensity_continuous (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ) :
    Continuous (Function.uncurry (thermalNoiseCovarianceMassDensity d F row)) := by
  have hθ := d.positive.2.2.2.1.1
  have hx : Continuous (fun p : ℝ × ℝ => max d.θ p.1) :=
    continuous_const.max continuous_fst
  have hz : Continuous (fun p : ℝ × ℝ => max d.θ p.2) :=
    continuous_const.max continuous_snd
  have hd := (drift_continuousOn d F).comp_continuous hz (fun _ => hθ.trans_le (le_max_left _ _))
  refine ((covarianceKernel_continuousOn d F row hθ).comp_continuous
    (hx.prodMk (hz.prodMk hz)) ?_).div hd
    (fun p => (drift_pos d F (hθ.trans_le (le_max_left d.θ p.2))).ne')
  intro p
  exact ⟨le_max_left d.θ p.1, le_max_left d.θ p.2, le_max_left d.θ p.2⟩

/-- The transported covariance expressed in normalized mass, with elapsed
time replaced by inverse drift. The two arguments are the terminal and initial masses. -/
def thermalNoiseCovarianceMass (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    (terminal initial : ℝ) : ℝ :=
  ∫ x in terminal..initial, thermalNoiseCovarianceMassDensity d F row terminal x

private theorem continuous_interval_between {k : ℝ → ℝ → ℝ}
    (hk : Continuous (Function.uncurry k)) :
    Continuous (fun p : ℝ × ℝ => ∫ x in p.1..p.2, k p.1 x) := by
  let f (p : ℝ × ℝ) := k p.1
  have hf : Continuous f.uncurry := by
    change Continuous (Function.uncurry k ∘ fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
    exact hk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf continuous_snd
  have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf continuous_fst
  refine (h₁.sub h₂).congr fun p => ?_
  have hi : Continuous (k p.1) := by
    change Continuous (Function.uncurry k ∘ fun x : ℝ => (p.1, x))
    exact hk.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_interval_sub_left
    (hi.intervalIntegrable 0 p.2) (hi.intervalIntegrable 0 p.1)

/-- The projected covariance depends continuously on the terminal and initial masses. -/
theorem thermalNoiseCovarianceMass_continuous (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ) :
    Continuous (Function.uncurry (thermalNoiseCovarianceMass d F row)) :=
  continuous_interval_between (thermalNoiseCovarianceMassDensity_continuous d F row)

set_option maxHeartbeats 1600000 in
/-- The time integral on a live schedule equals the inverse-drift integral
between its terminal and initial normalized masses. -/
theorem thermalNoiseCovarianceIntegral_eq_mass (row : Fin 2 → ℝ) {y : ℝ}
    (hy : y ∈ Icc 120 t.endDate) :
    thermalNoiseCovarianceIntegral t row y =
      thermalNoiseCovarianceMass d F row (t.flow y) (massLevel d R s₀ / R) := by
  let g := thermalNoiseCovarianceMassDensity d F row (t.flow y)
  have hθ := d.positive.2.2.2.1.1
  have hsub : uIcc (120 : ℝ) y ⊆ Icc 120 t.endDate := by
    rw [uIcc_of_le hy.1]
    exact Icc_subset_Icc le_rfl hy.2
  have hf : ContinuousOn t.flow (uIcc 120 y) :=
    fun x hx => ((t.solution.2.2.2 x (hsub hx)).2.continuousWithinAt).mono hsub
  have hfd : ContinuousOn (fun z => -drift d F (t.flow z)) (uIcc 120 y) :=
    ((drift_continuousOn d F).comp hf (fun x hx => hθ.trans_le
      (t.solution.2.2.2 x (hsub hx)).1)).neg
  have hgd : Continuous g := by
    change Continuous (Function.uncurry (thermalNoiseCovarianceMassDensity d F row) ∘
      fun x : ℝ => (t.flow y, x))
    exact (thermalNoiseCovarianceMassDensity_continuous d F row).comp
      (continuous_const.prodMk continuous_id)
  have hderiv (x : ℝ) (hx : x ∈ Ioo (min 120 y) (max 120 y)) :
      HasDerivWithinAt t.flow (-drift d F (t.flow x)) (Ioi x) x := by
    have hx₀ : x ∈ Ioo (120 : ℝ) t.endDate := by
      rw [min_eq_left hy.1, max_eq_right hy.1] at hx
      exact ⟨hx.1, hx.2.trans_le hy.2⟩
    exact (((t.solution.2.2.2 x ⟨hx₀.1.le, hx₀.2.le⟩).2).hasDerivAt
      (Icc_mem_nhds hx₀.1 hx₀.2)).hasDerivWithinAt
  have hsubst := intervalIntegral.integral_comp_mul_deriv'' (f := t.flow) (g := g)
    (f' := fun z => -drift d F (t.flow z)) hf hderiv hfd hgd.continuousOn
  have hreg := intervalIntegral.integral_congr (μ := volume) (a := (120 : ℝ)) (b := y)
        (f := fun z => (g ∘ t.flow) z * -drift d F (t.flow z))
        (g := fun z => -thermalNoiseCovarianceKernel d F row (t.flow y) (t.flow z) (t.flow z))
        (fun z hz => by
          have hm := (t.solution.2.2.2 z (hsub hz)).1
          have hterm := (t.solution.2.2.2 y hy).1
          have hd := (drift_pos d F (hθ.trans_le hm)).ne'
          simp only [Function.comp_apply, g, thermalNoiseCovarianceMassDensity, max_eq_right hm,
            max_eq_right hterm, mul_neg]
          rw [div_mul_cancel₀ _ hd])
  rw [hreg, intervalIntegral.integral_neg] at hsubst
  rw [intervalIntegral.integral_symm (f := g) (t.flow y) (t.flow 120)] at hsubst
  simpa only [g, thermalNoiseCovarianceIntegral, thermalNoiseCovarianceMass, t.solution.2.1]
    using neg_injective hsubst

/-- The actual transported stopped noise in mass and surprisal coordinates. -/
def thermalNoisePropagatedPair {n : ℕ} (hn : n ≤ t.rounds) (a : ℝ) (π : Path t) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => thermalNoisePropagatedProjection t hn a
    (fun j => if i = j then 1 else 0) π)

private theorem roundCentered_linear (A B c e : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (π : Path t) :
    thermalRoundCenteredProjection t (A + c) (B + e) live r Finset.univ π =
      thermalRoundCenteredProjection t A B live r Finset.univ π +
      thermalRoundCenteredProjection t c e live r Finset.univ π := by
  simp only [thermalRoundCenteredProjection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [thermalRoundCenteredContact]
  split_ifs <;> simp only [contactCentered, contactCovarianceIncrement, add_mul, mul_add,
    Finset.sum_add_distrib, zero_add]
  ring

private theorem roundCentered_mul (A B c : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (π : Path t) :
    thermalRoundCenteredProjection t (c * A) (c * B) live r Finset.univ π =
      c * thermalRoundCenteredProjection t A B live r Finset.univ π := by
  simp only [thermalRoundCenteredProjection, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [thermalRoundCenteredContact]
  split_ifs
  · have h (u : t.Port) (s : ℕ) (j : Fin (s₀ + 1)) :
        contactCovarianceIncrement t (c * A) (c * B) u s j =
          c * contactCovarianceIncrement t A B u s j := by
      unfold contactCovarianceIncrement
      ring
    simp only [contactCentered, h]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [mul_zero]

/-- Testing the two-dimensional stopped noise gives the existing projection
for every fixed row. -/
theorem thermalNoisePropagatedPair_inner {n : ℕ} (hn : n ≤ t.rounds) (a : ℝ)
    (π : Path t) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪thermalNoisePropagatedPair t hn a π, v⟫ =
      thermalNoisePropagatedProjection t hn a (fun i => v i) π := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, thermalNoisePropagatedPair]
  change v 0 * _ + v 1 * _ = _
  simp only [thermalNoisePropagatedProjection, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [thermalNoiseRoundTransportRow, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, ite_eq_right h01, ite_eq_right h10, zero_mul, one_mul, add_zero, zero_add]
  rw [roundCentered_linear, roundCentered_mul, roundCentered_mul, add_div]
  simp only [mul_div_assoc]

/-- The actual finite law of the stopped propagated pair under the path probabilities. -/
def thermalNoisePropagatedLaw (hR : 0 < R) {n : ℕ} (hn : n ≤ t.rounds) (a : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨∑ π : Path t, ENNReal.ofReal (probability t π) •
    Measure.dirac (thermalNoisePropagatedPair t hn a π), ⟨by
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => path_probability_nonneg t hR π),
      path_probability_sum t hR, ENNReal.ofReal_one]⟩⟩

/-- The Lévy test of the actual two-dimensional finite law is the weighted
path sum already controlled by the stopped contact martingale. -/
theorem thermalNoisePropagatedLaw_charFun (hR : 0 < R) {n : ℕ} (hn : n ≤ t.rounds)
    (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    charFun (thermalNoisePropagatedLaw t hR hn a) v =
      ∑ π : Path t, (probability t π : ℂ) *
        Complex.exp ((thermalNoisePropagatedProjection t hn a (fun i => v i) π : ℂ) * Complex.I) := by
  rw [charFun_apply]
  change (∫ x, Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I) ∂
    (∑ π : Path t, ENNReal.ofReal (probability t π) •
      Measure.dirac (thermalNoisePropagatedPair t hn a π))) = _
  rw [integral_finsetSum_measure (fun π _ => (integrable_dirac (by simp)).smul_measure (by simp))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (path_probability_nonneg t hR π),
    thermalNoisePropagatedPair_inner, Complex.real_smul]


open ProbabilityTheory

private theorem thermalNoiseCovarianceMassDensity_expand (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    (terminal x : ℝ) :
    thermalNoiseCovarianceMassDensity d F row terminal x =
      (row 0 ^ 2 - row 0 * row 1) * thermalNoiseCovarianceMassDensity d F ![1, 0] terminal x +
      (row 1 ^ 2 - row 0 * row 1) * thermalNoiseCovarianceMassDensity d F ![0, 1] terminal x +
      (row 0 * row 1) * thermalNoiseCovarianceMassDensity d F ![1, 1] terminal x := by
  have hx := d.positive.2.2.2.1.1.trans_le (le_max_left d.θ x)
  let q (A B : ℝ) := thermalProjectedCovarianceRate d F A B (max d.θ x)
  let D := drift d F (max d.θ x)
  let X := drift d F (max d.θ terminal) / D
  let Y := (production d F (max d.θ x) - production d F (max d.θ terminal)) / D
  let P (A B : ℝ) := (A ^ 2 - A * B) * q 1 0 + (B ^ 2 - A * B) * q 0 1 + (A * B) * q 1 1
  have hp (A B : ℝ) : q A B = P A B := covarianceRate_expand d F A B hx
  simp only [thermalNoiseCovarianceMassDensity, thermalNoiseCovarianceKernel, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
  change q (row 0 * X + row 1 * Y) (row 1) / D =
    (row 0 ^ 2 - row 0 * row 1) * (q X 0 / D) +
    (row 1 ^ 2 - row 0 * row 1) * (q Y 1 / D) +
    (row 0 * row 1) * (q (X + Y) 1 / D)
  rw [hp (row 0 * X + row 1 * Y) (row 1), hp X 0, hp Y 1, hp (X + Y) 1]
  dsimp only [P]
  ring

theorem thermalNoiseCovarianceMassDensity_nonneg (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    (terminal x : ℝ) : 0 ≤ thermalNoiseCovarianceMassDensity d F row terminal x := by
  have hx := d.positive.2.2.2.1.1.trans_le (le_max_left d.θ x)
  unfold thermalNoiseCovarianceMassDensity thermalNoiseCovarianceKernel thermalProjectedCovarianceRate
  refine div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => tsum_nonneg fun j => ?_)
    (noisePeriod_pos d).le) (drift_pos d F hx).le
  have hn := nThermal_pos d F hx i j
  unfold thermalProjectedCovarianceModal
  positivity

private theorem integral_linear_combo (f g h : ℝ → ℝ) (A B C lo hi : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    (∫ x in lo..hi, A * f x + B * g x + C * h x) =
      A * (∫ x in lo..hi, f x) + B * (∫ x in lo..hi, g x) + C * (∫ x in lo..hi, h x) := by
  have h₁ := (hf.const_mul A).intervalIntegrable (μ := volume) lo hi
  have h₂ := (hg.const_mul B).intervalIntegrable (μ := volume) lo hi
  have h₃ := (hh.const_mul C).intervalIntegrable (μ := volume) lo hi
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1600000 in
private theorem covarianceMass_expand (d : Mesh) (F : Barrier) (row : Fin 2 → ℝ)
    (terminal initial : ℝ) :
    thermalNoiseCovarianceMass d F row terminal initial =
      (row 0 ^ 2 - row 0 * row 1) * thermalNoiseCovarianceMass d F ![1, 0] terminal initial +
      (row 1 ^ 2 - row 0 * row 1) * thermalNoiseCovarianceMass d F ![0, 1] terminal initial +
      (row 0 * row 1) * thermalNoiseCovarianceMass d F ![1, 1] terminal initial := by
  have hcont (v : Fin 2 → ℝ) : Continuous (thermalNoiseCovarianceMassDensity d F v terminal) := by
    change Continuous (Function.uncurry (thermalNoiseCovarianceMassDensity d F v) ∘
      fun x : ℝ => (terminal, x))
    exact (thermalNoiseCovarianceMassDensity_continuous d F v).comp
      (continuous_const.prodMk continuous_id)
  unfold thermalNoiseCovarianceMass
  calc
    _ = ∫ x in terminal..initial,
        (row 0 ^ 2 - row 0 * row 1) * thermalNoiseCovarianceMassDensity d F ![1, 0] terminal x +
        (row 1 ^ 2 - row 0 * row 1) * thermalNoiseCovarianceMassDensity d F ![0, 1] terminal x +
        (row 0 * row 1) * thermalNoiseCovarianceMassDensity d F ![1, 1] terminal x :=
      intervalIntegral.integral_congr (fun x _ => thermalNoiseCovarianceMassDensity_expand d F row terminal x)
    _ = _ := integral_linear_combo _ _ _ _ _ _ _ _ (hcont _) (hcont _) (hcont _)

/-- The covariance matrix of the stopped transported pair as a function of
the terminal and initial normalized masses. -/
def thermalNoiseCovarianceMatrix (d : Mesh) (F : Barrier)
    (terminal initial : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let V := fun row => thermalNoiseCovarianceMass d F row terminal initial
  let cross := (V ![1, 1] - V ![1, 0] - V ![0, 1]) / 2
  !![V (![1, 0]), cross; cross, V (![0, 1])]

/-- The integral of each projected covariance is the quadratic form of the
same two-dimensional covariance matrix. -/
theorem thermalNoiseCovarianceMatrix_project (d : Mesh) (F : Barrier)
    (terminal initial : ℝ) (row : Fin 2 → ℝ) :
    row ⬝ᵥ (thermalNoiseCovarianceMatrix d F terminal initial *ᵥ row) =
      thermalNoiseCovarianceMass d F row terminal initial := by
  rw [covarianceMass_expand d F row terminal initial]
  simp only [thermalNoiseCovarianceMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  ring

/-- The mass-integrated covariance is positive semidefinite on the physical
ordering of the mass endpoints. -/
theorem thermalNoiseCovarianceMatrix_posSemidef (d : Mesh) (F : Barrier)
    {terminal initial : ℝ} (h : terminal ≤ initial) :
    (thermalNoiseCovarianceMatrix d F terminal initial).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro row
    rw [star_trivial, thermalNoiseCovarianceMatrix_project]
    exact intervalIntegral.integral_nonneg h (fun x _ => thermalNoiseCovarianceMassDensity_nonneg d F row terminal x)

/-- Along a sequence of live complete prefixes with converging initial and
terminal masses, the actual stopped transported pair converges weakly to the
centered Gaussian with the integrated thermal covariance at those masses. -/
theorem thermalNoisePropagatedLaw_tendsto (d : Mesh) (F : Barrier)
    {a b M H : ℝ} (ha : 0 < a) (hab : a < b) (hM : d.θ ≤ M) (hH : 0 < H)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k)) (n : ℕ → ℕ)
    (hn : ∀ k, n k ≤ (t k).rounds)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hround : ∀ k, ((t k).rounds : ℝ) ≤ H * scale k ^ 2)
    (hdate : ∀ k, thermalPrefixDate (t k) ((t k).slots * n k) ≤ (t k).endDate)
    (hterminal : ∀ k, b ≤ (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k)))
    {terminal initial : ℝ}
    (hterm : Tendsto (fun k => (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k)))
      atTop (𝓝 terminal))
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial)) :
    Tendsto (fun k => thermalNoisePropagatedLaw (t k) (hpos k) (hn k) a) atTop
      (𝓝 (⟨multivariateGaussian 0 (thermalNoiseCovarianceMatrix d F terminal initial),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) := by
  let y (k : ℕ) := thermalPrefixDate (t k) ((t k).slots * n k)
  have hy (k : ℕ) : y k ∈ Icc 120 (t k).endDate :=
    thermalPrefixDate_mem (t k) (hpos k) le_rfl (hdate k)
  have hle : terminal ≤ initial := le_of_tendsto_of_tendsto hterm hinit
    (Eventually.of_forall fun k => by
      change (t k).flow (y k) ≤ massLevel d (scale k) (s k) / scale k
      rw [← (t k).solution.2.1]
      exact scheduleFlow_antitoneOn (t k) ⟨le_rfl, (t k).solution.1.le⟩ (hy k) (hy k).1)
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro v
  let row : Fin 2 → ℝ := fun i => v i
  let V (k : ℕ) := thermalNoiseRoundTransportRow (t k) row (y k)
  let D (k : ℕ) := thermalNoiseDeterministicVariance (t k) (hn k)
    (fun r => V k r 0) (fun r => V k r 1) (thermalNoiseRoundReferenceMass (t k))
  let C := thermalNoiseCovarianceMass d F row terminal initial
  have hI : Tendsto (fun k => thermalNoiseCovarianceIntegral (t k) row (y k)) atTop (𝓝 C) := by
    have hh := ((thermalNoiseCovarianceMass_continuous d F row).tendsto (terminal, initial)).comp
      (hterm.prodMk_nhds hinit)
    change Tendsto (fun k => thermalNoiseCovarianceMass d F row ((t k).flow (y k))
      (massLevel d (scale k) (s k) / scale k)) atTop (𝓝 C) at hh
    simpa only [← thermalNoiseCovarianceIntegral_eq_mass _ _ (hy _)] using hh
  have hD : Tendsto D atTop (𝓝 C) := by
    rw [Metric.tendsto_nhds] at hI ⊢
    intro ε hε
    filter_upwards [hI (ε / 2) (by positivity), hscale.eventually
      (thermalNoiseDeterministicVariance_integral_uniform d F (M := M) hH (half_pos hε) row)]
      with k hi ⟨_, h⟩
    have hq : dist (D k) (thermalNoiseCovarianceIntegral (t k) row (y k)) ≤ ε / 2 := by
      rw [Real.dist_eq]
      exact h (t k) (hcap k) (hround k) (hn k) (hdate k)
    exact (dist_triangle (D k) (thermalNoiseCovarianceIntegral (t k) row (y k)) C).trans_lt
      ((add_lt_add_of_le_of_lt hq hi).trans_eq (add_halves ε))
  let g (x : ℝ) : ℂ := (Real.exp (-x / 2) : ℝ)
  have hg : Continuous g := by fun_prop
  have hG := (hg.tendsto C).comp hD
  have hgauss : charFun (multivariateGaussian 0 (thermalNoiseCovarianceMatrix d F terminal initial)) v =
      g C := by
    rw [charFun_multivariateGaussian (thermalNoiseCovarianceMatrix_posSemidef d F hle)]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    change Complex.exp (-((↑(row ⬝ᵥ (thermalNoiseCovarianceMatrix d F terminal initial *ᵥ row)) : ℂ) / 2))
      = g C
    rw [thermalNoiseCovarianceMatrix_project]
    change Complex.exp (-(↑C / 2)) = (Real.exp (-C / 2) : ℂ)
    simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
      neg_div]
  change Tendsto (fun k => charFun (thermalNoisePropagatedLaw (t k) (hpos k) (hn k) a) v)
    atTop (𝓝 (charFun (multivariateGaussian 0 _) v))
  rw [hgauss, Metric.tendsto_nhds]
  rw [Metric.tendsto_nhds] at hG
  intro ε hε
  filter_upwards [hG (ε / 2) (half_pos hε), hscale.eventually
    (thermalNoisePropagatedProjection_gaussian_uniform d F ha hab hM hH (half_pos hε) row)]
    with k hgk ⟨_, h⟩
  have hb := h (t k) (hcap k) (hround k) (hn k) (hdate k) (hterminal k)
  rw [thermalNoisePropagatedLaw_charFun]
  exact (dist_triangle _ (g (D k)) _).trans_lt (by
    rw [dist_eq_norm]
    exact add_lt_add_of_le_of_lt hb hgk |>.trans_eq (add_halves ε))

end QG.Scalar.Records

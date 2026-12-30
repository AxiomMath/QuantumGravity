import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreVariance
import Mathlib.Topology.Sequences

/-! Gaussian calibration of the terminal score of the original stationary
walk, with the moving variance from Volume V `sp:V:noisesig`. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology NNReal
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Scalar.Microscopic
open QG.ScalarModel.BH.IdleLaw (Mesh Gates)

namespace QG.Scalar.Evaporation.AutonomousScoreLimit

open TerminalWalkScore TerminalWalkCalibration
open AutonomousMomentTransport AutonomousMomentBudget AutonomousScoreTransport AutonomousScoreVariance
open private expectation_const from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private integrated_mono from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

local instance wordPathMeasurableSpace (n : ℕ) : MeasurableSpace (WordPath n) := ⊤

/-- One completed cut of the stationary experiment and its deterministic
reference data. The flow, drift and covariance can vary between cuts. -/
structure Cut (F : Barrier) where
  setting : IdleLaw.Setting
  mesh : Mesh setting
  gates : Gates F mesh
  domain : StationaryDomain mesh
  steps : ℕ
  initial : ℕ
  initial_mem : initial ∈ stationaryUsed mesh
  radius : ℝ
  radius_pos : 0 < radius
  contactLength : ℝ
  contactLength_nonneg : 0 ≤ contactLength
  startDate : ℝ
  center : ℝ
  reference : ℕ → Fin 2 → ℝ
  derivative : ℕ → Fin 2 → ℝ
  drift : ℝ → Fin 2 → ℝ
  flow : ℝ → ℝ
  covariance : ℝ → Fin 2 → Fin 2 → ℝ
  covariance_nonneg : ∀ j < steps, ∀ r, 0 ≤ covarianceForm r (covariance (reference j 0))

variable {F : Barrier}

namespace Cut

def row (W : Cut F) : ℕ → Fin 2 → ℝ :=
  scoreInnovationRow W.mesh W.radius W.contactLength W.reference W.derivative W.steps

def varianceStep (W : Cut F) : ℕ → ℝ :=
  scoreVarianceStep W.mesh W.radius W.contactLength W.reference W.derivative W.covariance W.steps

def variance (W : Cut F) : ℝ :=
  let finalDate := gridDate W.startDate (W.contactLength / W.radius ^ 2) W.steps
  let terminal := W.flow finalDate
  let p (t : ℝ) := continuousScoreRow W.drift (terminalScoreRow W.mesh terminal) terminal (W.flow t)
  continuousScoreVariance p (fun t => W.covariance (W.flow t)) W.startDate finalDate

def law (W : Cut F) : ProbabilityMeasure ℝ :=
  observableLaw W.gates W.steps W.initial (centeredScore W.gates W.steps W.initial W.radius W.center)

/-- The projected transport error before expanding the terminal capacity. -/
def projectedError (W : Cut F) : ℝ :=
  expectation W.domain W.gates W.steps W.initial (fun w =>
    |projectedScore W.gates W.steps W.initial W.radius (W.reference W.steps 0)
      (W.radius ^ 2 * W.reference W.steps 1) w - projectedSum W.gates W.row W.steps W.initial w|)

/-- The capacity curvature, log-dimension rounding, and finite center
all use the terminal level of the same original walk. -/
def terminalError (W : Cut F) : ℝ :=
  (W.mesh.rate / W.radius) * expectation W.domain W.gates W.steps W.initial (fun w =>
    massFluctuation (s := W.setting) W.steps W.initial W.radius (W.reference W.steps 0) w ^ 2) +
  (Real.log 2 / W.radius +
    |(W.radius ^ 2 * W.reference W.steps 1 - W.radius ^ 2 * W.mesh.rate * (W.reference W.steps 0) ^ 2) /
      W.radius - W.center|)

theorem centeredError_le (W : Cut F) :
    expectation W.domain W.gates W.steps W.initial (fun w =>
      |centeredScore W.gates W.steps W.initial W.radius W.center w -
        projectedSum W.gates W.row W.steps W.initial w|) ≤ W.projectedError + W.terminalError := by
  rw [← integral_walkMeasure W.domain W.gates W.steps W.initial W.initial_mem]
  have h := centeredScore_transport_l1 W.domain W.gates W.steps W.initial W.initial_mem W.radius_pos
    (W.reference W.steps 0) (W.radius ^ 2 * W.reference W.steps 1) W.center W.row
    (b := W.projectedError) le_rfl
  exact h.trans_eq (by unfold terminalError; ring)

/-- The reached per-contact third moment implies the characteristic
charge of order `L²/R` on a bounded contact interval. -/
theorem integratedThird_le (W : Cut F) {K C : ℝ} (hC : 0 ≤ C)
    (hcount : (W.steps : ℝ) * W.contactLength ≤ K * W.radius ^ 2)
    (hthird : ∀ j < W.steps, ∀ l ≤ W.initial, l ∈ stationaryUsed W.mesh →
      transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3) ≤
        C * (W.contactLength / W.radius) ^ 3) :
    integratedThird W.domain W.gates W.row W.steps W.initial ≤ K * C * W.contactLength ^ 2 / W.radius := by
  have hr := W.radius_pos
  have hL := W.contactLength_nonneg
  have hlocal := integrated_mono W.domain W.gates W.steps W.initial W.initial_mem hthird
  calc
    _ ≤ (W.steps : ℝ) * (C * (W.contactLength / W.radius) ^ 3) := by
      simpa only [integratedThird, expectation_const W.domain W.gates W.steps W.initial W.initial_mem,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlocal
    _ = ((W.steps : ℝ) * W.contactLength) * (C * W.contactLength ^ 2 / W.radius ^ 3) := by
      field_simp [hr.ne']
    _ ≤ (K * W.radius ^ 2) * (C * W.contactLength ^ 2 / W.radius ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp [hr.ne']

end Cut

/-- The quantitative inputs for a sequence of installed cuts, with the
path covariance and the deterministic quadrature charged separately. -/
structure Asymptotic (W : ℕ → Cut F) : Prop where
  transport : Tendsto (fun i => (W i).projectedError + (W i).terminalError) atTop (𝓝 0)
  third : Tendsto (fun i => integratedThird (W i).domain (W i).gates (W i).row (W i).steps (W i).initial)
    atTop (𝓝 0)
  covariance : Tendsto (fun i => integratedVarianceError (W i).domain (W i).gates (W i).row
    (W i).steps (W i).initial (W i).varianceStep) atTop (𝓝 0)
  squares : Tendsto (fun i => ∑ j ∈ Finset.range (W i).steps, ((W i).varianceStep j) ^ 2) atTop (𝓝 0)
  quadrature : Tendsto (fun i => |(∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j) -
    (W i).variance|) atTop (𝓝 0)

theorem Asymptotic.subseq {W : ℕ → Cut F} (h : Asymptotic W) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Asymptotic (fun i => W (k i)) :=
  ⟨h.transport.comp hk, h.third.comp hk, h.covariance.comp hk, h.squares.comp hk, h.quadrature.comp hk⟩

/-- The scalar score of the exact walk inherits the weak Gaussian limit
along any sequence on which the continuous variances converge. -/
theorem centeredScore_tendsto_gaussian (W : ℕ → Cut F) (h : Asymptotic W) {v : ℝ≥0}
    (hvariance : Tendsto (fun i => (W i).variance) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun i => (W i).law) atTop (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hdet : Tendsto (fun i => ∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j) atTop (𝓝 (v : ℝ)) := by
    apply hvariance.congr_dist
    simpa only [Real.dist_eq, abs_sub_comm] using h.quadrature
  have hbudget := transportBudget_tendsto_zero (fun i => (W i).setting) (fun i => (W i).mesh)
    (fun i => (W i).domain) (fun i => (W i).gates) (fun i => (W i).steps) (fun i => (W i).initial)
    (fun i => (W i).initial_mem) (fun i => (W i).row) (fun i => (W i).varianceStep)
    h.third h.covariance h.squares
  have htransport := squeeze_zero (fun i => by
    rw [← integral_walkMeasure (W i).domain (W i).gates (W i).steps (W i).initial (W i).initial_mem]
    exact integral_nonneg fun _ => abs_nonneg _) (fun i => (W i).centeredError_le) h.transport
  exact walkObservableLaw_tendsto_gaussian (fun i => (W i).setting) (fun i => (W i).mesh)
    (fun i => (W i).domain) (fun i => (W i).gates) (fun i => (W i).steps) (fun i => (W i).initial)
    (fun i => (W i).initial_mem) (fun i => (W i).row) (fun i => (W i).varianceStep)
    (fun i j hj => scoreVarianceStep_nonneg (W i).mesh (W i).contactLength_nonneg (W i).reference
      (W i).derivative (W i).covariance (W i).steps j ((W i).covariance_nonneg j hj))
    v hdet hbudget (fun i => centeredScore (W i).gates (W i).steps (W i).initial (W i).radius (W i).center)
    htransport

private theorem gaussianReal_tendsto_variance {v : ℝ≥0} {V : ℕ → ℝ≥0}
    (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun i => (⟨gaussianReal 0 (V i), inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ ⟨gaussianReal 0 v, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hcont : Continuous (fun x : ℝ≥0 => Complex.exp (-(((x : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    fun_prop
  exact (hcont.tendsto v).comp hV

private theorem gaussianComparison_eventually_moving {μ : ℕ → ProbabilityMeasure ℝ}
    {V : ℕ → ℝ≥0} {v : ℝ≥0} (hv : v ≠ 0) (hV : Tendsto V atTop (𝓝 v))
    (hμ : Tendsto μ atTop (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, GaussianComparison (μ i) (V i) ε := by
  have hhalf := half_pos hε
  filter_upwards [gaussianComparison_eventually hv hμ hhalf,
    gaussianComparison_eventually hv (gaussianReal_tendsto_variance hV) hhalf] with i hμi hVi
  intro y
  have hG : |cdf (gaussianReal 0 (V i)) y - cdf (gaussianReal 0 v) y| ≤ ε / 2 := by
    rw [cdf_eq_real]
    exact (hVi y).1
  constructor
  · exact (abs_sub_le _ (cdf (gaussianReal 0 v) y) _).trans
      (by rw [abs_sub_comm (cdf (gaussianReal 0 v) y)]; linarith only [(hμi y).1, hG])
  · exact (abs_sub_le _ (cdf (gaussianReal 0 v) y) _).trans
      (by rw [abs_sub_comm (cdf (gaussianReal 0 v) y)]; linarith only [(hμi y).2, hG])

/-- Both endpoint conventions converge uniformly in the threshold to the
Gaussian at the current cut. A compact positive variance interval allows
arbitrary oscillation of the settings and cut dates. -/
theorem centeredScore_gaussianComparison_moving (W : ℕ → Cut F) (h : Asymptotic W)
    {lo hi : ℝ} (hlo : 0 < lo) (hvariance : ∀ i, (W i).variance ∈ Icc lo hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, GaussianComparison (W i).law (Real.toNNReal (W i).variance) ε := by
  by_contra! hfail
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop hfail
  obtain ⟨v, hv, j, hj, hvlim⟩ := isCompact_Icc.tendsto_subseq (fun i => hvariance (k i))
  have hvpos := hlo.trans_le hv.1
  have hvcoe : (Real.toNNReal v : ℝ) = v := Real.coe_toNNReal _ hvpos.le
  have hν : Real.toNNReal v ≠ 0 := by
    intro he
    rw [he, NNReal.coe_zero] at hvcoe
    linarith
  let U (i : ℕ) := W (k (j i))
  have hU : Asymptotic U := h.subseq (hk.tendsto_atTop.comp hj.tendsto_atTop)
  have hvU : Tendsto (fun i => (U i).variance) atTop (𝓝 v) := hvlim
  have hweak := centeredScore_tendsto_gaussian U hU (v := Real.toNNReal v) (by simpa only [hvcoe] using hvU)
  have hmove := gaussianComparison_eventually_moving hν ((continuous_real_toNNReal.tendsto v).comp hvU) hweak hε
  obtain ⟨i, hi⟩ := hmove.exists
  exact hbad (j i) hi

/-- A sequential calibration on every diverging choice of admissible cuts
implies simultaneous calibration of all cuts, even with empty fibers. -/
theorem centeredScore_gaussianComparison_uniform {A : ℕ → Type*} (W : ∀ i, A i → Cut F)
    {lo hi : ℝ} (hlo : 0 < lo) (hvariance : ∀ i a, (W i a).variance ∈ Icc lo hi)
    (hseq : ∀ (k : ℕ → ℕ), StrictMono k → ∀ a : ∀ i, A (k i), Asymptotic (fun i => W (k i) (a i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ a : A i, GaussianComparison (W i a).law (Real.toNNReal (W i a).variance) ε := by
  by_contra! hfail
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop hfail
  choose a ha using hbad
  have hgood := centeredScore_gaussianComparison_moving (fun i => W (k i) (a i)) (hseq k hk a)
    hlo (fun i => hvariance (k i) (a i)) hε
  obtain ⟨i, hi⟩ := hgood.exists
  exact ha i hi

end QG.Scalar.Evaporation.AutonomousScoreLimit

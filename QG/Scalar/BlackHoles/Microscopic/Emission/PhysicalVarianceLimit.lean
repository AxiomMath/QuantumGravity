import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceQuadrature

/-! Assemble the fitted variance estimates at the same-cut Gaussian interface. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalVarianceQuadrature

open QG.Scalar.Evaporation AutonomousScoreLimit AutonomousScoreVariance AutonomousScoreTransport
open AutonomousMomentTransport AutonomousMomentBudget TerminalWalkScore
open MainMassReference MainMassFlight PhysicalThird PhysicalScoreCovariance
open private physicalStep_tendsto_zero from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform
open private flight_reference_mem flight_rowNorm_le from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance
open private eventually_resolved_band from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceQuadrature

variable {F : Barrier}

/-- The original backward rows give a uniform upper bound for the variance sum. -/
theorem flight_varianceSum_uniform_upper (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (W : Cut F), 1 ≤ length₂ W.setting →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      W.covariance = mainCovariance W.mesh F →
      (∑ j ∈ Finset.range W.steps, W.varianceStep j) ≤ B := by
  obtain ⟨C, hC, hcov⟩ := mainCovariance_uniform_bound F modes ρ rmax a H x K hρ hr ha haH hx hK
  let T := 2 * (Real.exp (Y * Dcap) * (4 * rmax + 1))
  refine ⟨Y * (T ^ 2 * C), by positivity, ?_⟩
  intro W hL fit hcovariance
  have hM := fit.radius_eq ▸ W.radius_pos
  let dt := physicalStep W.setting
  have hdt : W.contactLength / W.radius ^ 2 = dt := by
    rw [fit.radius_eq, fit.length_eq]
    rfl
  have hS (j : ℕ) (hj : j < W.steps) (i k : Fin 2) : |W.covariance (W.reference j 0) i k| ≤ C := by
    have href := flight_reference_mem W fit j hj.le
    rw [hcovariance]
    exact hcov W.mesh hM hL fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper fit.mode_count
      fit.modes_subset _ ⟨(fit.main_lower.trans (le_add_of_nonneg_right hmargin)).trans href.1, href.2⟩ i k
  calc
    _ ≤ ∑ _j ∈ Finset.range W.steps, dt * (T ^ 2 * C) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hb := scoreVarianceStep_abs_le W.mesh W.contactLength_nonneg hC W.reference W.derivative
        W.covariance W.steps j (flight_rowNorm_le W hx hmargin (hρ.le.trans hr) hDcap fit hj') (hS j hj')
      rw [hdt] at hb
      exact (le_abs_self _).trans hb
    _ = ((W.steps : ℝ) * dt) * (T ^ 2 * C) := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right fit.horizon (mul_nonneg (sq_nonneg T) hC)

/-- All four moment and quadrature conditions of the statement on the same fitted cuts. The
projected and terminal transport is supplied separately. -/
theorem fitted_cut_asymptotic (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2)
    (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w)
    (W : ℕ → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) atTop atTop)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hfit : ∀ᶠ i in atTop, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap)
    (hwidth : ∀ᶠ i in atTop, w ≤ (W i).mesh.high - (W i).mesh.low)
    (hflow : ∀ᶠ i in atTop, InstalledMassFlow (W i))
    (hcov : ∀ᶠ i in atTop, (W i).covariance = mainCovariance (W i).mesh F)
    (hfield : ∀ᶠ i in atTop, ∀ t ∈ Icc (W i).startDate (cutDate (W i) (W i).steps),
      (W i).drift ((W i).flow t) = physicalDrift (W i).mesh F ((W i).flow t))
    (hderivative : ∀ᶠ i in atTop, 0 ≤ η i ∧ ∀ j < (W i).steps, ∀ k,
      |(W i).derivative j k - physicalDriftDerivative (W i).mesh F ((W i).reference j 0) k| ≤ η i)
    (htransport : Tendsto (fun i => (W i).projectedError + (W i).terminalError) atTop (𝓝 0)) :
    Asymptotic W := by
  obtain ⟨M₀, C, S, _, _, hb⟩ := eventually_covariance_and_squareVariance_flight F modes
    ρ rmax a H x K Y E margin Dcap hρ hr ha haH hx hx2 hK hY hE hmargin hDcap
  have hcharge := (hM.eventually_ge_atTop M₀).and (hfit.and hcov)
  have hcovRate := (MainMassAsymptotic.noise_tendsto_zero.comp hM).const_mul C
  have hsquareRate := (physicalStep_tendsto_zero.comp hM).const_mul S
  rw [mul_zero] at hcovRate hsquareRate
  refine ⟨htransport,
    asymptotic_third F modes ρ rmax a H x K Y E margin Dcap hρ hr ha haH hx hx2 hK hY hE hmargin hDcap W hM hfit,
    ?_, ?_,
    physical_variance_quadrature_tendsto F modes ρ rmax a H x K Y E margin Dcap w
      hρ hr ha haH hx hK hY.le hmargin.le hDcap hw W hM η hη hfit hwidth hflow hcov hfield hderivative⟩
  · refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hcovRate
    · unfold integratedVarianceError expectation
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u _ =>
        smul_nonneg (pathWeight_nonneg _ _ _ _) (abs_nonneg _)
    · filter_upwards [hcharge] with i hi
      exact (hb (W i) hi.1 hi.2.1 hi.2.2).1
  · apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _ hsquareRate
    filter_upwards [hcharge] with i hi
    exact (hb (W i) hi.1 hi.2.1 hi.2.2).2

/-- The continuous selected variance stays in a fixed compact positive
interval once the quadrature holds, on cuts with a positive lower duration. -/
theorem eventually_compact_cutVariance (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w T₀ : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w) (hT₀ : 0 < T₀)
    {ι : Type*} {l : Filter ι} (W : ι → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) l atTop)
    (hfit : ∀ᶠ i in l, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap)
    (hwidth : ∀ᶠ i in l, w ≤ (W i).mesh.high - (W i).mesh.low)
    (hcov : ∀ᶠ i in l, (W i).covariance = mainCovariance (W i).mesh F)
    (hduration : ∀ᶠ i in l, T₀ ≤ ((W i).steps : ℝ) * physicalStep (W i).setting)
    (hquadrature : Tendsto (fun i =>
      |(∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j) - (W i).variance|) l (𝓝 0)) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ i in l, (W i).variance ∈ Icc lo hi := by
  obtain ⟨lo, hlo, hlower⟩ := eventually_positive_cutVariance F modes
    ρ rmax a H x K Y E margin Dcap w T₀ hρ hr ha haH hx hmargin hDcap hw hT₀
    W hM hfit hwidth hcov hduration hquadrature
  obtain ⟨B, _, hB⟩ := flight_varianceSum_uniform_upper F modes ρ rmax a H x K Y E margin Dcap
    hρ hr ha haH hx hK hY hmargin hDcap
  have hunit := hquadrature.eventually (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1))
  refine ⟨lo, B + 1, hlo, ?_⟩
  filter_upwards [eventually_resolved_band W hM hw, hfit, hcov, hlower, hunit] with i hres hf hc hlow herror
  refine ⟨hlow, ?_⟩
  have hsum := hB (W i) hres.1 hf hc
  have hdiff := (abs_le.mp herror).1
  linarith only [hsum, hdiff]

/-- The moving Gaussian comparison accepts a compact positive interval that holds
eventually along the same measured sequence. -/
theorem score_gaussianComparison_of_eventual_variance (W : ℕ → Cut F) (hW : Asymptotic W)
    {lo hi : ℝ} (hlo : 0 < lo) (hvariance : ∀ᶠ i in atTop, (W i).variance ∈ Icc lo hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, TerminalWalkCalibration.GaussianComparison (W i).law (Real.toNNReal (W i).variance) ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hvariance
  let U (j : ℕ) := W (j + N)
  have hU : Asymptotic U := hW.subseq (tendsto_add_atTop_nat N)
  have hUi (j : ℕ) : (U j).variance ∈ Icc lo hi := hN (j + N) (Nat.le_add_left N j)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (centeredScore_gaussianComparison_moving U hU hlo hUi hε)
  apply eventually_atTop.mpr
  refine ⟨m + N, fun i hi => ?_⟩
  have hmi : m ≤ i - N := (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_left N m) hi)).mpr hi
  simpa only [U, Nat.sub_add_cancel (le_trans (Nat.le_add_left N m) hi)] using hm (i - N) hmi

end QG.Scalar.Microscopic.PhysicalVarianceQuadrature

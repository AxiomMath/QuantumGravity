import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitObservation

/-! The same fitted cuts supply the sequential Gaussian comparison. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation AutonomousMomentTransport AutonomousScoreLimit TerminalWalkCalibration
open MainMassReference MainMassFlight PhysicalThird PhysicalShiftedWindow PhysicalScoreCovariance
open PhysicalVarianceQuadrature PhysicalProjectedTransport

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- The fitted cuts eventually use the supplied rounded visits exactly.
A positive duration floor supplies the moving nondegenerate Gaussian
comparison on the same sequence. -/
theorem fittedVisits_asymptotic (S : CompactDesign)
    (s : ℕ → IdleLaw.Setting) (P : ∀ i, Opening B (s i)) (R u y : ℕ → ℝ)
    (domain : ∀ i, StationaryDomain (P i).d)
    (hM : Tendsto (fun i => (s i).2.1) atTop atTop)
    (hentry : ∀ᶠ i in atTop, IdleLaw.mass (s i) (P i).initial ≤ 2 * (s i).2.1)
    (hfit : ∀ᶠ i in atTop, CutFit S (P i) (R i) (u i) (y i)) :
    ∃ W : ℕ → Cut F, Asymptotic W ∧
      (∀ᶠ i in atTop,
        ∃ (hinit : (P i).initial ∈ stationaryUsed (P i).d)
          (hm : 0 < (s i).2.1) (hl : 0 < length₂ (s i)) (hlo : 0 < (P i).d.x₀ + S.margin)
          (flight : RateBand (mainMassRate (P i).d F) ((P i).d.x₀ + S.margin)
            (IdleLaw.mass (s i) (P i).initial / (s i).2.1)),
          W i = visitCut (P i) (R i) (u i) (y i)
            (visitCenter (P i) flight (stepAt (P i) (R i) (u i) (y i)))
            (domain i) hinit hm hl hlo flight) ∧
      (∀ T₀ > (0 : ℝ),
        (∀ᶠ i in atTop, T₀ ≤ (stepAt (P i) (R i) (u i) (y i) : ℝ) * physicalStep (s i)) →
        ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, GaussianComparison (W i).law
          (Real.toNNReal (W i).variance) ε) := by
  obtain ⟨Mmin, E, Dcap, hE, hDcap, hget⟩ := exists_fittedVisit (v := v) (f := f) (J := J) S F
  let matched (i : ℕ) (W : Cut F) :=
    ∃ (hinit : (P i).initial ∈ stationaryUsed (P i).d)
      (hm : 0 < (s i).2.1) (hl : 0 < length₂ (s i)) (hlo : 0 < (P i).d.x₀ + S.margin)
      (flight : RateBand (mainMassRate (P i).d F) ((P i).d.x₀ + S.margin)
        (IdleLaw.mass (s i) (P i).initial / (s i).2.1)),
      W = visitCut (P i) (R i) (u i) (y i)
        (visitCenter (P i) flight (stepAt (P i) (R i) (u i) (y i)))
        (domain i) hinit hm hl hlo flight
  let admissible (i : ℕ) (W : Cut F) : Prop :=
    matched i W ∧
    FlightFit W S.modes S.rateLower S.rateUpper S.frequencyLower S.frequencyUpper
      S.xLower S.modeCount (S.maxTime + 1) E S.margin Dcap ∧
    InstalledMassFlow W ∧ InstalledEntropyReference W ∧ InstalledDerivative W ∧
    W.covariance = mainCovariance W.mesh F ∧ W.drift = physicalDrift W.mesh F ∧
    cutoffCenterError W = 0 ∧ S.bandwidth ≤ W.mesh.high - W.mesh.low
  have hex : ∀ᶠ i in atTop, ∃ W, admissible i W := by
    filter_upwards [hM.eventually_ge_atTop Mmin, hentry, hfit] with i hi he hf
    obtain ⟨hinit, hm, hl, hlo, flight, hflight, hflow, hentropy, hderiv, hcov, hfield, hc⟩ :=
      hget (P i) (R i) (u i) (y i) hi he hf (domain i)
    exact ⟨_, ⟨hinit, hm, hl, hlo, flight, rfl⟩, hflight, hflow, hentropy, hderiv,
      hcov, hfield, hc, hf.bandwidth⟩
  obtain ⟨_, W₀, _⟩ := hex.exists
  let W (i : ℕ) : Cut F := if hw : ∃ cut, admissible i cut then hw.choose else W₀
  have hW : ∀ᶠ i in atTop, admissible i (W i) := by
    filter_upwards [hex] with i hi
    simpa only [W, dite_eq_left hi] using hi.choose_spec
  have hmatched : ∀ᶠ i in atTop, matched i (W i) := hW.mono fun _ hw => hw.1
  have hWM : Tendsto (fun i => (W i).setting.2.1) atTop atTop := by
    refine hM.congr' ?_
    filter_upwards [hmatched] with i hi
    obtain ⟨_, _, _, _, _, hcut⟩ := hi
    rw [hcut]
    rfl
  have hWF := hW.mono fun _ hw => hw.2.1
  have hwidth := hW.mono fun _ hw => hw.2.2.2.2.2.2.2.2
  have hcov := hW.mono fun _ hw => hw.2.2.2.2.2.1
  have hasym := fitted_cut_asymptotic_of_center F S.modes S.rateLower S.rateUpper
    S.frequencyLower S.frequencyUpper S.xLower S.modeCount (S.maxTime + 1)
    E S.margin Dcap S.bandwidth S.rateLower_pos S.rate_order S.frequencyLower_pos S.frequency_order
    S.xLower_pos S.xLower_le S.modeCount_nonneg (by linarith only [S.maxTime_pos])
    hE S.margin_pos hDcap S.bandwidth_pos W hWM hWF hwidth
    (hW.mono fun _ hw => hw.2.2.1) hcov
    (hW.mono fun _ hw t _ => congrFun hw.2.2.2.2.2.2.1 _)
    (hW.mono fun _ hw => hw.2.2.2.1) (hW.mono fun _ hw => hw.2.2.2.2.1)
    (tendsto_const_nhds.congr' (hW.mono fun _ hw => hw.2.2.2.2.2.2.2.1.symm))
  refine ⟨W, hasym, hmatched, ?_⟩
  intro T₀ hT₀ htime ε hε
  have hduration : ∀ᶠ i in atTop, T₀ ≤ ((W i).steps : ℝ) * physicalStep (W i).setting := by
    filter_upwards [hmatched, htime] with i hm ht
    obtain ⟨_, _, _, _, _, hcut⟩ := hm
    rw [hcut]
    exact ht
  obtain ⟨a, b, ha, hv⟩ := eventually_compact_cutVariance F S.modes S.rateLower S.rateUpper
    S.frequencyLower S.frequencyUpper S.xLower S.modeCount (S.maxTime + 1)
    E S.margin Dcap S.bandwidth T₀ S.rateLower_pos S.rate_order S.frequencyLower_pos S.frequency_order
    S.xLower_pos S.modeCount_nonneg (by linarith only [S.maxTime_pos]) S.margin_pos.le hDcap
    S.bandwidth_pos hT₀ W hWM hWF hwidth hcov hduration hasym.quadrature
  exact score_gaussianComparison_of_eventual_variance W hasym ha hv hε

end QG.Scalar.Microscopic.PhysicalCutCenter

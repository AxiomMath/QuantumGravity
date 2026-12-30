import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalUniformVisitGaussian
import QG.Scalar.Integration.Emission.RegisteredVisitGaussianFit

/-! Gaussian comparison at the literal rounded visits of a common compact design. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic.PhysicalCutCenter QG.Scalar.Microscopic.PhysicalShiftedWindow QG.Scalar.Microscopic.PhysicalScoreCovariance
open QG.Scalar.Microscopic.PhysicalVarianceQuadrature QG.Scalar.Microscopic.PhysicalProjectedTransport
open QG.Scalar.Evaporation AutonomousMomentTransport AutonomousScoreLimit TerminalWalkCalibration
open QG.Scalar.Microscopic.MainMassReference QG.Scalar.Microscopic.MainMassFlight
open private exists_fittedVisit_before_system from QG.Scalar.Integration.Emission.RegisteredVisitGaussianFit

set_option autoImplicit false

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- The barrier and compact design give a mass threshold valid for every
realized system's fitted visits with the stated physical duration floor. -/
theorem exists_fittedVisit_gaussian (S : CompactDesign) (F : Barrier) {T₀ ε : ℝ}
    (hT₀ : 0 < T₀) (hε : 0 < ε) :
    ∃ Mmin : ℝ, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
      (P : Opening B s) (R u y : ℝ),
      Mmin ≤ s.2.1 → IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
      CutFit S P R u y →
      T₀ ≤ (stepAt P R u y : ℝ) * physicalStep s →
      ∀ domain : StationaryDomain P.d, Nonempty (FittedGaussianVisit S P R u y domain ε) := by
  obtain ⟨Mfit, E, Dcap, hE, hDcap, hget⟩ := exists_fittedVisit_before_system S F
  by_contra h
  push Not at h
  choose c x w f J B s P R u y hM hentry hfit htime domain hbad using
    fun n : ℕ => h (max (n : ℝ) Mfit)
  choose hinit hm hl hlo flight hWF hflow hEntropy hD hcov hfield hcenter using
    fun n : ℕ => hget (P n) (R n) (u n) (y n) ((le_max_right _ _).trans (hM n))
      (hentry n) (hfit n) (domain n)
  -- Each opening can have a different system. The cuts need only share F.
  let W (n : ℕ) : Cut F :=
    visitCut (P n) (R n) (u n) (y n) (visitCenter (P n) (flight n)
      (stepAt (P n) (R n) (u n) (y n))) (domain n) (hinit n) (hm n) (hl n) (hlo n) (flight n)
  have hWM : Tendsto (fun n => (W n).setting.2.1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left _ _).trans (hM n)) tendsto_natCast_atTop_atTop
  have hwidth : ∀ᶠ n in atTop, S.bandwidth ≤ (W n).mesh.high - (W n).mesh.low :=
    Eventually.of_forall fun n => (hfit n).bandwidth
  have hasym := fitted_cut_asymptotic_of_center F S.modes S.rateLower S.rateUpper
    S.frequencyLower S.frequencyUpper S.xLower S.modeCount (S.maxTime + 1)
    E S.margin Dcap S.bandwidth S.rateLower_pos S.rate_order S.frequencyLower_pos S.frequency_order
    S.xLower_pos S.xLower_le S.modeCount_nonneg (by linarith only [S.maxTime_pos])
    hE S.margin_pos hDcap S.bandwidth_pos W hWM (Eventually.of_forall hWF) hwidth
    (Eventually.of_forall hflow) (Eventually.of_forall hcov)
    (Eventually.of_forall fun n t _ => congrFun (hfield n) ((W n).flow t))
    (Eventually.of_forall hEntropy) (Eventually.of_forall hD)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hcenter n).symm))
  have hduration : ∀ᶠ n in atTop, T₀ ≤ ((W n).steps : ℝ) * physicalStep (W n).setting :=
    Eventually.of_forall htime
  obtain ⟨_, _, ha, hv⟩ := eventually_compact_cutVariance F S.modes S.rateLower S.rateUpper
    S.frequencyLower S.frequencyUpper S.xLower S.modeCount (S.maxTime + 1)
    E S.margin Dcap S.bandwidth T₀ S.rateLower_pos S.rate_order S.frequencyLower_pos S.frequency_order
    S.xLower_pos S.modeCount_nonneg (by linarith only [S.maxTime_pos]) S.margin_pos.le hDcap
    S.bandwidth_pos hT₀ W hWM (Eventually.of_forall hWF) hwidth (Eventually.of_forall hcov)
    hduration hasym.quadrature
  obtain ⟨n, hn⟩ := (score_gaussianComparison_of_eventual_variance W hasym ha hv hε).exists
  exact (hbad n).false ⟨hinit n, hm n, hl n, hlo n, flight n, hn⟩

end QG.Scalar.Integration.RegisteredEmission

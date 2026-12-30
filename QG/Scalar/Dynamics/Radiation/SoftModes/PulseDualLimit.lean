import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneFilter
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficient
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCentreEnergy
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetFitted
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! A single frequency-localized dual comparison controls the coefficient
in physical amplitude and in every inhomogeneous energy norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private cancelFlight_annular from QG.Scalar.Fields.Returns.Laws.ClosingPulse
open private annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private annular_weight_away energyRoot_contDiffAt bracket_contDiff
  from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private amplitude_ae toEnergy_toAmp weighted_ae normAmp_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {N : ℕ} {w : SplittingWindows N c}
    {S : Sectors x.H} {B : ℕ → Op x.H} {A : Shear c} {T : ℝ}

theorem pulseCoefficient_valid {P : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (hB : PulseContacts P R ρ w S B)
    (A : Shear c) (T : ℝ) {a : Amp} (ha : Annular a) :
    ∀ᶠ L : ℝ in atTop, let u := pulseCoefficient w S B A T a L
      Amplitude (toAmp c u) ∧ SmoothEnergy u := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    idealPulsePrimitive_coefficient P R hρ hρ₀ hρ₁ w S B hB A T ha] with L hL h
  obtain ⟨M,hX,_,hEq,_⟩ := h.exists
  let q := pulseDepth 11
  have hY := amplitude_indicator (amplitude_ae hX hEq) (pulseRegion_measurable L q)
  obtain ⟨hSm,hAmp,_⟩ := idealCentre_energy c q hL hY
    (fun k hk => indicator_of_notMem hk _)
  exact ⟨hAmp,hSm⟩

private theorem pulse_cap_flight (R T : ℝ) (u : Amp) :
    pulseCapNorm R (freeFlight T u) = pulseCapNorm R u := by
  let I := Metric.closedBall (0:Space3) R
  have h : I.indicator (freeFlight T u) = freeFlight T (I.indicator u) := by
    funext k i
    by_cases hk : k ∈ I
    · rw [indicator_of_mem hk]
      simp only [freeFlight,indicator_of_mem hk]
    · rw [indicator_of_notMem hk]
      simp only [freeFlight,indicator_of_notMem hk,Pi.zero_apply,mul_zero]
  exact (congrArg normAmp h).trans (normAmp_flight T _)

/-- Use a real Schwartz representative of every backwards propagated
probe. This keeps the estimate uniform over the full annular test space. -/
private theorem pulse_dual_test {R ε : ℝ} {f : Amp}
    (h : ∀ v : Label, Annular (amplitude c.hbar v) →
      |(pairAmp f (freeFlight T (amplitude c.hbar v))).im| ≤
        ε * pulseCapNorm R (amplitude c.hbar v))
    (g : Amp) (hg : Annular g) :
    |(pairAmp f g).im| ≤ ε * pulseCapNorm R g := by
  have hBack : Annular (freeFlight (-T) g) := by
    simpa only [neg_neg] using annularNeg (cancelFlight_annular (-T) hg)
  obtain ⟨v,hv⟩ := annularAmplitude_exists_label c.quantum hBack (score_screen hBack)
  have hv' := h v (hv.symm ▸ hBack)
  rwa [hv,← freeFlight_add_time,neg_add_cancel,freeFlight_zero,pulse_cap_flight] at hv'

private theorem pulse_dual_weight {R ε : ℝ} {f : Amp} (hε : 0 ≤ ε)
    (h : ∀ g : Amp, Annular g → |(pairAmp f g).im| ≤ ε * pulseCapNorm R g)
    {b : Space3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k ∈ Metric.closedBall (0:Space3) R, |b k| ≤ C)
    (hs : ∀ (m : ℕ) k, k ≠ 0 → ContDiffAt ℝ m b k)
    (hf : Amplitude (weightedAmp f b)) :
    normAmp (weightedAmp f b) ≤ ε * C := by
  apply normAmp_le_of_annular_im_bound hf (mul_nonneg hε hC)
  intro g hg
  have hu := annular_weight_away hg hs
  rw [weighted_amp_pair,mul_assoc]
  exact (h _ hu).trans (mul_le_mul_of_nonneg_left (pulseCapNorm_le hg.1 hu.1 hC hb) hε)

private theorem pulse_dual_both (c : Constants) (m : ℕ) {R ε : ℝ} {y : Amp}
    (hR : 0 < R) (hε : 0 ≤ ε) (hf : Amplitude (toAmp c y)) (hy : X m y)
    (h : ∀ g : Amp, Annular g → |(pairAmp (toAmp c y) g).im| ≤ ε * pulseCapNorm R g) :
    normAmp (toAmp c y) + xNorm m y ≤ ε *
      (1 + Real.sqrt (c.hbar * R) * Real.sqrt (1+R^2)^m) := by
  have hOne : weightedAmp (toAmp c y) (fun _ => 1) = toAmp c y := by
    funext k
    exact one_smul ℝ _
  have h₀ := pulse_dual_weight hε h (b := fun _ => 1) zero_le_one
    (fun _ _ => (abs_one : |(1:ℝ)| = 1).le) (fun _ _ _ => contDiffAt_const)
    (by rw [hOne]; exact hf)
  let b (k : Space3) := Real.sqrt (c.hbar*‖k‖) * bracket k^m
  have he : weightedAmp (toAmp c y) b =ᵐ[volume] xWeight m y := by
    refine EventuallyEq.trans ?_ (weighted_ae (toEnergy_toAmp c y) m)
    refine .of_forall fun k => ?_
    simp only [xWeight,weightedAmp,toEnergy,b,smul_smul,mul_comm (bracket k^m)]
  have hs (n : ℕ) (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ n b k :=
    (energyRoot_contDiffAt c n hk).mul ((bracket_contDiff n).pow m).contDiffAt
  have hb (k : Space3) (hk : k ∈ Metric.closedBall (0:Space3) R) :
      |b k| ≤ Real.sqrt (c.hbar*R) * Real.sqrt (1+R^2)^m := by
    rw [Metric.mem_closedBall,dist_zero_right] at hk
    unfold b bracket
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact c.quantum.le
  have h₁ := pulse_dual_weight hε h (by positivity) hb hs (amplitude_ae hy he.symm)
  rw [normAmp_ae he] at h₁
  rw [hOne] at h₀
  rw [mul_add]
  exact add_le_add h₀ h₁

/-- Comparison before taking the limit. The test scale can depend on the
fixed data and duration. It is independent of the probe and of L. -/
def PulseDualLimit (e : Canonical.Background x) (w : SplittingWindows N c)
    (S : Sectors x.H) (B : ℕ → Op x.H) (A : Shear c) : Prop :=
  ∀ T z (hz : Annular (amplitude c.hbar z)) {r : Amp},
    Canonical.ReturnWave e (closingPulse c T z hz) r →
    ∃ R > (0:ℝ), ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, 0 ≤ ε L ∧ ∀ v : Label, Annular (amplitude c.hbar v) →
        let g := amplitude c.hbar v
        let u := pulseCoefficient w S B A T (amplitude c.hbar z) L
        |2 * c.hbar * (pairAmp r (freeFlight T g)).im -
          2 * c.hbar * (pairAmp (toAmp c u) (freeFlight T g)).im| ≤ ε L * pulseCapNorm R g

theorem pulseCoefficientLimit_of_dual {P : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (hB : PulseContacts P R ρ w S B)
    {e : Canonical.Background x} (h : PulseDualLimit e w S B A) :
    PulseCoefficientLimit e w S B A := by
  intro T z hz r hr m δ
  obtain ⟨R,hR,ε,hε,hD⟩ := h T z hz hr
  let u L := pulseCoefficient w S B A T (amplitude c.hbar z) L
  have hV := pulseCoefficient_valid hρ hρ₀ hρ₁ hB A T hz
  have hr' := amplitude_ae hr.1 (toAmp_toEnergy c r).symm
  have hGood : ∀ᶠ L : ℝ in atTop, Amplitude (toAmp c (δ L)) ∧ X m (δ L) := by
    filter_upwards [hV] with L hL
    exact ⟨by rw [show δ L = toEnergy c r - u L from rfl,toAmp_sub_eq]
              exact amplitude_sub hr' hL.1, x_sub (hr.2.1 m) (hL.2 m)⟩
  let C := 1 + Real.sqrt (c.hbar * R) * Real.sqrt (1+R^2)^m
  have hp : 0 < 2 * c.hbar := mul_pos two_pos c.quantum
  have hLim : Tendsto (fun L => ε L / (2*c.hbar) * C) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using (hε.div_const (2*c.hbar)).mul_const C
  refine ⟨hGood,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (.of_forall fun _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_⟩
  filter_upwards [hV,hGood,hD] with L hU hG hDL
  refine pulse_dual_both c m hR (div_nonneg hDL.1 hp.le) hG.1 hG.2 (pulse_dual_test (c := c) (T := T) ?_)
  intro v hv
  have hTest := hDL.2 v hv
  dsimp only at hTest
  rw [show δ L = toEnergy c r - u L from rfl,toAmp_sub_eq,
    pair_sub_left hr' hU.1 (freeFlight_valid _ hv.1),
    realFrame_pair_congr (toAmp_toEnergy c r) EventuallyEq.rfl,Complex.sub_im,
    div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  rwa [← mul_sub,abs_mul,abs_of_pos hp] at hTest

end QG.Scalar.Dynamics.Radiation

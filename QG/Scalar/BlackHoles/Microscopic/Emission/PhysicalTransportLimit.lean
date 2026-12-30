import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalProjectedTransport
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceLimit

/-! The projected and terminal field of the fitted-cut asymptotic. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalProjectedTransport

open QG.Scalar.Evaporation AutonomousScoreLimit AutonomousMomentTransport TerminalWalkScore TerminalWalkCalibration
open MainMassReference MainMassFlight PhysicalThird PhysicalVarianceQuadrature PhysicalScoreCovariance MainPrefix
open private logarithmic_power_div_tendsto from QG.Scalar.BlackHoles.Microscopic.Emission.MainTerminalCapacityRemainder

variable {F : Barrier}

/-- Normalized center discrepancy in the exact terminal error, using the actual fitted
entropy and mass at the completed cut. -/
def cutoffCenterError (W : Cut F) : ℝ :=
  |(W.radius ^ 2 * W.reference W.steps 1 - W.radius ^ 2 * W.mesh.rate * (W.reference W.steps 0) ^ 2) /
    W.radius - W.center|

/-- With the fitted references the exact center requirement is proximity
to the paper's finite-design center in fluctuation units. -/
theorem cutoffCenterError_eq (W : Cut F) (hentropy : InstalledEntropyReference W)
    {lo : ℝ} (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1))
    (hstep : 0 ≤ physicalStep W.setting) (htime : (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration)
    (hR : W.radius = W.setting.2.1)
    (hmass : W.radius * W.reference W.steps 0 = W.setting.2.1 * physicalSample flight W.steps) :
    cutoffCenterError W = |paperCenter W flight - W.center| := by
  rw [cutoffCenterError, cutoffCenterMismatch_eq W hentropy flight hstep htime hR hmass]

private theorem terminalError_nonneg (W : Cut F) : 0 ≤ W.terminalError := by
  unfold Cut.terminalError expectation
  exact add_nonneg (mul_nonneg (div_nonneg W.mesh.allowed.2.2.2.2.1.1.le W.radius_pos.le)
    (Finset.sum_nonneg fun w _ => smul_nonneg (pathWeight_nonneg _ _ _ _) (sq_nonneg _)))
    (add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) W.radius_pos.le) (abs_nonneg _))

/-- This supplies exactly the projected and terminal transport field,
with the selected center assumption made at its original units. -/
theorem fitted_transport_tendsto (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2)
    (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap)
    {ι : Type*} {l : Filter ι} (W : ι → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) l atTop)
    (hfit : ∀ᶠ i in l, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap)
    (hEntropy : ∀ᶠ i in l, InstalledEntropyReference (W i))
    (hD : ∀ᶠ i in l, InstalledDerivative (W i))
    (hcenter : Tendsto (fun i => cutoffCenterError (W i)) l (𝓝 0)) :
    Tendsto (fun i => (W i).projectedError + (W i).terminalError) l (𝓝 0) := by
  obtain ⟨Mprojected, C, _, hprojected⟩ := projectedError_flight_uniform F modes ρ rmax a H x K Y E margin Dcap
    hρ hr ha haH hx hx2 hK hY hE hmargin hDcap
  obtain ⟨Mterminal, hterminal⟩ := eventually_terminalError_le F modes ρ a x H K Y E margin
    hρ ha hx (ha.le.trans haH) hK hY hE hmargin
  have hrate₁ := ((logarithmic_power_div_tendsto 8 (show (0 : ℝ) < 1 by norm_num)).comp hM).const_mul C
  have hrate₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp hM
  rw [mul_zero] at hrate₁
  have hbound := (hrate₁.add hrate₂).add hcenter
  simp only [add_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hbound
  · refine add_nonneg ?_ (terminalError_nonneg (W i))
    unfold Cut.projectedError expectation
    exact Finset.sum_nonneg fun w _ => smul_nonneg (pathWeight_nonneg _ _ _ _) (abs_nonneg _)
  · filter_upwards [hM.eventually_ge_atTop Mprojected, hM.eventually_ge_atTop Mterminal,
      hfit, hEntropy, hD] with i hip hit hW hA hD'
    have hp := hprojected (W i) hip hW hA hD'
    obtain ⟨lo, flight, he, hlo, ht, href⟩ := hW.fitted
    have hh := hterminal (W i) hit hW.rate_lower hW.low_lower hW.main_lower hW.high_upper
      hW.mode_count hW.modes_subset hW.entry_upper flight he hlo hW.horizon ht (href _ le_rfl)
    have hM₀ := hW.radius_eq ▸ (W i).radius_pos
    have heq : (W i).setting.2.1 ^ (1 / 10 : ℝ) / (W i).radius =
        (W i).setting.2.1 ^ (-(9 / 10 : ℝ)) := by
      rw [hW.radius_eq]
      calc
        _ = (W i).setting.2.1 ^ (1 / 10 : ℝ) / (W i).setting.2.1 ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (W i).setting.2.1 ^ ((1 / 10 : ℝ) - 1) := (Real.rpow_sub hM₀ _ _).symm
        _ = _ := by norm_num
    change (W i).terminalError ≤ (W i).setting.2.1 ^ (1 / 10 : ℝ) / (W i).radius +
      cutoffCenterError (W i) at hh
    rw [heq] at hh
    have hlog : length₂ (W i).setting ^ 4 = Real.log (W i).setting.2.1 ^ 8 := by
      change (Real.log (W i).setting.2.1 ^ (2 : ℕ)) ^ 4 = _
      rw [← pow_mul]
    rw [hlog] at hp
    simp only [Function.comp_apply, Real.rpow_one]
    linarith only [hp, hh]

/-- Complete the five asymptotic fields on the same fitted scalar cuts. The flow and
installed references, compact stage, and center remain premises on that actual family. -/
theorem fitted_cut_asymptotic_of_center (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2)
    (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w)
    (W : ℕ → Cut F) (hM : Tendsto (fun i => (W i).setting.2.1) atTop atTop)
    (hfit : ∀ᶠ i in atTop, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap)
    (hwidth : ∀ᶠ i in atTop, w ≤ (W i).mesh.high - (W i).mesh.low)
    (hflow : ∀ᶠ i in atTop, InstalledMassFlow (W i))
    (hcov : ∀ᶠ i in atTop, (W i).covariance = mainCovariance (W i).mesh F)
    (hfield : ∀ᶠ i in atTop, ∀ t ∈ Icc (W i).startDate (cutDate (W i) (W i).steps),
      (W i).drift ((W i).flow t) = physicalDrift (W i).mesh F ((W i).flow t))
    (hEntropy : ∀ᶠ i in atTop, InstalledEntropyReference (W i))
    (hD : ∀ᶠ i in atTop, InstalledDerivative (W i))
    (hcenter : Tendsto (fun i => cutoffCenterError (W i)) atTop (𝓝 0)) :
    Asymptotic W := by
  refine fitted_cut_asymptotic F modes ρ rmax a H x K Y E margin Dcap w
    hρ hr ha haH hx hx2 hK hY hE hmargin hDcap hw W hM (fun _ => 0) tendsto_const_nhds
    hfit hwidth hflow hcov hfield ?_ ?_
  · filter_upwards [hD] with i hd
    exact ⟨le_rfl, fun j hj k => by rw [hd j hj k, sub_self, abs_zero]⟩
  · exact fitted_transport_tendsto F modes ρ rmax a H x K Y E margin Dcap
      hρ hr ha haH hx hx2 hK hY hE hmargin hDcap W hM hfit hEntropy hD hcenter

end QG.Scalar.Microscopic.PhysicalProjectedTransport

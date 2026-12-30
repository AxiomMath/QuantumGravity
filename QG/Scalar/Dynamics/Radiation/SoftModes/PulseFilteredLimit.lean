import QG.Scalar.Dynamics.Radiation.SoftModes.PulseDualLimit
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapPlane
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneRemoval

/-! Removal of the two cutoffs at one common radius, uniformly over
all annular probes, before conversion back to strong convergence. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem pulseCubicFlight_polar (c : Constants) (T : ℝ) (χ ψ : Space3 × Space3 → ℝ)
    (a g : Amp) :
    pulsePolar (pulseCubicFlight c T χ ψ) a g =
      pulsePolar (pulsePlaneIntegral χ (pulseShearFlight c T)) a g +
      2 * pulsePolar (pulsePlaneIntegral ψ (pulseGapFlight c T)) a g := by
  simp only [pulsePolar,pulseCubicFlight]
  ring

theorem pulseCubicFlight_filter_removal (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (T : ℝ) {a : Amp} (ha : Annular a) :
    ∃ R > (0:ℝ), ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ L, 0 ≤ ε L ∧
      ∀ g, Annular g →
        |pulsePolar (pulseCubicFlight c T (fun _ => 1) (fun _ => 1)) a g -
          pulsePolar (pulseCubicFlight c T (rareShearFilter cut L) (rareGapFilter cut D L)) a g|
          ≤ ε L * pulseCapNorm R g := by
  obtain ⟨r,R,hr,hR,hs⟩ := ha.2.2
  obtain ⟨ε,hε,hS⟩ := pulseShearFlight_filter_removal c cut T ha hr hR hs
  obtain ⟨δ,hδ,hG⟩ := pulsePlaneIntegral_filter_removal (pulsePlaneExpansion_gapFlight c T)
    (fun _ h => (pulseGapFlight_integral c h T).1) ha hr hR hs (rareGapFilter cut D)
    (rareGapFilter_measurable cut D) (rareGapFilter_contract cut D) (rareGapFilter_tendsto_ae cut D)
  refine ⟨4*R,by linarith,fun L => ε L + 2 * δ L,?_,fun L =>
    ⟨add_nonneg (hS L).1 (mul_nonneg two_pos.le (hG L).1),fun g hg => ?_⟩⟩
  · simpa only [mul_zero,add_zero] using hε.add (hδ.const_mul 2)
  rw [pulseCubicFlight_polar,pulseCubicFlight_polar,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),add_mul,mul_assoc]
  exact add_le_add ((hS L).2 g hg) (mul_le_mul_of_nonneg_left ((hG L).2 g hg) two_pos.le)

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {N : ℕ}
    {P : WickVertexCubeFamily N} {w : SplittingWindows N c} {B : ℕ → Op x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}

theorem pulseCoefficientLimit_of_flight (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    (e : Canonical.Background x)
    (h : ∀ T z (hz : Annular (amplitude c.hbar z)) {r : Amp},
      Canonical.ReturnWave e (closingPulse c T z hz) r →
      ∀ v : Label, Annular (amplitude c.hbar v) →
        2*c.hbar*(pairAmp r (freeFlight T (amplitude c.hbar v))).im =
        pulsePolar (pulseCubicFlight c T (fun _ => 1) (fun _ => 1))
          (amplitude c.hbar z) (amplitude c.hbar v)) :
    PulseCoefficientLimit e w S B (lateShear c) := by
  apply pulseCoefficientLimit_of_dual (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hB
  intro T z hz r hr
  obtain ⟨R,hR,ε,hε,hBound⟩ := pulseCubicFlight_filter_removal c (lateShear c).cut
    (datedGapCut c W j₀ w.d) T hz
  refine ⟨R,hR,ε,hε,?_⟩
  filter_upwards [pulseCoefficient_filtered p hF hw hB hz T] with L hL
  refine ⟨(hBound L).1,fun v hv => ?_⟩
  dsimp only
  rw [h T z hz hr v hv,hL _ hv]
  exact (hBound L).2 _ hv

end QG.Scalar.Dynamics.Radiation

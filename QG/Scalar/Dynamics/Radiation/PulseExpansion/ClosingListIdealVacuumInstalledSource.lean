import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSourcePrice
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetFrames

/-! The pulse support selects a fixed forcing before the strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {H : Hilbert} {c : Constants} {N : ℕ}

theorem idealVacuumInstalled_leading_weight (c : Constants) {L : ℝ} (hL : 1 ≤ L)
    {p : ℕ} {u : Amp} (hu : Amplitude u) (hSupp : ∀ k ∉ pulseRegion L p, u k = 0) :
    Amplitude (weightAmp (softConcentrationWeight c 255) u) :=
  (idealColour_radial_interval_weights c hu
    (show 0 < 1/(L*pulseWidth L^p) by positivity [pulseWidth_one hL])
    (R := pulseWidth L^p/L) (fun k hk => by
      by_contra hn
      exact hk (hSupp k hn))).2 255

theorem idealVacuumInstalled_source_stable
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) {B : ℕ → Op H} (hB : PulseContacts P R ρ w S B)
    (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n))
    (T : ℕ → Fin 2 → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ M i (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T M i v)))
    {L : ℝ} (hL : 1 ≤ L) {p : ℕ} (hSize : 6*pulseWidth L^p ≤ L)
    (i : Fin 2) {u : Amp} (hu : Amplitude u)
    (huW : Amplitude (weightAmp (softConcentrationWeight c 255) u))
    (hSupp : ∀ k ∉ pulseRegion L p, u k = 0) :
    ∃ f : H.E, ∀ᶠ M : ℕ in atTop,
      idealColourQuadratic S c (T M i) hu huW (idealVacuumSource_vacuum S c) = f := by
  obtain ⟨Ts,K,hK,hTs,hBand⟩ := pulse_contact_bands P R hρ hρ₀ hρ₁ w S hB V hV
  let Ω := idealVacuumSource_vacuum S c
  let Qn n := idealColourQuadratic S c (Ts n) hu huW Ω
  let E := (S.fock c.hbar).energy
  have hVac (d : ℝ) (hd : 0 ≤ d) : E.P (Iic d) (Ω : H.E) = (Ω : H.E) := by
    have hv : Graph E.operator (Ω : H.E) ((0 : ℝ) • (Ω : H.E)) := by
      change Graph (S.fock c.hbar).energy.operator (S.fock c.hbar).o ((0 : ℝ) • (S.fock c.hbar).o)
      simpa only [zero_smul] using vacuum_energy (S.fock c.hbar)
    apply projectionFixed E measurableSet_Iic
    exact ((eigenLaw E 0 (Ω : H.E)).mp hv).mono fun e he => by simpa only [he, mem_Iic] using hd
  refine ⟨∑ n ∈ pulseIndices w L p i, Qn n, ?_⟩
  filter_upwards [pulseIndices_prefix w hL hSize i] with M hM
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
  change idealColourQuadratic S c (T M i) hu huW Ω = _
  rw [← idealColourShell_sum_eq_prefix w S V Ts hTs i M (T M i) (hT M i),
    idealColourQuadratic_sum, LinearMap.sum_apply]
  apply (Finset.sum_subset (s₂ := J) hM.1 ?_).symm
  intro n hn hn'
  have h := (hBand n).2.2.2 hu huW
  have hCap := h.cap 1 le_rfl Ω (hVac _ (by positivity [h.radius]))
  have hShellNorm : ‖Qn n‖ ≤ K*pulseShellCost w n u := by
    simpa only [Qn, mul_one, Ω, idealVacuumSource_vacuum, Subtype.coe_mk, S.vac_norm] using hCap
  change Qn n = 0
  apply norm_le_zero_iff.mp
  exact hShellNorm.trans_eq (by simp [pulseShellCost, pulseRegion_unused hSupp (hM.2 n hn hn')])

end QG.Scalar.Dynamics.Radiation

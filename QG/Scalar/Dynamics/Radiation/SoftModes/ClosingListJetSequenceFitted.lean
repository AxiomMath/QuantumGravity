import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSequenceRun
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetFitted

/-! Fitted energy endpoints from the power-small history paths. -/

noncomputable section

open Filter Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private pulse_price_subpower from QG.Scalar.Dynamics.Radiation.Counting.PulseJetEndpoint

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ} {e : Canonical.Background x}

set_option maxHeartbeats 1400000 in
/-- The same paths used for the signed letter comparisons supply a smooth
fitted endpoint for any freely closed power-small sequence. -/
theorem powerHistory_fitted (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors x.H) (A : Shear c) (B₀ : WhiteBasis)
    (B : ℕ → Op x.H) (hB : PulseContacts P R ρ w S B) (hC : PulseCoefficientLimit e w S B A)
    (d : ℕ) (hd : 32 ≤ d) {h : History} (hh : closing c h) {L b : ℕ → ℝ}
    (hSignal : SmallSignal L b) (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16:ℝ)/d)) :
    ∃ (G : ℝ → ℝ) (Z V : ℕ → Amp),
      subpower atTop id G 0 ∧ (∀ n, SmoothEnergy (pulseEnergy c (L n) (Z n))) ∧
      (∀ᶠ n in atTop, 1 ≤ G (L n) ∧
        PowerHistory w S B A (L n) (b n) (G (L n)) 2 d 0 0 h (Z n) (V n) ∧
        PulseJet (L n) (b n) (G (L n)) (2+d*11*h.length) 0 (V n) (Z n) ∧
        (∀ k ∉ pulseRegion (L n) (2+d*11*h.length), V n k = 0) ∧
        pulseEnergy c (L n) (V n) = closingListCoefficient c w S B A (L n) 0 h) ∧
      FittedReturn e h b (fun n => pulseEnergy c (L n) (Z n)) := by
  obtain ⟨G,hG,hRun⟩ := powerHistory_exists P R hρ hρ₀ hρ₁ w S A B₀ B hB 2 le_rfl d hd h hh
    (radialSubpower_const 0)
  let q := 2+d*11*h.length
  let Good (n : ℕ) (Z V : Amp) := 1 ≤ L n ∧ 1 ≤ G (L n) ∧
    PowerHistory w S B A (L n) (b n) (G (L n)) 2 d 0 0 h Z V ∧
    PulseJet (L n) (b n) (G (L n)) q 0 V Z ∧ (∀ k ∉ pulseRegion (L n) q, V k = 0) ∧
    pulseEnergy c (L n) V = closingListCoefficient c w S B A (L n) 0 h
  let ok n := ∃ Z V, Good n Z V
  have hOk : ∀ᶠ n in atTop, ok n := by
    filter_upwards [hSignal.1.eventually_ge_atTop 1,hSignal.1.eventually hRun,hb] with n hl hRun hb
    have hZero : PulseJet (L n) (b n) 0 2 0 0 0 := by
      refine ⟨zero_amplitude,fun _ _ => rfl,zero_amplitude,zero_amplitude,?_,?_⟩ <;>
        simp only [smul_zero,sub_zero,normAmp_zero,zero_mul,le_refl]
    obtain ⟨Z,V,hPath,hJet,hSupp,hEnergy⟩ := hRun.2 hb hZero (fun _ _ => rfl)
    refine ⟨Z,V,hl,hRun.1,hPath,hJet,hSupp,?_⟩
    simpa only [pulseEnergy_zero,freeFlight_zero_amp,zero_add] using hEnergy
  have hAll (n : ℕ) : ∃ Z V, SmoothEnergy (pulseEnergy c (L n) Z) ∧ (ok n → Good n Z V) := by
    by_cases hn : ok n
    · obtain ⟨Z,V,hZV⟩ := hn
      have hJet := hZV.2.2.2.1
      exact ⟨Z,V,(idealCentre_energy c q hZV.1 hJet.valid hJet.support).1,fun _ => hZV⟩
    · refine ⟨0,0,?_,fun hg => (hn hg).elim⟩
      rw [pulseEnergy_zero]
      exact Geometry.x_zero
  choose Z V hSmooth hChosen using hAll
  have hEndpoint : ∀ᶠ n in atTop, Good n (Z n) (V n) := hOk.mono fun n hn => hChosen n hn
  obtain ⟨r,hr⟩ := returnWave_of_closing e _ hh
  refine ⟨G,Z,V,hG,hSmooth,hEndpoint.mono (fun _ hn => hn.2),?_⟩
  apply fittedReturn_of_closingListCoefficient hC hh hr hSignal hSmooth
  intro m
  let C (l : ℝ) := (1+(1+c.hbar)*(1+pulseWidth l^q)^(m+1))*G l
  have hC' : subpower atTop id C 0 := radialSubpower_mul (pulse_price_subpower c q m) hG
  have hd₀ : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hRate := (tendsto_rpow_neg_atTop (div_pos (by norm_num : (0:ℝ) < 8) hd₀)).comp hSignal.1
  refine ⟨fun n => (L n)^(-(8:ℝ)/d),?_,?_⟩
  · simpa only [Function.comp_def,neg_div] using hRate
  filter_upwards [hEndpoint,hb,hSignal.1.eventually (pulse_subpower_power d (by omega) hC')]
    with n hn hb hSmall
  obtain ⟨hl,_,_,hJet,hSupp,hCoeff⟩ := hn
  have hIndicator : (pulseRegion (L n) q).indicator (V n) = V n := by
    funext k
    by_cases hk : k ∈ pulseRegion (L n) q
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk,hSupp k hk]
  obtain ⟨hA,hX,hBound⟩ := hJet.energy hl c m
  dsimp only at hA hX hBound ⊢
  rw [hIndicator,hCoeff] at hA hX hBound
  refine ⟨hA,hX,hBound.trans ?_⟩
  calc
    _ = b n ^ 2 * (C (L n) * |b n|) := by unfold C; rw [← sq_abs (b n)]; ring
    _ ≤ b n ^ 2 * (|C (L n)| * |b n|) := by gcongr; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hSmall hb) (sq_nonneg _)

end QG.Scalar.Dynamics.Radiation

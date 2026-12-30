import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareIdeal
import QG.Scalar.Dynamics.Radiation.Counting.FittedReturn
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent
import QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate

/-! The actual fitted single supplies the one-particle convergence in the
ideal comparison. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private toEnergy_toAmp X_zero_iff from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private endpoint_weighted_sub from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

variable {c : Constants} {x : Realized c}

/-- The normalized single is formed before multiplying by the count. Its representative is
total even at early indices outside the amplitude-domain hypothesis. -/
def closingList_fittedIdealSingle (S : Sectors x.H)
    (b : ℕ → ℝ) (y : ℕ → Amp) (n : ℕ) : x.H.E :=
  closingList_pulseSingle S (clockLabel (toAmp c ((b n^2)⁻¹ • y n))).property

/-- FittedReturn supplies convergence in the half-energy graph, hence
in every graph used by the ideal comparison. -/
theorem closingList_fittedIdealSingle_converges (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {e : Canonical.Background x} {d : History}
    {b : ℕ → ℝ} {y : ℕ → Amp} {r : Amp} (hr : Canonical.ReturnWave e d r)
    (hb : Tendsto b atTop (𝓝[≠] (0 : ℝ))) (hFit : FittedReturn e d b y)
    (p : ℝ) (hp : p ≤ 1/2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, x.F.energy.graphBound p
      (closingList_fittedIdealSingle S b y n-closingList_pulseSingle S hr.1) δ := by
  let g n := (b n^2)⁻¹ • y n
  let f n := toAmp c (g n)
  let a n := f n-r
  let A n := (clockLabel (f n)).property
  let v n := closingList_fittedIdealSingle S b y n
  let v₀ := closingList_pulseSingle S hr.1
  obtain ⟨hAmp,_⟩ := hFit.limits hr hb
  obtain ⟨hG,hGlim⟩ := hFit.energy hr hb
  have hEq (n : ℕ) : toEnergy c (a n) =ᵐ[volume] g n-toEnergy c r := by
    have h := toEnergy_toAmp c (g n)
    change toEnergy c (f n-r) =ᵐ[volume] _
    rw [toEnergy, endpoint_weighted_sub]
    exact h.sub EventuallyEq.rfl
  have hD (n : ℕ) : Amplitude (toEnergy c (a n)) :=
    amplitude_of_ae_eq
      (amplitude_sub (hG n) ((X_zero_iff _).mp (hr.2.1 0))) (hEq n).symm
  have hPrice : Tendsto (fun n => normAmp (a n)+normAmp (g n-toEnergy c r)) atTop (𝓝 0) := by
    simpa only [add_zero] using hAmp.2.2.add hGlim
  obtain ⟨hv₀,hv₀m⟩ := closingList_pulseSingle_spec S hr.1
  filter_upwards [hAmp.2.1,hPrice.eventually (gt_mem_nhds hδ)] with n hn hN
  obtain ⟨hv,hvm⟩ := closingList_pulseSingle_spec S (A n)
  have hv1 : S.wave 1 (v n) =ᵐ[volume] rareSingleSector (f n) := by
    exact hv.trans (EventuallyEq.of_eq (congrArg rareSingleSector (clockLabel_valid hn)))
  have hvOnly (m : ℕ) (hm : m ≠ 1) : S.wave m (v n) =ᵐ[volume] 0 := hvm m hm
  have hOne : S.wave 1 (v n-v₀) =ᵐ[volume] rareSingleSector (a n) :=
    (wave_sub_ae S 1 _ _).trans ((hv1.sub hv₀).trans (EventuallyEq.rfl))
  have hOther (m : ℕ) (hm : m ≠ 1) : S.wave m (v n-v₀) =ᵐ[volume] 0 :=
    (wave_sub_ae S m _ _).trans (by simpa only [sub_zero] using (hvOnly m hm).sub (hv₀m m hm))
  obtain ⟨z,hz,hzN⟩ := rareSingle_halfGraph S c (amplitude_sub hn hr.1) (hD n) hOne hOther
  rw [← hF] at hz
  have hzB : ‖z‖ ≤ normAmp (a n) + normAmp (toEnergy c (a n)) := by
    have h₁ : 0 ≤ normAmp (a n) := Real.sqrt_nonneg _
    have h₂ : 0 ≤ normAmp (toEnergy c (a n)) := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg h₁ h₂)).mp
    nlinarith [mul_nonneg h₁ h₂]
  rw [normAmp_ae_eq (hEq n)] at hzB
  obtain ⟨out,hOut,hOutN⟩ := powerMono (freeOrbit x.F c.quantum).positive hp hz
  exact ⟨out,hOut,hOutN.trans (hzB.trans hN.le)⟩

/-- Apply the oriented comparison to the single of the commonly fitted
endpoint, using the same phase and signed derivative as in the norm input. -/
theorem closingList_rareOriented_of_fittedIdealNorm (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (d : History) (hd : closing c d) (D : RareGapCut)
    (e : Canonical.Background x) {r : Amp} (hr : Canonical.ReturnWave e d r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {M c₀ C : ℝ} (hM : 0 < M) (hc : 0 < c₀) (hC : 0 ≤ C)
    (hRange : ∀ᶠ n in atTop, (L n)^(-M) ≤ closingRareScale L b n)
    (q : ℕ → ℂ) (hq : ∀ n, ‖q n‖ = 1) {y : ℕ → Amp} (hFit : FittedReturn e d b y)
    (hQuiet : ∀ m : ℕ, ∃ K, ∀ᶠ n in atTop,
      x.F.energy.graphBound m (closingSpectralRun w d (L n) (b n) x.F.o) K)
    (hOpening : ∃ F : ℕ → ℝ, subpower atTop L F 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w d (L n)-rareReturn_filteredPairColumn S d hd D (L n))
        (F n/L n))
    (hNorm : ∀ᶠ n in atTop,
      let s := countScale L b n
      let ρ := closingRareScale L b n
      ‖q n • closingSpectralRun w d (L n) (b n) x.F.o-x.F.o -
        ((s : ℂ) • closingList_fittedIdealSingle S b y n +
          (b n : ℂ) • rareReturn_exitDerivative w d (L n))‖ ≤
        C*(ρ^2+ρ*(L n)^(-c₀))) :
    ClosingListPulseOriented w S d r L b :=
  closingList_rareOriented_of_idealNorm w S hF d hd D e hr hsmall hs hM hc hC hRange q hq
    (closingList_fittedIdealSingle S b y) hQuiet
    (fun p hp δ hδ => closingList_fittedIdealSingle_converges S hF hr hsmall.2 hFit p hp.2.le δ hδ)
    hOpening hNorm

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Dynamics.Radiation.Counting.PulseJetSamples
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! The physical energy and amplitude errors of a closing pulse,
before multiplying the displacement by the count scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amp_indicator_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {c : Constants} {H : Hilbert} {x : Realized c} {N : ℕ} {w : SplittingWindows N c}
    {S : Sectors H} {B : ℕ → Op H} {A : Shear c} {T : ℝ} {a : Amp}
    {L b : ℕ → ℝ} {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ}

theorem PulseSamples.ball (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (Z : Unitary x.H x.H) (hZ : w.Rotation P R₀ ρ S Z)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (ha : Annular a)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀)
    {X : ℕ → Amp} {f : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n))}
    (h : PulseSamples w S B₀ M F G X f) :
    InnerBall x A S B Z T a
      (fun n => countScale L b n • toAmp c ((b n ^ 2)⁻¹ • pulseEnergy c (L n) (X n)))
      L b (fun n => (f n).phase) := by
  obtain ⟨K,hK,hBall⟩ := innerBall_of_symbol_motion P R₀ hρ hρ₀ hρ₁ w hw hd A S B hF Z hZ
    hL hb T ha f hB (h.motion hL)
  refine ⟨K,hK,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,h.2.2.2,hBall] with n hn hX hB
  intro j hj v hv
  rw [countScale,hX.1.displacement hn S c]
  exact hB j hj v hv

/-- Retain exactly the laboratory frequencies used at the last Taylor step. -/
def pulseCoefficient (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (l : ℝ) : Amp :=
  pulseEnergy c l ((pulseRegion l (pulseDepth 11)).indicator (pulseSecond w S B A T a l 11))

private theorem pulseEnergy_sub (c : Constants) (l d : ℝ) (f g : Amp) :
    pulseEnergy c l (f - d • g) = pulseEnergy c l f - d • pulseEnergy c l g := by
  funext k i
  simp only [pulseEnergy,toEnergy,weightedAmp,dilate,Pi.smul_apply,Pi.sub_apply,
    Complex.real_smul,Complex.ofReal_inv]
  ring

private theorem pulse_price_subpower (c : Constants) (q m : ℕ) :
    subpower atTop id (fun l => 1+(1+c.hbar)*(1+pulseWidth l^q)^(m+1)) 0 := by
  apply freePrice_add (radialSubpower_const 1)
  apply radialSubpower_mul (radialSubpower_const _)
  simp only [← Real.rpow_natCast (n := m+1)]
  apply radialSubpower_rpow (Nat.cast_nonneg _) (freePrice_add (radialSubpower_const 1)
    (pulseWidth_pow q))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
  have hp := pulseWidth_one hl
  positivity

theorem PulseJet.energy {l t K : ℝ} {q : ℕ} {f v : Amp}
    (h : PulseJet l t K q 0 v f) (hl : 1 ≤ l) (c : Constants) (m : ℕ) :
    let δ := pulseEnergy c l f - t^2 • pulseEnergy c l ((pulseRegion l q).indicator v)
    Amplitude (toAmp c δ) ∧ ScalarModel.X m δ ∧
      normAmp (toAmp c δ) + xNorm m δ ≤
        (1+(1+c.hbar)*(1+pulseWidth l^q)^(m+1))*K*|t|^3 := by
  let I := pulseRegion l q
  let u := I.indicator (f - t^2 • v)
  have hI := pulseRegion_measurable l q
  have hv := amplitude_sub h.valid (line_valid h.second (t^2))
  have hu : Amplitude u := amplitude_indicator hv hI
  have hE : u = f - t^2 • I.indicator v := by
    funext k
    by_cases hk : k ∈ I
    · simp [u,hk]
    · simp [u,hk,h.support k hk]
  have hN := h.secondError
  rw [smul_zero,sub_zero] at hN
  have hU : normAmp u ≤ K*l*|t|^3 := (amp_indicator_norm_le hv hI).trans hN
  obtain ⟨hSmooth,hAmp,hLabel,hWeight⟩ :=
    idealCentre_energy c q hl hu (fun k hk => indicator_of_notMem hk _)
  have hl₀ := zero_lt_one.trans_le hl
  have hNorm := congrArg normAmp hLabel
  rw [normAmp_real_smul _ hAmp,abs_of_pos hl₀,normAmp_dilate (inv_pos.mpr hl₀)] at hNorm
  dsimp only
  rw [← pulseEnergy_sub,← hE]
  refine ⟨hAmp,hSmooth m,?_⟩
  have hA : normAmp (toAmp c (pulseEnergy c l u)) = normAmp u/l := by
    rw [eq_div_iff hl₀.ne',mul_comm]
    exact hNorm
  rw [hA]
  let D := (1+c.hbar)*(1+pulseWidth l^q)^(m+1)
  have hw := pulseWidth_one hl
  have hc := c.quantum
  have hD : 0 ≤ D := by unfold D; positivity
  refine (add_le_add_right (hWeight m) (normAmp u/l)).trans ?_
  change normAmp u/l + D/l * normAmp u ≤ (1+D)*K*|t|^3
  calc
    _ = (1+D)/l * normAmp u := by ring
    _ ≤ (1+D)/l * (K*l*|t|^3) := by gcongr
    _ = _ := by field_simp

theorem PulseSamples.energy {X : ℕ → Amp}
    {f : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n))}
    (h : PulseSamples w S B M F G X f) (hL : Tendsto L atTop atTop)
    (hb : BoundedCounts L b) (m : ℕ) :
    ∀ᶠ n in atTop,
      let δ := pulseEnergy c (L n) (X n) - b n ^ 2 • pulseCoefficient w S B A T a (L n)
      Amplitude (toAmp c δ) ∧ ScalarModel.X m δ ∧
        normAmp (toAmp c δ) + xNorm m δ ≤ b n ^ 2 * (L n)^(-1/4:ℝ) := by
  let C l := (1+(1+c.hbar)*(1+pulseWidth l^(pulseDepth 11))^(m+1))*G l
  have hC : subpower atTop id C 0 :=
    radialSubpower_mul (pulse_price_subpower c (pulseDepth 11) m) h.2.1
  obtain ⟨D,hD⟩ := hb
  filter_upwards [hL.eventually_ge_atTop 1,h.2.2.2,
    hL.eventually (pulse_subpower_small hC (le_max_left 0 D))] with n hn hX hSmall
  obtain ⟨hA,hE,hN⟩ := hX.1.energy hn c m
  refine ⟨hA,hE,hN.trans ?_⟩
  calc
    C (L n)*|b n|^3 = b n^2 * (C (L n)*|b n|) := by rw [← sq_abs (b n)]; ring
    _ ≤ b n^2 * (|C (L n)| * |b n|) := by gcongr; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hSmall ((hD n).trans (le_max_right _ D))) (sq_nonneg _)

end QG.Scalar.Dynamics.Radiation

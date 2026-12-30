import QG.Scalar.Dynamics.Radiation.Counting.PulseJetTrack
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSymbolMotion

/-! Specialize the common interval of strengths to arbitrary bounded
count sequences, including possible zero strengths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private outgoing_subpower_of_comp from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

variable {c : Constants} {H : Hilbert} {N : ℕ} {w : SplittingWindows N c}
    {S : Sectors H} {B : ℕ → Op H} {A : Shear c} {T : ℝ} {a : Amp}
    {L b : ℕ → ℝ}

def pulseEnergy (c : Constants) (L : ℝ) (X : Amp) : Amp :=
  toEnergy c (L⁻¹ • dilate L⁻¹ X)

theorem pulseEnergy_zero (c : Constants) (l : ℝ) : pulseEnergy c l 0 = 0 := by
  funext k i
  simp [pulseEnergy,toEnergy,weightedAmp,dilate]

theorem PulseJet.displacement {l t G : ℝ} {v X : Amp}
    (h : PulseJet l t G (pulseDepth 11) 0 v X) (hl : 1 ≤ l)
    (S : Sectors H) (c : Constants) :
    S.displacement ((l*t^2) • toAmp c ((t^2)⁻¹ • pulseEnergy c l X)) =
      S.displacement (dilate l⁻¹ X) := by
  have hl₀ := zero_lt_one.trans_le hl
  by_cases ht : t = 0
  · have hn := h.firstError
    rw [ht,zero_smul,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
      ← ampLp_norm h.valid] at hn
    have hx := norm_le_zero_iff.mp hn
    have he : X =ᵐ[volume] 0 := (frameRep_ampLp h.valid).symm.trans
      (by rw [hx]; exact realFrame_rep_zero)
    have hz : dilate l⁻¹ (0 : Amp) = 0 := by funext k i; simp [dilate]
    rw [ht,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_smul]
    apply S.displacement_congr zero_amplitude (dilate_valid (inv_pos.mpr hl₀) h.valid)
    exact ((dilate_congr_amp (inv_pos.mpr hl₀) he).trans (EventuallyEq.of_eq hz)).symm
  · rw [toAmp_smul_eq,smul_smul,mul_inv_cancel_right₀ (pow_ne_zero 2 ht)]
    exact congrArg S.displacement (idealCentre_energy c _ hl h.valid h.support).2.2.1

/-- The finite initial segment of a sequence carries no estimates.
Supply only the exact two impulse exits and the free zero label there. -/
private def pulse_initial_frames (A : Shear c) (T : ℝ) {a : Amp} (ha : Amplitude a)
    (l t : ℝ) : PulseFrames A T a l t (dilate l⁻¹ 0) := by
  let e j := (t:ℂ) • innerPulseImpulseEdge T a l j
  let g (j : ℕ) := if 1 ≤ l ∧ (j = 3 ∨ j = 9) then idealImpulseExit A l 0 (e (j-1)) else 0
  let θ (j : ℕ) := if j = 2 ∨ j = 8 then idealImpulseAngle A l 0 (e j) else 0
  refine ⟨g,θ,?_,by simp [g],?_,?_,?_⟩
  · intro j _
    unfold g
    split
    · next h =>
        have hl := zero_lt_one.trans_le h.1
        exact idealImpulseExit_valid A hl zero_amplitude (amplitude_smul _
          (innerPulseImpulseEdge_valid hl ha (by omega)))
    · exact zero_amplitude
  · funext k i
    simp [g,dilate]
  · intro hl j hj
    rcases hj with rfl | rfl <;> simp [g,e,θ,hl]
  · refine ⟨?_,by simp [θ]⟩
    funext k i
    simp [g,freeFlight]

/-- The small and large graph comparisons use this one choice of fitted
displacements and phases. No lower bound on the count is needed. -/
def PulseSamples (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (M : ℕ → ℝ) (F : ℝ) (G : ℝ → ℝ) (X : ℕ → Amp)
    (P : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n))) : Prop :=
  1 ≤ F ∧ subpower atTop id G 0 ∧
    (∀ n, SmoothEnergy (pulseEnergy c (L n) (X n)) ∧ Amplitude (toAmp c (pulseEnergy c (L n) (X n)))) ∧
    ∀ᶠ n in atTop, PulseJet (L n) (b n) (G (L n)) (pulseDepth 11) 0
      (pulseSecond w S B A T a (L n) 11) (X n) ∧ PulseTrack w S B M F (G (L n)) (P n)

set_option maxHeartbeats 850000 in
theorem pulseSamples_exists (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (A : Shear c) (B₀ : WhiteBasis)
    (T : ℝ) {a : Amp} (ha : Annular a) (hB : PulseContacts P R ρ w S B)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) :
    ∃ M F G X, ∃ Z : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n)),
      PulseSamples w S B M F G X Z ∧
      ∀ᶠ l : ℝ in atTop, ∀ {t : ℝ}, l*t^2 ≤ 1 →
        ∃ (u : Amp) (f : PulseFrames A T a l t (dilate l⁻¹ u)),
          PulseJet l t (G l) (pulseDepth 11) 0 (pulseSecond w S B A T a l 11) u ∧
            PulseTrack w S B M F (G l) f := by
  classical
  obtain ⟨D,hD⟩ := hb
  obtain ⟨M,F,G,hF,hG,hTrack⟩ :=
    pulseTrack_exists P R hρ hρ₀ hρ₁ w S A B₀ T ha (le_max_left 1 D)
  let Good (n : ℕ) (X : Amp) (Z : PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ X)) :=
    PulseJet (L n) (b n) (G (L n)) (pulseDepth 11) 0
      (pulseSecond w S B A T a (L n) 11) X ∧ PulseTrack w S B M F (G (L n)) Z
  let ok n := 1 ≤ L n ∧ ∃ X Z, Good n X Z
  have hok : ∀ᶠ n in atTop, ok n := by
    filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hTrack] with n hn h
    exact ⟨hn,h.2 hB ((hD n).trans (le_max_right _ D))⟩
  have hAll (n : ℕ) : ∃ X Z, (SmoothEnergy (pulseEnergy c (L n) X) ∧
      Amplitude (toAmp c (pulseEnergy c (L n) X))) ∧ (ok n → Good n X Z) := by
    by_cases hn : ok n
    · obtain ⟨hl,X,Z,hX⟩ := hn
      have h := idealCentre_energy c _ hl hX.1.valid hX.1.support
      exact ⟨X,Z,⟨h.1,h.2.1⟩,fun _ => hX⟩
    · refine ⟨0,pulse_initial_frames A T ha.1 (L n) (b n),?_,fun h => (hn h).elim⟩
      rw [pulseEnergy_zero,toAmp_zero]
      exact ⟨Geometry.x_zero,zero_amplitude⟩
  choose X Z hValid hGood using hAll
  refine ⟨M,F,G,X,Z,⟨hF,hG,hValid,hok.mono fun n hn => hGood n hn⟩,?_⟩
  filter_upwards [hTrack] with l h
  exact fun ht => h.2 hB (ht.trans (le_max_left 1 D))

theorem PulseSamples.motion {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ} {X : ℕ → Amp}
    {Z : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n))}
    (h : PulseSamples w S B M F G X Z) (hL : Tendsto L atTop atTop) :
    PulseSymbolMotion S w B Z := by
  refine ⟨M,G ∘ L,outgoing_subpower_of_comp hL h.2.1,?_⟩
  filter_upwards [h.2.2.2] with n hn
  intro j i t hj hs
  obtain ⟨Y,h₀,h₁,h₂,h₃,hY⟩ := hn.2.colours hj hs
  refine ⟨Y,h₀,h₁,h₂,h₃,hY.centre,?_⟩
  filter_upwards [hY.test] with k hk
  intro s ht
  exact ⟨(hk s ht).1,(hk s ht).2.2.2.trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (abs_nonneg _))⟩

end QG.Scalar.Dynamics.Radiation

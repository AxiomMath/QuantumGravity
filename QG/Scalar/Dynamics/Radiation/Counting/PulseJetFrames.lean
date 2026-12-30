import QG.Scalar.Dynamics.Radiation.Counting.PulseJetRun

/-! The comoving frames for the same paths and displacement representatives. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private idealImpulseLabDrift idealImpulseTranslated from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

variable {c : Constants} {H : Hilbert} {N : ℕ} {w : SplittingWindows N c}
    {S : Sectors H} {B : ℕ → Op H} {A : Shear c} {T L b G F t : ℝ}
    {a u v : Amp} {X : ℕ → Amp} {θ : ℕ → ℝ}

/-- Common exponent covering all centre, velocity and derivative supports. -/
def pulseExtent := pulseDepth 11 + 1

def PulseRun.frames (h : PulseRun w S B A T a L b G 11 X θ)
    (hL : 1 ≤ L) : PulseFrames A T a L b (dilate L⁻¹ (X 11)) where
  labels j := dilate L⁻¹ (X j)
  angle := θ
  valid j hj := dilate_valid (inv_pos.mpr (zero_lt_one.trans_le hL)) (h.jet j hj).valid
  start := by
    rw [h.start]
    funext k i
    simp [dilate]
  finish := rfl
  impulse := by
    intro _ j hj e
    have h₀ := zero_lt_one.trans_le hL
    obtain ⟨he,hθ⟩ := (h.path j (by omega)).impulse hj
    refine ⟨?_,hθ⟩
    unfold idealImpulseExit idealImpulseLabDrift idealImpulseTranslated
    rw [dilate_inverse h₀]
    exact dilate_congr_amp (inv_pos.mpr h₀) he
  wait := by
    have h₀ := zero_lt_one.trans_le hL
    obtain ⟨he,hθ⟩ := (h.path 5 (by decide)).wait rfl
    refine ⟨?_,hθ⟩
    rw [he,← flight_dilate (inv_pos.mpr h₀),inv_mul_cancel_left₀ h₀.ne']

/-- Uniform data at each signed colour. The two error tests concern the
same velocity. The strength-relative estimate is used on the vacuum. -/
structure PulseTrackColour (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (i : Fin 2) (M : ℕ → ℝ) (L b F G : ℝ) (u : Amp)
    (Z : IdealColourFinitePath (-1/c.hbar) t) : Prop where
  leading : Amplitude u ∧ normAmp u ≤ F*L ∧ ∀ k ∉ pulseRegion L pulseExtent, u k = 0
  centre : ∀ s ∈ uIcc 0 t,
    ∃ y, PulseCentre c L M y ∧ Z.centre s = dilate L (L • toAmp c y)
  support : ∀ s ∈ uIcc 0 t, normAmp (Z.centre s) ≤ F*L*|b| ∧
    ∀ k ∉ pulseRegion L pulseExtent, Z.centre s k = 0
  near : ∀ s ∈ uIcc 0 t, normAmp (Z.centre s - b • u) ≤ G*L*b^2
  test : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
    let J := wickVertexDyadic_colourBlockPrefix w.d i n
    let R := pulseContactBlock S B J
    let δ := idealColourVelocity S c R (Z.amplitude s) - Z.velocity s
    PulseSymbolTest S c R L (Z.centre s) (Z.velocity s) (Z.scalar s) ∧
      (∀ᵐ k ∂volume, k ∉ pulseRegion L pulseExtent → δ k = 0) ∧
      normAmp (weightAmp (labelWeight 1) δ) ≤ b^2 ∧
      pulseQuadraticCost w L (Z.centre s) J ≤ G*|b|

structure PulseTrack (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (M : ℕ → ℝ) (F G : ℝ) {g : Amp} (P : PulseFrames A T a L b g) : Prop where
  positions : ∀ j ≤ 11, ∃ y, PulseCentre c L M y ∧ P.labels j = L • toAmp c y
  colours : ∀ {j i t}, j < 11 → innerPulseColourSlot j = some (i,t) →
    ∃ Z : IdealColourFinitePath (-1/c.hbar) t,
      Z.centre 0 = dilate L (P.labels j) ∧ Z.centre t = dilate L (P.labels (j+1)) ∧
      Z.action 0 = 0 ∧ P.angle j = -Z.action t ∧
      PulseTrackColour w S B i M L b F G (pulseLab L (pulseLeading T a j)) Z

theorem pulse_track_norm (hL : 0 < L) (hSmall : G*|b| ≤ 1)
    (hu : Amplitude u) (hN : normAmp u ≤ F*L)
    (hv : Amplitude v) (hNear : normAmp (v - b • u) ≤ G*L*b^2) :
    normAmp v ≤ (F+1)*L*|b| := by
  have he := normAmp_add_bound (amplitude_sub hv (line_valid hu b)) (line_valid hu b)
  rw [sub_add_cancel,normAmp_real_smul _ hu] at he
  have h := mul_le_of_le_one_left (show 0 ≤ L*|b| by positivity) hSmall
  rw [show G*|b| *(L*|b|) = G*L*b^2 by rw [← sq_abs b]; ring] at h
  exact he.trans ((add_le_add (hNear.trans h) (mul_le_mul_of_nonneg_left hN (abs_nonneg _))).trans_eq
    (by ring))

theorem PulseRun.near {j : ℕ} (h : PulseRun w S B A T a L b G 11 X θ) (hj : j < 11)
    {i : Fin 2} {Z : IdealColourFinitePath (-1/c.hbar) t}
    {hx : Amplitude (X j)}
    (hZ : PulseColourPath S c (pulseContactBlock S B (pulseIndices w L (pulseDepth (j+1)) i))
        L b G (pulseDepth (j+1)) hx Z) (s : ℝ) (hs : s ∈ uIcc 0 t) :
    normAmp (Z.centre s - b • pulseLab L (pulseLeading T a j)) ≤ 2*G*L*b^2 := by
  have he := h.jet j hj.le
  have hn := normAmp_add_bound (amplitude_sub (Z.amplitude s) hx)
    (amplitude_sub hx (line_valid he.linear b))
  rw [sub_add_sub_cancel] at hn
  exact hn.trans ((add_le_add (hZ.change s hs) he.firstError).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation

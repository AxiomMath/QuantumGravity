import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficientAlgebra

/-! The exact common-primitive formula for the eleven-letter coefficient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private idealImpulseDrift_opposite idealPulse_zero_velocity idealPulsePrefixColour_velocity
  idealPulsePrefix_velocity_join idealPulseEnergy_congr from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficientAlgebra
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {H : Hilbert} {N : ℕ}

private theorem idealPulseCoefficient_zeroLabel (S : Sectors H) (c : Constants) (B : Op H)
    {X : Amp} (hX : Amplitude X) (h : X = 0) :
    idealColourVelocity S c B hX = idealColourVelocity S c B zero_amplitude := by
  subst X
  rfl

private theorem idealPulseCoefficient_expand (w : SplittingWindows N c) (S : Sectors H)
    (B : ℕ → Op H) (A : Shear c) (T : ℝ) {a : Amp} (ha : Amplitude a) {L : ℝ} (hL : 0 < L) :
    let e := pulseLab L a
    let f := pulseLab L (freeFlight T a)
    let v (q : ℕ) (i : Fin 2) {X : Amp} (hX : Amplitude X) :=
      idealColourVelocity S c (pulseContactBlock S B (pulseIndices w L (pulseDepth q) i)) hX
    let he := pulseLab_valid hL ha
    let hf := pulseLab_valid hL (freeFlight_valid T ha)
    pulseSecond w S B A T a L 11 =ᵐ[volume]
      freeFlight (L*T) (idealImpulseDrift A e 0 + v 4 0 he + v 5 1 he) -
        (idealImpulseDrift A f 0 + v 8 0 hf + v 7 1 hf) := by
  intro e f v he hf
  let C (q : ℕ) (i : Fin 2) := pulseContactBlock S B (pulseIndices w L (pulseDepth q) i)
  have hZ (q : ℕ) (i : Fin 2) : idealColourVelocity S c (C q i) zero_amplitude =ᵐ[volume] 0 :=
    idealPulse_zero_velocity S c (C q i)
  have hZero : Amplitude (pulseLab L 0) := by rw [pulseLab_zero]; exact zero_amplitude
  have hVz (q : ℕ) (i : Fin 2) :
      idealColourVelocity S c (C q i) hZero = idealColourVelocity S c (C q i) zero_amplitude :=
    idealPulseCoefficient_zeroLabel S c (C q i) hZero (pulseLab_zero L)
  have hBefore : pulseSecond w S B A T a L 5 =ᵐ[volume]
      idealImpulseDrift A e 0 + v 4 0 he + v 5 1 he := by
    have hStep : pulseSecond w S B A T a L 5 =
        -idealColourVelocity S c (C 1 1) zero_amplitude -
          idealColourVelocity S c (C 2 0) zero_amplitude +
          idealImpulseDrift A e 0 + v 4 0 he + v 5 1 he := by
      have h₁ := pulseSecond_colour w S B A (j := 0) (t := -1) (T := T) (a := a) (L := L)
        (show Amplitude (pulseLab L (pulseLeading T a 0)) from hZero) (i := 1) rfl
      have h₂ := pulseSecond_colour w S B A (j := 1) (t := -1) (T := T) (a := a) (L := L)
        (show Amplitude (pulseLab L (pulseLeading T a 1)) from hZero) (i := 0) rfl
      have h₃ := pulseSecond_kick w S B A T a L (j := 2) (Or.inl rfl)
      have h₄ := pulseSecond_colour w S B A (j := 3) (t := 1) (T := T) (a := a) (L := L) he (i := 0) rfl
      have h₅ := pulseSecond_colour w S B A (j := 4) (t := 1) (T := T) (a := a) (L := L) he (i := 1) rfl
      rw [h₅,h₄,h₃,h₂,h₁]
      change (0 + (-1:ℝ) • idealColourVelocity S c (C 1 1) hZero +
        (-1:ℝ) • idealColourVelocity S c (C 2 0) hZero + idealImpulseDrift A e (pulseLab L 0) +
        (1:ℝ) • v 4 0 he + (1:ℝ) • v 5 1 he) = _
      rw [hVz 1 1,hVz 2 0,pulseLab_zero]
      simp only [zero_add,neg_one_smul,one_smul,sub_eq_add_neg]
    rw [hStep]
    filter_upwards [hZ 1 1,hZ 2 0] with k h₁ h₂
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,h₁,h₂,Pi.zero_apply,neg_zero,sub_zero,zero_add]
  have hAfter : pulseSecond w S B A T a L 11 =ᵐ[volume]
      pulseSecond w S B A T a L 6 - (idealImpulseDrift A f 0 + v 8 0 hf + v 7 1 hf) := by
    filter_upwards [hZ 10 0,hZ 11 1,idealImpulseDrift_opposite A hf] with k h₁ h₂ hNeg
    change idealColourVelocity S c (C 10 0) zero_amplitude k = 0 at h₁
    change idealColourVelocity S c (C 11 1) zero_amplitude k = 0 at h₂
    have hStep :
        pulseSecond w S B A T a L 11 =
          pulseSecond w S B A T a L 6 - v 7 1 hf - v 8 0 hf + idealImpulseDrift A (-f) f +
          idealColourVelocity S c (C 10 0) zero_amplitude + idealColourVelocity S c (C 11 1) zero_amplitude := by
      have h₇ := pulseSecond_colour w S B A (j := 6) (t := -1) (T := T) (a := a) (L := L) hf (i := 1) (by rfl)
      have h₈ := pulseSecond_colour w S B A (j := 7) (t := -1) (T := T) (a := a) (L := L) hf (i := 0) (by rfl)
      have h₉ := pulseSecond_kick w S B A T a L (j := 8) (Or.inr rfl)
      have h₁₀ := pulseSecond_colour w S B A (j := 9) (t := 1)
        (show Amplitude (pulseLab L (pulseLeading T a 9)) by
          rw [show pulseLeading T a 9 = 0 by rfl,pulseLab_zero]; exact zero_amplitude) (i := 0) (by rfl)
      have h₁₁ := pulseSecond_colour w S B A (j := 10) (t := 1)
        (show Amplitude (pulseLab L (pulseLeading T a 10)) by
          rw [show pulseLeading T a 10 = 0 by rfl,pulseLab_zero]; exact zero_amplitude) (i := 1) (by rfl)
      have hEdge : innerPulseImpulseEdge T a L 8 = -f := by
        change -freeFlight (L*T) (pulseLab L a) = -pulseLab L (freeFlight T a)
        rw [pulseLab_flight hL]
      rw [h₁₁,h₁₀,h₉,h₈,h₇]
      change (pulseSecond w S B A T a L 6 + (-1:ℝ) • v 7 1 hf +
        (-1:ℝ) • v 8 0 hf + idealImpulseDrift A (innerPulseImpulseEdge T a L 8) f +
        (1:ℝ) • idealColourVelocity S c (C 10 0) hZero +
        (1:ℝ) • idealColourVelocity S c (C 11 1) hZero) = _
      rw [hEdge,hVz 10 0,hVz 11 1]
      simp only [one_smul,neg_one_smul,sub_eq_add_neg]
    rw [hStep]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,h₁,h₂,add_zero] at hNeg ⊢
    rw [hNeg]
    abel
  rw [pulseSecond_wait] at hAfter
  exact hAfter.trans ((flight_congr _ hBefore).sub EventuallyEq.rfl)

private theorem idealPulsePrimitive_support
    {P : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) (hB : PulseContacts P R ρ w S B)
    (A : Shear c) {L : ℝ} (hL : 1 ≤ L) (hSize : 6*pulseWidth L^2 ≤ L)
    (M : ℕ) {f : Amp} (hf : Amplitude f)
    (hLab : ∀ k ∉ pulseRegion L 2, pulseLab L f k = 0)
    (hDrift : ∀ᵐ k ∂volume, k ∉ pulseRegion L 2 → idealImpulseDrift A (pulseLab L f) 0 k = 0) :
    Amplitude (idealPulsePrimitive w S B A L M f) ∧
      ∀ᵐ k ∂volume, k ∉ pulseRegion L 3 → idealPulsePrimitive w S B A L M f k = 0 := by
  have hv := pulseLab_valid (zero_lt_one.trans_le hL) hf
  rw [idealPulsePrimitive,dite_eq_left hv]
  refine ⟨amplitude_add (config_valid _) (idealColourVelocity_amplitude S c _ hv),?_⟩
  filter_upwards [hDrift,pulseRegion_velocity hρ₀ hρ₁ hB hL hSize (Finset.range M) hv hLab] with k hd hz hk
  rw [Pi.add_apply,hd (mt (@pulseRegion_mono L hL 2 3 (by decide) k) hk),hz hk,add_zero]

/-- At each sufficiently large laboratory scale the complete ordered
coefficient is the difference of a single primitive on the two incident
labels. The further prefix limit does not change this coefficient. -/
theorem idealPulsePrimitive_coefficient (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (_hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H) (hB : PulseContacts P R ρ w S B)
    (A : Shear c) (T : ℝ) {a : Amp} (ha : Annular a) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
      let u := idealPulsePrimitive w S B A L M
      let X := freeFlight (L*T) (u a) - u (freeFlight T a)
      Amplitude X ∧ (∀ᵐ k ∂volume, k ∉ pulseRegion L (pulseDepth 11) → X k = 0) ∧
      X =ᵐ[volume] pulseSecond w S B A T a L 11 ∧
      pulseCoefficient w S B A T a L =ᵐ[volume] pulseEnergy c L X := by
  obtain ⟨δ,R₁,hδ,hR₁,hAnn⟩ := ha.2.2
  obtain ⟨_,_,hDrift⟩ := idealImpulseDrift_annular A whiteBasis hδ hR₁.le
  filter_upwards [eventually_ge_atTop (1:ℝ), pulseWidth_eventually (pulseDepth 11),
    pulseRegion_fixed (M := R₁) hδ, hDrift] with L hL hSize hFix hDrift
  have hl := zero_lt_one.trans_le hL
  let f := freeFlight T a
  have hf : Amplitude f := freeFlight_valid T ha.1
  have hAnn' (k : Space3) (hk : ‖k‖ ∉ Icc δ R₁) : f k = 0 := by
    funext i
    simp [f,freeFlight,hAnn k hk]
  have haLab := pulseLab_valid hl ha.1
  have hfLab := pulseLab_valid hl hf
  have haSupp := pulseLab_support hl hFix hAnn
  have hfSupp := pulseLab_support hl hFix hAnn'
  have hDrift' (x : Amp) (hx : Amplitude x) (hAnnX : ∀ k, ‖k‖ ∉ Icc δ R₁ → x k = 0) :
      ∀ᵐ k ∂volume, k ∉ pulseRegion L 2 → idealImpulseDrift A (pulseLab L x) 0 k = 0 := by
    have h := (pulse_edge_support (T := T) (b := 1) hl hFix hx hAnnX (j := 2) (Or.inl rfl)).2
    rw [one_smul] at h
    exact (hDrift (pulseLab_valid hl hx) zero_amplitude h).2.1
  filter_upwards [eventually_ge_atTop ⌊pulseWidth L⌋₊] with M hM
  intro u X
  have hq₀ : 6*pulseWidth L^2 ≤ L := pulseRegion_size_mono hL (by decide) hSize
  obtain ⟨hu,huS⟩ := idealPulsePrimitive_support hρ₀ hρ₁ hB A hL hq₀ M ha.1 haSupp (hDrift' a ha.1 hAnn)
  obtain ⟨hv,hvS⟩ := idealPulsePrimitive_support hρ₀ hρ₁ hB A hL hq₀ M hf hfSupp (hDrift' f hf hAnn')
  have hX : Amplitude X := amplitude_sub (freeFlight_valid _ hu) hv
  have hXS : ∀ᵐ k ∂volume, k ∉ pulseRegion L (pulseDepth 11) → X k = 0 := by
    filter_upwards [huS,hvS] with k h₁ h₂ hk
    have hk' := mt (@pulseRegion_mono L hL 3 (pulseDepth 11) (by decide) k) hk
    have h₁' : u a k = 0 := h₁ hk'
    have h₂' : u (freeFlight T a) k = 0 := h₂ hk'
    funext i
    simp [X, freeFlight, h₁', h₂']
  let V (q : ℕ) (i : Fin 2) {Y : Amp} (hY : Amplitude Y) :=
    idealColourVelocity S c (pulseContactBlock S B (pulseIndices w L (pulseDepth q) i)) hY
  have hStable {q : ℕ} (hq : q ≤ 11) (i : Fin 2) {Y : Amp} (hY : Amplitude Y)
      (hy : ∀ k ∉ pulseRegion L 2, Y k = 0) :=
    idealPulsePrefixColour_velocity hρ₀ hρ₁ hB hL
      (pulseRegion_size_mono hL (show pulseDepth q ≤ pulseDepth 11 by unfold pulseDepth; omega) hSize)
      hM hY (fun k hk => hy k (mt (@pulseRegion_mono L hL 2 (pulseDepth q) (by unfold pulseDepth; omega) k) hk)) i
  have hStart : idealImpulseDrift A (pulseLab L a) 0 + V 4 0 haLab + V 5 1 haLab =ᵐ[volume] u a := by
    have hColour := ((hStable (q := 4) (by decide) 0 haLab haSupp).add
      (hStable (q := 5) (by decide) 1 haLab haSupp)).trans
        (idealPulsePrefix_velocity_join S B c w.d M haLab).symm
    simpa only [u,idealPulsePrimitive,dite_eq_left haLab,add_assoc] using
      (EventuallyEq.rfl (f := idealImpulseDrift A (pulseLab L a) 0)).add hColour
  have hEnd : idealImpulseDrift A (pulseLab L f) 0 + V 8 0 hfLab + V 7 1 hfLab =ᵐ[volume] u f := by
    have hColour := ((hStable (q := 8) (by decide) 0 hfLab hfSupp).add
      (hStable (q := 7) (by decide) 1 hfLab hfSupp)).trans
        (idealPulsePrefix_velocity_join S B c w.d M hfLab).symm
    simpa only [u,idealPulsePrimitive,dite_eq_left hfLab,add_assoc] using
      (EventuallyEq.rfl (f := idealImpulseDrift A (pulseLab L f) 0)).add hColour
  have hEq : pulseSecond w S B A T a L 11 =ᵐ[volume] X :=
    (idealPulseCoefficient_expand w S B A T ha.1 hl).trans ((flight_congr _ hStart).sub hEnd)
  have hWeighted : (pulseRegion L (pulseDepth 11)).indicator (pulseSecond w S B A T a L 11) =ᵐ[volume] X := by
    filter_upwards [hEq,hXS] with k he hs
    by_cases hk : k ∈ pulseRegion L (pulseDepth 11)
    · rw [indicator_of_mem hk,he]
    · rw [indicator_of_notMem hk,hs hk]
  exact ⟨hX,hXS,hEq.symm,idealPulseEnergy_congr c hl hWeighted⟩

end QG.Scalar.Dynamics.Radiation

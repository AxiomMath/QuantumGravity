import QG.Scalar.Fields.Newton.Activation.HighJetAlgebra

/-! The identity operator and equality on the actual first-variation lines. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}
    {B D W Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

theorem high_regular_zero {H : Hilbert} {G : Spectrum H} {m : ℕ} :
    BroadRegular G I m (fun _ => 0) :=
  ⟨fun _ => continuousOn_const,fun _ => ⟨0,le_rfl,fun _ _ _ => by simp⟩⟩

theorem HighJet.one (hL : Tendsto L atTop atTop) :
    HighJet c I L y (fun _ => 1) (fun _ _ => 1) := by
  have hLog := Real.tendsto_log_atTop.comp hL
  have hForm (G : Spectrum completedHilbert) (p : ℕ) : BroadImaginary J G p 0 0 := by
    intro n v _ a b _ _
    simp
  have hHamiltonian : BroadHamiltonian J I (fun _ => 0) := by
    have hReg : BroadRegular J I 3 (fun _ => 0) := high_regular_zero
    exact ⟨fun _ _ _ _ => by simp,hReg.1,hReg.2,fun p _ => ⟨0,le_rfl,fun _ _ => hForm J p⟩⟩
  refine ⟨fun _ _ => 0,fun _ _ => 0,.of_forall fun _ => HighVariation.zero c I,
    .of_forall fun n s _ => HighSecond.const c (toAmp c (y n s)) 1,high_subpower_const hL _,
    (HighScalar.constant (I := I) (high_subpower_const hLog 1)).bound,
    .of_forall fun _ => continuousOn_const,?_,.of_forall fun _ => high_regular_zero,
    .of_forall fun _ => hHamiltonian,
    fun p _ => ⟨_,high_subpower_const hLog 0,.of_forall fun _ _ _ G _ => hForm G p⟩,?_,?_,?_⟩
  · refine ⟨fun _ _ => 0,fun _ => high_subpower_const hLog 0,
      .of_forall fun n s _ => ⟨0,NewtonJetLine.const _ _ 1,?_⟩⟩
    intro p
    have hw : weightAmp (labelWeight p) 0 = 0 := funext fun _ => smul_zero _
    rw [hw,normAmp_zero]
  · simpa only [smul_zero] using (HighOrder.zero (c := c) (I := I) (k := 1) hL)
  · simpa only [smul_zero] using (HighOrder.zero (c := c) (I := I) (k := 2) hL)
  · intro k _
    refine ⟨fun _ _ => 1,.of_forall fun _ => ⟨0,high_regular_one⟩,?_,HighApprox.one hL⟩
    simpa only [smul_zero,add_zero,Complex.ofReal_one,one_smul,sub_self] using
      (HighOrder.zero (c := c) (I := I) (k := 3) hL)

/-- The scalar and its line through the centre determine every use
of the scalar in a displaced expansion. -/
theorem HighExpansion.congr (h : HighExpansion c I L y T t B D)
    (hop : ∀ᶠ n in atTop, T n = U n)
    (ht : ∀ᶠ n in atTop, ∀ s ∈ I, let f := toAmp c (y n s)
      t n f = u n f ∧ ∀ v : Amp, Amplitude v →
        (∀ j, Amplitude (weightAmp (labelWeight j) v)) →
        ∀ r : ℝ, t n (f + r • v) = u n (f + r • v)) :
    HighExpansion c I L y U u B D := by
  refine ⟨?_,?_,?_,?_,h.regular,h.quadratic,h.form,h.first,h.second,?_⟩
  · intro ξ hξ
    filter_upwards [h.op ξ hξ,hop] with n hn he
    rwa [← he]
  · obtain ⟨C,hC,hc⟩ := h.scalar
    refine ⟨C,hC,?_⟩
    filter_upwards [hc,ht] with n hn he
    intro s hs
    rw [← (he s hs).1]
    exact hn s hs
  · filter_upwards [h.continuous,ht] with n hn he
    exact hn.congr fun s hs => (he s hs).1.symm
  · obtain ⟨C,hC,hc⟩ := h.line
    refine ⟨C,hC,?_⟩
    filter_upwards [hc,ht] with n hn he
    intro s hs
    obtain ⟨g,hg,hgN⟩ := hn s hs
    refine ⟨g,⟨hg.valid,hg.weighted,hg.price,hg.stone,?_⟩,hgN⟩
    intro v hv hvW
    rw [← funext ((he s hs).2 v hv hvW)]
    exact hg.deriv v hv hvW
  · intro k hk
    obtain ⟨P,hP,h₃,hA⟩ := h.expansion k hk
    refine ⟨P,hP,h₃.congr ?_,?_⟩
    · filter_upwards [ht] with n hn
      intro s hs
      rw [(hn s hs).1]
    · intro φ hφ s hs hy R D' v hv ξ hξ
      filter_upwards [hA φ hφ s hs hy R D' v hv ξ hξ,hφ.eventually hop] with n hn he
      rwa [← he]

theorem HighJet.congr_lines (h : HighExpansion c I L y T t B D)
    (hVar : ∀ᶠ n in atTop, HighVariation c I (B n) (D n))
    (hSecond : ∀ᶠ n in atTop, ∀ s ∈ I, HighSecond c (toAmp c (y n s)) (t n) (D n s))
    (hop : ∀ᶠ n in atTop, T n = U n)
    (ht : ∀ᶠ n in atTop, ∀ s ∈ I, let f := toAmp c (y n s)
      t n f = u n f ∧ ∀ v : Amp, Amplitude v →
        (∀ j, Amplitude (weightAmp (labelWeight j) v)) →
        ∀ r : ℝ, t n (f + r • v) = u n (f + r • v)) :
    HighJet c I L y U u := by
  refine ⟨B,D,hVar,?_,h.congr hop ht⟩
  filter_upwards [hSecond,ht] with n hn he s hs
  exact (hn s hs).congr fun v hv hw => .of_forall fun r => ((he s hs).2 v hv hw r).symm

theorem HighJet.congr (h : HighJet c I L y T t)
    (he : ∀ᶠ n in atTop, T n = U n ∧ ∀ f, t n f = u n f) :
    HighJet c I L y U u := by
  obtain ⟨B,D,hVar,hSecond,h⟩ := h
  exact HighJet.congr_lines h hVar hSecond (he.mono fun _ e => e.1)
    (he.mono fun _ e _ _ => ⟨e.2 _,fun _ _ _ _ => e.2 _⟩)

end QG.Scalar.Fields

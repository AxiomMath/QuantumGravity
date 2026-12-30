import QG.Scalar.Fields.Newton.Cubic.NewtonArcFlow
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeedSub
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Signed arcs with a prescribed displacement bound and every weighted derivative. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newton_lower_label)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The arc starts at the actual incident amplitude and satisfies the
weighted velocity identities throughout the closed signed interval. -/
def ShortArc {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (δ : ℝ) (j : ℕ) (s : Finset ℕ) (L : ℝ)
    (x : Amp) (f : ℝ → Amp) : Prop :=
  ∃ (hL : 1 ≤ L) (hf : ∀ u, Amplitude (f u)), f 0 = x ∧
    (∀ u m, Amplitude (weightAmp (labelWeight m) (f u))) ∧
    ∀ u ∈ Icc (-1 : ℝ) 1,
      let g := newtonCubicSpeed C w δ j s hL (hf u)
      Amplitude g ∧ (∀ m, Amplitude (weightAmp (labelWeight m) g)) ∧
        ∀ m, HasDerivAt (fun t => ampLp (weightAmp (labelWeight m) (L • f t)))
          (ampLp (weightAmp (labelWeight m) g)) u

/-- The small-speed and local Lipschitz estimates price the whole arc in
one prescribed label norm. The flow retains its identities at all orders. -/
theorem short_arc_motion {N j₀ : ℕ} {c : Constants} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    {δ D ε : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (_hL : 1 ≤ L) (z : Bool) (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ (j : ℕ) {x : Amp}, Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
        normAmp (weightAmp (labelWeight n) x) + ε ≤ D →
        ∃ f : ℝ → Amp, ShortArc C w δ j s L x f ∧
          ∀ u ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight n) (f u - x)) ≤ ε := by
  have hRate : 0 < ε / 2 / D := div_pos (half_pos hε) hD
  filter_upwards [newton_arc_speed C hw hδ hD hRate n]
    with L speed hL z s hs j x hx hxW hX
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨B, hB, support⟩ := newton_arc_support C w δ j s hL hs
  obtain ⟨K, hK, lip⟩ := newton_arc_speed_sub C w hδ hD n j s hL hs
  let F : ∀ {a : Amp}, Amplitude a → Amp := fun {_} ha => newtonCubicSpeed C w δ j s hL ha
  have small {a : Amp} (ha : Amplitude a) (haW : ∀ m, Amplitude (weightAmp (labelWeight m) a))
      (hN : normAmp (weightAmp (labelWeight n) a) ≤ D) :
      normAmp (weightAmp (labelWeight n) (F ha)) ≤ L * (ε / 2) := by
    have h₀ := (newton_lower_label (Nat.zero_le n) ha (haW n)).2.trans hN
    exact (speed hL z s hs j ha haW h₀).trans
      ((mul_le_mul_of_nonneg_left hN (mul_nonneg hL₀.le hRate.le)).trans_eq
        (by rw [mul_assoc, div_mul_cancel₀ _ hD.ne']))
  obtain ⟨f, hf, hStart, hW, path⟩ := newton_arc_flow n hε hK hB hL F
    (fun {_} ha => support ha) (fun {_} ha => small ha)
    (fun {_ _} ha hb => lip ha hb) hx hxW hX
  refine ⟨f, ⟨hL, hf, hStart, hW, ?_⟩, fun u hu => (path u hu).1⟩
  intro u hu
  obtain ⟨hg, hgW, _⟩ := support (hf u) (hW u)
  exact ⟨hg, hgW, (path u hu).2.2⟩

end QG.Scalar.Fields

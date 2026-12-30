import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc
import QG.Scalar.Dynamics.Einstein.Opening.OpeningColourCentre

/-! Centre and scalar rate for either orientation of the signed path. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem OpeningArc.centre {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a t : ℝ} {j : ℕ → ℕ} {z : Bool}
    {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp} (h : OpeningArc C w δ a j z L x f)
    (hδ : 0 < δ) (ha : 0 < a) (ht : |t| ≤ 1) :
    ∃ (g : ℕ → ℝ → Amp) (α : ℕ → ℝ → ℝ), ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) z (L n) t
      (fun s => toEnergy c (f n s)) (g n) (α n) := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h.motion
  have choice (n : ℕ) : ∃ g α, n₀ ≤ n → BroadColourCentre C w δ a (j n) z (L n) t
      (fun s => toEnergy c (f n s)) g α := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨hl,M,T,keep,move⟩ := hn₀ n hn
      obtain ⟨g,α,sol⟩ := opening_colour_centre C w hδ ha keep hl (h.valid n)
        (h.weighted n) (fun s hs => (move s hs).2) ht
      exact ⟨g,α,fun _ => sol⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose g α sol using choice
  exact ⟨g,α,eventually_atTop.mpr ⟨n₀,sol⟩⟩

end QG.Scalar.Dynamics.Einstein

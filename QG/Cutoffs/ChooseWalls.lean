import QG.Cutoffs.PaddedData

/-! Choose all wall sizes after the bare preparation. The choices also handle any
additional tests available for sufficiently small positive wall coefficients on one active
count pair at a time. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Approximation

variable {c : Constants} {p : Plan c} {q : Degrees} {r : References p}

theorem choosePaddedWalls (h : PaddedStages p q r) (hb : BlockPrices p q)
    (P : Counts → ℕ → ℝ → Prop)
    (ht : ∀ A d, Even d → q.J A.index ≤ d → ∀ᶠ ρ in 𝓝[>] (0:ℝ), P A d ρ) :
    ∃ (η : ℕ → ℝ) (hη : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d:ℝ)+2)^2)),
      PaddedData (setWalls p η hη) q r ∧
      ∀ A d, Even d → q.J A.index ≤ d → ∀ w : Wall,
        P A d (w.val * η d) ∧ w.val * η d *
          radialCeiling c.hbar (A.g+A.s) (d/2+1) d < dyadic d := by
  obtain ⟨η,hη,hw,ht'⟩ := h.walls P ht
  exact ⟨η,hη,⟨h.replace η hη,hw,hb⟩,ht'⟩

end QG.Cutoffs

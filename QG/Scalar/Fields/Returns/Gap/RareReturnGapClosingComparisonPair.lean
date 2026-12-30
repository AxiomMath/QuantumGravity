import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRate

/-! The first free column in the clock comparison is the one in the bare remainder. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- A pair identified by the pure quadratic jet in the clock comparison
inverse-dilates to the exact shear-filtered pair used by the free
remainder. In particular the free remainder may use the same phase and
pair in the compensated physical comparison. -/
theorem rareReturn_closing_match_free_pair (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) {pair a : x.H.E} :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let D := (x.F.scaling L).symm
    let τ := -1 / c.hbar
    HasDerivAt (fun β : ℝ => D
      ((A.form (shift q)).quadraticPart.action S B ((-τ)*β)
        (x.F.free t ((A.form (shift g)).quadraticPart.action S B (τ*β) S.vac)))) (D pair) 0 →
    S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
      (rareShearFilter x.θ.boundary.cut.cut L) 0 →
    (∀ m, m ≠ 2 → S.wave m a =ᵐ[volume] 0) →
    D pair = a := by
  intro t g q D τ hPair ha ha₀
  obtain ⟨_, u, hu, hu₂, hu₀⟩ := rareReturn_gapNonlinear_free_jet A S B hx z hz hs T hL
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hScaling : x.F.scaling L = S.scaling L := by rw [hF]; rfl
  have hFree : D pair = u := by
    dsimp only [D] at hPair ⊢
    rw [hScaling] at hPair ⊢
    have hFlight (v : x.H.E) : x.F.free t v = (S.fock c.hbar).free t v := by rw [hF]
    exact (by simpa only [hFlight] using hPair :
      HasDerivAt (fun β : ℝ => (S.scaling L).symm
        ((A.form (shift q)).quadraticPart.action S B ((-τ)*β)
          ((S.fock c.hbar).free t
            ((A.form (shift g)).quadraticPart.action S B (τ*β) S.vac))))
        ((S.scaling L).symm pair) 0).unique hu
  rw [hFree]
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    exact hu₂.trans ha.symm
  · exact (hu₀ m hm).trans (ha₀ m hm).symm

end QG.Scalar.Fields

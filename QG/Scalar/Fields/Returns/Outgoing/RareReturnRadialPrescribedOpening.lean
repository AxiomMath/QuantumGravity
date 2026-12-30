import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

/-! The prescribed lower collision supplies the radial comparison for the two annular opening pairs. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering QG.Spectral QG.Canonical

variable {c : Constants} {x : Realized c}

/-- Both annular opening pairs have subpower-over-scale graph error under
the prescribed radial map and its inverse. The fixed-count graph estimate
comes from the installed collision and its ordinary band reserve. -/
theorem rareReturn_radial_opening_rate_of_prescribed_lower
    {p : Packets x} {A : CollisionData} (h : FullCollisionCoreBounds p A)
    {f : Factors h.fullSignedRealization}
    (R : RadialProduct.Data h.fullSignedPackets A f)
    (G : LowerClockGatedOperator h.fullSignedPackets A R.ϑ R.bands (c.mass * R.M.B))
    (hrows : LowerOrdinaryRows h.fullSignedPackets A) (hrsv : OrdinaryBandReserve p A)
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass / 2)
    (hR : R.low.shifts = hardShiftData c hB hhalf)
    (S : Sectors h.fullSignedRealization.H) (hF : h.fullSignedRealization.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t)
    {a r W : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (hW : 0 < W) (g : ℝ → Amp) (shear gap : ℝ → h.fullSignedRealization.H.E)
    (hAnn : ∀ᶠ L in atTop, ∀ᵐ k ∂volume, g L k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ W/L)
    (hShear : ∀ᶠ L in atTop, (S.wave 2 (shear L) =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter cut 1) 0 (g L)) ∧
      ∀ n, n ≠ 2 → S.wave n (shear L) =ᵐ[volume] 0)
    (hGap : ∀ᶠ L in atTop, (S.wave 2 (gap L) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) (g L)) ∧
      ∀ n, n ≠ 2 → S.wave n (gap L) =ᵐ[volume] 0)
    (hNormA : subpower atTop id (fun L => ‖shear L‖) 0)
    (hNormG : subpower atTop id (fun L => ‖gap L‖) 0) :
    ∃ M₁ M₂ : ℝ → ℝ, subpower atTop id M₁ 0 ∧ subpower atTop id M₂ 0 ∧
      ∀ᶠ L in atTop, ∀ inv : Bool,
        let U := if inv then f.radial.symm else f.radial
        h.fullSignedRealization.F.energy.graphBound a
          ((h.fullSignedRealization.F.scaling L).symm (U (shear L) - shear L)) (M₁ L / L) ∧
        h.fullSignedRealization.F.energy.graphBound a
          ((h.fullSignedRealization.F.scaling L).symm (U (gap L) - gap L)) (M₂ L / L) := by
  obtain ⟨δ, hδ, C, hC, hsmall⟩ := lowerClock_full_smallGraph h hrsv
  obtain ⟨η, hη, J, hJ, hRate⟩ :=
    rareReturn_radial_fixedCount_of_prescribed_lower h R G hrows hB hhalf hR hδ hC ha hsmall 2
  exact rareReturn_radial_opening_rate R S hF cut D T h₃ hGrow hStage
    ha hη.1 hJ hη.2 hRate hr hW g shear gap hAnn hShear hGap hNormA hNormG

end QG.Scalar.Fields

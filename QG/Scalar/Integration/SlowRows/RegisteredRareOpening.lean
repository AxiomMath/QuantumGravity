import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialPrescribedOpening
import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

/-! The physical rare-opening comparison on the original registered radial product. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Spectral Canonical RadialGroup Scattering Fields
open private installedCollision_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private rareReturn_cutoff_sup rareReturn_full_collision_band_count
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

/-- The graph estimates on the full signed comparison transfer to the
original generator. The product estimate uses its original shift, insertion
and angle operator, with their entry laws on the original packets. -/
theorem rareReturn_radial_fixedCount_of_installed_lower
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (R : RadialProduct.Data p A f)
    (G : LowerClockGatedOperator p A R.ϑ R.bands (c.mass * R.M.B))
    (hrows : LowerOrdinaryRows p A) (hrsv : OrdinaryBandReserve p A)
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass / 2)
    (hShift : R.low.shifts = hardShiftData c hB hhalf)
    {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∃ η ∈ Ioo (0 : ℝ) (c.mass * R.M.B), ∃ J ≥ (0 : ℝ),
      RareReturnLowerFixedCount R N a η J 6 := by
  have hK := installedCollision_operator_eq h g
  obtain ⟨δ, hδ, C, hC, hSmall⟩ := lowerClock_full_smallGraph h hrsv
  have hSmall' : LowerClockSmallGraph x δ C := by
    intro B hBand n u v hu hn hv
    exact hSmall B hBand n u v hu hn (hK ▸ hv)
  obtain ⟨M, hM, hPrice⟩ := rareReturn_full_collision_band_count h (c.mass * R.M.B)
  have hPrice' (n : ℕ) (u : collisionCoreSubmodule x) (v : x.H.E)
      (hu : boundedEnergy x (c.mass * R.M.B) u) (hn : finiteCount x n u)
      (hv : Graph x.K.operator u v) : ‖v‖ ≤ M * ((n : ℝ) + 1) * ‖(u : x.H.E)‖ :=
    hPrice n u v hu hn (hK ▸ hv)
  obtain ⟨D, hD, hCut⟩ := rareReturn_cutoff_sup R.ϑ
  obtain ⟨η, hη, J, hJ, hBound⟩ := rareReturn_lowerClock_product_fixedCount R.low G
    h.ratio_eq h.mark_radius hrows g (occupationRadialCarrier_restScreen x R.ϑ _)
    hB hhalf hShift hδ hC ha hSmall' N hD hCut hM hPrice'
  refine ⟨min η (c.mass * R.M.B / 2), ⟨lt_min hη (by positivity), ?_⟩, J, hJ, ?_⟩
  · exact (min_le_right _ _).trans_lt (by linarith)
  · intro e he heη u hu hN U hU
    exact hBound ⟨he, heη.trans (min_le_left _ _)⟩ hu hN U hU

section Registration

variable {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- A common lower window gives the installed signed ends and same-order
energy bounds. At the installed hard shift both opening pairs have a
subpower-over-scale error in the same shifted comoving graph in each
orientation of the original radial map. -/
theorem registeredRareReturn_radial_opening_rate
    {p : Packets (finalCut F plan o)} {A : CollisionData}
    (R : RadialProduct.Data p A (registeredFactors F plan o))
    (gK : GeneratorLaw p A true) (h : FullCollisionCoreBounds p A)
    (hrows : LowerOrdinaryRows p A) (hrsv : OrdinaryBandReserve p A)
    (cut : ShearCut) (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t)
    {a r W : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hW : 0 < W)
    (g : ℝ → Amp) (shear gap : ℝ → completedHilbert.E)
    (hAnn : ∀ᶠ L in atTop, ∀ᵐ k ∂volume, g L k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ W/L)
    (hShear : ∀ᶠ L in atTop, (completedSectors.wave 2 (shear L) =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter cut 1) 0 (g L)) ∧
      ∀ n, n ≠ 2 → completedSectors.wave n (shear L) =ᵐ[volume] 0)
    (hGap : ∀ᶠ L in atTop, (completedSectors.wave 2 (gap L) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) (g L)) ∧
      ∀ n, n ≠ 2 → completedSectors.wave n (gap L) =ᵐ[volume] 0)
    (hNormShear : subpower atTop id (fun L => ‖shear L‖) 0)
    (hNormGap : subpower atTop id (fun L => ‖gap L‖) 0) :
    let x := finalCut F plan o
    let E₀ := x.F.energy
    let B := c.mass * R.M.B
    ∃ E, ∃ hE : E ∈ Ioc (0 : ℝ) (c.mass / 2), ∀ hB : B ∈ Ioc 0 E,
      RadialEnds (registeredFactors F plan o) ∧
      (∀ out, R.EndGraphBounds out) ∧
      (PowerOrderOn E₀ F.radial.map univ a a ∧ PowerOrderOn E₀ F.radial.map.symm univ a a) ∧
      (R.low.shifts = hardShiftData c hB.1 (hB.2.trans hE.2) →
        ∃ M₁ M₂ : ℝ → ℝ, subpower atTop id M₁ 0 ∧ subpower atTop id M₂ 0 ∧
          ∀ᶠ L in atTop, ∀ inv : Bool,
            let U : Unitary completedHilbert completedHilbert :=
              if inv then F.radial.map.symm else F.radial.map
            E₀.graphBound a ((x.F.scaling L).symm (U (shear L) - shear L)) (M₁ L / L) ∧
            E₀.graphBound a ((x.F.scaling L).symm (U (gap L) - gap L)) (M₂ L / L)) := by
  intro x E₀ B
  obtain ⟨E₁, hE₁, hEnds⟩ := registeredRadialEnds_of_lowerOrdinaryRows F plan o R gK h hrows hrsv
  obtain ⟨E₂, hE₂, hAngular⟩ := exists_lowerClockGatedOperator p A R.ϑ R.bands
    h.ratio_eq h.mark_radius hrows
  let E := min E₁ (min E₂ (c.mass / 2))
  have hE : E ∈ Ioc (0 : ℝ) (c.mass / 2) :=
    ⟨lt_min hE₁ (lt_min hE₂ (by positivity [planck_pos c])),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨E, hE, fun hB => ?_⟩
  obtain ⟨hEnd, hGraph⟩ := hEnds ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  refine ⟨hEnd, hGraph, registeredRadialProduct_power F plan o R (hGraph false) ha, fun hShift => ?_⟩
  obtain ⟨G⟩ := hAngular B ⟨hB.1, hB.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨η, hη, J, hJ, hFixed⟩ := rareReturn_radial_fixedCount_of_installed_lower h gK R G hrows hrsv
    hB.1 (hB.2.trans hE.2) hShift ha 2
  exact rareReturn_radial_opening_rate R completedSectors rfl cut D T h₃ hGrow hStage
    ha hη.1 hJ hη.2 hFixed hr hW g shear gap hAnn hShear hGap hNormShear hNormGap

end Registration
end QG.Scalar.Integration

import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFitMotion
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFlight
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWickRows
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnTrials

/-! The two tests of the same regular Newton factor. The local
motion and its fitted endpoint estimates precede the global paths. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- For every late physical splitting, one distance floor supplies
the incident opening and both fitted local turns of every short wait.
The remaining forward pair and signed flights use the same global
series, near test and controlled Einstein stages. -/
theorem newton_hit_calibration_rows (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {N j₀ : ℕ} {ε δ a : ℝ} {cube : WickVertexCubeFamily N}
      {Z : Choice c cube 25 ε j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ a)
      {D : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z D → ∀ (s : Schedule),
      let stage := fun j => S.design.windows.stage (r j)
      let B := c.mass * r visible / 2
      ∃ space₀ : ℕ → ℝ, ∀ᶠ first : ℕ in atTop, ∀ space : ℕ → ℝ, space₀ ≤ space →
        let near := nearTest c S.design.g space
        NewtonHitTests c s visible first stage Y.K near D ∧
        NewtonHitFitted s visible first stage Y.K near D (lateShear c) ∧
        ∀ (U₀ Ug : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
          FromRows c s visible first stage Y.K (Y.A false) near T₀ 1 B U₀.map →
          FromRows c s visible first stage Y.K (Y.A true) near Tg 1 B Ug.map →
          (∀ t i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage
            (Y.K i) (Y.A t i) near d) →
          let Zg := (Z.regular (U₀.inverse.trans Ug)).map
          ∀ {β ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages S.fit.region β ℓ C₀),
          P.controls → 0 < C₀ → Tendsto β atTop atTop → Tendsto ℓ atTop atTop →
          (∀ᶠ r in atTop, newtonWickCost c S.blocks.a β ℓ (S.design.windows.stage r) ≤ r) →
          newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 P.b₀ →
          (NewtonMomentumColour c s visible stage Y.K (Y.A true) near →
            NewtonMomentumWick S.design P completedSectors Zg (QG.Geometry.einsteinChart c).energy) ∧
          ∀ {C : Chart c} {e : Canonical.Evolution C} {T : History → Tangent} {d : ℝ},
            NewtonTrialFits e T d (fun z _ t => z ≠ 0 →
              NewtonTurnFlight s visible stage Y.K (Y.A true) near (lateShear c)
                (c.mass * S.blocks.a) (P.rows S.design) z (e.flow (energyData c z) t) t) →
            NewtonTrialFits e T d (fun z _ t => NewtonBandWait (lateShear c) completedSectors Zg
              (c.mass * S.blocks.a) (P.rows S.design) z (e.flow (energyData c z) t) t .joint) := by
  filter_upwards [newton_hit_wick_rows c, newton_hidden_series c, newton_ray_spectral_rows c]
    with visible wick acts spect
  intro A S N j₀ ε δ a cube Z Y D rot s stage B
  obtain ⟨u,opening⟩ := wick S Y rot s
  obtain ⟨v,turn⟩ := newton_hit_fitted rot S.design.g s stage (lateShear c) zero_le_one
    Y.hidden (fun i => acts Y.windows i (Y.common i))
  refine ⟨u ⊔ v,?_⟩
  filter_upwards [opening,Y.raw] with first test raw space hSpace near
  obtain ⟨incident,applyWick⟩ := test space (le_sup_left.trans hSpace)
  have fitted := turn space (le_sup_right.trans hSpace) first
  refine ⟨incident,fitted,?_⟩
  intro U₀ Ug T₀ Tg h₀ hg forms Zg β ℓ C₀ P hP hC hβ hℓ cost small
  refine ⟨applyWick U₀ Ug T₀ Tg h₀ hg forms P hP hC hβ hℓ cost small,?_⟩
  intro C e T d paths
  have hB : 0 < B := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  exact newton_turn_trials_rows (U₀ := U₀) (Ug := Ug) rot
    (fun i => spect Y.windows i (Y.common i)) h₀ hg (nearTest_position c S.design.g space first)
    zero_le_one hB Y.hidden (raw false) Y.ray (forms false) (forms true)
    (S.design.windows.unbounded.comp radialDyad_tendsto) (fitted.trials paths)

end QG.Scalar.Laboratory

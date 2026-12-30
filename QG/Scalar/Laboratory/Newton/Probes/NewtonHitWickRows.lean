import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries
import QG.Scalar.Fields.Newton.Spin.NewtonMomentumColour
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMotion
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOpening
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySpectralRows

/-! The opening on the common physical rows. The only trajectory
input for the Wick conclusion is the forward global colour pair
with its terminal weight and strong energy convergence. -/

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
set_option maxHeartbeats 2000000

/-- On the physical splitting, one distance floor works for every
late start and every installation on these actual rows. The two local
position estimates and the moving graph are discharged internally. -/
theorem newton_hit_wick_rows (c : Constants) :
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
        ∀ (U₀ Ug : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
          FromRows c s visible first stage Y.K (Y.A false) near T₀ 1 B U₀.map →
          FromRows c s visible first stage Y.K (Y.A true) near Tg 1 B Ug.map →
          (∀ t i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage
            (Y.K i) (Y.A t i) near d) →
          ∀ {β ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages S.fit.region β ℓ C₀),
          P.controls → 0 < C₀ → Tendsto β atTop atTop → Tendsto ℓ atTop atTop →
          (∀ᶠ r in atTop, newtonWickCost c S.blocks.a β ℓ (S.design.windows.stage r) ≤ r) →
          newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 P.b₀ →
          NewtonMomentumColour c s visible stage Y.K (Y.A true) near →
          NewtonMomentumWick S.design P completedSectors (Z.regular (U₀.inverse.trans Ug)).map
            (QG.Geometry.einsteinChart c).energy := by
  filter_upwards [newton_hidden_series c, newton_ray_spectral_rows c] with visible acts spect
  intro A S N j₀ ε δ a cube Z Y D rot s stage B
  have hB : 0 < B := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  obtain ⟨space₀,positions⟩ := newton_hit_tests rot S.design.g s stage zero_le_one
    Y.hidden (fun i => acts Y.windows i (Y.common i))
  refine ⟨space₀,?_⟩
  filter_upwards [Y.raw] with first raw space hSpace near
  have tests := positions space hSpace first
  refine ⟨tests,?_⟩
  intro U₀ Ug T₀ Tg localRows globalRows forms β ℓ C₀ P hP hC hβ hℓ cost small paths
  exact newton_momentum_colour S P hP hC hβ hℓ cost small
    (fun {_} hb x => newton_ray_opening_rows (U₀ := U₀) (Ug := Ug) rot
      (fun i => spect Y.windows i (Y.common i)) localRows globalRows
      (nearTest_position c S.design.g space first) zero_le_one hB Y.hidden (raw false)
      Y.ray (forms false) (forms true) (S.design.windows.unbounded.comp radialDyad_tendsto) hb x)
    paths tests.momentum

end QG.Scalar.Laboratory

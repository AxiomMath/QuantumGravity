import QG.Scalar.Dynamics.Radiation.LargeApertureStages
import QG.Scalar.Fields.Newton.Activation.HighSelectedStrong

/-! The paid trial as used by the signed history. The same ordered
polynomials determine both roundings, the angular price and the
strong exterior at every meeting radius. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation.Aperture

open ScalarModel Boson Recognition Scattering Fields Canonical Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Exactly the stage information needed on the incident bank and its
propagated columns, available before either operating plan is selected. -/
structure Trial {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ} {d : Design c M}
    (fit : UpperClock.Fit d V) (_sec : Sectors x.H) (b : ℕ → ℕ) (widths : ℕ → ℝ) (C : ℝ) where
  stages : Stages fit.region (fun j => b j) widths C
  bounds : TrialShellBounds x.F.energy (stages.rows d)
    (c.mass * V.blocks.a) (24 * (c.mass / 4800) / c.mass)
  trial : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) fit.region bounds
  resolution : fit.flat = trial.joint
  controls : stages.controls
  saturation : stages.b₀ = c.mass^3/230400
  positive : 0 < C
  unbounded : Tendsto (fun j => (b j : ℝ)) atTop atTop
  width : Tendsto widths atTop atTop
  cost : ∀ᶠ r in atTop, newtonWickCost c V.blocks.a (fun j => b j) widths (d.windows.stage r) ≤ r
  margin : newtonOpeningBudget c * Real.sqrt V.blocks.a ≤ min 1 stages.b₀
  exterior : ∃ (E : QG.Scalar.Integration.ScheduleInputs) (cost base : ℕ → ℝ) (first : ℕ),
    WindowTests E (newtonWindowCost cost
      (highStageRate base (highProfileExteriorCost c V.blocks.a fit.region.profiles))) d.windows first

theorem trial_of_prices {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ} (h : Einstein.ApertureTrial S.fit b ℓ C)
    (chosen : S.fit.region.profiles = Einstein.selectedAperture c S.blocks.a (fun j => b j) ℓ C)
    (hC : 0 < C) (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (wick : ∀ᶠ r in atTop, newtonWickCost c S.blocks.a (fun j => b j) ℓ
      (S.design.windows.stage r) ≤ r)
    (margin : newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 (c.mass^3/230400))
    {E : QG.Scalar.Integration.ScheduleInputs} {cost base : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost
      (highStageRate base (highProfileExteriorCost c S.blocks.a S.fit.region.profiles)))
      S.design.windows first) :
    ∃ T : Trial S.fit completedSectors b ℓ C, Angular S.design T.stages := by
  obtain ⟨P,G,R,resolution,controls,angular⟩ := aperture_stages h chosen
  have sat := controls.b₀_eq
  exact ⟨⟨P,G,R,resolution,controls,sat,hC,tendsto_natCast_atTop_atTop.comp hb,hℓ,wick,
    sat.symm ▸ margin,⟨E,cost,base,first,windows⟩⟩,angular⟩

/-- Read the exterior on the installed trial at its own price. -/
theorem strong {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : Trial S.fit completedSectors b ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (_windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (_hRate : ∀ᶠ j in atTop, highStageRate old (highExteriorCost c S.blocks.a) j ≤ |rate j|)
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I)
    (hCurve : HighShellCurve c S.design.windows S.blocks.a I L
      (fun n => CellRegion.scale (i n)) y)
    (hFloor : ∀ᶠ n in atTop, ∀ s ∈ I, L n ^ (99/100 : ℝ) / 4 ≤ L n * xNorm 0 (y n s) ^ 2)
    (hInterval : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ,
      (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c S.design.windows (L ∘ φ) (fun n => y (φ n) (s n))) :
    HighJet c I L y
      (fun n => highStrongExterior S.design S.fit.region.profiles
        S.blocks.a S.fit.region.carrierStart (i n))
      (fun n f => newtonGramValue S.design S.fit.region f (L n) (i n)) := by
  obtain ⟨_,_,base,_,hw⟩ := trial.exterior
  exact high_profile_strong S.design S.fit.region hw (old := base)
    (.of_forall fun _ => le_abs_self _) hL hNear hI hCurve hFloor hInterval

end QG.Scalar.Dynamics.Radiation.Aperture

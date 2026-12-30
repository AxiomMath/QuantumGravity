import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterCompose
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterSpecies
import QG.Scalar.Integration.Experiments.RegisteredNewtonOuter

/-! The outer Newton word at the distances selected before installation. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest speciesTest)
open QG.Scalar.Integration.RegisteredSplitting (Anchor Slow outerWord Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Both signs of the literal installed word preserve the two propagated
shells with rapid error. The near and species floors, and one threshold
for the exact maximum-TT events, precede every allowed installation. -/
theorem sharp_shift_shell_outer_newton_parts (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData}
    (S : RadialRegistration.Selection c A) {N j₀ : ℕ} {η δ a : ℝ}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ a)
    (_ : TrialOnsets S.design.windows) {scale : ℝ} (ha : 0 < scale),
    let W := S.design.windows
    let stage := fun j => W.stage (r j)
    let Ec := S.fit.region.carrierStart
    ∀ᶠ first : ℕ in atTop, ∀ original originalSpecies : ℕ → ℝ,
      ∃ floor floorSpecies : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ floorSpecies ∧
      ∃ H ≥ (1 : ℝ), ∀ D D' : ℕ → ℝ, floor ≤ D → floorSpecies ≤ D' →
      ∀ {s : Schedule} {B : ℝ}, 0 < B →
      ∀ {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}
        {T₀ Tg : Bool → ℕ → Op completedHilbert} {F K G : ℕ → Op completedHilbert},
      FromRows c s visible first stage Y.K (Y.A false) (nearTest c S.design.g D) T₀ 1 B U₀.map →
      FromRows c s visible first stage Y.K (Y.A true) (nearTest c S.design.g D) Tg 1 B Ug.map →
      Anchor c W Ec F Sa.map → Slow c W Ec B K G Ss.map →
      QG.Scalar.Integration.RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer ha)
        c s stage ha (speciesTest c S.design.g D') B first R.map →
      ShiftOuterPropagation c H (outerWord U₀ Ug Sa Ss R).map ∧
      ShiftOuterHardPropagation c H U₀.map ∧
      ShiftOuterHardPropagation c H Ug.map ∧
      ShiftOuterHardPropagation c H R.map := by
  filter_upwards [sharp_shift_shell_subtraction_newton c] with visible hSubtract
  intro A S N j₀ η δ a cube Z Y hW scale ha W stage Ec
  obtain ⟨species, hSpecies⟩ := sharp_shift_shell_species_newton c S.design.g
  filter_upwards [hSubtract Y hW S.design.g (fun _ => 0)] with first hFirst
  intro original originalSpecies
  obtain ⟨near, _, hNear⟩ := hFirst
  let floor := fun j => max (original j) (near j)
  let floorSpecies := fun j => max (originalSpecies j) (species j)
  let Hc := shellSubtractionActiveFrequency c
  let Hr := max (c.length*(6*scale)) ((r first)^(-(1/2) : ℝ))
  let H := max 1 (max Hc Hr)
  have hHc : Hc ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hHr : Hr ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨floor, floorSpecies, (fun _ => le_max_left _ _), (fun _ => le_max_left _ _), H,
    le_max_left _ _, ?_⟩
  intro D D' hD hD' s B hB U₀ Ug Sa Ss R T₀ Tg F K G h₀ hg hSa hSs hR
  have hSub := hNear D (fun j => (le_max_right _ _).trans (hD j)) hB h₀ hg
  have hFill (t : Bool) : ShiftOuterFillingPropagation c H (if t then Ug.map else U₀.map) 9 1 := by
    intro C ρ θ θ' α β N hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hN
    have hρ₁ : ρ < 1 := by linarith
    have hSep : 2*α < 1-ρ := by linarith
    obtain ⟨L, hL, h⟩ := (hSub t).1 hC hρ hρ₁ hSep hGap (by linarith : θ' < 1) N
    refine ⟨L, hL, h.mono fun d hd sign => ?_⟩
    apply ShiftOuterStep.threshold (H := Hc) _ hHc
    intro v hv
    simp only [one_mul]
    cases sign
    · exact hd v hv false
    · exact hd v hv true
  have hHard (t : Bool) : ShiftOuterHardPropagation c H (if t then Ug.map else U₀.map) := by
    intro C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
    obtain ⟨L, hL, h⟩ := (hSub t).2 hC (zero_lt_one.trans_le hC₀)
      ((hθ.trans hGap).le) hGap (by linarith : θ' < 1) N
    refine ⟨L, hL, h.mono fun d hd sign => ?_⟩
    apply ShiftOuterStep.threshold (H := Hc) _ hHc
    intro v hv
    cases sign
    · exact hd v hv false
    · exact hd v hv true
  have hConv : ShiftOuterHardPropagation c Hr R.map :=
    hSpecies D' (fun j => (le_max_right _ _).trans (hD' j)) ha hB hR
  have hRHard : ShiftOuterHardPropagation c H R.map := hConv.threshold hHr
  exact ⟨⟨sharp_shift_shell_outer_filling_compose S.fit.region hSa hSs hR hB (hFill false) (hFill true),
    sharp_shift_shell_outer_hard_compose S.fit.region hSa hSs (hHard false) (hHard true)
      hRHard⟩, hHard false, hHard true, hRHard⟩

theorem sharp_shift_shell_outer_newton (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData}
    (S : RadialRegistration.Selection c A) {N j₀ : ℕ} {η δ a : ℝ}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ a)
    (_ : TrialOnsets S.design.windows) {scale : ℝ} (ha : 0 < scale),
    let W := S.design.windows
    let stage := fun j => W.stage (r j)
    let Ec := S.fit.region.carrierStart
    ∀ᶠ first : ℕ in atTop, ∀ original originalSpecies : ℕ → ℝ,
      ∃ floor floorSpecies : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ floorSpecies ∧
      ∃ H ≥ (1 : ℝ), ∀ D D' : ℕ → ℝ, floor ≤ D → floorSpecies ≤ D' →
      ∀ {s : Schedule} {B : ℝ}, 0 < B →
      ∀ {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}
        {T₀ Tg : Bool → ℕ → Op completedHilbert} {F K G : ℕ → Op completedHilbert},
      FromRows c s visible first stage Y.K (Y.A false) (nearTest c S.design.g D) T₀ 1 B U₀.map →
      FromRows c s visible first stage Y.K (Y.A true) (nearTest c S.design.g D) Tg 1 B Ug.map →
      Anchor c W Ec F Sa.map → Slow c W Ec B K G Ss.map →
      QG.Scalar.Integration.RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer ha)
        c s stage ha (speciesTest c S.design.g D') B first R.map →
      ShiftOuterPropagation c H (outerWord U₀ Ug Sa Ss R).map := by
  filter_upwards [sharp_shift_shell_outer_newton_parts c] with visible hOuter
  intro A S N j₀ η δ a cube Z Y hW scale ha W stage Ec
  filter_upwards [hOuter S Y hW ha] with first hFirst
  intro original originalSpecies
  obtain ⟨floor, floorSpecies, hFloor, hFloorSpecies, H, hH, hParts⟩ := hFirst original originalSpecies
  refine ⟨floor, floorSpecies, hFloor, hFloorSpecies, H, hH, ?_⟩
  intro D D' hD hD' s B hB U₀ Ug Sa Ss R T₀ Tg F K G h₀ hg hSa hSs hR
  exact (hParts D D' hD hD' hB h₀ hg hSa hSs hR).1

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Dynamics.Einstein.MarkedWords.PhysicalConversionBands
import QG.Scalar.Dynamics.Einstein.MarkedWords.RegularPrice
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPhysicalFixation

/-! Both response insertions and the radiation shift use the same two
distances on the actual Newton word. The lower bounds may be increased
to meet the opening and laboratory tests. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Fields Scattering Radiation
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- Prices before the laboratory extension. The first pair of factors,
anchor, slow factor and species conversion all refer to the same word. -/
theorem eventually_priced_physical (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {n j₀ : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
      {Z : Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      TrialOnsets S.design.windows →
    ∀ᶠ first : ℕ in atTop, ∀ original originalSpecies : ℕ → ℝ,
      ∃ floor species : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ species ∧
      ∀ {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule}
        {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
        (word : PhysicalWord S Y motion s first d d' shell), floor ≤ d → species ≤ d' →
      let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
      let U := (Z.regular Q).map
      PowerPlacementFix (base c) S.design.windows Q.map ∧
      (∀ {t : ℝ}, 1 ≤ t → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors t v →
        Q.map v = v) ∧
      (∀ sign : Bool, ShiftShellMotion c (fun _ _ => if sign then U else U.symm)) ∧
      ∀ rows : ShiftRows c, rows.Enclosed →
        ∀ sign : Bool, rows.PricedBlock (fun _ => if sign then U else U.symm) := by
  filter_upwards [priced_regular_newton c,sharp_shift_patch_regular_newton c]
    with visible prices motion
  intro A S n j₀ η δ cube Z Y onsets
  have ha := S.fit.region.a_pos
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hB : 0 < c.mass * r visible / 2 := half_pos (mul_pos hMass (pow_pos (by norm_num) _))
  filter_upwards [prices S Y onsets ha,motion S Y onsets ha,
    opening_physical_fixation c S,physical_conversion_bands c visible]
    with first blocks shift fixation conversion
  intro original originalSpecies
  obtain ⟨d₀,d₀',h₀,h₀',_,_,block⟩ := blocks original originalSpecies
  obtain ⟨d₁,d₁',h₁,h₁',_,_,shells⟩ := shift d₀ d₀'
  refine ⟨d₁,d₁',h₀.trans h₁,h₀'.trans h₁',?_⟩
  intro F s d d' shell word hd hd' Q U
  obtain ⟨fix,outer⟩ := fixation word
  have hs := (shells d d' hd hd' hB (U₀ := word.U₀) (Ug := word.Ug)
    (Sa := word.Sa) (Ss := word.Ss) (R := word.R)
    word.localRows word.globalRows word.anchor word.slow word.conversion).2
  have price := (block d d' (h₁.trans hd) (h₁'.trans hd') hB
    (U₀ := word.U₀) (Ug := word.Ug) (Sa := word.Sa) (Ss := word.Ss) (R := word.R)
    word.localRows word.globalRows word.anchor word.slow word.conversion (conversion S word)).2
  exact ⟨fix,outer,hs,price⟩

end QG.Scalar.Dynamics.Einstein

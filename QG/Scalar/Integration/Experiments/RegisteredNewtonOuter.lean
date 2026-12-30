import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Integration.Experiments.RegisteredNewtonDistances
import QG.Scalar.Integration.Placement.RegisteredOccupiedSandwich
import QG.Scalar.Integration.LocalTests.RegisteredTensorMotion
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftTail

/-! Install both colour maps, the two occupied maps and the normalized
conversion at the distances paying all four Newton forms. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion RegisteredSpeciesConversion
open QG.Scalar.Microscopic.BandFockProduct
open Canonical.CellFrame (decaysOnFree)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- All sufficiently large distances give the same four form estimates
on the selected rows. Both scattering ends then require only the hidden
tensor identity and the occupied tests, with no colour action premises. -/
theorem NewtonRows.install {c : Constants} {A : CollisionData}
    {S : RadialRegistration.Selection c A} {N j₀ visible : ℕ} {η δ a : ℝ}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ a)
    (s : Schedule) (hW : TrialOnsets S.design.windows) {scale : ℝ} (ha : 0 < scale) :
    let B := c.mass * r visible / 2
    let W := S.design.windows
    let stage := fun j => W.stage (r j)
    let Ec := S.fit.region.carrierStart
    (∀ e ≥ Ec, B < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) →
    ∀ᶠ first : ℕ in atTop,
      (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
      (∀ t b, Raw c visible first stage (Y.K b) (Y.A t b) 1) ∧
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (ε : ℕ → ℝ), (∀ j, 0 < ε j) →
    ∃ space species : ℕ → ℝ,
      (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ (D D' : ℕ → ℝ), space ≤ D → species ≤ D' →
    let near := nearTest c S.design.g D
    let lastTest := speciesTest c S.design.g D'
    Position c first near ∧
    (∀ j, Captures c (nearBand_measurable c j) (near j) (modes j) (dim j) (r j) (ε j) ∧
      Captures c (speciesBand_measurable c j) (lastTest j) (modes j) (dim j) (r j) (ε j) ∧
      NewtonPositionTransfer c j (near j) (w j)) ∧
    ∀ H G : ℕ → Op completedHilbert,
    (∀ j, OccupiedBlock c W Ec (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j)) →
    SlowBlocks c W Ec G →
    ∃ (U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
      let Q := outerWord U₀ Ug Sa Ss R
      FromRows c s visible first stage Y.K (Y.A false) near T₀ 1 B U₀.map ∧
      FromRows c s visible first stage Y.K (Y.A true) near Tg 1 B Ug.map ∧
      (∀ t b, ∀ᶠ d : ℝ in atTop,
        QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (Y.K b) (Y.A t b) near d) ∧
      Anchor c W Ec H Sa.map ∧
      Slow c W Ec B (fun j => slowCompression c G (rareReturn_outerDyadicSlab B j))
        (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B j)) Ss.map ∧
      RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer ha)
        c s stage ha lastTest B first R.map ∧
      QG.Scalar.Laboratory.NewtonSoftPosition c first lastTest ∧
      QG.Scalar.Laboratory.NewtonSoftAction c completedSectors ((Sa.map.trans Ss.map).symm.trans R.map.symm) ∧
      OuterBands c B (9 * 9 * (125 * 3) * 3) Q.map ∧ JointOrders (base c).F Q.map ∧
      (∀ v, Q.map (U₀.map (Ug.map.symm (S.fit.region.active v))) =
        R.map.symm (S.fit.region.active v) ∧
        Q.map.symm (R.map.symm (S.fit.region.active v)) =
          U₀.map (Ug.map.symm (S.fit.region.active v))) ∧
      ((∀ i ≥ visible, ∀ b n, ActsOnHidden c (outerHiddenBand_measurable c i) n (Y.K b n i)) →
        (∀ j, decaysOnFree (base c) (H j)) → (∀ j, decaysOnFree (base c) (G j)) →
        decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) ∧
        decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map.symm - 1) ∧
        ∀ out,
          let split := FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
          (∀ j, split (H j)) → (∀ j, split (G j)) → FieldPair (base c) out Q.map) := by
  intro B W stage Ec hStart
  have hB : 0 < B := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  filter_upwards [Y.raw,
    install_nearby_rows S s hW visible j₀ (RegisteredTensor.transfer ha) ha
      (RegisteredTensor.transfer_motion ha c) Y.K zero_le_one Y.hidden hStart,
    exists_newton_positions c S.design.g W hW visible j₀ Y.K zero_le_one Y.hidden Y.hiddenClips]
    with first raw inst pos
  obtain ⟨w, hw, choose⟩ := pos.2 Y.A raw Y.clips
  refine ⟨inst.1, raw, w, hw, ?_⟩
  intro modes hModes dim ε hε
  obtain ⟨space, species, floors, dist⟩ := choose modes hModes dim ε hε
  refine ⟨space, species, floors, ?_⟩
  intro D D' hD hD' near lastTest
  obtain ⟨hNear, both, forms⟩ := dist D D' hD hD'
  refine ⟨hNear, both, ?_⟩
  intro H G hH hG
  obtain ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, h₀, hg, hSa, hSs, hR, hSoft, bands, joint, active, free⟩ :=
    inst.2 D D' H G (Y.A false) (Y.A true) (fun j _ => (floors j).1.trans (hD j))
      (fun j _ => (floors j).2.trans (hD' j)) (raw false) (raw true) hH hG
  refine ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, h₀, hg, ?_, hSa, hSs, hR, hSoft,
    QG.Scalar.Laboratory.newton_soft_tail W Ec Sa.map Ss.map R.map hSa.sandwich hSs.sandwich hR hB hSoft,
    bands, joint, active, ?_⟩
  · rintro (_ | _)
    · exact forms false h₀
    · exact forms true hg
  intro hAct hfH hfG
  obtain ⟨hf, hi, group⟩ := free hAct hfH hfG
  refine ⟨hf, hi, ?_⟩
  intro out
  obtain ⟨hk, ha'⟩ := Y.actions out
  exact group out (fun b j _ => hk b j) (fun b j _ => ha' false b j)
    (fun b j _ => ha' true b j)

end QG.Scalar.Integration.RegisteredNearby

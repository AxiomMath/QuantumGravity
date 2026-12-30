import QG.Scalar.Integration.Experiments.RegisteredNewtonOuter
import QG.Scalar.Integration.SlowRows.RegisteredSlowFamily
import QG.Scalar.Integration.Splitting.RegisteredAnchorAction
import QG.Scalar.Fields.Occupation.OccupiedAnchorFree
import QG.Scalar.Fields.Occupation.OccupiedAnchorBlock
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries

/-! The installed word at the two physical distances. The anchor uses
the near test of both colour rows. The slow shell sum uses the second
test, also used in the normalized conversion. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering Witness
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion RegisteredSpeciesConversion
open Canonical.CellFrame (decaysOnFree)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- One visible threshold works for all selections. Both scattering
ends act on the same word that supplies the four raw forms and the
active readback. Only the individual slow kernels are input rows. -/
theorem physical_newton (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData}
      (S : RadialRegistration.Selection c A) {N j₀ : ℕ} {η δ a : ℝ}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ a)
      (s : Schedule) (cut : ShearCut) {lo hi C : ℝ} {p : ℕ} (shell : ℕ → Op completedHilbert),
    0 ≤ C → (∀ᶠ k in atTop, SlowKernel c lo hi C p k (shell k)) →
    TrialOnsets S.design.windows → ∀ {scale : ℝ} (ha : 0 < scale),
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
    let H := occupiedAnchorRow c W Ec S.design.g D cut
    let G := slowFamily c W Ec S.design.g D' shell first
    ∃ (U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
      let Q := outerWord U₀ Ug Sa Ss R
      FromRows c s visible first stage Y.K (Y.A false) near T₀ 1 B U₀.map ∧
      FromRows c s visible first stage Y.K (Y.A true) near Tg 1 B Ug.map ∧
      (∀ t b, ∀ᶠ d : ℝ in atTop,
        QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (Y.K b) (Y.A t b) near d) ∧
      Anchor c W Ec H Sa.map ∧
      (∀ j ≥ first, let X := slowMask c W Ec S.design.g (D' j) j
        HasSum (fun k => X * slowShell shell j k * X) (G j)) ∧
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
      decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) ∧
      decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map.symm - 1) ∧
      ∀ out, FieldPair (base c) out Q.map := by
  filter_upwards [newton_hidden_series c] with visible acts
  intro A S N j₀ η δ a cube Z Y s cut lo hi C p shell hC hshell hW scale ha B W stage Ec hStart
  filter_upwards [Y.install (S := S) s hW ha hStart, slow_blocks W Ec S.design.g hC hshell]
    with first inst slow
  obtain ⟨later, raw, w, hw, choose⟩ := inst
  refine ⟨later, raw, w, hw, ?_⟩
  intro modes hModes dim ε hε
  obtain ⟨space, species, floors, dist⟩ := choose modes hModes dim ε hε
  refine ⟨space, species, floors, ?_⟩
  intro D D' hD hD' near lastTest
  obtain ⟨position, captures, install⟩ := dist D D' hD hD'
  refine ⟨position, captures, ?_⟩
  intro H G
  have hDist (j : ℕ) : D j ≠ 0 :=
    ((pow_pos (radialDyad_pos j) 1000).trans_le ((floors j).1.trans (hD j))).ne'
  have hfH (j : ℕ) := occupiedAnchorRow_free c W Ec S.design.g D cut j (hDist j)
  obtain ⟨hG, hfG, split, read⟩ := slow D' (fun j _ => (floors j).2.trans (hD' j))
  obtain ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, h₀, hg, forms, hSa, hSs, hR, hSoft, soft, bands, joint,
    active, free⟩ := install H G (occupiedAnchorBlock c W Ec S.design.g D cut) hG
  obtain ⟨hf, hi, pair⟩ := free (fun i h b => acts Y.windows b (Y.common b) i h) hfH hfG
  refine ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, h₀, hg, forms, hSa, read, hSs, hR, hSoft, soft, bands,
    joint, active, hf, hi, fun out => pair out ?_ (split out)⟩
  intro j u hu
  exact occupiedAnchorRow_group c W Ec S.design.g D cut j (hDist j) out u
    (groupFamilies_field (base c) hu)

end QG.Scalar.Integration.RegisteredNearby

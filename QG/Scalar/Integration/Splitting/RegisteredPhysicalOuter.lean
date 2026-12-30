import QG.Scalar.Integration.Splitting.RegisteredAnchorInstallation
import QG.Scalar.Integration.SlowRows.RegisteredSlowBlocks
import QG.Scalar.Integration.Splitting.RegisteredOuterInstallation
import QG.Scalar.Scattering.Radial.RadialSelection

/-! The five factors of `sp:I:qu:outer-bands`, at the selected trial. The two occupied
evolutions come from the averaged and maximum blocks. Their dates and partitions are fixed
before testing either free end. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

/-- Assemble on the carrier chosen before the delay profiles. All
signed field tests and both escape tests are on local generators. -/
theorem install_physical_outer {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) (s : Schedule) (hW : TrialOnsets S.design.windows)
    (visible j₀ : ℕ) (D : PairDyads) {a : ℝ} (ha : 0 < a)
    (tensor : ∀ (M : RadialMotion) j, TransferMotion M c (D j))
    (K : Bool → ℕ → ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) :
    let B := c.mass * r visible / 2
    let stage := fun j => S.design.windows.stage (r j)
    let W := S.design.windows
    let Ec := S.fit.region.carrierStart
    let act := fun out => FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
    (∀ e ≥ Ec, B < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) →
    ∀ᶠ first : ℕ in atTop, (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
    ∀ (near L H G : ℕ → Op completedHilbert) (A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert),
      Position c first near →
      (∀ i, Raw c visible first stage (K i) (A₀ i) C) →
      (∀ i, Raw c visible first stage (K i) (Ag i) C) →
      (∀ j, IsSelfAdjoint (L j)) →
      (∀ j ≥ first, ∀ M : RadialMotion, Function.Commute (L j) (M.act (base c))) →
      (∀ j, OccupiedBlock c W Ec (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j)) →
      SlowBlocks c W Ec G →
      ∃ (U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
        let Q := outerWord U₀ Ug Sa Ss R
        FromRows c s visible first stage K A₀ near T₀ C B U₀.map ∧
        FromRows c s visible first stage K Ag near Tg C B Ug.map ∧
        Anchor c W Ec H Sa.map ∧
        Slow c W Ec B (fun j => slowCompression c G (rareReturn_outerDyadicSlab B j))
          (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B j)) Ss.map ∧
        RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map ∧
        OuterBands c B (9 * 9 * (125 * 3) * 3) Q.map ∧ JointOrders (base c).F Q.map ∧
        (∀ v, Q.map (U₀.map (Ug.map.symm (S.fit.region.active v))) =
          R.map.symm (S.fit.region.active v) ∧
          Q.map.symm (R.map.symm (S.fit.region.active v)) =
            U₀.map (Ug.map.symm (S.fit.region.active v))) ∧
        ((∀ out, HiddenTest c s visible first stage K near B out) →
          (∀ j ≥ first, decaysOnFree (base c) (L j)) →
          (∀ j, decaysOnFree (base c) (H j)) → (∀ j, decaysOnFree (base c) (G j)) →
          decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) ∧
          decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map.symm - 1)) ∧
        ∀ out, (∀ i j, visible ≤ j → ∀ n, act out (K i n j)) →
          (∀ j ≥ first, act out (near j)) →
          (∀ i j, first ≤ j → ∀ n, act out (A₀ i n j)) →
          (∀ i j, first ≤ j → ∀ n, act out (Ag i n j)) →
          (∀ j ≥ first, act out (L j)) →
          (∀ j ≥ first, act out (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) →
          (∀ j, act out (H j)) → (∀ j, act out (G j)) → FieldPair (base c) out Q.map := by
  intro B stage W Ec act hStart
  have hp := mul_pos (mass_pos c) (radialDyad_pos visible)
  have hB : B ∈ Ioc 0 (c.mass * r visible) := ⟨half_pos hp, (half_lt_self hp).le⟩
  let F := S.fit.region
  let region : Canonical.CellRegion.Data (base c) W S.blocks.a S.blocks.trialPower :=
    ⟨F.a_pos, F.profiles, F.stage_min, F.carrierStart, F.carrierStart_pos, F.measurable,
      F.active, F.projection, F.wave⟩
  filter_upwards [install_at_windows c s W hW visible j₀ D ha tensor K hC hK] with first hFirst
  refine ⟨hFirst.1, ?_⟩
  intro near L H G A₀ Ag hn h₀ hg hL hM hH hG
  obtain ⟨Sa, haS, haB, haJ, haA⟩ := install_anchor region hB.1
    (fun e he => ⟨(half_lt_self hB.1).trans (hStart e he).1, (hStart e he).2⟩) H hH
  obtain ⟨Ss, hsS, hsB, hsJ, hsA, hsF, hsP⟩ := install_slow_blocks region hB.1 hStart hG
  obtain ⟨U₀, Ug, R, T₀, Tg, hU₀, hUg, hR, hBR, hJR⟩ := hFirst.2 near L A₀ Ag hn h₀ hg hL hM
  obtain ⟨hBand, hJoint⟩ := outerWord_graphs (U₀ := U₀) (Ug := Ug) (Sa := Sa) (Ss := Ss) (R := R)
    hU₀ hUg haB haJ hsB hsJ hBR hJR
  refine ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, hU₀, hUg, haS, hsS, hR, hBand, hJoint, ?_, ?_, ?_⟩
  · exact fun v => outerWord_active (Sa := Sa) (Ss := Ss) U₀ Ug R (haA v).2 (hsA v).2
  · intro ht hLF hHF hGF
    exact outerWord_free (U₀ := U₀) (Ug := Ug) (Sa := Sa) (Ss := Ss) (R := R)
      hU₀ hUg hR hB hC hK hn ht hL hLF (haS.free hHF) (hsF hGF)
  · intro out hKt hNear ht₀ htg hLt hT hHt hGt
    exact outerWord_field (U₀ := U₀) (Ug := Ug) (Sa := Sa) (Ss := Ss) (R := R)
      hU₀ hUg hR hB.1 hL out hKt hNear ht₀ htg hLt hT (haS.fieldPair out hHt) (hsP out hGt)

end QG.Scalar.Integration.RegisteredSplitting

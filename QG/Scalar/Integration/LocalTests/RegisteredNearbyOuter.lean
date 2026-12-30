import QG.Scalar.Integration.LocalTests.RegisteredNearbyAction
import QG.Scalar.Integration.Splitting.RegisteredGroupWord
import QG.Scalar.Integration.Experiments.RegisteredNewtonPosition

/-! Install the two actual position tests of `sp:I:qu:outer` and `sp:I:qu:remaining`. The
colour tests and the species test use the same fitted bump and the respective distances
fixed before the late registration. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open RegisteredSplitting RegisteredSplitting.ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)
open Canonical.CellFrame (decaysOnFree)
open QG.Scalar.Microscopic.BandFockProduct
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

/-- Test the sixteen legs on the visible part of the small band. -/
def nearTest (c : Constants) (g : Bump) (D : ℕ → ℝ) (j : ℕ) : Op completedHilbert :=
  nearbyLift c (nearBand_measurable c j) g (D j)

/-- Test only the lower side of the gap in the conversion factor. -/
def speciesTest (c : Constants) (g : Bump) (D : ℕ → ℝ) (j : ℕ) : Op completedHilbert :=
  nearbyLift c (speciesBand_measurable c j) g (D j)

theorem nearTest_position (c : Constants) (g : Bump) (D : ℕ → ℝ) (first : ℕ) :
    Position c first (nearTest c g D) :=
  nearLift_position (fun j => nearbyBand c (nearBand c j) g (D j))
    (fun j _ => ⟨IsSelfAdjoint.of_nonneg (nearbyBand_nonneg g (D j) c _),
      nearbyBand_norm g (D j) c _⟩)
    (fun j _ => nearbyLift_count (nearBand_measurable c j) g (D j))
    (fun j _ => nearbyLift_motion g (D j)
      (U := Icc ((r j ^ 3)⁻¹) ((Real.sqrt (r j))⁻¹)) (nearBand_measurable c j))

theorem speciesTest_motion (c : Constants) (g : Bump) (D : ℕ → ℝ) (j : ℕ) (M : RadialMotion) :
    Function.Commute (speciesTest c g D j) (M.act (base c)) :=
  band_motion (D := Iic ((r j) ^ (-(1/2) : ℝ))) (speciesBand_measurable c j) _
    (fun _ _ => bandLift_join _ (nearbyBand c (speciesBand c j) g (D j))) M
    (nearbyLift_motion g (D j) (U := Iic ((r j) ^ (-(1/2) : ℝ))) (speciesBand_measurable c j) M)

/-- Use the original fixed-count rows of the Newton sum. The hidden
tensor law is needed only for the free comparison, and only on the
specified combined count of the incoming factors. -/
theorem install_nearby_rows {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) (s : Schedule) (hW : TrialOnsets S.design.windows)
    (visible j₀ : ℕ) (D : PairDyads) {a : ℝ} (ha : 0 < a)
    (tensor : ∀ (M : RadialMotion) j, TransferMotion M c (D j))
    (K : Bool → ℕ → ℕ → Op completedHilbert)
    {C : ℝ} (hC : 0 ≤ C) (hK : ∀ b, Hidden c visible (K b) C) :
    let B := c.mass * r visible / 2
    let stage := fun j => S.design.windows.stage (r j)
    let W := S.design.windows
    let Ec := S.fit.region.carrierStart
    (∀ e ≥ Ec, B < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) →
    ∀ᶠ first : ℕ in atTop, (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
    ∀ (space species : ℕ → ℝ) (H G : ℕ → Op completedHilbert)
      (A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert),
      (∀ j ≥ first, r j ^ 1000 ≤ space j) → (∀ j ≥ first, r j ^ 210 ≤ species j) →
      (∀ i, Raw c visible first stage (K i) (A₀ i) C) →
      (∀ i, Raw c visible first stage (K i) (Ag i) C) →
      (∀ j, OccupiedBlock c W Ec (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j)) →
      SlowBlocks c W Ec G →
      ∃ (U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
        let near := nearTest c S.design.g space
        let lastTest := speciesTest c S.design.g species
        let Q := outerWord U₀ Ug Sa Ss R
        FromRows c s visible first stage K A₀ near T₀ C B U₀.map ∧
        FromRows c s visible first stage K Ag near Tg C B Ug.map ∧
        Anchor c W Ec H Sa.map ∧
        Slow c W Ec B (fun j => slowCompression c G (rareReturn_outerDyadicSlab B j))
          (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B j)) Ss.map ∧
        RegisteredSpeciesBlocks.Installed D c s stage ha lastTest B first R.map ∧
        QG.Scalar.Laboratory.NewtonSoftPosition c first lastTest ∧
        OuterBands c B (9 * 9 * (125 * 3) * 3) Q.map ∧ JointOrders (base c).F Q.map ∧
        (∀ v, Q.map (U₀.map (Ug.map.symm (S.fit.region.active v))) =
          R.map.symm (S.fit.region.active v) ∧
          Q.map.symm (R.map.symm (S.fit.region.active v)) =
            U₀.map (Ug.map.symm (S.fit.region.active v))) ∧
        ((∀ i ≥ visible, ∀ b n, ActsOnHidden c (outerHiddenBand_measurable c i) n (K b n i)) →
          (∀ j, decaysOnFree (base c) (H j)) → (∀ j, decaysOnFree (base c) (G j)) →
          decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) ∧
          decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map.symm - 1) ∧
          ∀ out,
            let act := FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
            let split := FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
            (∀ i j, visible ≤ j → ∀ n, act (K i n j * groupInput c)) →
            (∀ i j, first ≤ j → ∀ n, act (A₀ i n j * groupInput c)) →
            (∀ i j, first ≤ j → ∀ n, act (Ag i n j * groupInput c)) →
            (∀ j, split (H j)) → (∀ j, split (G j)) → FieldPair (base c) out Q.map) := by
  intro B stage W Ec hStart
  have hp := mul_pos (mass_pos c) (radialDyad_pos visible)
  have hB : B ∈ Ioc 0 (c.mass * r visible) := ⟨half_pos hp, (half_lt_self hp).le⟩
  obtain ⟨i, hi⟩ := eventually_atTop.mp (radialDyad_tendsto.eventually_ge_atTop ((128:ℝ)^4))
  filter_upwards [install_physical_outer S s hW visible j₀ D ha tensor K hC hK hStart,
    registeredConversionStarts c W hW.step visible j₀, eventually_ge_atTop i,
    eventually_ge_atTop (visible + 7)] with first installed onset hLate hFirst
  refine ⟨installed.1, ?_⟩
  intro space species H G A₀ Ag hSpace hSpecies h₀ hg hH hG
  let g := S.design.g
  let N := fun j => nearbyBand c (nearBand c j) g (space j)
  let Y := fun j => nearbyBand c (speciesBand c j) g (species j)
  have pos := nearTest_position c g space first
  have self (j : ℕ) : IsSelfAdjoint (speciesTest c g species j) :=
    IsSelfAdjoint.of_nonneg (nearbyLift_nonneg (speciesBand_measurable c j) g (species j) c)
  obtain ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, hU₀, hUg, hSa, hSs, hR, hBand, hJoint, active, free, _⟩ :=
    installed.2 _ _ H G A₀ Ag pos h₀ hg self (fun j _ => speciesTest_motion c g species j) hH hG
  refine ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, hU₀, hUg, hSa, hSs, hR,
    speciesLift_newton (by omega) Y, hBand, hJoint, active, ?_⟩
  intro hAct hfH hfG
  have hn (j : ℕ) (hj : first ≤ j) := nearbyLift_decay (c := c) (nearBand_measurable c j) g
    ((pow_pos (radialDyad_pos j) 1000).trans_le (hSpace j hj)).ne'
  have hfN (j : ℕ) (hj : first ≤ j) := band_free (nearBand_measurable c j) (nearLift c N j)
    (fun _ _ => bandLift_join _ (N j)) (hn j hj)
  have ht := hiddenTest_of_tensor s stage hB.1
    (fun l hl => hi l (hLate.trans hl)) hAct hfN (fun j _ i _ _ _ => nearLift_tensor N i j)
  have hfY := speciesLift_free (first := first) Y fun j hj =>
    nearbyLift_decay (c := c) (speciesBand_measurable c j) g
      ((pow_pos (radialDyad_pos j) 210).trans_le (hSpecies j hj)).ne'
  obtain ⟨hF, hI⟩ := free ht hfY hfH hfG
  refine ⟨hF, hI, ?_⟩
  intro out act split hk hq hgg
  exact outerWord_group (U₀ := U₀) (Ug := Ug) (Sa := Sa) (Ss := Ss) (R := R)
    hU₀ hUg hSa hSs hR hB hC hK pos ht hFirst (fun l he => (onset l he).2.2.2.2)
    (fun y => tensor (.spatial y)) self hH hG hfN hfY hfH hfG out hk hq hgg
    (fun j _ => nearbyLift_split c (nearBand_measurable c j) g (space j) out)
    (fun j _ => nearbyLift_split c (speciesBand_measurable c j) g (species j) out)

/-- On the chosen fit the same two tests give the signed field actions,
the free comparison and the position input for the Newton trial. -/
theorem install_nearby {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) (s : Schedule) (hW : TrialOnsets S.design.windows)
    (visible j₀ : ℕ) (D : PairDyads) {a : ℝ} (ha : 0 < a)
    (tensor : ∀ (M : RadialMotion) j, TransferMotion M c (D j))
    (K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹}))
    {C : ℝ} (hC : 0 ≤ C) (hK : ∀ b, Hidden c visible (hiddenLift c (K b)) C) :
    let B := c.mass * r visible / 2
    let stage := fun j => S.design.windows.stage (r j)
    let W := S.design.windows
    let Ec := S.fit.region.carrierStart
    let hidden := fun b => hiddenLift c (K b)
    (∀ e ≥ Ec, B < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) →
    ∀ᶠ first : ℕ in atTop, (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
    ∀ (space species : ℕ → ℝ) (H G : ℕ → Op completedHilbert)
      (A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert),
      (∀ j ≥ first, r j ^ 1000 ≤ space j) → (∀ j ≥ first, r j ^ 210 ≤ species j) →
      (∀ i, Raw c visible first stage (hidden i) (A₀ i) C) →
      (∀ i, Raw c visible first stage (hidden i) (Ag i) C) →
      (∀ j, OccupiedBlock c W Ec (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j)) →
      SlowBlocks c W Ec G →
      ∃ (U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)) (T₀ Tg : Bool → ℕ → Op completedHilbert),
        let near := nearTest c S.design.g space
        let lastTest := speciesTest c S.design.g species
        let Q := outerWord U₀ Ug Sa Ss R
        FromRows c s visible first stage hidden A₀ near T₀ C B U₀.map ∧
        FromRows c s visible first stage hidden Ag near Tg C B Ug.map ∧
        Anchor c W Ec H Sa.map ∧
        Slow c W Ec B (fun j => slowCompression c G (rareReturn_outerDyadicSlab B j))
          (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B j)) Ss.map ∧
        RegisteredSpeciesBlocks.Installed D c s stage ha lastTest B first R.map ∧
        QG.Scalar.Laboratory.NewtonSoftPosition c first lastTest ∧
        OuterBands c B (9 * 9 * (125 * 3) * 3) Q.map ∧ JointOrders (base c).F Q.map ∧
        (∀ v, Q.map (U₀.map (Ug.map.symm (S.fit.region.active v))) =
          R.map.symm (S.fit.region.active v) ∧
          Q.map.symm (R.map.symm (S.fit.region.active v)) =
            U₀.map (Ug.map.symm (S.fit.region.active v))) ∧
        ((∀ j, decaysOnFree (base c) (H j)) → (∀ j, decaysOnFree (base c) (G j)) →
          decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1) ∧
          decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map.symm - 1) ∧
          ∀ out,
            let act := FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
            let split := FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
            (∀ i j, visible ≤ j → ∀ n, act (hidden i n j * groupInput c)) →
            (∀ i j, first ≤ j → ∀ n, act (A₀ i n j * groupInput c)) →
            (∀ i j, first ≤ j → ∀ n, act (Ag i n j * groupInput c)) →
            (∀ j, split (H j)) → (∀ j, split (G j)) → FieldPair (base c) out Q.map) := by
  intro B stage W Ec hidden hStart
  filter_upwards [install_nearby_rows S s hW visible j₀ D ha tensor hidden hC hK hStart]
    with first h
  refine ⟨h.1, ?_⟩
  intro space species H G A₀ Ag hSpace hSpecies h₀ hg hH hG
  obtain ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, hU₀, hUg, hSa, hSs, hR, soft, bands, joint, active, free⟩ :=
    h.2 space species H G A₀ Ag hSpace hSpecies h₀ hg hH hG
  exact ⟨U₀, Ug, Sa, Ss, R, T₀, Tg, hU₀, hUg, hSa, hSs, hR, soft, bands, joint, active,
    free (fun i _ b n => hiddenLift_action c (K b) n i)⟩

end QG.Scalar.Integration.RegisteredNearby

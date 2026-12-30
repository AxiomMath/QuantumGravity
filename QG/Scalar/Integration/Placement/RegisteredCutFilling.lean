import QG.Scalar.Integration.Shapes.RegisteredNativeCopies
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryFillingFamily

/-! The shell count, price rate, exterior radius and decay envelope of the
elementary filling family apply uniformly to the restricted registered cuts. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BodyPlacement (nearestScale markerBand)
open Canonical.BH.IdleLaw (Live Opening)
open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalFillingLevelReads (Input marker_in eventually_cross_level_of_massRange)
open QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice (apertureRate)
open QG.Scalar.Microscopic.PhysicalStationaryFillingRank (exists_family fits)
open QG.Scalar.Microscopic.PhysicalStationaryLevelFilling (MeshFilling)
open QG.Scalar.Microscopic.PhysicalCopyTrueMarker (referenceRadius referenceScale)
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- The elementary filling levels and their joint restored orthogonality,
on the original mesh before its cut and opening are installed. -/
structure OriginalLevels {c : Constants} (x : Realized c) {b : Radius} (p : Body.Calibration b)
    {s : IdleLaw.Setting} (d : Mesh s) (τ rate count exteriorRadius : ℝ) (bound : ℕ → ℝ) where
  level : ∀ i : HighLevel s,
    QG.Scalar.Microscopic.PhysicalStationaryLevelFilling.Level (x := x) p (mass s i.1) τ rate count exteriorRadius bound
      (dimension d i.1)
  mass_ge_one : ∀ i : HighLevel s, 1 ≤ mass s i.1
  narrow : 0 < τ ∧ τ ≤ 1/8
  cross_level : ∀ (i i' : HighLevel s), i ≠ i' → ∀ j j' (X Y : Space3),
    ⟪restore x 0 X ((level i).column j), restore x 0 Y ((level i').column j')⟫_ℂ = 0

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
  (o : OperatingData completedHilbert) {ρ : ℝ}
  (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X₀" => (elementaryInputs c).witness
local notation "X" => ChartRestriction.cut (finalCut F plan o) hs hr

variable {b : Radius} {p : Body.Calibration b} {massValue τ rate count exteriorRadius : ℝ}
  {bound : ℕ → ℝ} {d : ℕ}

private def levelAtCut (A : QG.Scalar.Microscopic.PhysicalStationaryLevelFilling.Level (x := X₀) p massValue τ rate count exteriorRadius bound d) :
    QG.Scalar.Microscopic.PhysicalStationaryLevelFilling.Level (x := X) p massValue τ rate count exteriorRadius bound d :=
  { A with input := { A.input with shell := { A.input.shell with } } }

private theorem restoreColumnAtCut
    (A : QG.Scalar.Microscopic.PhysicalStationaryLevelFilling.Level (x := X₀) p massValue τ rate count exteriorRadius bound d) (j : Fin d) (y : Space3) :
    restore X 0 y ((levelAtCut F plan o hs hr A).column j) = restore X₀ 0 y (A.column j) := rfl

/-- Retype the original levels on the chosen opening at the restricted cut. -/
def OriginalLevels.atCut {s : IdleLaw.Setting} {w : Field X} {f : Factors X} {J : ℝ}
    {H : Barrier} {B : Canonical.BH.System w f J H} (P : Opening B s)
    (U : OriginalLevels X₀ p P.d τ rate count exteriorRadius bound) {C : ℝ}
    (hC : max 2 count ≤ C) : MeshFilling p P τ C rate count exteriorRadius bound where
  level i := levelAtCut F plan o hs hr (U.level i)
  count_le := hC
  mass_ge_one := U.mass_ge_one
  narrow := U.narrow
  cross_level i i' hne j j' y y' := by
    rw [restoreColumnAtCut, restoreColumnAtCut]
    exact U.cross_level i i' hne j j' y y'

/-- The elementary filling parameters work uniformly on the original
mass range and every mesh below the rate ceiling. -/
theorem exists_uniform_original_levels (c : Constants) (p : Body.Calibration b) {τ maxRate : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : maxRate < 4 * Real.pi) :
    ∃ (rate count exteriorRadius : ℝ) (bound : ℕ → ℝ),
      maxRate < rate ∧ 0 < count ∧ 0 < exteriorRadius ∧ exteriorRadius < dagger b.b ∧
      (∀ n, 0 ≤ bound n) ∧
      ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j → s.2.1 ∈ Canonical.Aperture.massRange j →
        ∀ d : Mesh s, d.rate ≤ maxRate →
          Nonempty (OriginalLevels (elementaryInputs c).witness p d τ rate count exteriorRadius bound) := by
  let x₀ := (elementaryInputs c).witness
  have hτ₈ : τ ≤ 1/8 := hτ'.trans (by norm_num)
  obtain ⟨slack, _, hSlack, ⟨A⟩⟩ :=
    exists_family x₀ p hτ (hτ₈.trans (by norm_num)) hRate
  let rate := apertureRate p (dagger b.b) - slack
  obtain ⟨marker, hMarker, _⟩ := QG.Scalar.Microscopic.FlatMarkerFamily.exists_interior_family x₀ hτ hτ₈
  obtain ⟨m₀, hM₀⟩ := eventually_atTop.mp (hMarker.and
    ((eventual_reference (oneDateMarkerRadius_strict_eventually hτ₈)).and
      ((QG.Scalar.Microscopic.PhysicalFillingThreshold.eventually_room p (C := 11) (by norm_num)).and
        (eventually_ge_atTop (max 1 A.floor)))))
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hHigh := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).comp hR
  refine ⟨rate, A.count, A.exteriorRadius, A.bound, hSlack, A.count_pos, A.exteriorRadius_pos,
    A.exteriorRadius_lt, A.bound_nonneg, ?_⟩
  filter_upwards [hHigh.eventually_ge_atTop m₀,
    eventually_cross_level_of_massRange (x := x₀) p hτ.le hτ'] with j hj hCross
  intro s hs hRange d hd
  have mass_floor (i : HighLevel s) : m₀ ≤ mass s i.1 := by
    have hh : m₀ ≤ threshold s := by simpa only [Function.comp_apply, threshold, hs] using hj
    exact hh.trans i.2.le
  have level_nonempty (i : HighLevel s) :
      Nonempty (QG.Scalar.Microscopic.PhysicalStationaryLevelFilling.Level (x := x₀) p (mass s i.1) τ rate A.count
        A.exteriorRadius A.bound (dimension d i.1)) := by
    let m := mass s i.1
    obtain ⟨hFlat, hGuard, ⟨q, Q⟩, hMass⟩ := hM₀ m (mass_floor i)
    obtain ⟨_, _, hGuard⟩ := hGuard q Q.scale_eq
    obtain ⟨hUnit, hRead, hOff, _⟩ := hFlat q Q.bands.pos Q.scale_eq
    let ms : Ici A.floor := ⟨m, (le_max_right _ _).trans hMass⟩
    let W := A.shell ms
    have hOutside : ∀ n, n ≠ 3 → x₀.F.wave n (marker q) =ᵐ[volume] 0 :=
      fun n hn => hOff n hn.symm
    let I : Input x₀ p m τ rate A.count A.exteriorRadius A.bound :=
      ⟨W, q, Q.bands, Q.scale_eq, marker q, hRead, hOutside,
        marker_in Q.bands Q.scale_eq hτ₈ hRead hOutside hGuard.le⟩
    have hSeparate : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)) := by
      rw [← Q.scale_eq, Set.disjoint_left]
      exact fun e he he' => (Q.bands.separates e he').not_ge he.1
    have hm : 0 < m := (show (0 : ℝ) < 1 by norm_num).trans_le ((le_max_left _ _).trans hMass)
    exact ⟨⟨I, hUnit, hGuard.le, (A.marker_room ms q Q.bands.pos Q.scale_eq).le,
      hSeparate, fits d W hm (hd.trans hSlack.le)⟩⟩
  let level (i : HighLevel s) := Classical.choice (level_nonempty i)
  refine ⟨⟨level, fun i => (le_max_left _ _).trans (hM₀ _ (mass_floor i)).2.2.2,
    ⟨hτ, hτ₈⟩, ?_⟩⟩
  intro i i' hne a a' y y'
  exact hCross s hs hRange i.1 i'.1
    (fun hi => hne (Subtype.ext hi)) i.2 i'.2
    (level i).input (level i').input ((level i).coefficients (ket a))
    ((level i').coefficients (ket a')) y y'

/-- Select the numerical filling bounds and the stage threshold on the elementary
space. At any later restricted cut the same Fock reads give the full mesh filling. -/
theorem exists_uniform_cut_filling (c : Constants) (p : Body.Calibration b) {τ maxRate : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : maxRate < 4 * Real.pi) :
    ∃ (rate count exteriorRadius : ℝ) (bound : ℕ → ℝ),
      maxRate < rate ∧ 0 < count ∧ 0 < exteriorRadius ∧ exteriorRadius < dagger b.b ∧
      (∀ n, 0 ≤ bound n) ∧
      ∀ᶠ j : ℕ in atTop,
        ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
          (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
          (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
          (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
          let x := ChartRestriction.cut (finalCut F plan o) hs hr
          ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
            {B : Canonical.BH.System w f J H}, ∀ key : Live B, key.val.1 = j →
          ∀ (P : Opening B key.val), P.d.rate ≤ maxRate →
          ∀ C ≥ max 2 count, Nonempty (MeshFilling p P τ C rate count exteriorRadius bound) := by
  obtain ⟨rate, count, exteriorRadius, bound, hRate', hCount, hExterior, hInside, hBound, hLevels⟩ :=
    exists_uniform_original_levels c p hτ hτ' hRate
  refine ⟨rate, count, exteriorRadius, bound, hRate', hCount, hExterior, hInside, hBound, ?_⟩
  filter_upwards [hLevels] with j hLevels
  intro axes m F plan o ρ hs hr x w f J H B key hKey P hP C hC
  obtain ⟨U⟩ := hLevels key.val hKey (hKey ▸ key.property.2.1) P.d hP
  exact ⟨OriginalLevels.atCut F plan o hs hr P U hC⟩

end QG.Scalar.Integration.RegisteredEmission

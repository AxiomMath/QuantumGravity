import QG.Scalar.Integration.Placement.RegisteredCutShell
import QG.Scalar.Integration.Placement.RegisteredCutInterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCommonStageInterior

/-! Readiness of the ordinary and parity stages on one preselected dyad tail. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Records (refiningMesh)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign roundedCutoffExponent)
open QG.Scalar.Microscopic.PhysicalSelectedBodyWidth (width width_gt_ports)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {b : Radius}

/-- Fix a common graph floor for the original and mounted hard families
at the two widths determined by the filling parameters. -/
private theorem exists_fixed_cut_interiors (c : Constants) (p : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (k : ℕ) (D : StageDesign)
    {rate count ext : ℝ} {bd : ℕ → ℝ} (hCount : 0 ≤ count)
    (hExt : 0 < ext) (hInside : ext < dagger b.b) :
    ∃ (floor : ℕ) (hard : ℝ → completedHilbert.E),
      (∀ m > 0, Canonical.BodyPlacement.Hard (elementaryInputs c).witness b m τ
        (width k D (count + 3)) (hard m)) ∧
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
      (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
      let x := ChartRestriction.cut (finalCut F plan o) hs hr
      ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier} (B : Canonical.BH.System w f J H)
        (W : StageFilling B p τ k),
        W.rate = rate → W.count = count → W.exteriorRadius = ext → W.bound = bd →
        ∃ (U : QG.Scalar.Microscopic.PhysicalCommonStageInterior.Fixed B p τ k D W.rate W.count W.exteriorRadius W.bound)
          (V : QG.Scalar.Microscopic.PhysicalSelectedParitySource.Fixed W D),
          V.hard = hard ∧ ∀ j, floor ≤ j →
            QG.Scalar.Microscopic.PhysicalScheduledStoredInterior.Ready B p τ (width k D W.count)
              W.rate W.count W.exteriorRadius W.bound U.hard k j ∧ V.GraphReady j := by
  have hWidth : 0 < width k D count :=
    (by norm_num : (0 : ℝ) < 392).trans (width_gt_ports k D count)
  have hParityWidth : 0 < width k D (count + 3) :=
    (by norm_num : (0 : ℝ) < 392).trans (width_gt_ports k D (count + 3))
  obtain ⟨hard, hHard, hInterior⟩ := exists_cut_hard_interior c p (rate := rate) (bd := bd)
    hτ hτ' hWidth hCount hExt hInside
  obtain ⟨parityHard, hParityHard, hParityInterior⟩ := exists_cut_parity_interior c p
    (rate := (refiningMesh k).rate) (bound := fun n => Real.sqrt 2 * bd n)
    hτ hτ' hParityWidth hCount hExt hInside
  have hσ : 0 < roundedCutoffExponent k := by unfold roundedCutoffExponent; positivity
  have hq : 0 < ((k : ℝ) + 1) := by positivity
  obtain ⟨floor, hFloor⟩ := eventually_atTop.mp
    ((hInterior _ hσ _ hq k).and (hParityInterior _ hσ _ hq k))
  refine ⟨floor, parityHard, hParityHard, ?_⟩
  intro axes m F plan o ρ hs hr x w f J H B W hRate hCountEq hExtEq hBound
  subst rate count ext bd
  let U : QG.Scalar.Microscopic.PhysicalCommonStageInterior.Fixed B p τ k D W.rate W.count W.exteriorRadius W.bound :=
    ⟨hard, hHard, fun σ hσ q hq l =>
      (hInterior σ hσ q hq l).mono fun _ h => h F plan o hs hr B⟩
  let V : QG.Scalar.Microscopic.PhysicalSelectedParitySource.Fixed W D :=
    ⟨parityHard, hParityHard, fun σ hσ q hq l =>
      (hParityInterior σ hσ q hq l).mono fun _ h => h F plan o hs hr B⟩
  refine ⟨U, V, rfl, fun j hj => ⟨(hFloor j hj).1 F plan o hs hr B, ?_⟩⟩
  intro s hKey level hMass hThreshold hTop P M hAssigned hRange I
  exact (hFloor j hj).2 F plan o hs hr B s hKey level hMass hThreshold hTop P M hAssigned hRange I

/-- Choose the hard wave and all filling parameters with a common
floor for the original compression and both installed graph tests. -/
theorem exists_original_fixed_stages (c : Constants) (p : Body.Calibration b) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (D : ℕ → StageDesign) :
    ∃ (A : ℕ → OriginalStage) (floor : ℕ → ℕ),
      (∀ k j, floor k ≤ j → width k (D k) ((A k).count + 3) ≤ r j ^ (1/10 : ℝ) ∧
        (A k).Ready c p τ k (D k) j) ∧
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
        (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
        (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
        let x := ChartRestriction.cut (finalCut F plan o) hs hr
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
          (B : Canonical.BH.System w f J H),
          ∃ (W : ∀ k, StageFilling B p τ k)
            (U : ∀ k, QG.Scalar.Microscopic.PhysicalCommonStageInterior.Fixed B p τ k (D k)
              (W k).rate (W k).count (W k).exteriorRadius (W k).bound)
            (V : ∀ k, QG.Scalar.Microscopic.PhysicalSelectedParitySource.Fixed (W k) (D k)),
            (∀ k, OriginalStage.mk (W k).rate (W k).count (W k).exteriorRadius (W k).bound
              (V k).hard = A k) ∧
            ∀ k j, floor k ≤ j → (W k).Ready (D k) j ∧ (U k).Ready j ∧ (V k).Ready j := by
  obtain ⟨rate, count, ext, bd, stageFloor, hParams, hWidth, hLevels, hStages⟩ :=
    exists_original_cut_stages c p hτ hτ'
  have hGraphs (k : ℕ) := exists_fixed_cut_interiors c p hτ hτ' k (D k)
    (rate := rate k) (bd := bd k) (hParams k).2.1.le (hParams k).2.2.1 (hParams k).2.2.2.1
  choose graphFloor hard hHard hGraphs using hGraphs
  let A (k : ℕ) : OriginalStage := ⟨rate k, count k, ext k, bd k, hard k⟩
  have hReady (k : ℕ) := (A k).eventually_ready c p hτ hτ' k (D k) (hParams k).1
    (hParams k).2.2.2.2 (hHard k)
    ((eventually_ge_atTop (stageFloor k (D k))).mono fun j hj => hLevels k (D k) j hj)
  choose mountFloor hMount using fun k => eventually_atTop.mp (hReady k)
  let floor k := max (stageFloor k (D k)) (max (graphFloor k) (mountFloor k))
  refine ⟨A, floor, fun k j hj => ⟨(hWidth k (D k) j ((le_max_left _ _).trans hj)).2,
    hMount k j ((le_max_right _ _).trans ((le_max_right _ _).trans hj))⟩, ?_⟩
  intro axes m F plan o ρ hs hr x w f J H B
  obtain ⟨W, hW, hReady⟩ := hStages F plan o hs hr B
  choose U V hSame hInterior using fun k => hGraphs k F plan o hs hr B (W k)
    (hW k).1 (hW k).2.1 (hW k).2.2.1 (hW k).2.2.2
  refine ⟨W, U, V, ?_, ?_⟩
  · intro k
    rw [(hW k).1, (hW k).2.1, (hW k).2.2.1, (hW k).2.2.2, hSame k]
  intro k j hj
  obtain ⟨hFill, hGeometry, hMount⟩ := hReady k (D k) j ((le_max_left _ _).trans hj)
  obtain ⟨hOrdinary, hParity⟩ := hInterior k j
    ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
  exact ⟨hFill, ⟨hFill.1, hOrdinary⟩, ⟨hGeometry, hMount, hParity⟩⟩

/-- The shell counts and shared readiness floors precede the restricted
cut. Both hard graphs use the same original stage data and live keys. -/
theorem exists_fixed_cut_stages (c : Constants) (p : Body.Calibration b) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (D : ℕ → StageDesign) :
    ∃ (count : ℕ → ℝ) (floor : ℕ → ℕ),
      (∀ k j, floor k ≤ j → width k (D k) (count k + 3) ≤ r j ^ (1/10 : ℝ)) ∧
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
        (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
        (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
        let x := ChartRestriction.cut (finalCut F plan o) hs hr
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
          (B : Canonical.BH.System w f J H),
          ∃ (W : ∀ k, StageFilling B p τ k)
            (U : ∀ k, QG.Scalar.Microscopic.PhysicalCommonStageInterior.Fixed B p τ k (D k)
              (W k).rate (W k).count (W k).exteriorRadius (W k).bound)
            (V : ∀ k, QG.Scalar.Microscopic.PhysicalSelectedParitySource.Fixed (W k) (D k)),
            (∀ k, (W k).count = count k) ∧
            ∀ k j, floor k ≤ j → (W k).Ready (D k) j ∧ (U k).Ready j ∧ (V k).Ready j := by
  obtain ⟨A, floor, ready, install⟩ := exists_original_fixed_stages c p hτ hτ' D
  refine ⟨fun k => (A k).count, floor, fun k j h => (ready k j h).1, ?_⟩
  intro axes m F plan o ρ hs hr x w f J H B
  obtain ⟨W, U, V, same, body⟩ := install F plan o hs hr B
  exact ⟨W, U, V, fun k => congrArg OriginalStage.count (same k), body⟩

end QG.Scalar.Integration.RegisteredEmission

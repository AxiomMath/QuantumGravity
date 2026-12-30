import QG.Scalar.Integration.Placement.RegisteredCutFilling
import QG.Scalar.Integration.Placement.RegisteredCutMount
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityReadiness

/-! Choose the rounded filling data and both body widths before the cut. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Records (refiningMesh)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open QG.Scalar.Microscopic.PhysicalStationaryBodyHeight (height_ge_geometry)
open QG.Scalar.Microscopic.PhysicalSelectedBodyWidth (width filling_le_half_width height_le_width)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (OriginalMesh ParityMesh)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel)
open Canonical.BH.IdleLaw (Live Opening)
open private roundedCutoffExponent_pos from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedStageTable

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {b : Radius}

/-- The physical width tests use only the live setting. Their shared tail
can therefore be selected before the realized carrier. -/
private theorem eventually_bodyWidth (p : Body.Calibration b) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (k : ℕ) (D : StageDesign) (shellCount : ℝ) :
    ∀ᶠ j : ℕ in atTop, width k D shellCount ≤ r j ^ (1/10 : ℝ) ∧
      ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
        (B : Canonical.BH.System w f J H), QG.Scalar.Microscopic.PhysicalSelectedBodyWidth.Ready B τ k D shellCount j := by
  let C := width k D shellCount
  have hC : 22 ≤ C := (height_ge_geometry k).trans (height_le_width k D shellCount)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨M, _, hM⟩ := QG.Scalar.Microscopic.PhysicalLargeBodyThreshold.geometry p hτ hτ' hC
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hPow {a : ℝ} (ha : 0 < a) : ∀ᶠ j : ℕ in atTop, C ≤ r j ^ a :=
    ((tendsto_rpow_atTop ha).comp hr).eventually_ge_atTop C
  have hSub : subpower atTop r (fun _ => C) 0 := by
    intro ε hε
    filter_upwards [hPow hε] with j hj
    simpa only [Function.comp_apply, zero_add, abs_of_pos hCpos] using hj
  filter_upwards [hPow (show (0 : ℝ) < 1/10 by norm_num), eventually_ge_atTop (25 : ℕ),
    hPow (roundedCutoffExponent_pos k), QG.Scalar.Microscopic.PhysicalPolygonResidualSupport.eventually_windows hSub,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 9/10 by norm_num)).comp hr).eventually_ge_atTop M]
    with j hSmall hj hWidth hWin hGeo
  refine ⟨hSmall, fun B => ⟨hj, hWidth, fun l hl => ⟨hWin l.val hl, hM ?_⟩⟩⟩
  change M ≤ r l.val.1 ^ (9/10 : ℝ)
  simpa only [Function.comp_apply, hl] using hGeo

/-- One stage floor supplies the original elementary levels, both width
bounds, and the corresponding filling and compression on each restricted cut. -/
theorem exists_original_cut_stages (c : Constants) (p : Body.Calibration b) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) :
    ∃ (rate count ext : ℕ → ℝ) (bd : ℕ → ℕ → ℝ) (floor : ℕ → StageDesign → ℕ),
      (∀ k, (refiningMesh k).rate < rate k ∧ 0 < count k ∧
        0 < ext k ∧ ext k < dagger b.b ∧ ∀ n, 0 ≤ bd k n) ∧
      (∀ k D j, floor k D ≤ j → width k D (count k) ≤ r j ^ (1/10 : ℝ) ∧
        width k D (count k + 3) ≤ r j ^ (1/10 : ℝ)) ∧
      (∀ k D j, floor k D ≤ j → ∀ (s : IdleLaw.Setting), s.1 = j →
        s.2.1 ∈ Canonical.Aperture.massRange j → ∀ d : Mesh s, d.rate ≤ (refiningMesh k).rate →
          Nonempty (OriginalLevels (elementaryInputs c).witness p d τ (rate k) (count k) (ext k) (bd k))) ∧
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
        (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
        (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
        let x := ChartRestriction.cut (finalCut F plan o) hs hr
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
          (B : Canonical.BH.System w f J H),
          ∃ W : ∀ k, StageFilling B p τ k,
            (∀ k, (W k).rate = rate k ∧ (W k).count = count k ∧
              (W k).exteriorRadius = ext k ∧ (W k).bound = bd k) ∧
            ∀ k D j, floor k D ≤ j →
              (W k).Ready D j ∧ QG.Scalar.Microscopic.PhysicalSelectedBodyWidth.Ready B τ k D ((W k).count + 3) j ∧
              ∀ key : Live B, key.val.1 = j → ∀ P : Opening B key.val,
                P.d.rate ≤ (refiningMesh k).rate → ∀ M : OriginalMesh (W k) D P,
                ∃ V : ParityMesh (W k) D P,
                  ∀ i, MountedLevel.FromCompression (M.level i) (V.atLevel i) := by
  have hτ₁ : τ ≤ 1 := hτ'.trans (by norm_num)
  have hFillings (k : ℕ) :=
    exists_uniform_original_levels c p hτ hτ' (refiningMesh k).positive.2.2.2.2.2.2
  choose rate count ext bd hRate hCount hExt hCollar hBound hFill using hFillings
  have hMount (k : ℕ) (D : StageDesign) :=
    eventually_mount_cut_mesh c p (Cf := width k D (count k) / 2)
      (count := count k) (ext := ext k) hτ hτ'
      ((refiningMesh k).positive.2.2.2.2.2.1.trans (hRate k)) (hRate k) (hBound k)
  have hTails (k : ℕ) (D : StageDesign) := ((hFill k).and (hMount k D)).and
    ((eventually_bodyWidth p hτ hτ₁ k D (count k)).and
      (eventually_bodyWidth p hτ hτ₁ k D (count k + 3)))
  choose floor hFloor using fun k D => eventually_atTop.mp (hTails k D)
  refine ⟨rate, count, ext, bd, floor, fun k => ⟨hRate k, hCount k, hExt k, hCollar k, hBound k⟩,
    fun k D j hj => ⟨(hFloor k D j hj).2.1.1, (hFloor k D j hj).2.2.1⟩,
    fun k D j hj => (hFloor k D j hj).1.1, ?_⟩
  intro axes m F plan o ρ hs hr x w f J H B
  let W (k : ℕ) : StageFilling B p τ k :=
    ⟨rate k, count k, ext k, bd k, hRate k, hCount k, hExt k, hCollar k, hBound k,
      (hFill k).mono fun _ h key hKey P hMesh _ hC =>
        (h key.val hKey (hKey ▸ key.property.2.1) P.d hMesh).map
          (fun U => OriginalLevels.atCut F plan o hs hr P U hC)⟩
  refine ⟨W, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro k D j hj
  have h := hFloor k D j hj
  refine ⟨⟨h.2.1.2 B, ?_⟩, h.2.2.2 B, ?_⟩
  · intro key hKey P hMesh
    exact (h.1.1 key.val hKey (hKey ▸ key.property.2.1) P.d hMesh).map
      (fun U => OriginalLevels.atCut F plan o hs hr P U (filling_le_half_width k D (count k)))
  · intro key hKey P hMesh M
    exact h.1.2 F plan o hs hr B key hKey P hMesh M (filling_le_half_width k D (count k + 3))

/-- The same stage data pay for the ordinary filling and the wider parity
geometry uniformly over the restricted registered cuts. Keep the
compression of each original level at the selected mesh rate. -/
theorem exists_cut_stages (c : Constants) (p : Body.Calibration b) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) :
    ∃ (rate count ext : ℕ → ℝ) (bd : ℕ → ℕ → ℝ) (floor : ℕ → StageDesign → ℕ),
      (∀ k, (refiningMesh k).rate < rate k ∧ 0 < count k ∧
        0 < ext k ∧ ext k < dagger b.b ∧ ∀ n, 0 ≤ bd k n) ∧
      (∀ k D j, floor k D ≤ j → width k D (count k) ≤ r j ^ (1/10 : ℝ) ∧
        width k D (count k + 3) ≤ r j ^ (1/10 : ℝ)) ∧
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
        (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
        (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
        let x := ChartRestriction.cut (finalCut F plan o) hs hr
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
          (B : Canonical.BH.System w f J H),
          ∃ W : ∀ k, StageFilling B p τ k,
            (∀ k, (W k).rate = rate k ∧ (W k).count = count k ∧
              (W k).exteriorRadius = ext k ∧ (W k).bound = bd k) ∧
            ∀ k D j, floor k D ≤ j →
              (W k).Ready D j ∧ QG.Scalar.Microscopic.PhysicalSelectedBodyWidth.Ready B τ k D ((W k).count + 3) j ∧
              ∀ key : Live B, key.val.1 = j → ∀ P : Opening B key.val,
                P.d.rate ≤ (refiningMesh k).rate → ∀ M : OriginalMesh (W k) D P,
                ∃ V : ParityMesh (W k) D P,
                  ∀ i, MountedLevel.FromCompression (M.level i) (V.atLevel i) := by
  obtain ⟨rate, count, ext, bd, floor, hParams, hWidth, _, hStages⟩ :=
    exists_original_cut_stages c p hτ hτ'
  exact ⟨rate, count, ext, bd, floor, hParams, hWidth, hStages⟩

end QG.Scalar.Integration.RegisteredEmission

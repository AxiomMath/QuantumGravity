import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalMount
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyThreshold

/-! Select a single floor before the meshes and the attained shell
choices. The height pays for three extra marker legs. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open PhysicalFillingOpening (HighLevel)
open PhysicalStationaryLevelFilling (Level)
open PhysicalInstalledParityFilling (MountedLevel)
open PhysicalInstalledStoredFrame (mass_pos)
open PhysicalLargeBodyOpening (Geometry)
open PhysicalLargeBodyProduct (Inputs column)
open private restore_origin from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLevelFilling

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
    {b : Radius} {p : Body.Calibration b} {τ C rate count ext : ℝ}
    {bound : ℕ → ℝ} {hard : ℝ → x.H.E}

/-- Uniformly in the live mass interval, every mesh below the
chosen rate and every original family of stationary levels gives
the full mounted columns with the original compression certificates. -/
theorem eventually_originalMount (x : Realized c) (p : Body.Calibration b) {rate' : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : 0 < rate) (hGap : rate' < rate)
    (hBound : ∀ n, 0 ≤ bound n) (hC : 22 ≤ C) (hc : max 2 (count + 3) ≤ C / 2)
    (hard : ℝ → x.H.E) (hHard : ∀ m > 0, BodyPlacement.Hard x b m τ C (hard m))
    (ext : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j → s.2.1 ∈ Aperture.massRange j →
      ∀ (d : Mesh s), d.rate ≤ rate' →
      ∀ (L : ∀ i : HighLevel s,
        Level (x := x) p (mass s i.1) τ rate count ext bound (dimension d i.1))
        {H : Harmonics} {F : Barrier} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
        (P : PartnerPorts.Data x H F d D), uniformFrames μ → 7 * P.C < C → d.C < C →
      ∃ U : OriginalMount p P τ C rate' count ext (fun n => Real.sqrt 2 * bound n) hard,
        ∀ i, MountedLevel.FromCompression (L i) (U.level i) := by
  obtain ⟨m₀, _, hGeo⟩ := PhysicalLargeBodyThreshold.geometry p hτ (hτ'.trans (by norm_num)) hC
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).comp hr
  filter_upwards [ht.eventually_ge_atTop m₀,
    eventually_mount_raw_mesh x p (count := count) (ext := ext) hτ hτ' hRate hGap hBound]
    with j hfloor mount s hs hRange d hMesh L H F μ D P uniform hp hd
  have htop : m₀ ≤ threshold s := by
    simpa only [Function.comp_apply, threshold, hs] using hfloor
  obtain ⟨V, compression, filled, _, _, gram⟩ := mount s hs hRange d hMesh L hc
  obtain ⟨U, eq⟩ := exists_originalMount P uniform hp hd hc (hGeo htop) hHard V filled gram
  exact ⟨U, by rw [eq]; exact compression⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid

import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadGraphCut
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadSeries
import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTailSum

/-! A finite raw row on an energy ball approximates the raw generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private numberCut_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
open private broad_raw_colour_row from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadGraphCut

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- Keep the shells through radius `l^32` at count cutoff `⌈l^4⌉₊`,
using an energy-bounded comparison vector for either raw row. -/
theorem broad_either_cut (Y : NewtonRows Z visible Ec δ a) (masked : Bool) :
    ∀ᶠ l : ℝ in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32) ∧
      ∀ {E : ℝ}, 2 * Z.window.C₁ ≤ E → 0 ≤ E →
        ∀ (G : BroadRawGroup Y masked b j) {u x z : completedHilbert.E},
          Graph G.generator.operator u x → Graph ((base c).F.number.power 3) u z →
          ∀ v : completedHilbert.E, boundedEnergy (base c) E v →
            let F := broadNewtonSum Y (2*E) j masked I
            let m : ℕ := ⌈l^4⌉₊
            let M : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
            ‖x - F u‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ + ((m : ℝ)+1) * ‖u-v‖ +
              (l^8)⁻¹ * ‖v‖ + ‖F‖ * (‖v-u‖ + ‖M u-u‖) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    newton_profile_tail_sum cube c (ramp c) (profile_spec c).1
      (profile_edges c).1 (profile_edges c).2] with l hl hTail
  intro j b
  let B (i : ℕ) : Op completedHilbert := if masked then Y.mask j i else 1
  have hB (i : ℕ) : NewtonColourMask c (B i) := by
    cases masked
    · exact NewtonColourMask.one c
    · exact Y.masks j i
  have row := broad_raw_colour_row Y masked b j
  obtain ⟨I, hI, hTrim⟩ := hTail Z.window Y.windows hB (newtonRawKeep Z.window.d b j)
  refine ⟨I, hI, ?_⟩
  intro E hE hE₀ G u x z hx hz v hv F m M
  let A := Y.A masked b m j
  let P : Op completedHilbert := (base c).F.energy.P (Iic (2*E))
  have hDouble : 0 ≤ 2*E := mul_nonneg (by norm_num) hE₀
  have hm : 3 ≤ m := by
    have hCeil : l^4 ≤ (m : ℝ) := Nat.le_ceil _
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hl 4
    exact_mod_cast (show (3 : ℝ) ≤ (m : ℝ) by linarith only [hp, hCeil])
  have hContract (w : completedHilbert.E) : ‖M w‖ ≤ ‖w‖ :=
    (fromSpectral (base c).F.number).toEvents.contract measurableSet_Iic w
  have hIdem (w : completedHilbert.E) : M (M w) = M w := numberCut_finiteCount c m w
  obtain ⟨x', hx', hNumber⟩ := G.number_cut hz
  have hCut : ‖x - A (M u)‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ := by
    rw [graphUnique hx hx']
    exact hNumber m hm
  have hCompare : ‖A (M u) - A (M v)‖ ≤ ((m : ℝ)+1) * ‖u-v‖ := by
    have hBound := row.step m (M (u-v)) (numberCut_finiteCount c m (u-v))
    calc
      _ = ‖A (M (u-v))‖ := by simp only [map_sub]
      _ ≤ ((m : ℝ)+1) * ‖M (u-v)‖ := by simpa only [one_mul] using hBound.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hContract _) (by positivity)
  have hWindow : NewtonColourWindowSum Z.window Y.U B
      (newtonRawKeep Z.window.d b j) (2*E) m (P * A * P) :=
    row.window (2*E) hDouble m
  have hTailBound : ‖P * A * P - F * M‖ ≤ (l^8)⁻¹ := by
    simp only [F, broadNewtonSum, Finset.sum_mul]
    exact hTrim (D := 2*E) hDouble hWindow
  have hEnergy : boundedEnergy (base c) E (M v) :=
    (DFunLike.congr_fun (number_energy_commute (base c) m E).eq.symm v).trans (congrArg M hv)
  have hClip : (P * A * P) (M v) = A (M v) := by
    have h := broad_series_clip Z.window hB row m hEnergy
      (show E + 2 * Z.window.C₁ ≤ 2*E by linarith only [hE])
    change (P * A * P) (M (M v)) = A (M v) at h
    rwa [hIdem] at h
  have hOmitted : ‖A (M v) - F (M v)‖ ≤ (l^8)⁻¹ * ‖v‖ := by
    calc
      _ = ‖(P * A * P - F * M) (M v)‖ := by
        change ‖A (M v) - F (M v)‖ = ‖(P * A * P) (M v) - F (M (M v))‖
        rw [hIdem, hClip]
      _ ≤ ‖P * A * P - F * M‖ * ‖M v‖ := (P * A * P - F * M).le_opNorm _
      _ ≤ _ := mul_le_mul hTailBound (hContract v) (norm_nonneg _) (by positivity)
  have hOut : ‖F (M v) - F u‖ ≤ ‖F‖ * (‖v-u‖ + ‖M u-u‖) := by
    calc
      _ = ‖F (M v-u)‖ := by rw [map_sub]
      _ ≤ ‖F‖ * ‖M v-u‖ := F.le_opNorm _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg F)
        calc
          ‖M v-u‖ = ‖M (v-u) + (M u-u)‖ := by rw [map_sub, sub_add_sub_cancel]
          _ ≤ ‖M (v-u)‖ + ‖M u-u‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (hContract (v-u)) (le_refl ‖M u-u‖)
  have hLast : ‖A (M v) - F u‖ ≤ ‖A (M v) - F (M v)‖ + ‖F (M v) - F u‖ := by
    simpa only [dist_eq_norm] using dist_triangle (A (M v)) (F (M v)) (F u)
  calc
    _ ≤ ‖x - A (M u)‖ + ‖A (M u) - A (M v)‖ + ‖A (M v) - F u‖ := by
      simpa only [dist_eq_norm] using dist_triangle4 x (A (M u)) (A (M v)) (F u)
    _ ≤ _ := by
      simpa only [add_assoc] using
        add_le_add (add_le_add hCut hCompare) (hLast.trans (add_le_add hOmitted hOut))

/-- The finite cut estimate for the masked raw row. -/
theorem broad_masked_cut (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32) ∧
      ∀ {E : ℝ}, 2 * Z.window.C₁ ≤ E → 0 ≤ E →
        ∀ (G : BroadRawGroup Y true b j) {u x z : completedHilbert.E},
          Graph G.generator.operator u x → Graph ((base c).F.number.power 3) u z →
          ∀ v : completedHilbert.E, boundedEnergy (base c) E v →
            let F := broadNewtonSum Y (2*E) j true I
            let m : ℕ := ⌈l^4⌉₊
            let M : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
            ‖x - F u‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ + ((m : ℝ)+1) * ‖u-v‖ +
              (l^8)⁻¹ * ‖v‖ + ‖F‖ * (‖v-u‖ + ‖M u-u‖) := broad_either_cut Y true

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourTransfer

/-! Readback and restoration of the actual interval generator at arbitrary occupation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

theorem broad_series_graph {s : Schedule} {first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {B M : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (installed : FromRows c s visible first stage K H near T B M V)
    (pos : Position c first near) (b : Bool) {A : Set ℝ} (hA : MeasurableSet A)
    (D : Interval c s visible first stage (K b) near (T b) (2*B) A)
    {v : completedHilbert.E} {e : ℝ} {n : ℕ} (he : boundedEnergy (base c) e v)
    (hv : finiteCount (base c) n v) :
    let P := (base c).F.energy.P A
    Graph D.generator.operator v
      (P (newtonColourRaw c s visible first stage (K b) (H b) near n (P v))) := by
  intro P
  rw [← newton_colour_read installed pos b (outer_energy_project_finiteCount hA hv)]
  exact D.series ⌈e⌉₊ n v (boundedEnergy_mono (Nat.le_ceil e) he) hv

/-- The literal installed generator restores the reference row on
every finite column satisfying the simultaneous support and position
tests. The interval can be any one covering the fourth band. -/
theorem broad_installed_restore (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
    (∀ j, NewtonPositionTransfer c j (near j) 1) →
    let stage := fun i => W.stage (r i)
    ∀ᶠ l : ℝ in atTop, ∀ {d R : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l → 1 ≤ R →
      ∀ (t b : Bool) (k : ℕ), c.mass*r k ≤ 16*l →
        (t = true → d/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d) →
      ∀ {ρ : ℝ} {n : ℕ} {z : completedHilbert.E}, 0 ≤ ρ → finiteCount (base c) n z →
        BroadSoftBand c W l d z → (t = true → BroadGrid c W Ec l d z) →
        BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) z →
        BroadPlaced Y s near t b l d ρ n z →
      ∀ {T : Bool → ℕ → Op completedHilbert} {B M : ℝ}
        {V : Unitary completedHilbert completedHilbert},
        FromRows c s visible first stage Y.K (Y.A t) near T B M V →
        ∀ {A : Set ℝ}, MeasurableSet A → newtonColourBand d 4 ⊆ A →
        ∀ D : Interval c s visible first stage (Y.K b) near (T b) (2*B) A,
          let y := newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n z
          Graph D.generator.operator z y ∧
          ‖y - Y.A t b n k z‖ ≤ 7*(2*ρ + 2*broadPrune l R*‖z‖) := by
  filter_upwards [broad_restore_projected c C] with j₀ restored
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos transfer stage
  have late := broad_meeting_late c (eventually_ge_atTop 0) ((broad_row_transfer Y).and
    ((broad_series_transfer Y s pos transfer).and (eventually_gt_atTop (0:ℝ))))
  filter_upwards [late,restored Z Y hδ ha hW s pos] with l late price
  intro d R hd hd' hR t b k hk hkt ρ n z hρ hz band grid cap placed T B M V install A hA hSub D y
  obtain ⟨row,series,hd₀⟩ := (late hd).1
  let E : Spectrum completedHilbert := (base c).F.energy
  have hZ := band.energy
  have hY : E.P (newtonColourBand d 4) y = y :=
    broad_band_widen hd₀ (by norm_num : (3:ℝ)+3/16 ≤ 4)
      (series t b stage n 3 (by constructor <;> norm_num) z hz hZ)
  have hTarget := (row 3 (by norm_num) t b stage n z hz hZ).1 k
  have fix {v : completedHilbert.E} (hv : E.P (newtonColourBand d 4) v = v) :
      E.P A v = v := (congrArg (E.P A) hv.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc hA hSub v).trans hv)
  constructor
  · have hCeil : newtonColourBand d 3 ⊆ Iic (2*d) :=
      fun _ he => he.2.trans (by linarith only [hd₀])
    have hBound : boundedEnergy (base c) (2*d) z :=
      (congrArg (E.P (Iic (2*d))) hZ.symm).trans
        ((outer_projection_of_subset E measurableSet_Icc measurableSet_Iic hCeil z).trans hZ)
    have hg := broad_series_graph install pos b hA D hBound hz
    change Graph D.generator.operator z (E.P A
      (newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n (E.P A z))) at hg
    rw [fix (broad_band_widen hd₀ (by norm_num) hZ)] at hg
    change Graph D.generator.operator z (E.P A y) at hg
    rwa [fix hY] at hg
  · have h := price hd hd' hR t b k hk hkt hρ hz band grid cap placed
    change ‖E.P (newtonColourBand d 10) (y-Y.A t b n k z)‖ ≤ _ at h
    have hy : E.P (newtonColourBand d 10) y = y := broad_band_widen hd₀ (by norm_num) hY
    have ht : E.P (newtonColourBand d 10) (Y.A t b n k z) = Y.A t b n k z :=
      broad_band_widen hd₀ (by norm_num) hTarget
    rwa [map_sub,hy,ht] at h

end QG.Scalar.Dynamics.Radiation

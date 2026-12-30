import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPositionFloor
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadMiddleRestored
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadGridTransfer
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadPlacementSupport

/-! Application of the carrier grid to the two physical placements. -/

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
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- A finite radial test on a middle input, with a margin for one vertex.
The same test works for every meeting dyad. -/
def BroadGrid (c : Constants) (W : Windows) (Ec l d : ℝ) (v : completedHilbert.E) : Prop :=
  0 < l ∧ ∃ (t : ℝ) (I : Finset (Set ℝ)),
    t + 2*(6*c.hbar*l/c.mass) ≤ 3*t/2 ∧ (∀ V ∈ I, MeasurableSet V) ∧
    (∀ m (k : Shell m), (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 →
      (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 3*t/2) →
      ¬ Canonical.CellRegion.carrier c W Ec k) ∧
    ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t

theorem BroadGrid.restrict {l d : ℝ} {v w : completedHilbert.E} (h : BroadGrid c W Ec l d v)
    (hw : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      completedSectors.wave m v k ≠ 0) : BroadGrid c W Ec l d w := by
  obtain ⟨hl,t,I,ht,hI,hTest,hv⟩ := h
  refine ⟨hl,t,I,ht,hI,hTest,fun m => ?_⟩
  filter_upwards [hv m,hw m] with k hV hW hne
  exact hV (hW hne)

/-- The measured global row equals the tested extension on finite middle
inputs after both energy placements. The local row uses no grid. -/
theorem broad_grid_middle (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ (t b : Bool) {l d : ℝ}, 2*Z.window.C₁*1000 ≤ d →
      ∀ {n} {v : completedHilbert.E}, finiteCount (base c) n v →
        (base c).F.energy.P (newtonColourBand d 3) v = v →
        let stage := fun i => W.stage (r i)
        middle c visible stage j v = v → (t = true → BroadGrid c W Ec l d v) →
        middleRow c visible stage (Y.K b) (Y.A t b) j n v = broadPositionRow Y t b j n v := by
  filter_upwards [broad_grid_transfer Y hδ ha,broad_middle_restored Y hδ ha] with j transfer restore
  intro t b l d hd n v hv hE stage hM hGrid
  cases t
  · simp only [broadPositionRow,Bool.false_eq_true,ite_false,add_zero]
    rfl
  obtain ⟨hl,t,I,ht,hI,hTest,hv'⟩ := hGrid rfl
  obtain ⟨P,hP,hWave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W Ec (r j)) (newtonColourExclusion_isometry c W Ec (r j))
  obtain ⟨hPv,hOut⟩ := transfer P hWave hl hd ht I hI hTest n v hv hE hv'
  exact restore P hP hWave stage b n v hv hM hPv fun i hi =>
    hOut i hi.2 (mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j]))

/-- Actual position tests for both middle rows. The occupation cut is
arbitrary. It suffices that the finite input keeps the two guards. -/
theorem broad_installed_position (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (F : Bool → NewtonLocalGroup c)
    (s : Schedule) (G : ℕ → Set (Op completedHilbert)) :
    ∀ᶠ j in atTop, ∀ {q H}, BroadPositionTest Y F s G j q H →
      ∀ (t b : Bool) (P : Op completedHilbert), P ∈ G j →
      ∀ A, A = P ∨ (∃ τ, |τ| ≤ c.hbar⁻¹ ∧ A = newtonHitPath F b P τ) →
      let ε := ((r j)^q)⁻¹
      let stage := fun i => W.stage (r i)
      ∀ {l d D : ℝ} {y z : completedHilbert.E} {n : ℕ}, 2*Z.window.C₁*1000 ≤ d →
        ‖y‖ ≤ D → ‖y - A y‖ ≤ ε*D → ‖z-y‖ ≤ ε*D → finiteCount (base c) n z →
        middle c visible stage j z = z →
        outerSubtractionProjection completedSectors c visible (r j) ((stage j:ℝ)^(-3/4:ℝ)) z = z →
        (t = true → BroadGrid c W Ec l d z) →
        ∀ e : Bool, let w := newtonHitPlacement c s j e d z
          let u := middleRow c visible stage (Y.K b) (Y.A t b) j n w
          ‖H w - w‖ ≤ 20*ε*D ∧ ‖H u - u‖ ≤ 20*(r j)^29*ε*D := by
  filter_upwards [broad_grid_middle Y hδ ha,broad_hit_cut c] with j restore cut
  intro q H test t b P hP A hA ε stage l d D y z n hd hy hNear hClose hz hM hO hGrid e w u
  have hEnergy : broadEnergyCut c (c.mass * (16*r j)) z = z := by
    have h := middle_energy c visible stage j z
    rwa [hM] at h
  have hQ : broadHitCut c j z = z := by
    have h := DFunLike.congr_fun cut.2.2 z
    change broadHitCut c j (broadEnergyCut c (c.mass * (16*r j)) z) = _ at h
    rw [hEnergy] at h
    exact h
  have hSupport := broad_placement_support c s j e d z
  have hMw := (broad_support_guards visible stage j hSupport hM hO).1
  have hPlace := newton_hit_residual_placements c s j n d e
  have hw : finiteCount (base c) n w :=
    (DFunLike.congr_fun hPlace.2.1.symm.eq z).trans (congrArg (newtonHitPlacement c s j e d) hz)
  have hE : (base c).F.energy.P (newtonColourBand d 3) w = w := DFunLike.congr_fun hPlace.2.2 z
  have he : u = broadPositionRow Y t b j n w :=
    restore t b hd hw hE hMw fun ht => (hGrid ht).restrict hSupport
  rw [he]
  exact test t b P hP A hA hy hNear hClose hQ hz e d

end QG.Scalar.Dynamics.Radiation

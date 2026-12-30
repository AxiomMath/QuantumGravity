import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquareRows

/-! Fixation of the installed colour, occupied and conversion factors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Integration.RegisteredSpeciesBlocks (Kslab Kfull Kdiag last)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private fixed_of_spectral_parts from QG.Scalar.Integration.Splitting.RegisteredDyadicFixed
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

variable {c : Constants} {P : ∀ n, Shell n → Prop} {v : completedHilbert.E}
variable {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ} {B C : ℝ}
variable {near : ℕ → Op completedHilbert}

private theorem outerSquare_graph_zero {A : Set ℝ} {G : Spectrum completedHilbert}
    {K : ℕ → ℕ → Op completedHilbert} {middle T : ℕ → Op completedHilbert}
    (hRead : GraphReadback c s G A visible first stage K near middle T) (hA : MeasurableSet A)
    (hv : OuterShellSupport c P v)
    (hCommon : ∀ j ≥ visible, ∀ n (k : Shell n), P n k → ¬outerVisibleCarrier c visible j stage k)
    (hSub : ∀ j ≥ first, ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k) :
    Graph G.operator v 0 := by
  let u (d : ℕ) : completedHilbert.E := (compressionInput (base c) d d v).val
  refine rareReturn_outer_generator_zero_of_limits (G := G) (vCut := u) (gCut := fun _ => 0)
    (collisionCore_project_tendsto (base c) v) (Eventually.of_forall fun d => ?_)
    (Eventually.of_forall fun _ => rfl)
  let E : Spectrum completedHilbert := (base c).F.energy
  let w := E.P A (u d)
  have hw : OuterShellSupport c P w := outerShell_project (outerShell_compression hv d d) hA
  have hLeft (j : ℕ) : (if visible ≤ j then commonTerm c visible stage K d j w else 0) = 0 := by
    split
    · rename_i hj
      exact outerSquare_common_zero visible j stage K d hw (hCommon j hj)
    · rfl
  have hRight (j : ℕ) : (if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0) = 0 := by
    split
    · rename_i hj
      exact outerSquare_subtracted_zero s visible j stage near middle T hw (hSub j hj)
    · rfl
  have hGraph := hRead d d (u d) (compressionInput_energy (x := base c) d d v)
    (compressionInput_count (x := base c) d d v)
  change Graph G.operator (u d) (E.P A
    ((∑' j, if visible ≤ j then commonTerm c visible stage K d j w else 0) +
      ∑' j, if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0)) at hGraph
  simpa only [hLeft, hRight, tsum_zero, add_zero, map_zero] using hGraph

private theorem outerSquare_colour_fixed {K : ℕ → ℕ → Op completedHilbert}
    {T : ℕ → Op completedHilbert} {V : Unitary completedHilbert completedHilbert}
    (h : Installed c s visible first stage K near T C B V) (hB : 0 < B)
    (hv : OuterShellSupport c P v)
    (hCommon : ∀ j ≥ visible, ∀ n (k : Shell n), P n k → ¬outerVisibleCarrier c visible j stage k)
    (hSub : ∀ j ≥ first, ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k) :
    V v = v ∧ V.symm v = v := by
  obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := h
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let t := -1/c.hbar
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hLocal {A : Set ℝ} (hA : MeasurableSet A)
      (g : Interval c s visible first stage K near T C A) {w : completedHilbert.E}
      (hw : OuterShellSupport c P w) : Graph g.generator.operator w 0 :=
    outerSquare_graph_zero g.series hA hw hCommon hSub
  have hSlab : U t v = v := by
    refine fixed_of_spectral_parts E I hI hId (U t) v ?_ ?_
    · intro j
      have hCut := outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
      have hKernel := (hGraph j _ 0 hCut).mpr (hLocal (hI j) (D.slab j) (outerShell_project hv (hI j)))
      exact (rareReturn_outer_stone_fixes_kernel hU hKernel t).1
    · have hEmpty : E.P (∅ : Set ℝ) v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
      change U t (E.P (⋃ j, rareReturn_outerDyadicSlab B j)ᶜ v) = _
      rw [hCover, compl_univ, hEmpty, map_zero]
  have hBoundary : X v = v := by
    refine fixed_of_spectral_parts E J hJ hJd X v ?_ (hOff v)
    intro j
    let w := E.P (J j) v
    have hw : OuterShellSupport c P w := outerShell_project hv (hJ j)
    have hFull := (rareReturn_outer_stone_fixes_kernel (D.full j).stone
      (hLocal (hJ j) (D.full j) hw) t).1
    have hLeft := (rareReturn_outer_stone_fixes_kernel (D.left j).stone
      (hLocal ((hJ j).inter (hI j)) (D.left j) hw) (-t)).1
    have hRight := (rareReturn_outer_stone_fixes_kernel (D.right j).stone
      (hLocal ((hJ j).inter (hI (j+1))) (D.right j) hw) (-t)).1
    change X w = w
    rw [show X w = D.boundary j t w from hOn j v]
    change (D.right j).flow (-t) ((D.left j).flow (-t) ((D.full j).flow t w)) = w
    rw [hFull, hLeft, hRight]
  have hFix : (X.trans (U t)) v = v := (congrArg (U t) hBoundary).trans hSlab
  exact ⟨hFix, (X.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

theorem outerSquare_ordered_fixed {K : Bool → ℕ → ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {V : Unitary completedHilbert completedHilbert}
    (h : Ordered c s visible first stage K near T C B V) (hB : 0 < B)
    (hv : OuterShellSupport c P v)
    (hCommon : ∀ j ≥ visible, ∀ n (k : Shell n), P n k → ¬outerVisibleCarrier c visible j stage k)
    (hSub : ∀ j ≥ first, ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k) :
    V v = v ∧ V.symm v = v := by
  obtain ⟨U₀, U₁, rfl, h₀, h₁⟩ := h
  have hz := (outerSquare_colour_fixed h₀ hB hv hCommon hSub).1
  have ho := (outerSquare_colour_fixed h₁ hB hv hCommon hSub).1
  have hFix : (U₀.trans U₁) v = v := (congrArg U₁ hz).trans ho
  exact ⟨hFix, (U₀.trans U₁).symm_apply_eq.mpr hFix.symm⟩

theorem outerSquare_species_fixed {D : PairDyads} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {V : Unitary completedHilbert completedHilbert}
    (h : RegisteredSpeciesBlocks.Installed D c s stage ha L B first V) (hB : 0 < B)
    (hv : OuterShellSupport c P v)
    (hMiss : ∀ j ≥ first, ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬RegisteredConversionGate.eligible c (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k) :
    V v = v ∧ V.symm v = v := by
  obtain ⟨G,U,W,hU,rfl,hGraph,hOff,hOn⟩ := h
  have hCompress {A : Set ℝ} (hA : MeasurableSet A) (last' : ℕ)
      (u : completedHilbert.E) (hu : OuterShellSupport c P u) :
      compression D c s stage ha L A first last' u = 0 := by
    rw [compression_apply, Finset.sum_eq_zero, map_zero]
    intro j hj
    exact outerSquare_conversion_zero s stage j _ _ (outerShell_project hu hA)
      (hMiss j (Finset.mem_Ico.mp hj).1)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_fixed_of_bounded hB (Kslab D c s stage ha L B first)
    (Kfull D c s stage ha L B first) (Kdiag D c s stage ha L B first)
    hU (-1/c.hbar) hGraph hOff hOn v ?_ ?_ ?_
  · exact fun j => hCompress (hI j) _ _ (outerShell_project hv (hI j))
  · exact fun j => hCompress (hJ j) _ _ (outerShell_project hv (hJ j))
  · intro j
    have hPart i := hCompress ((hJ j).inter (hI i)) (last c B first j) _
      (outerShell_project hv (hJ j))
    exact (add_apply ..).trans ((congrArg₂ (· + ·) (hPart j) (hPart (j+1))).trans (zero_add _))

theorem outerSquare_occupied_fixed (W : Windows) (start : ℝ)
    (hv : OuterShellSupport c P v)
    (hMiss : ∀ n (k : Shell n), P n k → ¬ QG.Canonical.CellRegion.carrier c W start k)
    (U : Unitary completedHilbert completedHilbert)
    (hU : ∀ u, U u - u = occupiedProjection c W start (U (occupiedProjection c W start u) -
      occupiedProjection c W start u)) :
    U v = v ∧ U.symm v = v := by
  have hZero := outerRow_mask_zero hv (fun _ k => QG.Canonical.CellRegion.carrier c W start k)
    (occupiedProjection c W start) (occupiedProjection_wave c W start) hMiss
  have hFix : U v = v := sub_eq_zero.mp (by rw [hU, hZero, map_zero, sub_zero, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Dynamics.Radiation

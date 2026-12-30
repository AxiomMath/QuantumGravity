import QG.Scalar.Integration.LocalTests.RegisteredColourBlocks
import QG.Scalar.Integration.Splitting.RegisteredColourOrders
import QG.Scalar.Integration.Splitting.RegisteredDyadicMotion

/-! The colour of `sp:I:qu:outer`, at physical time one. Stone time is −1/ℏ on the slabs
and full windows, and +1/ℏ on the diagonal. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {C B : ℝ}

namespace Blocks

variable (D : Blocks c s visible first stage K near T C B)

def boundary (j : ℕ) (t : ℝ) : Unitary completedHilbert completedHilbert :=
  ((D.full j).flow t).trans (D.diagonal j (-t))

theorem boundary_reduce (hB : 0 < B) (j : ℕ) (t : ℝ) (v : completedHilbert.E) :
    let P : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j)
    P (D.boundary j t v) = D.boundary j t (P v) := by
  obtain ⟨_, _, _, hDiag, _⟩ := D.diagonal_laws hB j
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  exact (hDiag (-t) _).trans (congrArg (D.diagonal j (-t)) (((D.full j).support hJ).2 t v))

theorem slab_apply (hB : 0 < B) {G : Spectrum completedHilbert}
    {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone G U)
    (hGraph : ∀ j v w, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      (Graph G.operator v w ↔ Graph (D.slab j).generator.operator v w))
    (t : ℝ) (j : ℕ) (v : completedHilbert.E) :
    let P : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicSlab B j)
    U t (P v) = (D.slab j).flow t (P v) := by
  have hI := (rareReturn_outerDyadicSlab_laws hB).1 j
  exact outerDyadic_slab_apply_of_graph (D.slab j).stone hU _
    (outer_projection_of_subset (base c).F.energy hI hI Subset.rfl)
    ((D.slab j).support hI).2 (hGraph j) t v

end Blocks

/-- The installed map retains the actual interval spectra, their core
actions, the slab graph and the two boundary actions at each cut. -/
def Installed (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert) (C B : ℝ)
    (V : Unitary completedHilbert completedHilbert) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let t := -1 / c.hbar
  ∃ (D : Blocks c s visible first stage K near T C B)
    (G : Spectrum completedHilbert) (U : ℝ → Unitary completedHilbert completedHilbert)
    (X : Unitary completedHilbert completedHilbert), Stone G U ∧ V = X.trans (U t) ∧
    (∀ j v w, E.P (I j) v = v →
      (Graph G.operator v w ↔ Graph (D.slab j).generator.operator v w)) ∧
    (∀ v, X (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) ∧
    ∀ j v, X (E.P (J j) v) = D.boundary j t (E.P (J j) v)

/-- The joint graph estimates use all four interval types at the two
signed times. Neither the number price nor the input order depends on
the energy cut. -/
theorem Installed.joint {V : Unitary completedHilbert completedHilbert}
    (h : Installed c s visible first stage K near T C B V) (hC : 0 ≤ C) (hB : 0 < B)
    (hBand : OuterBands c B 3 V) : JointOrders (base c).F V := by
  obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := h
  apply hBand.joint_of_clip
  intro n
  let t := -1 / c.hbar
  obtain ⟨L, hL, hClip⟩ := interval_clip c s visible first stage K near T hC n t
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  exact outerDyadic_colourClip c hB (U t) X (fun j => (D.slab j).flow t)
    (fun j => (D.full j).flow t) (fun j => (D.left j).flow (-t)) (fun j => (D.right j).flow (-t))
    (fun j => ((D.slab j).support (hI j)).2 t) (fun j => D.boundary_reduce hB j t)
    (D.slab_apply hB hU hGraph t) hOff hOn n hL (fun j => (hClip (D.slab j)).1)
    (fun j => (hClip (D.full j)).1) (fun j => (hClip (D.left j)).2) (fun j => (hClip (D.right j)).2)

/-- Install a colour on the completed carrier. The input consists of
the physical local laws before closing or summing over the dyads. -/
theorem install (s : Schedule) (hC : 0 ≤ C) (hK : Hidden c visible K C)
    (hNear : Position c first near) (hT : Difference c visible first stage T C)
    (hB : B ∈ Ioc 0 (c.mass * r visible)) :
    ∃ R : FactorMap (elementaryBoundary c), Installed c s visible first stage K near T C B R.map ∧
      OuterBands c B 3 R.map ∧ JointOrders (base c).F R.map := by
  let D := blocks s hC hK hNear hT hB.1
  let E : Spectrum completedHilbert := (base c).F.energy
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB.1).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB.1).1
  have hSlab j := (D.slab j).support (hI j)
  have hFull j := (D.full j).support (hJ j)
  have hZero (v : completedHilbert.E) (hv : E.P (Iio B) v = v) :
      Graph (D.slab 0).generator.operator v 0 := by
    apply (D.slab 0).kernels.2.2
    exact (congrArg (E.P (Iio (c.mass * r visible))) hv.symm).trans
      ((outer_projection_of_subset E measurableSet_Iio measurableSet_Iio (Iio_subset_Iio hB.2) v).trans hv)
  obtain ⟨hLaw, hCont⟩ := colourStone_group_laws (fun j => (D.slab j).stone)
  choose Gdiag hDiag hkDiag hReduce hSum using D.diagonal_laws hB.1
  obtain ⟨G, U, X, hU, hGraph, hOff, hOn, hLow, hTransfer, hF, hI', hFour, hHigh⟩ :=
    outerDyadic_of_closed_groups (c := c) hB.1 (fun j => (D.slab j).generator)
      (fun j => (D.slab j).flow) (fun j => (D.slab j).stone) hLaw hCont
      (fun j => (hSlab j).2) (fun j => (hSlab j).1) hZero
      (fun j => (D.full j).generator) Gdiag (fun j => (D.full j).flow) D.diagonal
      (fun _ => t) (fun _ => -t) (fun j => (D.full j).stone) hDiag
      (fun j => (hFull j).2 t) (fun j => hReduce j (-t))
      (fun j => ⟨(D.slab j).kernels.1, (D.slab j).kernels.2.1⟩)
      (fun j => ⟨(D.full j).kernels.1, (D.full j).kernels.2.1⟩)
      (fun j => ⟨(hkDiag j).1, (hkDiag j).2.1⟩) t
  have hPres : Preserves (base c) (X.trans (U t)) := by
    exact outerDyadic_preserves_of_closed_groups hB.1 (fun j => (D.slab j).stone)
      (fun j => (hSlab j).2) hU t (fun j => (D.full j).flow t) (fun j => D.diagonal j (-t))
      hGraph hOff hOn (fun v hv => (hLow v hv).1) (fun j M => (D.slab j).motion M t)
      (fun j M => (D.full j).motion M t)
      (fun j M => ((D.right j).motion M (-t)).comp_left ((D.left j).motion M (-t)))
  let R : FactorMap (elementaryBoundary c) := ⟨X.trans (U t), hPres.equivariant, hF, hI'⟩
  have hR : Installed c s visible first stage K near T C B R.map :=
    ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩
  have hBand : OuterBands c B 3 R.map := ⟨by norm_num, hLow, hTransfer, hFour, hHigh⟩
  exact ⟨R, hR, hBand, hR.joint hC hB.1 hBand⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries

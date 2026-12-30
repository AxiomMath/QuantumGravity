import QG.Scalar.Integration.Splitting.RegisteredCommonPatch
import QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
import QG.Scalar.Integration.LocalTests.RegisteredColourPair

/-! Patching local inverse comparisons on the hidden families. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private dyadicSlab_fixes_complement from QG.Scalar.Integration.Splitting.RegisteredDyadicField

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Direct composition applies the first unitary first, so its inverse
operator is the left factor of the inverse product. -/
theorem CommonAction.inverse_trans {H : Hilbert} {out : Bool}
    {P : Submodule ℂ (ℝ → H.E)} {U V X Y : Unitary H H}
    (h : CommonAction out P (unitaryOp U.symm) (unitaryOp X.symm))
    (h' : CommonAction out P (unitaryOp V.symm) (unitaryOp Y.symm)) :
    CommonAction out P (unitaryOp (U.trans V).symm) (unitaryOp (X.trans Y).symm) :=
  h.mul h'


namespace ColourSeries

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : Bool → ℕ → ℕ → Op completedHilbert} {b out : Bool}
  {near T T' : ℕ → Op completedHilbert} {C B : ℝ}
  {V V' : Unitary completedHilbert completedHilbert}

/-- Common inverse actions on the corresponding intervals patch to the
installed colour, using a uniform energy ceiling for each hidden family. -/
theorem Installed.common_inverse
    (hV : Installed c s visible first stage (K b) near T C B V)
    (hV' : Installed c s visible first stage (K b) near T' C B V')
    (hB : 0 < B)
    (hLocal : ∀ {A : Set ℝ}, Piece B A →
      ∀ (g : Interval c s visible first stage (K b) near T C A)
        (g' : Interval c s visible first stage (K b) near T' C A) (t : ℝ),
        CommonAction out (hiddenFamilies c visible stage K B)
          (unitaryOp (g.flow t).symm) (unitaryOp (g'.flow t).symm)) :
    CommonAction out (hiddenFamilies c visible stage K B) (unitaryOp V.symm) (unitaryOp V'.symm) := by
  obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := hV
  obtain ⟨D', G', U', X', hU', rfl, hGraph', hOff', hOn'⟩ := hV'
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hEnergy (u : ℝ → completedHilbert.E) (hu : u ∈ hiddenFamilies c visible stage K B) :
      ∃ d : ℝ, ∀ a, boundedEnergy (base c) d (u a) :=
    (hidden_bounds hB u hu).1
  have hSlab : CommonAction out (hiddenFamilies c visible stage K B)
      (unitaryOp (U t).symm) (unitaryOp (U' t).symm) :=
    commonAction_patch_inverse (base c) hB (rareReturn_outerDyadicSlab B) (Or.inl rfl)
      (U t) (U' t) (fun j => (D.slab j).flow t) (fun j => (D'.slab j).flow t)
      (D.slab_apply hB hU hGraph t) (dyadicSlab_fixes_complement (base c) hB (U t))
      (fun j => ((D.slab j).support (hI j)).2 t)
      (D'.slab_apply hB hU' hGraph' t) (dyadicSlab_fixes_complement (base c) hB (U' t))
      (fun j => ((D'.slab j).support (hI j)).2 t)
      out (hiddenFamilies c visible stage K B) hEnergy
      (fun j _ hu => hidden_cut (Piece.slab j) hu)
      (fun j => hLocal (Piece.slab j) (D.slab j) (D'.slab j) t)
  have hBoundary : CommonAction out (hiddenFamilies c visible stage K B)
      (unitaryOp X.symm) (unitaryOp X'.symm) := by
    refine commonAction_patch_inverse (base c) hB (rareReturn_outerDyadicBoundaryWindow B)
      (Or.inr rfl) X X' (fun j => D.boundary j t) (fun j => D'.boundary j t)
      hOn hOff (fun j => D.boundary_reduce hB j t)
      hOn' hOff' (fun j => D'.boundary_reduce hB j t)
      out (hiddenFamilies c visible stage K B) hEnergy
      (fun j _ hu => hidden_cut (Piece.full j) hu) ?_
    intro j
    have hFull := hLocal (Piece.full j) (D.full j) (D'.full j) t
    have hLeft := hLocal (Piece.left j) (D.left j) (D'.left j) (-t)
    have hRight := hLocal (Piece.right j) (D.right j) (D'.right j) (-t)
    change CommonAction (H := completedHilbert) out (hiddenFamilies c visible stage K B)
      (unitaryOp (D.boundary j t).symm) (unitaryOp (D'.boundary j t).symm)
    simpa only [Blocks.boundary, Blocks.diagonal] using
      hFull.inverse_trans (hLeft.inverse_trans hRight)
  exact hBoundary.inverse_trans hSlab


end ColourSeries

end QG.Scalar.Integration.RegisteredSplitting

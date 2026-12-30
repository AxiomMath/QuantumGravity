import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquareBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadBoundaryPrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadInverseParts

/-! Square prices on the inverse slab and boundary of an installed colour. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The two inverse factors of the installed colours admit band prices
on the input band and its enlargement, respectively. -/
theorem broad_installed_price {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
    {C B a b q ε : ℝ} {U V : Unitary completedHilbert completedHilbert}
    (left : Installed c s visible first stage K near T C B U)
    (right : Installed c s visible first stage K near T' C B V)
    (hB : 0 < B) (ha : B ≤ a/2) (hb : 0 ≤ b) (hq : 0 < q) (hε : 0 ≤ ε)
    (hRows : ∀ d ∈ Icc (a/2) (2*b), ∀ w ∈ Icc q (8*q),
      BroadIntervalPrice c s visible first stage K near T T' C d w ε) :
    ∃ U₁ U₂ V₁ V₂ : Unitary completedHilbert completedHilbert,
      U.symm = U₁.trans U₂ ∧ V.symm = V₁.trans V₂ ∧
      BroadSquareBand c a b q (2*q) ε U₁ V₁ ∧
      BroadSquareBand c (a/2) (2*b) (2*q) (16*q) (13*ε) U₂ V₂ := by
  obtain ⟨D, G, S, X, hS, rfl, hGraph, hOff, hOn⟩ := left
  obtain ⟨F, G', S', X', hS', rfl, hGraph', hOff', hOn'⟩ := right
  let E : Spectrum completedHilbert := (base c).F.energy
  let t := -1 / c.hbar
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  obtain ⟨hI, hIApart, hICover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hJApart, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have ht : |t| ≤ c.hbar⁻¹ := by
    simp only [t, abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div, le_refl]
  have hNeg : |-t| ≤ c.hbar⁻¹ := by simpa only [abs_neg] using ht
  have hSlabOff (A : Unitary completedHilbert completedHilbert) (v : completedHilbert.E) :
      A (E.P (⋃ j, I j)ᶜ v) = E.P (⋃ j, I j)ᶜ v := by
    have hCover : (⋃ j, I j) = univ := hICover
    rw [hCover, compl_univ]
    have hZero : E.P ∅ v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
    rw [hZero, map_zero]
  have hSlab := broad_inverse_parts E I hI (S t) (fun j => (D.slab j).flow t)
    (fun j => ((D.slab j).support (hI j)).2 t) (D.slab_apply hB hS hGraph t) (hSlabOff (S t))
  have hSlab' := broad_inverse_parts E I hI (S' t) (fun j => (F.slab j).flow t)
    (fun j => ((F.slab j).support (hI j)).2 t) (F.slab_apply hB hS' hGraph' t) (hSlabOff (S' t))
  have hBoundary := broad_inverse_parts E J hJ X (fun j => D.boundary j t)
    (fun j => D.boundary_reduce hB j t) hOn hOff
  have hBoundary' := broad_inverse_parts E J hJ X' (fun j => F.boundary j t)
    (fun j => F.boundary_reduce hB j t) hOn' hOff'
  have hWide {d : ℝ} {A : Set ℝ} (hd : 0 ≤ d) (hA : A ⊆ Icc (d/2) (2*d)) :
      A ⊆ Icc (d/4) (4*d) :=
    hA.trans (Icc_subset_Icc (by linarith only [hd]) (by linarith only [hd]))
  have hQ₁ : q ∈ Icc q (8*q) := ⟨le_rfl, by linarith only [hq]⟩
  have hQ₂ : 2*q ∈ Icc q (8*q) := ⟨by linarith only [hq], by linarith only [hq]⟩
  have hQ₄ : 2*(2*q) ∈ Icc q (8*q) := ⟨by linarith only [hq], by linarith only [hq]⟩
  have hQ₈ : 4*(2*q) ∈ Icc q (8*q) := ⟨by linarith only [hq], by linarith⟩
  refine ⟨(S t).symm, X.symm, (S' t).symm, X'.symm, ?_, ?_, ?_, ?_⟩
  · exact LinearIsometryEquiv.symm_trans _ _
  · exact LinearIsometryEquiv.symm_trans _ _
  · refine broad_square_band (by linarith only [hq]) hε I hI hIApart _ _
      (fun j v => ⟨(hSlab.1 j v).1, (hSlab'.1 j v).1⟩)
      (fun v => ⟨hSlab.2 v, hSlab'.2 v⟩) ?_
    intro j d hj hd
    have hdB : B ≤ d := by linarith only [hB, ha, hd.1]
    have hRange := (broad_dyadic_parts hB j d hdB).1 hj
    refine ⟨hRange, ?_⟩
    intro v hSq hv
    change E.P (I j) v = v at hv
    have hd' : d ∈ Icc (a/2) (2*b) := ⟨by linarith only [hB, ha, hd.1],
      by linarith only [hb, hd.2]⟩
    have hU : (S t).symm v = (D.slab j).flow (-t) v := by
      rw [← (D.slab j).inverse]
      simpa only [hv] using (hSlab.1 j v).2
    have hV : (S' t).symm v = (F.slab j).flow (-t) v := by
      rw [← (F.slab j).inverse]
      simpa only [hv] using (hSlab'.1 j v).2
    simpa only [BroadSquarePrice, hU, hV] using
      hRows d hd' q hQ₁ (hI j) (hWide (hB.le.trans hdB) hRange) (D.slab j) (F.slab j) hNeg v hSq
  · refine broad_square_band (by linarith only [hq]) (mul_nonneg (by norm_num) hε)
      J hJ hJApart _ _ (fun j v => ⟨(hBoundary.1 j v).1, (hBoundary'.1 j v).1⟩)
      (fun v => ⟨hBoundary.2 v, hBoundary'.2 v⟩) ?_
    intro j d hj hd
    have hdB := ha.trans hd.1
    have hRange := (broad_dyadic_parts hB j d hdB).2 hj
    refine ⟨hRange, ?_⟩
    intro v hSq hv
    change E.P (J j) v = v at hv
    have hU : X.symm v = (D.boundary j t).symm v := by
      simpa only [hv] using (hBoundary.1 j v).2
    have hV : X'.symm v = (F.boundary j t).symm v := by
      simpa only [hv] using (hBoundary'.1 j v).2
    have hPrice := broad_boundary_price D F hB hε ht j (hWide (hB.le.trans hdB) hRange)
      (hRows d hd _ hQ₂) (hRows d hd _ hQ₄) (hRows d hd _ hQ₈) v hSq
    simpa only [BroadSquarePrice, hU, hV, show 8*(2*q) = 16*q by ring] using hPrice

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Dynamics.Radiation.Shares.BroadSquarePrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadInverseParts

/-! Signed comparison of the three flows forming an inverse boundary action. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false

/-- The successive square cutoffs (2q,4q,8q) give total price (13ε)
for the inverse boundary comparison. -/
theorem broad_boundary_price {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
    {C B d q ε t : ℝ} (D : Blocks c s visible first stage K near T C B)
    (F : Blocks c s visible first stage K near T' C B) (hB : 0 < B) (hε : 0 ≤ ε)
    (ht : |t| ≤ c.hbar⁻¹) (j : ℕ)
    (hJ : rareReturn_outerDyadicBoundaryWindow B j ⊆ Icc (d/4) (4*d))
    (hOne : BroadIntervalPrice c s visible first stage K near T T' C d q ε)
    (hTwo : BroadIntervalPrice c s visible first stage K near T T' C d (2*q) ε)
    (hFour : BroadIntervalPrice c s visible first stage K near T T' C d (4*q) ε)
    (v : completedHilbert.E)
    (hv : ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iic q) v = v) :
    BroadSquarePrice c (8*q) (13*ε) (D.boundary j t).symm (F.boundary j t).symm v := by
  rw [broad_boundary_inverse D j t, broad_boundary_inverse F j t]
  let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
  have hWindow := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hSlab := (rareReturn_outerDyadicSlab_laws hB).1
  have hRight := hOne (hWindow.inter (hSlab (j+1))) (inter_subset_left.trans hJ)
    (D.right j) (F.right j) ht v hv
  let w := Sq.P (Iic (2*q)) ((D.right j).flow t v)
  have hw : Sq.P (Iic (2*q)) w = w :=
    outer_projection_of_subset Sq measurableSet_Iic measurableSet_Iic Subset.rfl _
  have hLeft := hTwo (hWindow.inter (hSlab j)) (inter_subset_left.trans hJ)
    (D.left j) (F.left j) ht w hw
  let U := ((D.right j).flow t).trans ((D.left j).flow t)
  let V := ((F.right j).flow t).trans ((F.left j).flow t)
  have hDiagonal : BroadSquarePrice c (4*q) (4*ε) U V v := by
    simpa only [show 2*(2*q) = 4*q by ring, show 3*ε+ε = 4*ε by ring] using
      hRight.trans hε hε hLeft
  let z := Sq.P (Iic (4*q)) (U v)
  have hz : Sq.P (Iic (4*q)) z = z :=
    outer_projection_of_subset Sq measurableSet_Iic measurableSet_Iic Subset.rfl _
  have hNeg : |-t| ≤ c.hbar⁻¹ := by simpa only [abs_neg] using ht
  have hFull := hFour hWindow hJ (D.full j) (F.full j) hNeg z hz
  simpa only [show 2*(4*q) = 8*q by ring, show 3*(4*ε)+ε = 13*ε by ring] using
    hDiagonal.trans (mul_nonneg (by norm_num) hε) hε hFull

end QG.Scalar.Dynamics.Radiation

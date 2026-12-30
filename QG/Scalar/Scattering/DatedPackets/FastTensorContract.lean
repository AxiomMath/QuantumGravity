import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical

/-! The tensor incident contraction on the physical splitting plane. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields

open private tensorSplitMomenta tensorSplitSigns signedMomentumJet tensorSplitJet
  tensorSplitNormalization tensorSplitRadialFactor from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private screenedVertex screenedVertex_expand from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation

/-- Pairing the screened tensor row with a fibre gives the normalized signed
jet and its shear bracket on the two screened daughters and the incident fibre. -/
theorem fastTensor_contract (c : Constants) (z : Space3 × Space3) (a b : Component) (w : Fibre) :
    let k := tensorSplitMomenta z
    let K := momentumRadius k
    let J := fun j => normalizedLeg K (k j) (![screenCoordinate a z.1, screenCoordinate b z.2, w] j)
    (∑ ij : Axis × Axis, rareReturn_tensorTensorScreened c ij.1 ij.2 a b z * w (tt ij.1 ij.2)) =
      (tensorSplitNormalization c * tensorSplitRadialFactor z : ℝ) *
        (tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
          (rareSplitGap z / K : ℝ) * tensorSplitJet J) := by
  intro k K J
  change _ = screenedVertex c z a b w
  rw [Fintype.sum_prod_type]
  -- The expansion uses the tensor coordinates in all three slots, including at zero momentum.
  exact (screenedVertex_expand c z a b w).symm

/-- On the Wick plane the same pairing has the energy-unit multiplier `ħ`. -/
theorem fastTensor_physical_contract (c : Constants) (z : Space3 × Space3)
    (u v s t : Axis) (w : Fibre) :
    let k := tensorSplitMomenta z
    let K := momentumRadius k
    let J := fun j => normalizedLeg K (k j)
      (![screenCoordinate (tt u v) z.1, screenCoordinate (tt s t) z.2, w] j)
    (∑ ij : Axis × Axis, relativeEntry_wickShell_physicalVertex c (tt u v) (tt s t) (tt ij.1 ij.2)
        (wickVertexPlane z) * w (tt ij.1 ij.2)) =
      (c.hbar : ℂ) * ((tensorSplitNormalization c * tensorSplitRadialFactor z : ℝ) *
        (tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
          (rareSplitGap z / K : ℝ) * tensorSplitJet J)) := by
  intro k K J
  simp only [relativeEntry_wickShell_physicalTensor_plane, mul_assoc, ← Finset.mul_sum]
  rw [fastTensor_contract]

end QG.Scalar.Scattering

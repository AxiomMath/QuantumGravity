import QG.Scalar.Fields.Returns.Gap.RareReturnShearPairWindows
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearPrices

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private mixedShearPrice vertexShearPrice from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearPrices
open private tensorScalarVertexConstant from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock

/-- The actual canonical two-particle shear column carries the combined
shifted energy price on the original laboratory carrier. -/
theorem rareReturn_shearPair_paidColumn (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ Cdown Cmix Cten : ℝ, 0 ≤ Cdown ∧ 0 ≤ Cmix ∧ 0 ≤ Cten ∧
      ∀ {H : Hilbert} (S : Sectors H) (A : Fin 2 → Finset ℕ) (i : Fin 2) (G : Spectrum H) {L r M W : ℝ},
        0 < L → 0 < r → 0 ≤ M → 0 ≤ W →
        (∀ n ∈ A i, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Amp), (∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) →
        ∀ {b : H.E},
        (S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f) →
        (∀ m, m ≠ 2 → S.wave m b =ᵐ[volume] 0) →
        let R := 2*(1+M)*rareReturn_annularLog r L
        let w n := gapStageWidth D (cutDyad D.first n)
        let Q n := ‖(2 * Real.sqrt 3 : ℂ)‖ *
          (mixedShearPrice Cmix (w n) R ‖b‖ +
            9*vertexShearPrice (tensorScalarVertexConstant c) (w n) R ‖b‖ +
            9*vertexShearPrice Cten (w n) R ‖b‖)
        let Kreturn q := (1+c.hbar*(4*W*R))^q * (((A i).card : ℝ)*9) *
          Real.sqrt (Cdown*W^5) * (4*W*R) * (Real.sqrt 2 * ‖b‖)
        let Krise q := (1+c.hbar*(8*W*R+R))^q *
          (Real.sqrt (Fintype.card (Spins 3)) * ∑ n ∈ A i, Q n)
        let O := rareReturn_ordered_physicalOpening S c cut D (A i)
        let T := rareReturn_ordered_physicalTwoThree S c cut D (A i)
        Graph G.operator b (rareReturn_ordered_physicalSignedLow S
          ((-Complex.I) • O) ((-Complex.I) • T) b) →
        let y := Complex.I • ((rareReturn_orderedRaise S 1 O).adjoint b -
          rareReturn_orderedRaise S 2 T b)
        ∀ q ≥ 0, Graph G.operator b y ∧
          (S.fock (L*c.hbar)).energy.graphBound q y ((Kreturn q+Krise q)/L) := by
  obtain ⟨Cd,Cm,Ct,hCd,hCm,hCt,hRows⟩ := rareReturn_ordered_physicalShearRows c cut D
  refine ⟨Cd,Cm,Ct,hCd,hCm,hCt,?_⟩
  intro H S A i G L r M W hL hr hM hW hwidth f hf b hb hb₀ R w Q Kreturn Krise O T hGraph y q hq
  have hOcc := (rareReturn_shearPair_occupation_sign S c cut f hb hb₀).1
  have hp := hRows S A i hL hr hM hW hwidth f hf hOcc hb
  rw [rareReturn_ordered_physicalSignedLow_eq] at hGraph
  exact rareReturn_ordered_installed_shearColumn S O T hOcc hGraph
    (hp.scalarReturn q hq) (hp.threeParticle q hq)

end QG.Scalar.Fields

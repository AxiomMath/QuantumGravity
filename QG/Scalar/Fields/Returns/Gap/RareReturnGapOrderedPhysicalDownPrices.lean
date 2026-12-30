import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalReturn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalGenerator
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShear

/-! Graph prices for the exact downward columns on the original carrier. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

/-- The actual signed double-shell scalar contraction has the same
two inverse powers of the laboratory scale as the ordered scalar wave. -/
theorem rareReturn_ordered_physicalSignedReturn_price (c : Constants) (cut : ShearCut)
    (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Hilbert} (S : Sectors H) (A B : Finset ℕ) {L R W p : ℝ},
      0 < L → 0 ≤ R → 0 ≤ W → 0 ≤ p →
      (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
      ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
      (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
      ∀ {u : H.E}, rareReturn_orderedOccupation S 1 u = u →
      (S.wave 1 u =ᵐ[volume] fun k s => if s = (fun _ => sc) then f (k 0) else 0) →
      let U := (-Complex.I) • rareReturn_ordered_physicalOpening S c cut D A
      let V := (-Complex.I) • rareReturn_ordered_physicalOpening S c cut D B
      (S.fock (L*c.hbar)).energy.graphBound p
        ((rareReturn_orderedRaise S 1 V).adjoint (rareReturn_orderedRaise S 1 U u))
        (((1+c.hbar*R)^p * ((A.card : ℝ)*(B.card : ℝ)*C*W^8*R^2) * ‖f‖)/L^2) := by
  obtain ⟨C,hC,hprice⟩ := rareReturn_ordered_scalarReturn_price c cut D
  refine ⟨C,hC,?_⟩
  intro H S A B L R W p hL hR hW hp hwidth f hf u hu huWave U V
  dsimp only [U, V]
  rw [rareReturn_ordered_physicalSignedReturn_eq]
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalReturn_wave S c cut D A B hu f
    (rareReturn_ordered_physicalSingleCoord_of_wave S u f huWave)
  exact hprice S A B hL hR hW hp hwidth f hf hw h₀

/-- The scalar part of the first shear-pair column is controlled directly
on the physical shear wave, at each nonnegative laboratory graph power. -/
theorem rareReturn_ordered_physicalShearDown_price (c : Constants) (cut : ShearCut)
    (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Hilbert} (S : Sectors H) (A : Finset ℕ) {L r M W p : ℝ},
      0 < L → 0 < r → 0 ≤ M → 0 ≤ W → 0 ≤ p →
      (∀ n ∈ A, gapStageWidth D (cutDyad D.first n) ≤ W) →
      ∀ (f : Amp), (∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) →
      ∀ {b : H.E}, rareReturn_orderedOccupation S 2 b = b →
      (S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f) →
      let R := 2*(1+M)*rareReturn_annularLog r L
      (S.fock (L*c.hbar)).energy.graphBound p
        ((rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A)).adjoint b)
        (((1+c.hbar*(4*W*R))^p * ((A.card : ℝ)*9) *
          Real.sqrt (C*W^5) * (4*W*R) * (Real.sqrt 2 * ‖b‖))/L) := by
  obtain ⟨C,hC,hprice⟩ := rareReturn_ordered_shearDown_prefix c cut D
  refine ⟨C,hC,?_⟩
  intro H S A L r M W p hL hr hM hW hp hwidth f hf b hb hbWave R
  have hlog : 0 ≤ rareReturn_annularLog r L := zero_le_one.trans (le_max_left _ _)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hsupp (i j : Axis) :=
    (rareReturn_ordered_physicalShear_support S c cut hL hr hM hf hbWave i j).mono
      fun _ hx hn => (hx hn).1
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalMerge_wave S c cut D A hb
  exact hprice S A hL hR hW hp hwidth (rareReturn_ordered_physicalShearCoord S b)
    (rareReturn_ordered_physicalShearCoord_norm S b) hsupp hw h₀

end QG.Scalar.Fields

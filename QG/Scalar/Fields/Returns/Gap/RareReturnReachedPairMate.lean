import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Boson.TensorTests
open private conjugateMatrix jetMate from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate
open private tensorSplitMomenta tensorSplitLeg tensorSplitSigns tensorSplitJet tensorSplitJetValue
  tensorSplitRadialFactor signedMomentumJet from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet
open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks
open private openingKernel_mate gapShell_rotate from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private splittingSum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private reachedPairOrderedRow physicalTensorScalarOrderedRow from
  QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private physicalMixedDaughterRow physicalMixedReplacedPair_qmp from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private physicalTensorTensorRow physicalTensorTensorTerm from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private physicalTensorPair_qmp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private ae_symmetrize_congr scalarTripleSpin from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

private theorem symbolUnit_conj (a b : Component) : conj (symbolUnit a b) = symbolUnit a b := by
  by_cases h : b = a <;> simp [symbolUnit, h]

private theorem normalizedLeg_mate (r : ℝ) (k : Space3) (a : Component) :
    normalizedLeg r (-k) (symbolUnit a) = jetMate (normalizedLeg r k (symbolUnit a)) := by
  ext <;> simp [normalizedLeg_apply, legJet, jetMate, conjugateMatrix,
    tensorEntries, phaseDirection, PiLp.neg_apply, symbolUnit_conj]

private theorem signedMomentumJet_mate (j : Fin 3) (z : CubicJet) :
    signedMomentumJet (tensorSplitSigns j) (jetMate z) =
      jetMate (signedMomentumJet (tensorSplitSigns j) z) := by
  have h : conj (tensorSplitSigns j) = tensorSplitSigns j := by
    fin_cases j <;> simp [tensorSplitSigns]
  ext <;> simp [signedMomentumJet, jetMate, conjugateMatrix, h]

private theorem splitMomenta_neg (z : Space3 × Space3) :
    tensorSplitMomenta (-z.1,-z.2) = -tensorSplitMomenta z := by
  funext j
  fin_cases j <;> simp [tensorSplitMomenta, add_comm]

private theorem momentumRadius_neg (k : Shell 3) : momentumRadius (-k) = momentumRadius k := by
  simp [momentumRadius]

private theorem splitGap_neg (z : Space3 × Space3) :
    rareSplitGap (-z.1,-z.2) = rareSplitGap z := by
  simp only [rareSplitGap, ← neg_add, norm_neg]

private theorem tensorSplitLeg_mate (z : Space3 × Space3) (a : Spins 3) (j : Fin 3) :
    tensorSplitLeg (tensorSplitMomenta (-z.1,-z.2)) a j =
      jetMate (tensorSplitLeg (tensorSplitMomenta z) a j) := by
  rw [splitMomenta_neg]
  unfold tensorSplitLeg
  rw [momentumRadius_neg]
  exact normalizedLeg_mate _ _ _

private theorem tensorSplitJetValue_mate (z : Space3 × Space3) (a : Spins 3) :
    tensorSplitJetValue (-z.1,-z.2) a = conj (tensorSplitJetValue z a) := by
  have h (j : Fin 3) := tensorSplitLeg_mate z a j
  have hs (j : Fin 3) := signedMomentumJet_mate j (tensorSplitLeg (tensorSplitMomenta z) a j)
  dsimp only [tensorSplitJetValue]
  rw [show
      (fun j => signedMomentumJet (tensorSplitSigns j)
        (tensorSplitLeg (tensorSplitMomenta (-z.1,-z.2)) a j)) =
      (fun j => jetMate (signedMomentumJet (tensorSplitSigns j)
        (tensorSplitLeg (tensorSplitMomenta z) a j))) from funext (fun j => by rw [h j, hs j]),
    funext h]
  rw [splitGap_neg, splitMomenta_neg, momentumRadius_neg]
  simp only [tensorSplitJet, rareReturn_reachedPair_tensorSplitJet_mate, map_add, map_mul,
    Complex.conj_ofReal]

private theorem tensorTensorVertex_mate (c : Constants) (a : Spins 3) (z : Space3 × Space3) :
    rareReturn_tensorTensorVertex c a (-z.1,-z.2) = conj (rareReturn_tensorTensorVertex c a z) := by
  have h : tensorSplitRadialFactor (-z.1,-z.2) = tensorSplitRadialFactor z := by
    simp only [tensorSplitRadialFactor, splitMomenta_neg, momentumRadius_neg, ← neg_add, norm_neg]
  simp only [rareReturn_tensorTensorVertex, h, tensorSplitJetValue_mate, map_mul, Complex.conj_ofReal]

private theorem tensorTensorScreened_mate (c : Constants) (i j : Axis) (a b : Component)
    (z : Space3 × Space3) :
    rareReturn_tensorTensorScreened c i j a b (-z.1,-z.2) =
      conj (rareReturn_tensorTensorScreened c i j a b z) := by
  have h (x y : Component) (k : Space3) :
      screenCoordinate x (-k) y = conj (screenCoordinate x k y) := by
    rw [← screenCoordinate_conj_neg x y k, starRingEnd_self_apply]
  simp only [rareReturn_tensorTensorScreened, tensorTensorVertex_mate, h, map_sum, map_mul]

private theorem pairPrefactor_mate (c : Constants) (i j : Axis) (z : Space3 × Space3) :
    rarePairPrefactor c (-z.1,-z.2) i j = conj (rarePairPrefactor c z i j) := by
  have hP : Project (-z.1) = Project z.1 := by
    ext a b
    simp [Project, PiLp.neg_apply]
  have he : (Matrix.of fun a b => (-z.1 + -z.2) a * (-z.1 + -z.2) b) =
      (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) := by
    ext a b
    rw [← neg_add]
    simp [PiLp.neg_apply]
    ring
  unfold rarePairPrefactor
  dsimp only
  rw [Complex.conj_ofReal, he, TTproject, hP, TTproject, ← neg_add]
  simp only [norm_neg]

private theorem tensorScalarVertex_mate (c : Constants) (i j : Axis) (z : Space3 × Space3) :
    rareReturn_tensorScalarVertex c i j (-z.1,-z.2) = conj (rareReturn_tensorScalarVertex c i j z) := by
  have h : rarePairPrefactor c (-z.1 + -z.2, -(-z.2)) i j =
      conj (rarePairPrefactor c (z.1 + z.2, -z.2) i j) := by
    rw [← neg_add]
    exact pairPrefactor_mate c i j (z.1 + z.2, -z.2)
  unfold rareReturn_tensorScalarVertex
  dsimp only
  rw [h, splitGap_neg, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
  simp only [splittingSum, ← neg_add, norm_neg]

private theorem mixedCoefficient_mate (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (z : Space3 × Space3) :
    rareReturn_gapMixedCoefficient c cut D n i j (-z.1,-z.2) =
      conj (rareReturn_gapMixedCoefficient c cut D n i j z) := by
  simpa only [rareReturn_gapMixedCoefficient, map_one, neg_neg] using
    openingKernel_mate c cut D n (fun _ _ => 1) (-z.1) (-z.2) i j

private theorem gapVertexCoefficient_mate (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (V : Space3 × Space3 → ℂ)
    (h : ∀ z, V (-z.1,-z.2) = conj (V z)) (z : Space3 × Space3) :
    rareReturn_gapVertexCoefficient cut D n V (-z.1,-z.2) =
      conj (rareReturn_gapVertexCoefficient cut D n V z) := by
  have hgap := gapShell_rotate cut D n (LinearIsometryEquiv.neg ℝ) z
  change rareReturn_gapShell cut D n (-z.1,-z.2) = rareReturn_gapShell cut D n z at hgap
  simp only [rareReturn_gapVertexCoefficient, hgap, splitGap_neg, h, map_mul, Complex.conj_ofReal]

variable {H : Hilbert}

private theorem reachedPairOrderedRow_mate (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    reachedPairOrderedRow S c cut D n (S.mate v) =ᵐ[volume]
      mateSector (reachedPairOrderedRow S c cut D n v) := by
  filter_upwards [physicalTensorPair_qmp.ae (S.wave_mate v 2),
    physicalMixedReplacedPair_qmp.ae (S.wave_mate v 2)] with k hT hM
  have hPair : -(![k 0 + k 1,k 2] : Shell 2) = ![(-k) 0 + (-k) 1,(-k) 2] := by
    funext i
    fin_cases i <;> simp [add_comm]
  have hReplaced : -(![k 2,k 0 + k 1] : Shell 2) = ![(-k) 2,(-k) 0 + (-k) 1] := by
    funext i
    fin_cases i <;> simp [add_comm]
  have hwT (b : Spins 2) : S.wave 2 (S.mate v) ![k 0+k 1,k 2] b =
      conj (S.wave 2 v ![(-k) 0+(-k) 1,(-k) 2] b) := by
    have h := congrFun hT b
    simpa only [mateSector, hPair] using h
  have hwM (b : Spins 2) : S.wave 2 (S.mate v) ![k 2,k 0+k 1] b =
      conj (S.wave 2 v ![(-k) 2,(-k) 0+(-k) 1] b) := by
    have h := congrFun hM b
    simpa only [mateSector, hReplaced] using h
  funext s
  have hMixed : physicalMixedDaughterRow S c cut D n (S.mate v) k s =
      conj (physicalMixedDaughterRow S c cut D n v (-k) s) := by
    rcases h₀ : s 0 with ⟨a,b⟩ | ⟨⟩ <;> rcases h₁ : s 1 with ⟨i,j⟩ | ⟨⟩ <;>
      rcases h₂ : s 2 with ⟨u,w⟩ | ⟨⟩ <;>
      simp [physicalMixedDaughterRow, h₀, h₁, h₂, hwM, ← mixedCoefficient_mate, map_ofNat]
  have hScalar : physicalTensorScalarOrderedRow S c cut D n (S.mate v) k s =
      conj (physicalTensorScalarOrderedRow S c cut D n v (-k) s) := by
    by_cases hs : s = scalarTripleSpin
    · simp only [physicalTensorScalarOrderedRow, ite_eq_left hs, hwT, map_mul, map_ofNat,
        Complex.conj_ofReal, map_sum, ← gapVertexCoefficient_mate cut D n _
          (tensorScalarVertex_mate c _ _), Pi.neg_apply, neg_neg]
    · simp [physicalTensorScalarOrderedRow, hs]
  have hTensor : physicalTensorTensorRow S c cut D n (S.mate v) k s =
      conj (physicalTensorTensorRow S c cut D n v (-k) s) := by
    by_cases hs : s 2 = sc
    · simp only [physicalTensorTensorRow, physicalTensorTensorTerm, ite_eq_left hs, hwT, map_mul,
        map_ofNat, Complex.conj_ofReal, map_sum, ← gapVertexCoefficient_mate cut D n _
          (tensorTensorScreened_mate c _ _ _ _), Pi.neg_apply, neg_neg]
    · simp [physicalTensorTensorRow, hs]
  simp only [mateSector, reachedPairOrderedRow, map_add, hMixed, hScalar, hTensor]

private theorem symmetrize_mateSector (f : Sector 3) :
    symmetrize (mateSector f) = mateSector (symmetrize f) := by
  funext k s
  simp only [symmetrize, mateSector, map_div₀, map_sum, map_natCast]
  rfl

/-- The full unsigned daughter operator commutes with the momentum-reversing
mate on the original Fock carrier, including on the reached pair. -/
theorem rareReturn_reachedPair_canonicalUp_mate (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    T (S.mate v) = S.mate (T v) := by
  intro T
  obtain ⟨hL, hLzero⟩ := rareReturn_reachedPair_canonicalUp_wave S c cut D n (S.mate v)
  obtain ⟨hR, hRzero⟩ := rareReturn_reachedPair_canonicalUp_wave S c cut D n v
  apply S.ext
  intro m
  by_cases hm : m = 3
  · subst m
    refine hL.trans ((ae_symmetrize_congr (reachedPairOrderedRow_mate S c cut D n v)).trans ?_)
    rw [symmetrize_mateSector]
    exact ((S.wave_mate (T v) 3).trans (mateSector_congr hR)).symm
  · refine (hLzero m hm).trans ((S.wave_mate (T v) m).trans ?_).symm
    exact (mateSector_congr (hRzero m hm)).trans
      (ae_of_all _ fun _ => funext fun _ => by simp [mateSector])

end QG.Scalar.Fields

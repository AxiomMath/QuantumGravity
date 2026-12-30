import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticHermiteMatch
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Derivatives of the literal dilation and shears in the terminal Fock lift. -/

noncomputable section

set_option autoImplicit false

open scoped Classical Matrix.Norms.L2Operator NNReal
namespace QG.Scalar.Evaporation.TerminalQuadraticBlockDerivatives

open ScalarModel Oscillator Recognition Approximation Witness

open QG.Canonical.CompactModes
open TerminalQuadraticDilation TerminalQuadraticFockTransfer TerminalQuadraticGraph
open TerminalQuadraticHermiteMatch TerminalQuadraticProduct TerminalSymplecticPath

open private pathTime from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
open private matrixMap matrixChange_clm matrixChange_symm
  from QG.Scalar.Geometry.Normalization.PriorGaussianSqueeze
open private changePath lowerPath upperPath from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFockTransfer

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {J : (TerminalQuadraticGraph.Phase n →L[ℝ] TerminalQuadraticGraph.Phase n)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
  {L V : ℝ → E →L[ℝ] TerminalQuadraticGraph.Phase n} {b : ℝ≥0}

private abbrev PositionMap (n : ℕ) := Coord n →L[ℝ] Coord n

private abbrev positionMap (n : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)

private theorem matrixMap_eq (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixMap M = positionMap n M := rfl

private def submatrixLinear (row col : Fin n → Fin n ⊕ Fin n) :
    PhaseMatrix n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun M := M.submatrix row col
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extract a block of an endomorphism in the position-momentum coordinates. -/
def readBlock (row col : Fin n → Fin n ⊕ Fin n) :
    (TerminalQuadraticGraph.Phase n →L[ℝ] TerminalQuadraticGraph.Phase n) →L[ℝ] PositionMap n :=
  ((positionMap n).toAlgEquiv.toLinearMap.comp
    ((submatrixLinear row col).comp (phaseMap n).symm.toAlgEquiv.toLinearMap)).toContinuousLinearMap

private theorem readBlock_phaseMap (row col : Fin n → Fin n ⊕ Fin n) (M : PhaseMatrix n) :
    readBlock row col (phaseMap n M) = matrixMap (M.submatrix row col) := by
  change positionMap n (((phaseMap n).symm (phaseMap n M)).submatrix row col) = _
  rw [(phaseMap n).symm_apply_apply, matrixMap_eq]

variable (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)

private abbrev clampedMatrix (t : ℝ) := P.matrix (pathTime t)
private abbrev rightBlock (t : ℝ) := matrixMap (clampedMatrix P t).toBlocks₁₂
private abbrev leftBlock (t : ℝ) := matrixMap (clampedMatrix P t).toBlocks₂₁
private abbrev inverseDilation (t : ℝ) := (changePath P hNear t).symm.toContinuousLinearMap

/-- The actual right hand side of the classical matrix equation. -/
def phaseVelocity (t : ℝ) : TerminalQuadraticGraph.Phase n →L[ℝ] TerminalQuadraticGraph.Phase n :=
  transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t)) * phaseMap n (P.matrix t)

/-- The derivative of the position-position dilation block. -/
def dilationVelocity (t : ℝ) : PositionMap n := readBlock Sum.inl Sum.inl (phaseVelocity P t)

private def rightVelocity (t : ℝ) : PositionMap n := readBlock Sum.inl Sum.inr (phaseVelocity P t)
private def leftVelocity (t : ℝ) : PositionMap n := readBlock Sum.inr Sum.inl (phaseVelocity P t)

private def inverseVelocity (t : ℝ) : PositionMap n :=
  -(inverseDilation P hNear t * dilationVelocity P t * inverseDilation P hNear t)

/-- The derivative of the lower shear, obtained from (C A^{-1}). -/
def lowerVelocity (t : ℝ) : PositionMap n :=
  leftVelocity P t * inverseDilation P hNear t + leftBlock P t * inverseVelocity P hNear t

/-- The derivative of the upper shear, obtained from (A^{-1} B). -/
def upperVelocity (t : ℝ) : PositionMap n :=
  inverseVelocity P hNear t * rightBlock P t + inverseDilation P hNear t * rightVelocity P t

/-- Clamping preserves the matrix equation as a derivative within the closed interval. -/
theorem phase_hasDerivWithinAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => phaseMap n (clampedMatrix P u)) (phaseVelocity P t)
      (Set.Icc 0 1) t :=
  (P.tangent t ht).hasDerivWithinAt.congr_of_mem (fun u hu => by
    change phaseMap n (P.matrix (Set.projIcc 0 1 zero_le_one u)) = phaseMap n (P.matrix u)
    rw [Set.projIcc_of_mem _ hu]) ht

private theorem block_hasDerivWithinAt (row col : Fin n → Fin n ⊕ Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => matrixMap ((clampedMatrix P u).submatrix row col))
      (readBlock row col (phaseVelocity P t)) (Set.Icc 0 1) t := by
  have h := (readBlock row col).hasFDerivAt.comp_hasDerivWithinAt t (phase_hasDerivWithinAt P ht)
  exact h.congr_of_mem (fun u _ => (readBlock_phaseMap row col (clampedMatrix P u)).symm) ht

/-- The literal coordinate dilation, including the within-interval derivatives at both ends. -/
theorem dilation_hasDerivWithinAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => (changePath P hNear u).toContinuousLinearMap)
      (dilationVelocity P t) (Set.Icc 0 1) t := by
  refine (block_hasDerivWithinAt P Sum.inl Sum.inl ht).congr_of_mem (fun u _ => ?_) ht
  rw [changePath, matrixChange_clm]
  rfl

private abbrev dilationUnit (t : ℝ) : (PositionMap n)ˣ :=
  (changePath P hNear t).toUnit

set_option synthInstance.maxHeartbeats 200000 in
private theorem inverseDilation_hasDerivWithinAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (inverseDilation P hNear) (inverseVelocity P hNear t) (Set.Icc 0 1) t := by
  let _ : CompleteSpace (PositionMap n) := ContinuousLinearMap.instCompleteSpace
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (dilationUnit P hNear t)).comp_hasDerivWithinAt t
    (dilation_hasDerivWithinAt P hNear ht)
  change HasDerivWithinAt (fun u => Ring.inverse (↑(dilationUnit P hNear u) : PositionMap n))
    (inverseVelocity P hNear t) (Set.Icc 0 1) t at h
  exact h.congr_of_mem (fun u _ => (Ring.inverse_unit (dilationUnit P hNear u)).symm) ht

private theorem inverseDilation_eq (t : ℝ) :
    inverseDilation P hNear t = matrixMap (clampedMatrix P t).toBlocks₁₁⁻¹ := by
  apply ContinuousLinearMap.ext
  exact matrixChange_symm _ _

private theorem lowerPath_eq (t : ℝ) :
    lowerPath P t = leftBlock P t * inverseDilation P hNear t := by
  rw [inverseDilation_eq]
  simp only [lowerPath, leftBlock, clampedMatrix, matrixMap_eq, map_mul]

private theorem upperPath_eq (t : ℝ) :
    upperPath P t = inverseDilation P hNear t * rightBlock P t := by
  rw [inverseDilation_eq]
  simp only [upperPath, rightBlock, clampedMatrix, matrixMap_eq, map_mul]

/-- The derivative of the literal lower shear on the entire closed interval. -/
theorem lower_hasDerivWithinAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (lowerPath P) (lowerVelocity P hNear t) (Set.Icc 0 1) t := by
  have hc : HasDerivWithinAt (leftBlock P) (leftVelocity P t) (Set.Icc 0 1) t :=
    block_hasDerivWithinAt P Sum.inr Sum.inl ht
  have h := hc.mul (inverseDilation_hasDerivWithinAt P hNear ht)
  exact h.congr_of_mem (fun u _ => lowerPath_eq P hNear u) ht

/-- The derivative of the literal upper shear on the entire closed interval. -/
theorem upper_hasDerivWithinAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (upperPath P) (upperVelocity P hNear t) (Set.Icc 0 1) t := by
  have hb : HasDerivWithinAt (rightBlock P) (rightVelocity P t) (Set.Icc 0 1) t :=
    block_hasDerivWithinAt P Sum.inl Sum.inr ht
  have h := (inverseDilation_hasDerivWithinAt P hNear ht).mul hb
  exact h.congr_of_mem (fun u _ => upperPath_eq P hNear u) ht

private theorem phase_norm_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖phaseMap n (P.matrix t)‖ ≤ 1 + gronwallBound 0 b b 1 := by
  have h : ‖phaseMap n (P.matrix t) - 1‖ ≤ gronwallBound 0 b b 1 := by
    rw [← map_one (phaseMap n), ← map_sub, ← Matrix.cstar_norm_def]
    exact (P.near t ht).trans
      (gronwallBound_mono (le_refl 0) (NNReal.coe_nonneg b) (NNReal.coe_nonneg b) ht.2)
  calc
    ‖phaseMap n (P.matrix t)‖ = ‖1 + (phaseMap n (P.matrix t) - 1)‖ := by rw [add_comm 1, sub_add_cancel]
    _ ≤ 1 + gronwallBound 0 b b 1 := by
      apply (norm_add_le _ _).trans
      exact add_le_add ContinuousLinearMap.norm_id_le h

private theorem dilationVelocity_norm_le
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖dilationVelocity P t‖ ≤ ‖readBlock (n := n) Sum.inl Sum.inl‖ *
      ((b : ℝ) * (1 + gronwallBound 0 b b 1)) := by
  apply ((readBlock Sum.inl Sum.inl).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul (hB t ht) (phase_norm_le P ht)
    (norm_nonneg _) (NNReal.coe_nonneg b))

private theorem uniform_matrix_bound
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖inverseDilation P hNear t‖ ≤ R ∧ |density (changePath P hNear t)| ≤ R ∧
      ‖dilationVelocity P t‖ ≤ R := by
  have hi : ContinuousOn (inverseDilation P hNear) (Set.Icc 0 1) :=
    fun _ ht => (inverseDilation_hasDerivWithinAt P hNear ht).continuousWithinAt
  have hd : ContinuousOn (fun t => density (changePath P hNear t)) (Set.Icc 0 1) :=
    fun _ ht => (density_hasDerivWithinAt (dilation_hasDerivWithinAt P hNear ht)).continuousWithinAt
  obtain ⟨Ri, hRi⟩ := isCompact_Icc.bddAbove_image hi.norm
  obtain ⟨Rd, hRd⟩ := isCompact_Icc.bddAbove_image hd.abs
  let Ra := ‖readBlock (n := n) Sum.inl Sum.inl‖ * ((b : ℝ) * (1 + gronwallBound 0 b b 1))
  refine ⟨max (max 1 Ra) (max Ri Rd), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro t ht
  exact ⟨(hRi ⟨t, ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hRd ⟨t, ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (dilationVelocity_norm_le P hB ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-- The actual coefficient of the oscillator estimate along the classical transport. -/
def pathGeneratorBudget (t : ℝ) : ℝ :=
  generatorBudget (changePath P hNear t) (lowerPath P t)
    (lowerVelocity P hNear t) (dilationVelocity P t) (upperVelocity P hNear t)

/-- The literal block derivatives supply the oscillator estimate with a uniform matrix bound.
The prescribed physical rate must bound the actual coefficient on the half-open interval. -/
def blockDerivativeData {δ : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b)
    (hRate : ∀ t ∈ Set.Ico (0 : ℝ) 1, pathGeneratorBudget P hNear t ≤ δ) :
    BlockDerivativeData P hNear δ where
  DA := dilationVelocity P
  DK := lowerVelocity P hNear
  DM := upperVelocity P hNear
  differentiateA := fun _ ht => dilation_hasDerivWithinAt P hNear ht
  differentiateK := fun _ ht => lower_hasDerivWithinAt P hNear ht
  differentiateM := fun _ ht => upper_hasDerivWithinAt P hNear ht
  R := (uniform_matrix_bound P hNear hB).choose
  one_le_R := (uniform_matrix_bound P hNear hB).choose_spec.1
  matrix_bound := (uniform_matrix_bound P hNear hB).choose_spec.2
  budget := hRate

/-- Both endpoint norm estimates on the original physical number graph. -/
theorem graphComparison_of_pathGeneratorBudget {c : Constants}
    (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b)
    (hRate : ∀ t ∈ Set.Ico (0 : ℝ) 1, pathGeneratorBudget P hNear t ≤ δ)
    (v : x.H.E) (G : ℝ) (hv : numberGraph x v G) :
    ‖pathLift x e he ho P hNear 1 v - v‖ ≤ δ * G ∧
      ‖(pathLift x e he ho P hNear 1).symm v - v‖ ≤ δ * G :=
  graphComparison_of_hermiteSlotMatching x e he ho P hNear hδ
    (hermiteSlotMatching x e he ho) (blockDerivativeData P hNear hB hRate) v G hv

end QG.Scalar.Evaporation.TerminalQuadraticBlockDerivatives

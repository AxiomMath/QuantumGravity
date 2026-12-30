import QG.Scalar.Laboratory.Resets.ResetCoordinateBlock

/-! Rotate four specified field axes with the four ancillary coordinates. -/

noncomputable section
open Filter
open scoped InnerProductSpace ContinuousMap ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness

variable {n : ℕ}

private def selectedResetAxes (i : Fin 4 ↪ Fin n) : Fin (4+4) ↪ Fin (n+4) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((i.sumMap (Function.Embedding.refl (Fin 4))).trans finSumFinEquiv.toEmbedding)

@[simp] private theorem selectedResetAxes_left (i : Fin 4 ↪ Fin n) (j : Fin 4) :
    selectedResetAxes i (Fin.castAdd 4 j) = Fin.castAdd 4 (i j) := by
  change finSumFinEquiv (Sum.map i (id : Fin 4 → Fin 4)
    (finSumFinEquiv.symm (Fin.castAdd 4 j))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] private theorem selectedResetAxes_right (i : Fin 4 ↪ Fin n) (j : Fin 4) :
    selectedResetAxes i (Fin.natAdd 4 j) = Fin.natAdd n j := by
  change finSumFinEquiv (Sum.map i (id : Fin 4 → Fin 4)
    (finSumFinEquiv.symm (Fin.natAdd 4 j))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

private def selectedFieldIndex (i : Fin 4 ↪ Fin n) : Fin (4+(n-4)) ≃ Fin n := by
  classical
  have hn : 4 ≤ n := by
    simpa using Fintype.card_le_of_injective i i.injective
  have hc : Fintype.card (↥((Set.range i)ᶜ)) = n-4 := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    simp only [Fintype.card_fin]
  exact finSumFinEquiv.symm.trans
    ((i.toEquivRange.sumCongr (Fintype.equivFinOfCardEq hc).symm).trans
      (Equiv.Set.sumCompl (Set.range i)))

private theorem selectedFieldIndex_apply (i : Fin 4 ↪ Fin n) (j : Fin 4) :
    selectedFieldIndex i (Fin.castAdd (n-4) j) = i j := by
  classical
  simp [selectedFieldIndex, finSumFinEquiv_symm_apply_castAdd]

private def interleaveResetIndex : Fin ((4+4)+(n-4)) ≃ Fin ((4+(n-4))+4) :=
  finSumFinEquiv.symm.trans <|
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin (n-4)))).trans
      ((Equiv.sumAssoc (Fin 4) (Fin 4) (Fin (n-4))).trans
        ((Equiv.sumCongr (Equiv.refl (Fin 4)) (Equiv.sumComm (Fin 4) (Fin (n-4)))).trans
          ((Equiv.sumAssoc (Fin 4) (Fin (n-4)) (Fin 4)).symm.trans
            ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 4))).trans finSumFinEquiv)))))

private def selectedResetIndex (i : Fin 4 ↪ Fin n) : Fin ((4+4)+(n-4)) ≃ Fin (n+4) :=
  interleaveResetIndex.trans <|
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (selectedFieldIndex i) (Equiv.refl (Fin 4))).trans
      finSumFinEquiv)

private theorem selectedResetIndex_apply (i : Fin 4 ↪ Fin n) (j : Fin (4+4)) :
    selectedResetIndex i (Fin.castAdd (n-4) j) = selectedResetAxes i j := by
  cases j using Fin.addCases with
  | left j =>
    have hi : interleaveResetIndex (n := n) (Fin.castAdd (n-4) (Fin.castAdd 4 j)) =
        Fin.castAdd 4 (Fin.castAdd (n-4) j) := by
      simp only [interleaveResetIndex, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl]
      rfl
    unfold selectedResetIndex
    rw [Equiv.trans_apply, hi]
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, selectedFieldIndex_apply, selectedResetAxes_left]
  | right j =>
    have hi : interleaveResetIndex (n := n) (Fin.castAdd (n-4) (Fin.natAdd 4 j)) =
        Fin.natAdd (4+(n-4)) j := by
      simp only [interleaveResetIndex, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_symm_apply_natAdd]
      rfl
    unfold selectedResetIndex
    rw [Equiv.trans_apply, hi]
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_right, selectedResetAxes_right]

private theorem selectedResetIndex_complement (i : Fin 4 ↪ Fin n) (j : Fin (n-4)) :
    selectedResetIndex i (Fin.natAdd (4+4) j) =
      Fin.castAdd 4 (selectedFieldIndex i (Fin.natAdd 4 j)) := by
  simp [selectedResetIndex, interleaveResetIndex, finSumFinEquiv_symm_apply_natAdd]

/-- Place a four-coordinate block on the selected field axes, with its
complement in the remaining ordinary prefix coordinates. -/
def selectFieldCoordinates (i : Fin 4 ↪ Fin n) : Coord (4+(n-4)) ≃ₗᵢ[ℝ] Coord n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (selectedFieldIndex i)

private def selectResetCoordinates (i : Fin 4 ↪ Fin n) :
    Coord ((4+4)+(n-4)) ≃ₗᵢ[ℝ] Coord (n+4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (selectedResetIndex i)

private theorem selectResetCoordinates_read (i : Fin 4 ↪ Fin n)
    (x : Coord ((4+4)+(n-4))) (j : Fin ((4+4)+(n-4))) :
    selectResetCoordinates i x (selectedResetIndex i j) = x j := by
  simp [selectResetCoordinates, LinearIsometryEquiv.piLpCongrLeft_apply]

private theorem selectFieldCoordinates_read (i : Fin 4 ↪ Fin n)
    (x : Coord (4+(n-4))) (j : Fin (4+(n-4))) :
    selectFieldCoordinates i x (selectedFieldIndex i j) = x j := by
  simp [selectFieldCoordinates, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The field complement is enumerated in the same order before and
after attaching the ancillary packet coordinates. -/
theorem selectResetCoordinates_join (i : Fin 4 ↪ Fin n)
    (q u : Coord 4) (v : Coord (n-4)) :
    selectResetCoordinates i (joinCoord (joinCoord q u) v) =
      joinCoord (selectFieldCoordinates i (joinCoord q v)) u := by
  apply PiLp.ext
  intro j
  obtain ⟨k, rfl⟩ := (selectedResetIndex i).surjective j
  rw [selectResetCoordinates_read]
  cases k using Fin.addCases with
  | left k =>
    rw [selectedResetIndex_apply, joinCoord_left]
    cases k using Fin.addCases with
    | left k =>
      rw [selectedResetAxes_left, joinCoord_left, joinCoord_left,
        ← selectedFieldIndex_apply i k, selectFieldCoordinates_read, joinCoord_left]
    | right k =>
      rw [selectedResetAxes_right, joinCoord_right, joinCoord_right]
  | right k =>
    rw [selectedResetIndex_complement, joinCoord_right, joinCoord_left, selectFieldCoordinates_read,
      joinCoord_right]

/-- The independent two-coordinate rotations on the four physical/ancillary
pairs. All coordinates in the orthogonal complement are fixed. -/
def selectedResetRotation (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ) :
    Coord (n+4) ≃ₗᵢ[ℝ] Coord (n+4) :=
  (selectResetCoordinates i).symm.trans
    ((blockCoordinate (n-4) (resetCoordinateRotation θ)).trans (selectResetCoordinates i))

open private blockLeft blockRight blockJoin from QG.Scalar.Laboratory.Resets.ResetCoordinateBlock

private theorem selectedResetRotation_read (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (x : Coord (n+4)) (j : Fin (4+4)) :
    selectedResetRotation i θ x (selectedResetAxes i j) =
      resetCoordinateRotation θ (blockLeft ((selectResetCoordinates i).symm x)) j := by
  rw [← selectedResetIndex_apply, selectedResetRotation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, selectResetCoordinates_read]
  exact joinCoord_left _ _ j

private theorem selectResetCoordinates_symm_read (i : Fin 4 ↪ Fin n)
    (x : Coord (n+4)) (j : Fin (4+4)) :
    blockLeft ((selectResetCoordinates i).symm x) j = x (selectedResetAxes i j) := by
  change (selectResetCoordinates i).symm x (Fin.castAdd (n-4) j) = _
  rw [← selectedResetIndex_apply, ← selectResetCoordinates_read,
    LinearIsometryEquiv.apply_symm_apply]

theorem selectedResetRotation_field (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (x : Coord (n+4)) (j : Fin 4) :
    selectedResetRotation i θ x (Fin.castAdd 4 (i j)) =
      Real.cos (θ j) * x (Fin.castAdd 4 (i j)) + Real.sin (θ j) * x (Fin.natAdd n j) := by
  rw [← selectedResetAxes_left i j, selectedResetRotation_read, resetCoordinateRotation_left,
    selectResetCoordinates_symm_read, selectResetCoordinates_symm_read,
    selectedResetAxes_left, selectedResetAxes_right]

theorem selectedResetRotation_packet (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (x : Coord (n+4)) (j : Fin 4) :
    selectedResetRotation i θ x (Fin.natAdd n j) =
      Real.cos (θ j) * x (Fin.natAdd n j) - Real.sin (θ j) * x (Fin.castAdd 4 (i j)) := by
  rw [← selectedResetAxes_right i j, selectedResetRotation_read, resetCoordinateRotation_right,
    selectResetCoordinates_symm_read, selectResetCoordinates_symm_read,
    selectedResetAxes_left, selectedResetAxes_right]

private theorem selectedResetRotation_read_complement (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (x : Coord (n+4)) (j : Fin (n-4)) :
    selectedResetRotation i θ x (selectedResetIndex i (Fin.natAdd (4+4) j)) =
      x (selectedResetIndex i (Fin.natAdd (4+4) j)) := by
  rw [selectedResetRotation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, selectResetCoordinates_read]
  change joinCoord _ _ (Fin.natAdd (4+4) j) = _
  rw [joinCoord_right]
  change (selectResetCoordinates i).symm x (Fin.natAdd (4+4) j) = _
  rw [← selectResetCoordinates_read, LinearIsometryEquiv.apply_symm_apply]

theorem selectedResetRotation_fixed (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (x : Coord (n+4)) (j : Fin n) (hj : j ∉ Set.range i) :
    selectedResetRotation i θ x (Fin.castAdd 4 j) = x (Fin.castAdd 4 j) := by
  obtain ⟨k, hk⟩ := (selectedResetIndex i).surjective (Fin.castAdd 4 j)
  rw [← hk]
  rcases hu : finSumFinEquiv.symm k with u | v
  · have h : k = Fin.castAdd (n-4) u := by
      rw [← finSumFinEquiv_apply_left]
      exact (finSumFinEquiv.symm_apply_eq.mp hu)
    rw [h, selectedResetIndex_apply] at hk
    cases u using Fin.addCases with
    | left u =>
      rw [selectedResetAxes_left] at hk
      exact (hj ⟨u, Fin.castAdd_injective _ _ hk⟩).elim
    | right u =>
      rw [selectedResetAxes_right] at hk
      have hval := congrArg Fin.val hk
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
  · have h : k = Fin.natAdd (4+4) v := by
      rw [← finSumFinEquiv_apply_right]
      exact (finSumFinEquiv.symm_apply_eq.mp hu)
    rw [h]
    exact selectedResetRotation_read_complement i θ x v

private theorem selectedResetRotation_joint (i : Fin 4 ↪ Fin n) :
    Continuous (fun z : (Fin 4 → ℝ) × Coord (n+4) => selectedResetRotation i z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+4) => ℝ)).comp
  apply continuous_pi
  rw [Fin.forall_fin_add]
  constructor
  · intro j
    change Continuous (fun z : (Fin 4 → ℝ) × Coord (n+4) =>
      selectedResetRotation i z.1 z.2 (Fin.castAdd 4 j))
    by_cases hj : j ∈ Set.range i
    · obtain ⟨a,rfl⟩ := hj
      simp only [selectedResetRotation_field]
      fun_prop
    · simp only [selectedResetRotation_fixed i _ _ j hj]
      exact (EuclideanSpace.proj (Fin.castAdd 4 j)).continuous.comp continuous_snd
  · intro j
    change Continuous (fun z : (Fin 4 → ℝ) × Coord (n+4) =>
      selectedResetRotation i z.1 z.2 (Fin.natAdd n j))
    simp only [selectedResetRotation_packet]
    fun_prop

/-- Joint strong continuity on the full finite oscillator for all angles. -/
theorem selectedResetUnitary_continuous (i : Fin 4 ↪ Fin n) :
    Continuous (fun z : (Fin 4 → ℝ) × Osc (n+4) => coordinateUnitary (selectedResetRotation i z.1) z.2) := by
  let R (θ : Fin 4 → ℝ) : C(Coord (n+4), Coord (n+4)) :=
    ⟨selectedResetRotation i θ, (selectedResetRotation i θ).continuous⟩
  have hR : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R (selectedResetRotation_joint i)
  exact continuous_snd.compMeasurePreservingLp (hR.comp continuous_fst)
    (fun z => (selectedResetRotation i z.1).measurePreserving) ENNReal.ofNat_ne_top

theorem selectedResetRotation_zero (i : Fin 4 ↪ Fin n) :
    selectedResetRotation i 0 = LinearIsometryEquiv.refl ℝ (Coord (n+4)) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  constructor
  · intro j
    change selectedResetRotation i 0 x (Fin.castAdd 4 j) = _
    by_cases hj : j ∈ Set.range i
    · obtain ⟨a,rfl⟩ := hj
      rw [selectedResetRotation_field]
      simp
    · exact selectedResetRotation_fixed i 0 x j hj
  · intro j
    change selectedResetRotation i 0 x (Fin.natAdd n j) = _
    rw [selectedResetRotation_packet]
    simp

/-- Exact Weyl covariance on the full finite carrier with the ordinary
midpoint phase and the original Lebesgue measure. -/
theorem selectedResetRotation_weyl (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (q p : Coord (n+4)) (v : Osc (n+4)) :
    let U := coordinateUnitary (selectedResetRotation i θ)
    U.symm (weylCoord 1 q p (U v)) =
      weylCoord 1 (selectedResetRotation i θ q) (selectedResetRotation i θ p) v :=
  coordinateUnitary_weyl (selectedResetRotation i θ) 1 q p v

end QG.Scalar.Laboratory

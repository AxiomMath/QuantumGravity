import QG.Scalar.Laboratory.Controls.LabDecoder
import QG.Scalar.BlackHoles.Records.Memory.Columns
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Normal channels for the exact ideal product tests of the original opening. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition QG.Scalar.Records

variable {H K : Hilbert}

private def isoFromKet {α : Type} [Fintype α] (v : α → H.E)
    (hv : Orthonormal ℂ v) : Iso (Register α) H :=
  let b := EuclideanSpace.basisFun α ℂ
  let f := b.toBasis.constr ℂ v
  f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    have he : f ∘ b.toBasis = v := funext (fun i => b.toBasis.constr_basis ℂ v i)
    rwa [he])

@[simp] private theorem isoFromKet_ket {α : Type} [Fintype α]
    (v : α → H.E) (hv : Orthonormal ℂ v) (i : α) :
    isoFromKet v hv (ket i) = v i :=
  (EuclideanSpace.basisFun α ℂ).toBasis.constr_basis ℂ v i

private theorem inclusion_entry (J : Iso H K) (B : Op K) (u v : H.E) :
    ⟪u, (inclusionChannel J).pull B v⟫_ℂ = ⟪J u, B (J v)⟫_ℂ := by
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero, sandwichEntry]
  rfl

private theorem stateAt_read {α : Type} [Fintype α] (i : α) (B : Op (Register α)) :
    (stateAt i).read B = ev (ket i) B :=
  pureRead (ket i) ((EuclideanSpace.basisFun α ℂ).norm_eq_one i) B

/-- The product decoder basis in the literal `basisWord` law, including
the empty and failure labels at both sites. -/
theorem labBasisWord_orthonormal (s : Program) : Orthonormal ℂ (basisWord s) := by
  apply orthonormal_iff_ite.mpr
  intro l m
  let z (a i : Lab.Letter) := decoderVector (s.basis false) a.1 i.1 *
    decoderVector (s.basis true) a.2 i.2
  have hsum (i : Lab.Letter) :
      ⟪ket i, basisWord s m⟫_ℂ = z m i := by
    simp only [basisWord, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [QG.Scalar.Records.ket_inner i i, ite_eq_left rfl, mul_one]
    · intro j _ h
      rw [QG.Scalar.Records.ket_inner i j, ite_eq_right h.symm, mul_zero]
    · simp
  calc
    _ = ∑ i, conj (z l i) * z m i := by
      change ⟪∑ i, z l i • ket i, basisWord s m⟫_ℂ = _
      simp only [sum_inner, inner_smul_left, hsum]
    _ = (∑ i, conj (decoderVector (s.basis false) l.1 i) *
            decoderVector (s.basis false) m.1 i) *
          (∑ j, conj (decoderVector (s.basis true) l.2 j) *
            decoderVector (s.basis true) m.2 j) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [z]
      rw [map_mul]
      ring
    _ = _ := by
      rw [labDecoder_orthonormal, labDecoder_orthonormal]
      by_cases h₁ : l.1 = m.1 <;> by_cases h₂ : l.2 = m.2 <;>
        simp [Prod.ext_iff, h₁, h₂]

private def basisWordIso (s : Program) : Iso (Register Lab.Letter) (Register Lab.Letter) :=
  isoFromKet (basisWord s) (labBasisWord_orthonormal s)

private theorem basisWord_squares (s : Program) (v : (Register Lab.Letter).E) :
    ∑ l, ‖⟪basisWord s l, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  let U := basisWordIso s
  have hU : Function.Surjective U := LinearMap.injective_iff_surjective.mp U.injective
  obtain ⟨u, rfl⟩ := hU v
  have he (l : Lab.Letter) : basisWord s l = U (ket l) :=
    (isoFromKet_ket _ _ _).symm
  simp only [he, U.inner_map_map, U.norm_map]
  let b := (EuclideanSpace.basisFun Lab.Letter ℂ).toHilbertBasis
  have hb := basisSquares (K := Register Lab.Letter) b u
  simpa only [b, ket, OrthonormalBasis.coe_toHilbertBasis] using
    (hasSum_fintype fun l => ‖⟪b l, u⟫_ℂ‖ ^ 2).unique hb

private def classicalColumn (s : Program) (k : Use) (l : Lab.Letter) :
    Between (Register Lab.Letter) (Register Report) :=
  outer (ket (recorded k l)) (basisWord s l)

private theorem classicalColumn_mass (s : Program) (k : Use) (v : (Register Lab.Letter).E) :
    ∑ l, ‖classicalColumn s k l v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hk (l : Lab.Letter) : ‖ket (recorded k l)‖ = 1 :=
    (EuclideanSpace.basisFun Report ℂ).norm_eq_one _
  simpa only [classicalColumn, outer, InnerProductSpace.rankOne_apply, norm_smul, hk, mul_one]
    using basisWord_squares s v

private def labClassicalWordChannel (s : Program) (k : Use) :
    Channel (Register Lab.Letter) (Register Report) :=
  columnChannel (classicalColumn s k) (classicalColumn_mass s k)

private theorem labClassicalWordChannel_pull (s : Program) (k : Use) (M : Op (Register Report)) :
    (labClassicalWordChannel s k).pull M =
      ∑ l, ev (ket (recorded k l)) M • outer (basisWord s l) (basisWord s l) := by
  apply operatorDiag
  intro v
  rw [labClassicalWordChannel, column_read]
  simp only [sum_apply, inner_sum, smul_apply, classicalColumn, outer,
    InnerProductSpace.rankOne_apply, map_smul, inner_smul_left, inner_smul_right,
    inner_conj_symm, ev]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem recorded_injective (k : Use) : Function.Injective (recorded k) := by
  intro a b h
  exact Option.some.inj (congrArg Prod.fst (Option.some.inj h))

private def coherentWordIso : Iso (Register Lab.Letter) (Register Report) :=
  isoFromKet (fun l => ket (recorded .first l))
    ((EuclideanSpace.basisFun Report ℂ).orthonormal.comp _ (recorded_injective .first))

private theorem coherentWordIso_ket (l : Lab.Letter) :
    coherentWordIso (ket l) = ket (recorded .first l) :=
  isoFromKet_ket (H := Register Report) (fun l => ket (recorded .first l)) _ l

private theorem coherentWord_pull (M : Op (Register Report)) :
    (inclusionChannel coherentWordIso).pull M =
      ∑ i, ∑ j, ⟪ket (recorded .first i), M (ket (recorded .first j))⟫_ℂ • mu i j := by
  conv_lhs => rw [expand_mu ((inclusionChannel coherentWordIso).pull M)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inclusion_entry]
  rw [coherentWordIso_ket, coherentWordIso_ket]

/-- A single normal channel for the unmodified `idealWord` map in all
program and terminal-use cases. -/
def labIdealWordChannel (s : Program) (k : Use) : Channel (Register Lab.Letter) (Register Report) :=
  if ¬s.writer ∧ k ≠ .entry then prepare (Register Lab.Letter) (stateAt (some (none, none)))
  else if s.coherent ∨ k = .entry then inclusionChannel coherentWordIso
  else labClassicalWordChannel s k

theorem labIdealWordChannel_pull (s : Program) (k : Use) (M : Op (Register Report)) :
    (labIdealWordChannel s k).pull M = idealWord s k M := by
  unfold labIdealWordChannel idealWord
  split_ifs
  · change (stateAt (some (none, none))).read M • (1 : Op (Register Lab.Letter)) = _
    rw [stateAt_read]
  · exact coherentWord_pull M
  · exact labClassicalWordChannel_pull s k M

private def labIdealBlankReport (s : Program) (k : Use) : State (Register Report) :=
  (channelState (labIdealWordChannel s k) (stateAt (0, 0))).choose

private theorem labIdealBlankReport_read (s : Program) (k : Use) (M : Op (Register Report)) :
    (labIdealBlankReport s k).read M = ev (ket (0, 0)) (idealWord s k M) := by
  rw [labIdealBlankReport, ← (channelState (labIdealWordChannel s k) (stateAt (0, 0))).choose_spec M,
    stateAt_read, labIdealWordChannel_pull]

/-- The ideal reported output uses the word channel when accepted and
reached, and otherwise uses its exact report for the empty input. -/
def labIdealReportChannel (s : Program) (k : Use) : Channel (Register Lab.Letter) (Register Report) :=
  if s.accept ∧ reached s then labIdealWordChannel s k
  else prepare (Register Lab.Letter) (labIdealBlankReport s k)

theorem labIdealReportChannel_pull (s : Program) (k : Use) (M : Op (Register Report)) :
    (labIdealReportChannel s k).pull M = ideal s k M := by
  unfold labIdealReportChannel ideal
  split_ifs
  · exact labIdealWordChannel_pull s k M
  · change (labIdealBlankReport s k).read M • (1 : Op (Register Lab.Letter)) = _
    rw [labIdealBlankReport_read]

private def someFlagIso : Iso (Register Lab.Letter) (Register Flag) :=
  isoFromKet (fun l => ket (some l))
    ((EuclideanSpace.basisFun Flag ℂ).orthonormal.comp _ (Option.some_injective Lab.Letter))

private theorem someFlagIso_ket (l : Lab.Letter) :
    someFlagIso (ket l) = ket (some l) :=
  isoFromKet_ket (H := Register Flag) (fun l => ket (some l)) _ l

private theorem someFlag_pull (A : Op (Register Flag)) :
    (inclusionChannel someFlagIso).pull A =
      ∑ i, ∑ j, ⟪ket (some i), A (ket (some j))⟫_ℂ • mu i j := by
  conv_lhs => rw [expand_mu ((inclusionChannel someFlagIso).pull A)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inclusion_entry]
  rw [someFlagIso_ket, someFlagIso_ket]

/-- The ideal channel on the exact supplied output split. An accepted
offer attaches the ready flag to its ideal report. A missed offer retains
the full input in the `some` flag subregister and prepares the exact empty report. -/
def labIdealFlagsChannel (R : Split (Register Report) (Register Flag) K) (s : Program) (k : Use) :
    Channel (Register Lab.Letter) K :=
  if s.accept then
    postChannel (labIdealReportChannel s k) (partialExpectation R (stateAt none))
  else
    postChannel (inclusionChannel someFlagIso) (partialExpectation (swapLegs R) (labIdealBlankReport s k))

/-- The exact ideal side of `Opening.flags`, including the whole missed
flag matrix for arbitrary report and flag tests. -/
theorem labIdealFlagsChannel_pull (R : Split (Register Report) (Register Flag) K)
    (s : Program) (k : Use) (M : Op (Register Report)) (A : Op (Register Flag)) :
    (labIdealFlagsChannel R s k).pull (R.left.pull M * R.right.pull A) =
      if s.accept then ev (ket none) A • ideal s k M
      else ev (ket (0, 0)) (idealWord s k M) •
        ∑ i, ∑ j, ⟪ket (some i), A (ket (some j))⟫_ℂ • mu i j := by
  unfold labIdealFlagsChannel
  split_ifs
  · rw [postChannel_pull, (blankFresh R (stateAt none)).2 M A, map_smul,
      labIdealReportChannel_pull, stateAt_read]
  · rw [postChannel_pull, (split_commute R M A).eq]
    change (inclusionChannel someFlagIso).pull
      ((partialExpectation (swapLegs R) (labIdealBlankReport s k)).pull
        ((swapLegs R).left.pull A * (swapLegs R).right.pull M)) = _
    rw [(blankFresh (swapLegs R) (labIdealBlankReport s k)).2 A M, map_smul,
      labIdealBlankReport_read, someFlag_pull]


/-- The missed flag preserves every matrix unit, including off-diagonal
ones, while the report remains the ideal read of the blank word. -/
theorem labIdealFlagsChannel_missed_mu (R : Split (Register Report) (Register Flag) K)
    (s : Program) (k : Use) (h : s.accept = false) (M : Op (Register Report)) (i j : Lab.Letter) :
    (labIdealFlagsChannel R s k).pull (R.left.pull M * R.right.pull (mu (some i) (some j))) =
      ev (ket (0, 0)) (idealWord s k M) • mu i j := by
  rw [labIdealFlagsChannel_pull, h]
  simp only [Bool.false_eq_true, ite_false]
  rw [← someFlag_pull]
  congr 1
  apply op_ext_ket
  intro u v
  rw [inclusion_entry]
  rw [someFlagIso_ket, someFlagIso_ket]
  rw [QG.Scalar.Records.ketEntry (some i) (some j) (some u) (some v),
    QG.Scalar.Records.ketEntry i j u v]
  simp only [Option.some.injEq]
  split_ifs <;> rfl

/-- A normal witness for the exact ideal product-test equality of
`Opening.flags` on any supplied output split. -/
theorem labOpening_idealFlags (R : Split (Register Report) (Register Flag) K)
    (s : Program) (k : Use) :
    ∃ Ψ : Channel (Register Lab.Letter) K, ∀ M A,
      Ψ.pull (R.left.pull M * R.right.pull A) =
        if s.accept then ev (ket none) A • ideal s k M
        else ev (ket (0, 0)) (idealWord s k M) •
          ∑ i, ∑ j, ⟪ket (some i), A (ket (some j))⟫_ℂ • mu i j :=
  ⟨labIdealFlagsChannel R s k, labIdealFlagsChannel_pull R s k⟩

end QG.Scalar.Laboratory

import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFrameCoordinates

/-! Finite frames in their literal occupied addresses and extension of
the reciprocal gate by the identity. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private partnerSlotColumn_orthogonal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private slotAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks
open private unitary_decEq_congr from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g) {ι : Type} [Fintype ι]
variable (f : ι → PartnerSlotIndex d D →₀ ℂ)

/-- Exactly the legal positions used by the finite family of columns. -/
def partnerFrameRows : Finset (PartnerSlotIndex d D) :=
  Finset.univ.biUnion fun i => (f i).support

def partnerFrameMatrix : Matrix (partnerFrameRows f) ι ℂ :=
  fun j i => f i j.val

theorem partnerFrameMatrix_column (i : ι) (v : Y.slot.rem.E) :
    (∑ j : partnerFrameRows f, partnerFrameMatrix f j i • partnerSlotColumn Y j.val v) =
      Finsupp.linearCombination ℂ (fun j => partnerSlotColumn Y j v) (f i) := by
  classical
  rw [Finsupp.linearCombination_apply_of_mem_supported ℂ
    (s := partnerFrameRows f) (fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩)]
  change (∑ j : partnerFrameRows f, f i j.val • partnerSlotColumn Y j.val v) = _
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (partnerFrameRows f) (fun j => f i j • partnerSlotColumn Y j v)

private theorem partnerFrameMatrix_inner (v : Y.slot.rem.E) (hv : ⟪v,v⟫_ℂ = 1) (i j : ι) :
    ((partnerFrameMatrix f)ᴴ * partnerFrameMatrix f) i j =
      ⟪Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v) (f i),
        Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v) (f j)⟫_ℂ := by
  rw [← partnerFrameMatrix_column Y f i v, ← partnerFrameMatrix_column Y f j v]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · rw [LinearIsometry.inner_map_map, hv, mul_one, mul_comm]
    rfl
  · intro l _ hl
    rw [partnerSlotColumn_orthogonal Y (i := l.val) (j := k.val) (fun h => hl (Subtype.ext h)) v v, mul_zero]
  · simp

/-- Evaluate the frame Gram on any unit vector in the same spectator. -/
theorem partnerFrameMatrix_isometry (v : Y.slot.rem.E) (hv : ⟪v,v⟫_ℂ = 1)
    (h : ∀ i j, ⟪Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v) (f i),
        Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v) (f j)⟫_ℂ =
          if i = j then 1 else 0) :
    (partnerFrameMatrix f)ᴴ * partnerFrameMatrix f = 1 := by
  ext i j
  rw [partnerFrameMatrix_inner Y f v hv i j, h, Matrix.one_apply]

/-- A finite physical frame at each price, with real coefficients in
the original slot and reciprocal gates in those frames. -/
structure PartnerContactFrames (d : Mesh s) (D : PartnerFrame.Data s μ) where
  Index : ℝ → Type
  finite : ∀ p, Fintype (Index p)
  coordinates : ∀ p, Index p → PartnerSlotIndex d D →₀ ℂ
  price : ∀ p i j, j ∈ (coordinates p i).support → (partnerSlotAddress j).price = p
  real : ∀ p i j, conj (coordinates p i j) = coordinates p i j
  gram : ∀ p, let _ := finite p
    (partnerFrameMatrix (coordinates p))ᴴ * partnerFrameMatrix (coordinates p) = 1
  gate : ∀ p, Matrix (Index p) (Index p) ℂ
  unitary : ∀ p, let _ := finite p; gate p ∈ Matrix.unitaryGroup (Index p) ℂ
  symmetric : ∀ p, (gate p)ᵀ = gate p

namespace PartnerContactFrames

variable (B : PartnerContactFrames d D)

private def addressEmbedding : PartnerSlotIndex d D ↪ PartnerWalk.Address d D :=
  ⟨partnerSlotAddress, slotAddress_injective⟩

/-- Put the unitary in the original charged Hilbert sum, preserving all
spectator vectors and fixing every unused address. -/
def toBlocks : PartnerContactBlocks d D where
  Index p := let _ := B.finite p; partnerFrameRows (B.coordinates p)
  finite p := by dsimp; infer_instance
  label p := by
    let _ := B.finite p
    exact (Function.Embedding.subtype _).trans addressEmbedding
  legal p i := by
    let _ := B.finite p
    exact i.val.1.2.2.property
  price p i := by
    let _ := B.finite p
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp i.property
    exact B.price p j i.val hj
  gate p := by
    let _ := B.finite p
    exact embedPartnerBlock (partnerFrameMatrix (B.coordinates p)) (B.gate p)
  unitary p := by
    let _ := B.finite p
    convert embedPartnerBlock_unitary _ _ (B.gram p) (B.unitary p) using 1
    exact unitary_decEq_congr _ _ _
  symmetric p := by
    let _ := B.finite p
    exact embedPartnerBlock_symmetric _ _ (fun i j => B.real p j i.val) (B.symmetric p)

end PartnerContactFrames

end QG.Scalar.Microscopic

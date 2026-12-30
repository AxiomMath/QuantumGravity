import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalSource
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingBankSourcePiece

/-! Physical vacancy insertion of both scalar parities of a canonical source. -/

noncomputable section

open QG.ScalarModel MeasureTheory Set
open QG.Canonical.BindingRanges
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.BindingPhysicalInsert

open BindingPhysicalSource (SourceAtRadius)
open BindingFrameBankInsert (Plan)

variable {c : Constants} {x : Realized c} {radius : ℝ}

/-- Both scalar signs use the same physical window and patch labels. The
particle count separates the two images within each slot. -/
structure PlansAtRadius (r : ℝ) where
  plan : Bool → Plan BindingSourceBasis.index
  parity : ∀ even, (plan even).even = even
  radius : ∀ even, (plan even).radius = r
  window : (plan false).window = (plan true).window
  labels : (plan false).label = (plan true).label

/-- The plans for the recoil radius of a first or assigned binding row. -/
abbrev Plans (m : ℕ) := PlansAtRadius (BindingHeadGeometry.radius m)

variable (P : PlansAtRadius radius) (Q : SourceAtRadius (x := x) radius)

theorem pieceInputs (even : Bool) :
    BindingBankSourcePiece.Inputs x (P.plan even) (Q.parity even).space where
  positiveParticles := (Q.parity even).positiveNumber
  ball v := by rw [P.radius even]; exact (Q.parity even).recoil v
  mate := (Q.parity even).mate
  momentum hU := (Q.parity even).momentum _ hU
  rotation := (Q.parity even).rotation
  sign v := by
    simpa only [Plan.parity, P.parity even, RowSign.eigenvalue] using
      BindingParityInsert.piece_eigen x.θ.boundary.symmetry Q.space v

private def coordinate (even : Bool) :
    Q.space →ₗ[ℂ] (Q.parity even).space :=
  BindingParityInsert.coordinate x.θ.boundary.symmetry Q.space Q.sign even

def embedding : Q.space →ₗᵢ[ℂ] x.H.E :=
  BindingParityInsert.assemble x.θ.boundary.symmetry Q.space Q.sign
    (fun even => (pieceInputs P Q even).embedding) (by
      intro even v
      have he : (P.plan even).parity = RowSign.eigenvalue even := by
        rw [Plan.parity, RowSign.eigenvalue, P.parity]
      rw [← he]
      exact (pieceInputs P Q even).embedding_sign v)

theorem embedding_apply (v : Q.space) :
    embedding P Q v =
      (pieceInputs P Q false).embedding (coordinate Q false v) +
      (pieceInputs P Q true).embedding (coordinate Q true v) := rfl

private theorem intertwines (A : x.H.E →+ x.H.E)
    (hQ : MapsTo A (Q.space : Set x.H.E) Q.space)
    (hPart : ∀ even, MapsTo A ((Q.parity even).space : Set x.H.E) (Q.parity even).space)
    (hProj : ∀ even, Function.Commute (RowSign.parity x.θ.boundary.symmetry even) A)
    (hCopy : ∀ even (v : (Q.parity even).space),
      A ((pieceInputs P Q even).embedding v) =
        (pieceInputs P Q even).embedding ⟨A v.val, hPart even v.property⟩)
    (v : Q.space) :
    A (embedding P Q v) = embedding P Q ⟨A v.val, hQ v.property⟩ :=
  BindingParityInsert.assemble_intertwines x.θ.boundary.symmetry Q.space Q.sign _ _ A
    (fun y => ⟨A y.val, hQ y.property⟩)
    (fun even y => ⟨A y.val, hPart even y.property⟩)
    (fun even y => Subtype.ext (hProj even y.val))
    hCopy v

theorem momentum {U : Set Space3} (hU : MeasurableSet U) (v : Q.space) :
    RowMomentum.cut x U (embedding P Q v) =
      embedding P Q ⟨RowMomentum.cut x U v.val, Q.momentum U hU v.property⟩ :=
  intertwines P Q (RowMomentum.cut x U).toLinearMap.toAddMonoidHom (Q.momentum U hU)
    (fun even => (Q.parity even).momentum U hU)
    (fun even => BindingPhysicalSource.commute_apply
      (RowSign.parity_commutes _ even (RowSign.momentum_sign x hU)).symm)
    (fun even => (pieceInputs P Q even).momentumCut hU) v

theorem rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : Q.space) :
    x.F.boost A (embedding P Q v) =
      embedding P Q ⟨x.F.boost A v.val, Q.rotation A hA v.property⟩ :=
  intertwines P Q (x.F.boost A).toLinearEquiv.toLinearMap.toAddMonoidHom
    (Q.rotation A hA) (fun even => (Q.parity even).rotation A hA)
    (fun even => BindingPhysicalSource.commute_apply
      (RowSign.parity_commutes _ even (RowSign.rotation_sign x A hA)).symm)
    (fun even => (pieceInputs P Q even).embedding_rotation A hA) v

theorem mate (v : Q.space) :
    x.θ.boundary.symmetry.mate (embedding P Q v) =
      embedding P Q ⟨x.θ.boundary.symmetry.mate v.val, Q.mate v.property⟩ :=
  intertwines P Q (RowMate.mateOp x.θ.boundary.symmetry).toLinearMap.toAddMonoidHom
    Q.mate (fun even => (Q.parity even).mate) (fun even => (RowSign.mate_parity x even).symm)
    (fun even => (pieceInputs P Q even).embedding_mate) v

theorem sign (v : Q.space) :
    x.θ.boundary.symmetry.sign (embedding P Q v) =
      embedding P Q ⟨x.θ.boundary.symmetry.sign v.val, Q.sign v.property⟩ :=
  intertwines P Q x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap.toAddMonoidHom
    Q.sign (fun even => (Q.parity even).sign)
    (fun even => BindingPhysicalSource.commute_apply
      (RowSign.parity_commutes _ even (Commute.refl (unitaryOp x.θ.boundary.symmetry.sign))).symm)
    (fun even => (pieceInputs P Q even).sign_intertwines) v

theorem energy {U : Set ℝ} (hU : MeasurableSet U)
    (hContains : ∀ even, (P.plan even).bin ⊆ U) (v : Q.space) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U) (embedding P Q v) =
      embedding P Q v :=
  BindingParityInsert.assemble_read x.θ.boundary.symmetry Q.space Q.sign _ _
    (x.F.energy.P _) (fun even => (pieceInputs P Q even).energyWindow hU (hContains even)) v

/-- The joined slot retains both parity components at its own patch. -/
def patch (v : Q.space) (k : BindingSourceBasis.index) : x.H.E :=
  (pieceInputs P Q false).patchPiece (coordinate Q false v) k +
  (pieceInputs P Q true).patchPiece (coordinate Q true v) k

theorem patch_hasSum (v : Q.space) : HasSum (patch P Q v) (embedding P Q v) :=
  ((pieceInputs P Q false).patch_hasSum (coordinate Q false v)).add
    ((pieceInputs P Q true).patch_hasSum (coordinate Q true v))

theorem patch_reads (v : Q.space) (k : BindingSourceBasis.index) :
    (vacancyFramePatch x (P.plan false).window ((P.plan false).label k)).reads (patch P Q v k) := by
  let P₀ := P.plan false
  let V := vacancyFramePatch x P₀.window (P₀.label k)
  have hI : MeasurableSet P₀.window := measurableSet_Ico
  have h₀ := (pieceInputs P Q false).patch_reads (coordinate Q false v) k
  have h₁ := (pieceInputs P Q true).patch_reads (coordinate Q true v) k
  rw [← P.window, ← P.labels] at h₁
  apply (VacancyPatchBanks.mem_readSubspace x V hI _).mp
  exact (VacancyPatchBanks.readSubspace x V hI).add_mem
    ((VacancyPatchBanks.mem_readSubspace x V hI _).mpr h₀)
    ((VacancyPatchBanks.mem_readSubspace x V hI _).mpr h₁)

theorem patch_hasSum_indexed {ι : Type*} (slots : BindingSourceBasis.index ↪ ι)
    (slotPatch : ι → Vacancy x (P.plan false).window)
    (hSlot : ∀ k, slotPatch (slots k) =
      vacancyFramePatch x (P.plan false).window ((P.plan false).label k)) (v : Q.space) :
    ∃ f : ι → x.H.E, HasSum f (embedding P Q v) ∧ ∀ i, (slotPatch i).reads (f i) := by
  classical
  let f := Function.extend slots (patch P Q v) 0
  refine ⟨f, ?_, ?_⟩
  · exact (hasSum_extend_zero slots.injective).mpr (patch_hasSum P Q v)
  · intro i
    by_cases hi : i ∈ Set.range slots
    · obtain ⟨k, rfl⟩ := hi
      rw [show f (slots k) = patch P Q v k from slots.injective.extend_apply _ _ _, hSlot]
      exact patch_reads P Q v k
    · rw [show f i = 0 from Function.extend_apply' _ _ _ hi]
      exact (VacancyPatchBanks.mem_readSubspace x (slotPatch i) measurableSet_Ico 0).mp
        ((VacancyPatchBanks.readSubspace x (slotPatch i) measurableSet_Ico).zero_mem)

theorem orthogonal_of_labels {r' : ℝ} (R : PlansAtRadius r') (U : SourceAtRadius (x := x) r')
    (h : ∀ even odd k l, (P.plan even).label k ≠ (R.plan odd).label l)
    (v : Q.space) (w : U.space) :
    ⟪embedding P Q v, embedding R U w⟫_ℂ = 0 := by
  rw [embedding_apply, embedding_apply, inner_add_left, inner_add_right, inner_add_right]
  simp only [BindingBankSourcePiece.Inputs.orthogonal_of_labels _ _ (h false false),
    BindingBankSourcePiece.Inputs.orthogonal_of_labels _ _ (h false true),
    BindingBankSourcePiece.Inputs.orthogonal_of_labels _ _ (h true false),
    BindingBankSourcePiece.Inputs.orthogonal_of_labels _ _ (h true true), add_zero]

end QG.Scalar.Binding.BindingPhysicalInsert

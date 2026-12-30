import QG.Scalar.Measurements.Stations.Recovery.StationSyndrome
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! A complete input basis with one family for the bounded errors and one
for their orthogonal complement. -/

noncomputable section

open scoped BigOperators InnerProductSpace Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Scalar.Records

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)

abbrev FailureIndex := Fin (Module.finrank ℂ (correctable E)ᗮ)

abbrev CorrectionIndex := (CorrectableWord k × k.Data) ⊕ FailureIndex E

abbrev SyndromeIndex := CorrectableWord k ⊕ FailureIndex E

abbrev Syndrome := Register (SyndromeIndex E)

abbrev Corrected := Register (k.Data × SyndromeIndex E)

private def goodColumn (a : CorrectableWord k × k.Data) : (Logical k).E :=
  corrupted E a.1.val a.2

private theorem span_goodColumns : Submodule.span ℂ (Set.range (goodColumn E)) = correctable E := by
  unfold correctable
  congr 1
  ext u
  constructor
  · rintro ⟨⟨⟨e,he⟩,i⟩,rfl⟩
    exact ⟨e,i,he,rfl⟩
  · rintro ⟨e,i,he,rfl⟩
    exact ⟨(⟨e,he⟩,i),rfl⟩

private def failureBasis : OrthonormalBasis (FailureIndex E) ℂ (correctable E)ᗮ :=
  stdOrthonormalBasis ℂ (correctable E)ᗮ

def correctionColumn : CorrectionIndex E → (Logical k).E :=
  Sum.elim (goodColumn E) (fun j => (failureBasis E j).val)

set_option maxHeartbeats 600000 in
private theorem correctionColumn_orthonormal : Orthonormal ℂ (correctionColumn E) := by
  rw [orthonormal_iff_ite]
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simpa only [correctionColumn, Sum.elim_inl, Sum.inl.injEq, goodColumn] using
        orthonormal_iff_ite.mp (corrupted_orthonormal E) a b
    | inr b =>
      simp only [correctionColumn, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ite_false]
      exact ((correctable E).mem_orthogonal _).mp (failureBasis E b).property _
        (corrupted_mem E a.1.property a.2)
  | inr a =>
    cases b with
    | inl b =>
      simp only [correctionColumn, Sum.elim_inl, Sum.elim_inr, Sum.inr_ne_inl, ite_false]
      have h := ((correctable E).mem_orthogonal _).mp
        (failureBasis E a).property _ (corrupted_mem E b.1.property b.2)
      rw [← inner_conj_symm, goodColumn, h, map_zero]
    | inr b =>
      simpa only [correctionColumn, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp (failureBasis E).orthonormal a b

private theorem correctionColumn_spans :
    Submodule.span ℂ (Set.range (correctionColumn E)) = ⊤ := by
  let S := correctable E
  let P := Submodule.span ℂ (Set.range (correctionColumn E))
  refine top_unique (fun x _ => ?_)
  have hGood : S ≤ P := by
    rw [show S = _ from (span_goodColumns E).symm]
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha⟩
    rw [← ha]
    exact Submodule.subset_span ⟨Sum.inl a,rfl⟩
  have hBad : Sᗮ ≤ P := by
    intro y hy
    have h := congrArg Sᗮ.subtype ((failureBasis E).sum_repr ⟨y,hy⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    change _ = y at h
    rw [← h]
    exact P.sum_mem fun j _ => P.smul_mem _ (Submodule.subset_span ⟨Sum.inr j,rfl⟩)
  obtain ⟨y,hy,z,hz,rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact P.add_mem (hGood hy) (hBad hz)

def correctionBasis : OrthonormalBasis (CorrectionIndex E) ℂ (Logical k).E :=
  OrthonormalBasis.mk (correctionColumn_orthonormal E) (correctionColumn_spans E).ge

theorem correctionBasis_apply (a : CorrectionIndex E) : correctionBasis E a = correctionColumn E a := by
  simp [correctionBasis]

def correctionCode : Split k.Message (Syndrome E) (Corrected E) :=
  registerSplit (Equiv.refl (k.Data × SyndromeIndex E))

private def correctedIndex : CorrectionIndex E → k.Data × SyndromeIndex E
  | Sum.inl (e,i) => (i,Sum.inl e)
  | Sum.inr j => (fun _ _ => 0, Sum.inr j)

private theorem correctedIndex_injective : Function.Injective (correctedIndex E) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨e,i⟩ := a
      obtain ⟨f,j⟩ := b
      exact congrArg Sum.inl (Prod.ext (Sum.inl.inj (congrArg Prod.snd h)) (congrArg Prod.fst h))
    | inr b => exact False.elim (Sum.inl_ne_inr (congrArg Prod.snd h))
  | inr a =>
    cases b with
    | inl b => exact False.elim (Sum.inr_ne_inl (congrArg Prod.snd h))
    | inr b => exact congrArg Sum.inr (Sum.inr.inj (congrArg Prod.snd h))

private theorem correctedColumns_orthonormal :
    Orthonormal ℂ (fun a => (ket (correctedIndex E a) : (Corrected E).E)) :=
  (EuclideanSpace.basisFun (k.Data × SyndromeIndex E) ℂ).orthonormal.comp _
    (correctedIndex_injective E)

/-- The decoder sends each good column to its original message and its own
syndrome, and assigns one fixed message to the complementary basis. -/
def correctionOuter : Iso (Logical k) (Corrected E) :=
  (registerColumnIsometry (fun a => ket (correctedIndex E a))
    (correctedColumns_orthonormal E)).comp (correctionBasis E).repr.toLinearIsometry

private theorem correctionOuter_column (a : CorrectionIndex E) :
    correctionOuter E (correctionColumn E a) = ket (correctedIndex E a) := by
  rw [← correctionBasis_apply]
  change registerColumnIsometry _ (correctedColumns_orthonormal E)
    ((correctionBasis E).repr (correctionBasis E a)) = _
  rw [OrthonormalBasis.repr_self, ← EuclideanSpace.basisFun_apply]
  change registerColumnIsometry _ (correctedColumns_orthonormal E) (ket a) = _
  exact registerColumnIsometry_ket _ (correctedColumns_orthonormal E) a

theorem correctionOuter_good (e : CorrectableWord k) (i : k.Data) :
    correctionOuter E (corrupted E e.val i) = (correctionCode E).pair (ket i) (ket (Sum.inl e)) := by
  exact (correctionOuter_column E (Sum.inl (e,i))).trans
    (registerSplit_ket (Equiv.refl (k.Data × SyndromeIndex E)) (i,Sum.inl e)).symm

theorem correctionOuter_bad (j : FailureIndex E) :
    correctionOuter E (correctionColumn E (Sum.inr j)) =
      (correctionCode E).pair (ket (fun _ _ => 0)) (ket (Sum.inr j)) := by
  exact (correctionOuter_column E (Sum.inr j)).trans
    (registerSplit_ket (Equiv.refl (k.Data × SyndromeIndex E)) (fun _ _ => 0, Sum.inr j)).symm

theorem correctionColumn_good_mem (e : CorrectableWord k) (i : k.Data) :
    correctionColumn E (Sum.inl (e,i)) ∈ correctable E := corrupted_mem E e.property i

theorem correctionColumn_bad_mem (j : FailureIndex E) :
    correctionColumn E (Sum.inr j) ∈ (correctable E)ᗮ := (failureBasis E j).property

end QG.Scalar.Measurements.Stations

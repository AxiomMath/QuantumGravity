import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenMomentumCut

/-! Finite heads of a fixed band basis as subspaces of the full complex carrier. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {S : Set Space3}

private def stationBandLift (S : Set Space3) : faceOneBodyBand S →L[ℂ] FaceOneBody :=
  (faceOneBodyBand S).subtypeL.codRestrict (faceOneBodyBand univ) fun v =>
    ⟨v.property.1, ae_of_all _ fun k hk => (hk (mem_univ k)).elim⟩

private theorem stationBandLift_rep (v : faceOneBodyBand S)
    (hf : Amplitude (frameRep v)) :
    faceOneBodyOfAmp (frameRep v) hf = stationBandLift S v :=
  Subtype.ext (ampLp_faceOneBodyBand_rep v)

/-- The first `n` modes, prior to choosing an unused list or a writer. -/
def stationDyadicHead (b : HilbertBasis ℕ ℂ (faceOneBodyBand S)) (n : ℕ) :
    Submodule ℂ FaceOneBody :=
  Submodule.span ℂ (range fun i : Fin n => stationBandLift S (b i.val))

instance (b : HilbertBasis ℕ ℂ (faceOneBodyBand S)) (n : ℕ) :
    FiniteDimensional ℂ (stationDyadicHead b n) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance (b : HilbertBasis ℕ ℂ (faceOneBodyBand S)) (n : ℕ) :
    CompleteSpace (faceOneBodyMomentumSubspace S ⊓ (stationDyadicHead b n)ᗮ :
        Submodule ℂ FaceOneBody) := by
  have h : IsClosed (faceOneBodyMomentumSubspace S : Set FaceOneBody) :=
    (faceOneBodyBand_closed S).preimage continuous_subtype_val
  exact (h.inter (stationDyadicHead b n).isClosed_orthogonal).completeSpace_coe

theorem stationDyadicHead_mono (b : HilbertBasis ℕ ℂ (faceOneBodyBand S)) :
    Monotone (stationDyadicHead b) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val, i.isLt.trans_le h⟩,rfl⟩

theorem stationDyadicHead_dense (b : HilbertBasis ℕ ℂ (faceOneBodyBand S)) :
    (⨆ n, stationDyadicHead b n).topologicalClosure = faceOneBodyMomentumSubspace S := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
      ((faceOneBodyBand_closed S).preimage continuous_subtype_val)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (b i.val).property
  intro v hv
  let z : faceOneBodyBand S := ⟨v.val,hv⟩
  have hs := (b.hasSum_repr z).mapL (stationBandLift S)
  change stationBandLift S z ∈ (⨆ n, stationDyadicHead b n).topologicalClosure
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
  refine Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.le_topologicalClosure
  apply (le_iSup (stationDyadicHead b) (i+1))
  exact Submodule.subset_span ⟨⟨i,Nat.lt_succ_self i⟩,rfl⟩

theorem stationDyadicHead_orthogonal (b : HilbertBasis ℕ ℂ (faceOneBodyBand S))
    (n j : ℕ) {f : Amp} (hf : Amplitude f) (he : f = frameRep (b (n+j))) :
    faceOneBodyOfAmp f hf ∈ (stationDyadicHead b n)ᗮ := by
  subst f
  rw [stationBandLift_rep]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    change ⟪b (n+j), b i.val⟫_ℂ = 0
    exact b.orthonormal.inner_eq_zero (by omega)
  | zero => exact inner_zero_right _
  | add _ _ _ _ h g => rw [inner_add_right,h,g,add_zero]
  | smul _ _ _ h => rw [inner_smul_right,h,mul_zero]

end QG.Scalar.Measurements.Stations

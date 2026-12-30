import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthBasis
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalCombine
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalExpansion
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! Complex one-particle spaces for the joint angular restrictions.
The rotation on an amplitude includes its Cartesian tensor indices. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (amplitudeReal amplitudeSum mapValid)
open QG.Scalar.Geometry (boundedReal_congr)
open private boundedReal_comp from QG.Scalar.Geometry.Flow.Composition
open private rotate_amplitude from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private amplitudeSpace_closed from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Real-linear operators commuting with spatial rotations and reflection. -/
def StationRotationMap (T : Amp → Amp) : Prop :=
  BoundedReal T ∧ ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) {f : Amp}, Amplitude f →
    T (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (T f)

theorem StationRotationMap.comp {T U : Amp → Amp}
    (hT : StationRotationMap T) (hU : StationRotationMap U) : StationRotationMap (T ∘ U) := by
  refine ⟨boundedReal_comp hT.1 hU.1,?_⟩
  intro R f hf
  have hu := mapValid hU.1 hf
  exact (boundedReal_congr hT.1 (mapValid hU.1 (rotate_amplitude R hf))
    (rotate_amplitude R hu) (hU.2 R hf)).trans (hT.2 R hu)

/-- A copy of the degree-l real representation, with values in amplitudes. -/
def StationAngularFamily (H : Harmonics) (l : ℕ) (x : Fin (2*l+1) → Amp) : Prop :=
  (∀ i, Amplitude (x i)) ∧
  ∀ i (R : QG.Scalar.Binding.VacancyRotation), QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (x i) =ᵐ[volume]
    ∑ a, QG.Scalar.Microscopic.partnerAngularRotation H l R.val i a • x a

variable {H : Harmonics} {l : ℕ}

theorem StationAngularFamily.map {x : Fin (2*l+1) → Amp} (hx : StationAngularFamily H l x)
    {T : Amp → Amp} (hT : StationRotationMap T) : StationAngularFamily H l (T ∘ x) := by
  refine ⟨fun i => mapValid hT.1 (hx.1 i),?_⟩
  intro i R
  obtain ⟨hv,he⟩ := stationSpherical_map_sum hT.1 x hx.1
    (QG.Scalar.Microscopic.partnerAngularRotation H l R.val i)
  exact (hT.2 R.val.symm (hx.1 i)).symm.trans
    ((boundedReal_congr hT.1 (rotate_amplitude _ (hx.1 i)) hv (hx.2 i R)).trans he)

namespace StationAzimuthBasis

variable (A : StationAzimuthBasis H)

private def columns (q : Finset ℕ) (S : Set ℝ) : Set RealFrameAmbient :=
  {u | ∃ l ∈ q, ∃ (x : Fin (2*l+1) → Amp) (v : Fin (2*l+1) → ℝ),
    StationAngularFamily H l x ∧ (A.project S l).mulVec v = v ∧
      u = ampLp (∑ i, v i • x i)}

/-- These closed complex spaces are independent of the programmed member,
the true member, the dates and the radial functions. -/
def space (q : Finset ℕ) (S : Set ℝ) : Submodule ℂ RealFrameAmbient :=
  (Submodule.span ℂ (A.columns q S)).topologicalClosure

instance spaceComplete (q : Finset ℕ) (S : Set ℝ) : CompleteSpace (A.space q S) :=
  (Submodule.span ℂ (A.columns q S)).isClosed_topologicalClosure.completeSpace_coe

theorem space_mem {q : Finset ℕ} {S : Set ℝ} (hl : l ∈ q)
    {x : Fin (2*l+1) → Amp} (hx : StationAngularFamily H l x)
    {v : Fin (2*l+1) → ℝ} (hv : (A.project S l).mulVec v = v) :
    ampLp (∑ i, v i • x i) ∈ A.space q S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l,hl,x,v,hx,hv,rfl⟩)

theorem space_screen (q : Finset ℕ) (S : Set ℝ) : A.space q S ≤ Geometry.amplitudeSpace := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) amplitudeSpace_closed
  rintro _ ⟨l,_,x,v,hx,_,rfl⟩
  exact (Geometry.amplitudePoint (amplitudeSum Finset.univ
    (fun i _ => amplitudeReal (v i) (hx.1 i)))).property

/-- Distinct degree lists separate the pilots from each other and the
data. Within the data list, disjoint axial windows suffice. -/
theorem space_orthogonal {q p : Finset ℕ} {S T : Set ℝ}
    (h : Disjoint q p ∨ Disjoint S T) : A.space q S ⟂ A.space p T := by
  unfold space
  rw [Submodule.isOrtho_iff_le,Submodule.orthogonal_closure]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨l,hl,x,v,hx,hv,rfl⟩ _ ⟨k,hk,y,w,hy,hw,rfl⟩
  have hu := amplitudeSum Finset.univ (fun i _ => amplitudeReal (v i) (hx.1 i))
  have hz := amplitudeSum Finset.univ (fun j _ => amplitudeReal (w j) (hy.1 j))
  rw [ampLp_inner hu hz]
  refine stationSpherical_combine H x y hx.1 hy.1 hx.2 hy.2 v w ?_
  intro he
  subst k
  have hST := h.resolve_left fun hd => Finset.disjoint_left.mp hd hl hk
  change v ⬝ᵥ w = 0
  have heq := Matrix.dotProduct_transpose_mulVec (A.project T l) v w
  rw [(A.orthogonal T l).1,hw] at heq
  rw [heq,← hv,mulVec_mulVec,(A.orthogonal T l).2.2.1 S hST.symm,zero_mulVec,dotProduct_zero]

end StationAzimuthBasis
end QG.Scalar.Measurements.Stations

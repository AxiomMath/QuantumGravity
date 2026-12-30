import QG.Scalar.Integration.Emission.RegisteredPolygonSlots

/-! Transport and orthogonality of the original elementary polygon slots. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH
open QG.Scalar.Microscopic.PhysicalAdmittedColours (elementary elementary_image span_eq_elementary generators_cross_depth)
open private elementary_mem_generators from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
  (D : RawCopies x IZ C₀ N)

/-- The original generators and elementary slots span the same subspace at each depth and dyad. -/
theorem slots_span (d j : ℕ) :
    Submodule.span ℂ (D.waves d j) = Submodule.span ℂ (D.slots d j) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨q, hq, hu⟩
    have hin : elementary (D.copies q) d ⊆ D.slots d j := fun _ h => ⟨q, hq, h⟩
    apply Submodule.span_mono hin
    rw [← span_eq_elementary (D.copies q) (D.ordered q) d]
    exact Submodule.subset_span hu
  · apply Submodule.span_mono
    rintro u ⟨q, hq, hu⟩
    exact ⟨q, hq, elementary_mem_generators (D.copies q) d hu⟩

/-- The copy shift exhausts the next elementary slots at the same dyad. -/
theorem slots_image (d j : ℕ) :
    IZ '' D.slots d j = D.slots (d + 1) j := by
  ext v
  constructor
  · rintro ⟨u, ⟨q, hq, hu⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [← elementary_image (D.copies q) (D.ordered q) d]
    exact mem_image_of_mem _ hu
  · rintro ⟨q, hq, hv⟩
    rw [← elementary_image (D.copies q) (D.ordered q) d] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, ⟨q, hq, hu⟩, rfl⟩

/-- Occupations at different keys are orthogonal at all copy depths. -/
theorem off_key {q q' : D.Key} (hne : q ≠ q') {d e : ℕ} {u v : x.H.E}
    (hu : u ∈ (D.copies q).generators d) (hv : v ∈ (D.copies q').generators e) :
    ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨_, _, _, _, _, hp⟩ := hu
  obtain ⟨_, _, _, _, _, hp'⟩ := hv
  exact QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.occupied_inner_eq_zero _ _
    (D.readsTT q) (D.readsTT q') (D.separate hne) hp.1 hp'.1

/-- Elementary slots at different depth–dyad pairs are orthogonal. -/
theorem slots_apart : Pairwise fun a b : ℕ × ℕ =>
    ∀ u ∈ D.slots a.1 a.2, ∀ v ∈ D.slots b.1 b.2, ⟪u, v⟫_ℂ = 0 := by
  rintro ⟨d, j⟩ ⟨e, k⟩ hne u ⟨q, hj, hu⟩ v ⟨q', hk, hv⟩
  have hgu := elementary_mem_generators (D.copies q) d hu
  have hgv := elementary_mem_generators (D.copies q') e hv
  by_cases h : q = q'
  · subst q'
    have hdepth : d ≠ e := fun he => hne (Prod.ext he (hj.symm.trans hk))
    exact generators_cross_depth (D.copies q) (D.ordered q) hdepth hgu hgv
  · exact D.off_key h hgu hgv

variable (U : Iso x.H x.H) (h : ∀ d j v, v ∈ D.slots d j → U v = IZ v)

/-- Any isometry agreeing on the original slots supplies the same signed copy step. -/
def withShift (q : D.Key) :
    Canonical.EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (D.initial q) (D.τ q) (D.C q)
      (D.mesh q) (D.shapes q) U where
  shapes := (D.copies q).shapes
  original := (D.copies q).original
  colours := (D.copies q).colours
  disjoint := (D.copies q).disjoint
  support := (D.copies q).support
  complete := (D.copies q).complete
  step F hF d z e k reverse v placed := by
    have hv : v ∈ D.slots d (D.s q).1 := ⟨q, rfl, F, hF, z, (e, k), reverse, placed⟩
    rw [h d (D.s q).1 v hv]
    exact (D.copies q).step F hF d z e k reverse v placed

theorem withShift_generators (q : D.Key) (d : ℕ) :
    (D.withShift U h q).generators d = (D.copies q).generators d := rfl

end QG.Scalar.Integration.RegisteredEmission.RawCopies

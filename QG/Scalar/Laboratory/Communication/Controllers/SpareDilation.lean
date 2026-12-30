import QG.Scalar.Laboratory.Communication.Controllers.SpareSpan
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! A single completion serves every physical scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.WorkingPlane

open ScalarModel Boson
open private QG.Boson.dilate_add_amp QG.Boson.dilate_smul_amp
  QG.Boson.dilate_congr_amp QG.Boson.dilate_mate_amp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {S : ℝ}

private def rescale (S : ℝ) : Amp →ₗ[ℂ] Amp where
  toFun := dilate S
  map_add' := QG.Boson.dilate_add_amp S
  map_smul' := QG.Boson.dilate_smul_amp S

private theorem species_scale (hS : 0 < S) {t : Bool} {f : Amp} (hf : f ∈ species t) :
    dilate S f ∈ species t := by
  have h := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hS.ne'
  cases t
  · change ScalarOnly (dilate S f)
    change ScalarOnly f at hf
    filter_upwards [h.ae hf] with k hk i j
    simp only [dilate, hk, mul_zero]
  · change TensorOnly (dilate S f)
    change TensorOnly f at hf
    filter_upwards [h.ae hf] with k hk
    simp only [dilate, hk, mul_zero]

namespace Axes

variable {ι : Type} [Fintype ι] (P : Axes ι) {m : ℕ} {Q : Axes (ι ⊕ Fin m)}

def scaled (hS : 0 < S) : Axes ι where
  q := dilate S ∘ P.q
  p := dilate S ∘ P.p
  pairs := by
    refine ⟨fun i => ⟨dilate_valid hS (P.pairs.1 i).1, dilate_valid hS (P.pairs.1 i).2⟩,
      fun i j => ?_⟩
    simp only [Function.comp_apply, dilate_pair hS]
    exact P.pairs.2 i j
  kind i := by
    obtain ⟨t, hq, hp⟩ := P.kind i
    exact ⟨t, species_scale hS hq, species_scale hS hp⟩
  negative i := by
    change realMate (dilate S (P.q i)) = -(rescale S (P.q i))
    rw [QG.Boson.dilate_mate_amp, show realMate (P.q i) = -P.q i from P.negative i, ← map_neg]
    rfl
  positive i := by
    change realMate (dilate S (P.p i)) = dilate S (P.p i)
    rw [QG.Boson.dilate_mate_amp, show realMate (P.p i) = P.p i from P.positive i]

private theorem plane_scaled (hS : 0 < S) :
    (P.scaled hS).plane = P.plane.map ((rescale S).restrictScalars ℝ) := by
  rw [plane, plane, Submodule.map_span, image_union, ← range_comp, ← range_comp]
  rfl

private theorem ambient_scaled (hS : 0 < S) :
    (P.scaled hS).ambient = P.ambient.map (rescale S) := by
  rw [ambient, ambient, Submodule.map_span, image_union, ← range_comp, ← range_comp]
  rfl

theorem Completes.scaled {P : Axes ι} (h : P.Completes Q) (hS : 0 < S) :
    (P.scaled hS).Completes (Q.scaled hS) := by
  constructor
  · intro i
    exact ⟨congrArg (dilate S) (h.first i).1, congrArg (dilate S) (h.first i).2⟩
  · rw [plane_scaled, ambient_scaled]
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, h.within hg, rfl⟩
  · rw [ambient_scaled, plane_scaled]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, hf, he⟩ := h.full g hg
    exact ⟨dilate S f, ⟨f, hf, rfl⟩, QG.Boson.dilate_congr_amp hS he⟩

theorem species_pair (i : ι) :
    (ScalarOnly (P.q i) ∧ ScalarOnly (P.p i)) ∨ (TensorOnly (P.q i) ∧ TensorOnly (P.p i)) := by
  obtain ⟨_ | _, hq, hp⟩ := P.kind i
  · exact .inl ⟨hq, hp⟩
  · exact .inr ⟨hq, hp⟩

/-- Both mate images already lie in the original complex span by parity. -/
theorem Completes.spans {P : Axes ι} (h : P.Completes Q)
    {c : Constants} {x : Realized c} {w : Field x} {A : OscFrame w ι}
    (hq : A.q = P.q) (hp : A.p = P.p) (f : Amp) :
    Canonical.Spares.finitePlane A f ↔ represented Q.plane f := by
  let U := range P.q ∪ range P.p
  have he : Submodule.span ℂ (U ∪ realMate '' U) = P.ambient := by
    apply le_antisymm _ (Submodule.span_mono subset_union_left)
    apply Submodule.span_le.mpr
    rintro g (hg | ⟨g, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩)
    · exact Submodule.subset_span hg
    · rw [show realMate (P.q i) = -P.q i from P.negative i]
      exact P.ambient.neg_mem (P.plane_le (P.q_mem i))
    · rw [show realMate (P.p i) = P.p i from P.positive i]
      exact P.plane_le (P.p_mem i)
  unfold Canonical.Spares.finitePlane
  rw [hq, hp]
  change (∃ g ∈ Submodule.span ℂ (U ∪ realMate '' U), f =ᵐ[volume] g) ↔ _
  rw [he]
  constructor
  · rintro ⟨g, hg, e⟩
    obtain ⟨u, hu, e'⟩ := h.full g hg
    exact ⟨u, hu, e.trans e'⟩
  · rintro ⟨g, hg, e⟩
    exact ⟨g, h.within hg, e⟩

end Axes
end QG.Scalar.Measurements.Laboratory.WorkingPlane

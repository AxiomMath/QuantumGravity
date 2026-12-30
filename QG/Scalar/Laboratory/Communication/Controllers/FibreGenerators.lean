import QG.ScalarModel.LabCompression
import QG.Boson.Cylinder
import QG.Recognition.Fourier

/-! Finite fibre generators for the closed span of spatial translates. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants}

/-- The closed linear span of the spatial translates of an input subspace. -/
def translatedSpan (x : Realized c) (S : Submodule ℂ x.H.E) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ {z | ∃ a : Space3, ∃ v ∈ S, z = shiftOrigin x 1 a v}).topologicalClosure

/-- A basis of the input subspace supplies finitely many generators under bounded
spatial momentum multipliers for an operator taking values in the translated span. -/
theorem finiteFibres_of_translatedSpan (x : Realized c) (S : Submodule ℂ x.H.E)
    [FiniteDimensional ℂ S] (P : Op x.H) (hP : ∀ v, P v ∈ translatedSpan x S) : finiteFibres x P := by
  let b := Module.finBasis ℂ S
  let g (i : Fin (Module.finrank ℂ S)) : x.H.E := b i
  let columns : Set x.H.E := {u | ∃ k, ∃ f : Space3 → ℂ, IsBoundedBorel f ∧
    u = x.F.charge.bounded (fun p => f p.2) (g k)}
  let W := Submodule.span ℂ columns
  have hColumn (a : Space3) (i : Fin (Module.finrank ℂ S)) : shiftOrigin x 1 a (g i) ∈ W := by
    let t : Space3 := (1 * c.length) • a
    let f : Space3 → ℂ := fun p => character c.hbar (0, t) (0, p)
    have hf : IsBoundedBorel f :=
      Boson.bb_comp (f := character c.hbar (0, t)) (g := fun p : Space3 => ((0, p) : Four))
        (Recognition.charBB c.hbar (0, t)) (measurable_const.prodMk measurable_id)
    have hChar : (fun p : Four => f p.2) = character c.hbar (0, t) := by
      funext p
      change character c.hbar (0, t) (0, p.2) = character c.hbar (0, t) p
      delta character
      simp only [zero_mul]
    apply Submodule.subset_span
    refine ⟨i, f, hf, ?_⟩
    rw [hChar]
    rfl
  have hSpan : Submodule.span ℂ {z | ∃ a : Space3, ∃ v ∈ S, z = shiftOrigin x 1 a v} ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, v, hv, rfl⟩
    let w : S := ⟨v, hv⟩
    have hw : (∑ i, b.repr w i • g i) = v := by
      change (∑ i, b.repr w i • S.subtype (b i)) = S.subtype w
      simpa only [map_sum, map_smul] using congrArg S.subtype (b.sum_repr w)
    rw [← hw, map_sum]
    simp only [map_smul]
    exact W.sum_mem fun i _ => W.smul_mem _ (hColumn a i)
  exact ⟨_, g, fun v => closure_mono hSpan (hP v)⟩

end QG.Scalar.Measurements.Laboratory

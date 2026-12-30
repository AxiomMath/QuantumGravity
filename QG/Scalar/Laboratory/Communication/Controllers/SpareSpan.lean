import QG.Scalar.Laboratory.Communication.Controllers.SpareExtension
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! A finite symplectic completion of the original addressed plane.
The actual complex span contains every new generator pointwise. The
reverse inclusion holds for the one-particle representatives a.e. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.WorkingPlane

open ScalarModel Boson

set_option autoImplicit false

private theorem represented_add {U : Submodule ℝ Amp} {f g : Amp}
    (hf : represented U f) (hg : represented U g) : represented U (f + g) := by
  obtain ⟨f', hf', ef⟩ := hf
  obtain ⟨g', hg', eg⟩ := hg
  exact ⟨_, U.add_mem hf' hg', ef.add eg⟩

private theorem represented_smul {U : Submodule ℝ Amp} {f : Amp}
    (hf : f ∈ U) (hI : represented U (Complex.I • f)) (z : ℂ) :
    represented U (z • f) := by
  have he : z • f = z.re • f + z.im • (Complex.I • f) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  obtain ⟨g, hg, e⟩ := hI
  rw [he]
  refine ⟨_, U.add_mem (U.smul_mem z.re hf) (U.smul_mem z.im hg), ?_⟩
  filter_upwards [e] with k hk
  simp only [Pi.add_apply, Pi.smul_apply, hk]

namespace Axes

variable {ι : Type} [Fintype ι] (P : Axes ι)

def ambient : Submodule ℂ Amp := Submodule.span ℂ (range P.q ∪ range P.p)

theorem plane_le : P.plane ≤ P.ambient.restrictScalars ℝ :=
  Submodule.span_le.mpr fun _ h => show _ ∈ Submodule.span ℂ _ from Submodule.subset_span h

theorem ambient_smooth (h : ∀ i m, X m (P.q i) ∧ X m (P.p i)) {f : Amp}
    (hf : f ∈ P.ambient) (m : ℕ) : X m f := by
  refine Submodule.span_induction (p := fun g _ => X m g) ?_ (Geometry.x_zero m)
    (fun _ _ _ _ => Geometry.x_add) ?_ hf
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (h i m).1
    · exact (h i m).2
  · intro z g _ hg
    have he : xWeight m (z • g) = z • xWeight m g := by
      funext k
      exact smul_comm (bracket k ^ m) z (g k)
    rw [X, he]
    exact amplitude_smul z hg

/-- A completion keeps the original pairs literally, even when a
linear dependence among other labels holds only almost everywhere. -/
structure Completes {m : ℕ} (Q : Axes (ι ⊕ Fin m)) : Prop where
  first : ∀ i, Q.q (.inl i) = P.q i ∧ Q.p (.inl i) = P.p i
  within : Q.plane ≤ P.ambient.restrictScalars ℝ
  full : ∀ f ∈ P.ambient, represented Q.plane f

theorem completion : ∃ m : ℕ, ∃ Q : Axes (ι ⊕ Fin m), P.Completes Q := by
  let s := (Finset.univ.image fun i => Complex.I • P.q i) ∪
    (Finset.univ.image fun i => Complex.I • P.p i)
  have hi (f : Amp) : f ∈ s ↔ (∃ i, Complex.I • P.q i = f) ∨ ∃ i, Complex.I • P.p i = f := by
    simp [s]
  have hs : ∀ f ∈ s, Amplitude f ∧ f ∈ P.ambient ∧
      (reflection f = -f ∨ reflection f = f) ∧ ∃ t, f ∈ species t := by
    intro f h
    rcases (hi f).mp h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨t, ht, _⟩ := P.kind i
      exact ⟨amplitude_smul _ (P.pairs.1 i).1, P.ambient.smul_mem _ (P.plane_le (P.q_mem i)),
        .inr (by rw [reflection_I, P.negative, smul_neg, neg_neg]), t, (species t).smul_mem _ ht⟩
    · obtain ⟨t, _, ht⟩ := P.kind i
      exact ⟨amplitude_smul _ (P.pairs.1 i).2, P.ambient.smul_mem _ (P.plane_le (P.p_mem i)),
        .inl (by rw [reflection_I, P.positive]), t, (species t).smul_mem _ ht⟩
  obtain ⟨m, Q, hQ, hle, hI⟩ := P.extend P.ambient P.plane_le s hs
  refine ⟨m, Q, hQ, hle, fun f hf => ?_⟩
  suffices ∀ z : ℂ, represented Q.plane (z • f) by simpa only [one_smul] using this 1
  refine Submodule.span_induction (p := fun g _ => ∀ z : ℂ, represented Q.plane (z • g))
    ?_ ?_ ?_ ?_ hf
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact represented_smul ((hQ i).1 ▸ Q.q_mem (.inl i))
        (hI _ ((hi _).mpr (.inl ⟨i, rfl⟩)))
    · exact represented_smul ((hQ i).2 ▸ Q.p_mem (.inl i))
        (hI _ ((hi _).mpr (.inr ⟨i, rfl⟩)))
  · intro z
    exact ⟨0, Q.plane.zero_mem, .of_eq (smul_zero z)⟩
  · intro g u _ _ hg hu z
    rw [smul_add]
    exact represented_add (hg z) (hu z)
  · intro a g _ hg z
    rw [smul_smul]
    exact hg (z * a)

end Axes

end QG.Scalar.Measurements.Laboratory.WorkingPlane

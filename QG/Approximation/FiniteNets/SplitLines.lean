import QG.Approximation.FiniteNets.TameLists

/-! Orthonormalize a finite set of generators in mutually orthogonal real slices, retaining the vacuum as the first nonzero step. -/

noncomputable section
open Filter Set Submodule InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {α : Type} {m : ℕ}

/-- The real form in each summand and orthogonality between summands. -/
structure SplitLines (F : α → Submodule ℝ H.E) : Prop where
  real : ∀ a, ∀ x ∈ F a, ∀ y ∈ F a, conj ⟪x,y⟫_ℂ = ⟪x,y⟫_ℂ
  orthogonal : ∀ a b, a ≠ b → ∀ x ∈ F a, ∀ y ∈ F b, ⟪x,y⟫_ℂ = 0

namespace SplitLines

variable {F : α → Submodule ℝ H.E} (h : SplitLines F)
    {s : Fin m → α} {f : Fin m → H.E}

private theorem real_scalar {c : ℂ} (hc : conj c = c) {a} {x : H.E} (hx : x ∈ F a) :
    c • x ∈ F a := by
  have hr : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hc
  rw [← hr,Complex.coe_smul]
  exact smul_mem _ _ hx

include h in
theorem retain (hf : ∀ i, f i ∈ F (s i)) (i : Fin m) :
    gramSchmidt ℂ f i ∈ F (s i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := eq_sub_of_add_eq (gramSchmidt_def'' ℂ f i).symm
    rw [he]
    apply sub_mem (hf i)
    apply sum_mem
    intro j hj
    have hj' := ih j (Finset.mem_Iio.mp hj)
    by_cases hs : s j = s i
    · rw [hs] at hj'
      refine real_scalar ?_ hj'
      rw [map_div₀,h.real _ _ hj' _ (hf i),map_pow,RCLike.conj_ofReal]
    rw [h.orthogonal _ _ hs _ hj' _ (hf i),zero_div,zero_smul]
    exact zero_mem _

include h in
theorem normed (hf : ∀ i, f i ∈ F (s i)) (i : Fin m) :
    gramSchmidtNormed ℂ f i ∈ F (s i) := by
  unfold gramSchmidtNormed
  exact real_scalar (by rw [map_inv₀,RCLike.conj_ofReal]) (h.retain hf i)

include h in
theorem basis {s : Fin (m+1) → α} {f : Fin (m+1) → H.E}
    (hf : ∀ i, f i ∈ F (s i)) (hu : ‖f 0‖ = 1) :
    ∃ (k : ℕ) (b : Fin k) (a : Fin k → α) (v : Fin k → H.E),
      a b = s 0 ∧ v b = f 0 ∧ Orthonormal ℂ v ∧ (∀ i, v i ∈ F (a i)) ∧
      span ℂ (range f) = span ℂ (range v) := by
  classical
  let w := gramSchmidtNormed ℂ f
  let B := {i : Fin (m+1) | w i ≠ 0}
  let e := (Fintype.equivFin B).symm
  have he : w 0 = f 0 := by
    change gramSchmidtNormed ℂ f ⊥ = f 0
    rw [gramSchmidtNormed,gramSchmidt_bot]
    change (‖f 0‖ : ℂ)⁻¹ • f 0 = f 0
    rw [hu,Complex.ofReal_one,inv_one,one_smul]
  have hz : 0 ∈ B := by
    change w 0 ≠ 0
    rw [he]
    exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let b : B := ⟨0,hz⟩
  let v (i) := w (e i)
  refine ⟨_,e.symm b,fun i => s (e i),v,?_,?_,?_,fun _ => h.normed hf _,?_⟩
  · dsimp only
    rw [e.apply_symm_apply]
  · unfold v
    rw [e.apply_symm_apply]
    exact he
  · exact (gramSchmidtNormed_orthonormal' (𝕜 := ℂ) f).comp e e.injective
  have hs : span ℂ (range w) = span ℂ (range f) :=
    (span_gramSchmidtNormed_range f).trans (span_gramSchmidt ℂ f)
  rw [← hs]
  refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
  · rintro _ ⟨i,rfl⟩
    by_cases hi : w i = 0
    · rw [hi]; exact zero_mem _
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact subset_span ⟨j,congrArg w (congrArg Subtype.val hj)⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨_,rfl⟩

end SplitLines
end QG.Approximation

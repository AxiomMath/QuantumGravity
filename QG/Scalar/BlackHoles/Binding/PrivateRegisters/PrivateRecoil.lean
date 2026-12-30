import QG.Scalar.BlackHoles.Records.Memory.Units
import QG.Recognition.Total

/-! The moment-code Gram lift of an involution of the joint digit and register. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PrivateRecoil

open QG.ScalarModel QG.Recognition
open QG.Scalar.Records (ket_inner)

private theorem lift_on_carrier {K : Hilbert} {X : Type*}
    (F : X → K.E) (P : X → X) (hP : Function.Involutive P)
    (hGram : ∀ a b, ⟪F a, F b⟫_ℂ = ⟪F (P a), F (P b)⟫_ℂ) :
    ∃ U : Unitary K K, Function.Involutive U ∧ (∀ a, U (F a) = F (P a)) ∧
      ∀ v : K.E, (∀ a, ⟪F a, v⟫_ℂ = 0) → U v = v := by
  let R := Submodule.span ℂ (Set.range F)
  let f : X ⊕ Rᗮ → K.E := Sum.elim F Subtype.val
  let p : X ⊕ Rᗮ → X ⊕ Rᗮ := Sum.map P id
  have hp : Function.Involutive p := by
    rintro (a | v)
    · exact congrArg Sum.inl (hP a)
    · rfl
  have hF (a : X) : F a ∈ R := Submodule.subset_span (Set.mem_range_self a)
  have hperp (v : K.E) (hv : ∀ a, ⟪F a, v⟫_ℂ = 0) : v ∈ Rᗮ := by
    have hspan : R ≤ (ℂ ∙ v)ᗮ := Submodule.span_le.mpr (by
      rintro _ ⟨a, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hv a))
    exact (R.mem_orthogonal v).mpr fun u hu =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hu)
  have htotal : Total f := by
    rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top,
      ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have htest (a : X ⊕ Rᗮ) : ⟪f a, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (Set.mem_range_self a))
    have hvR : v ∈ Rᗮ := hperp v (fun a => htest (.inl a))
    exact inner_self_eq_zero.mp (htest (.inr ⟨v, hvR⟩))
  have htotal' : Total (f ∘ p) := by
    rw [totalSpan, Set.range_comp, hp.surjective.range_eq, Set.image_univ]
    exact (totalSpan f).mp htotal
  have hg : Matrix.gram ℂ f = Matrix.gram ℂ (f ∘ p) := by
    apply Matrix.ext
    rintro (a | v) (b | w)
    · exact hGram a b
    · change ⟪F a, (w : K.E)⟫_ℂ = ⟪F (P a), (w : K.E)⟫_ℂ
      rw [Submodule.inner_right_of_mem_orthogonal (hF a) w.property,
        Submodule.inner_right_of_mem_orthogonal (hF (P a)) w.property]
    · change ⟪(v : K.E), F b⟫_ℂ = ⟪(v : K.E), F (P b)⟫_ℂ
      rw [Submodule.inner_left_of_mem_orthogonal (hF b) v.property,
        Submodule.inner_left_of_mem_orthogonal (hF (P b)) v.property]
    · rfl
  obtain ⟨U, hU⟩ := totalEquiv htotal htotal' hg
  have hUU : U.trans U = LinearIsometryEquiv.refl ℂ K.E := by
    apply unitaryOnTotal htotal
    intro a
    change U (U (f a)) = f a
    rw [hU a, Function.comp_apply, hU (p a), Function.comp_apply, hp a]
  exact ⟨U, fun v => DFunLike.congr_fun hUU v,
    fun a => hU (.inl a), fun v hv => hU (.inr ⟨v, hperp v hv⟩)⟩

/-- A single physical involution implements all the prescribed cellwise permutations.
It also fixes the orthogonal complement of the moment-decorated code. -/
theorem exists_unitary {H K : Hilbert} {d : ℕ} {ι : Type*}
    (J : Split H (Dits d) K) (N : ι → ℕ) (M : ι → Type*)
    (Z : ∀ i, M i → Fin (N i) → H.E) (A : ∀ i, M i → M i → ℂ)
    (hAcross : ∀ i k, i ≠ k → ∀ β γ q r, ⟪Z i β q, Z k γ r⟫_ℂ = 0)
    (hWithin : ∀ i β γ q r, ⟪Z i β q, Z i γ r⟫_ℂ = if q = r then A i β γ else 0)
    (W : ∀ i, Equiv.Perm (Fin (N i) × Fin d)) (hW : ∀ i, Function.Involutive (W i)) :
    ∃ U : Unitary K K, Function.Involutive U ∧
      (∀ i β q j, U (J.pair (Z i β q) (ket j)) =
        J.pair (Z i β (W i (q, j)).1) (ket (W i (q, j)).2)) ∧
      ∀ v : K.E, (∀ i β q j, ⟪J.pair (Z i β q) (ket j), v⟫_ℂ = 0) → U v = v := by
  let X := Σ i, M i × (Fin (N i) × Fin d)
  let F : X → K.E := fun a => J.pair (Z a.1 a.2.1 a.2.2.1) (ket a.2.2.2)
  let P : X → X := fun a => ⟨a.1, a.2.1, W a.1 a.2.2⟩
  have hP : Function.Involutive P := by
    rintro ⟨i, β, p⟩
    change (⟨i, β, W i (W i p)⟩ : X) = ⟨i, β, p⟩
    rw [hW i p]
  have hpair (i : ι) (β γ : M i) (p q : Fin (N i) × Fin d) :
      ⟪F ⟨i, β, p⟩, F ⟨i, γ, q⟩⟫_ℂ = if p = q then A i β γ else 0 := by
    change ⟪J.pair (Z i β p.1) (ket p.2), J.pair (Z i γ q.1) (ket q.2)⟫_ℂ = _
    rw [J.inner, hWithin, ket_inner (ι := Fin d) p.2 q.2]
    by_cases hq : p.1 = q.1 <;> by_cases hj : p.2 = q.2 <;> simp [Prod.ext_iff, hq, hj]
  have hGram (a b : X) : ⟪F a, F b⟫_ℂ = ⟪F (P a), F (P b)⟫_ℂ := by
    obtain ⟨i, β, p⟩ := a
    obtain ⟨k, γ, q⟩ := b
    by_cases h : i = k
    · subst k
      change ⟪F ⟨i, β, p⟩, F ⟨i, γ, q⟩⟫_ℂ = ⟪F ⟨i, β, W i p⟩, F ⟨i, γ, W i q⟩⟫_ℂ
      simp only [hpair, Equiv.apply_eq_iff_eq]
    · simp [F, P, J.inner, hAcross i k h]
  obtain ⟨U, hU, hAction, hFixed⟩ := lift_on_carrier F P hP hGram
  exact ⟨U, hU, fun i β q j => hAction ⟨i, β, q, j⟩,
    fun v hv => hFixed v (fun ⟨i, β, q, j⟩ => hv i β q j)⟩

end QG.Scalar.Binding.PrivateRecoil

import QG.Recognition.OldSpan

/-! K4 identifies the extended Gram space with the original Hilbert space.
The new action uses the sign g(-t,0) for a forward wait. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {H : Hilbert} {k : Gram Label} {l : Extension}

/-- End action and all extended columns, prior to forming the joint resolution. -/
structure EndAction (S : System Label H.E hbar) (l : Extension) where
  V : Four → Unitary H H
  law : ∀ a b v, V a (V b v) = V (a + b) v
  strong : ∀ v, Continuous fun a => V a v
  time : ∀ t, V (-t, 0) = S.act (.wait t)
  x : Extended → H.E
  old_eq : ∀ w, x (old w) = S.column w
  gram : ∀ u v, ⟪x u, x v⟫_ℂ = l u v
  disp : ∀ z u, S.act (.disp z) (x u) = x (.inl z :: u)
  shift : ∀ a u, V a (x u) = x (.inr a :: u)

theorem continuousHead (hc : ExtendedContinuous l) (w : Extended) (a : Four) :
    Continuous fun b : Four => l (.inr b :: w) (.inr a :: w) := by
  let f := fun b : Four =>
    (Fin.cons (α := fun _ => Label ⊕ Four) (.inr b) w.get :
      Fin (w.length + 1) → Label ⊕ Four)
  have h : Continuous f := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [f, Fin.cons_zero]; exact continuous_inr
    | succ i => simp only [f, Fin.cons_succ]; exact continuous_const
  simpa only [f, Function.comp_def, List.ofFn_cons, List.ofFn_get] using
    (hc _ _).comp (h.prodMk (continuous_const (y := f a)))

theorem translationLift (L : Kernel Extended) (hc : ExtendedContinuous L.matrix)
    (hr : AllContexts hbar L.matrix) :
    ∃ V : Four → (L.Space ≃ₗᵢ[ℂ] L.Space),
      (∀ a u, V a (L.vector u) = L.vector (.inr a :: u)) ∧
      (∀ a b x, V a (V b x) = V (a + b) x) ∧ ∀ x, Continuous fun a => V a x := by
  have undo (a : Four) (u v : Extended) :
      L.matrix u (.inr a :: .inr (-a) :: v) = L.matrix u v := by
    have h := hr.2 u [] v
    simpa [h.1] using (h.2.2.1 a (-a)).trans (by rw [add_neg_cancel]; exact h.1)
  let V := fun a : Four => L.unitary (List.cons (.inr a)) (hr.1 _)
    (List.cons (.inr (-a))) (undo a)
  have hx (a : Four) (u : Extended) : V a (L.vector u) = L.vector (.inr a :: u) :=
    L.unitary_vector _ _ _ _ _
  refine ⟨V, hx, ?_, L.continuous_orbit (fun a => List.cons (.inr a)) V hx
    (continuousHead hc)⟩
  intro a b x
  have hv : (V b).trans (V a) = V (a + b) := by
    apply unitaryOnTotal L.total
    intro u
    rw [LinearIsometryEquiv.trans_apply, hx, hx, hx]
    apply L.eq_of_inner_vector
    intro w
    simp only [L.inner_vector]
    exact (hr.2 w [] u).2.2.1 a b
  exact DFunLike.congr_fun hv x

theorem extendTranslations (S : System Label H.E hbar) (hs : Total S.column)
    (h : K4 hbar (Matrix.gram ℂ S.column) l) : Nonempty (EndAction S l) := by
  obtain ⟨hl, hold, hc, hr, hd, _⟩ := h
  let L : Kernel Extended := ⟨l, hl⟩
  have hg : Matrix.gram ℂ (L.vector ∘ old) = Matrix.gram ℂ S.column :=
    Matrix.ext fun w u => (L.inner_vector _ _).trans (hold w u)
  obtain ⟨U, hu⟩ := totalEquiv (extendedTotal L hd) hs hg
  obtain ⟨W, hw, ha, hcont⟩ := translationLift L hc hr
  let x := U ∘ L.vector
  let V := fun a => (U.symm.trans (W a)).trans U
  have hxo (w : Words) : x (old w) = S.column w := hu w
  have hx (u v : Extended) : ⟪x u, x v⟫_ℂ = l u v :=
    (U.inner_map_map _ _).trans (L.inner_vector u v)
  have shift (a : Four) (u : Extended) : V a (x u) = x (.inr a :: u) := by
    simp only [V, x, Function.comp_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, hw]
  refine ⟨⟨V, ?_, ?_, ?_, x, hxo, hx, ?_, shift⟩⟩
  · intro a b y
    simp only [V, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, ha]
  · intro y
    exact U.continuous.comp (hcont (U.symm y))
  · intro t
    apply unitaryOnTotal hs
    intro w
    rw [← hxo w, shift, hxo]
    exact hxo (.wait t :: w)
  · intro z u
    let D := S.act (.disp z)
    obtain ⟨y, hy⟩ := D.surjective (x (.inl z :: u))
    change D (x u) = x (.inl z :: u)
    rw [← hy]
    congr 1
    apply eqByTotal hs
    intro w
    have hdw : D (S.column w) = x (.inl z :: old w) := (hxo (.disp z :: w)).symm
    rw [← D.inner_map_map _ y, hdw, hy, hx, hr.1, ← hx, hxo]

theorem zeroFromExtension {S : System Label H.E hbar} (hs : Total S.column)
    (h : K4 hbar k l) (E : EndAction S l) (v : H.E) : S.act (.disp 0) v = v := by
  have he : S.act (.disp 0) = LinearIsometryEquiv.refl ℂ H.E := by
    apply unitaryOnTotal hs
    intro w
    apply eqByTotal hs
    intro u
    change ⟪S.column u, S.act _ (S.column w)⟫_ℂ = ⟪S.column u, S.column w⟫_ℂ
    rw [← E.old_eq w, ← E.old_eq u, E.disp, E.gram, E.gram]
    exact (h.2.2.2.1.2 (old u) [] (old w)).2.1
  exact DFunLike.congr_fun he v

end QG.Recognition

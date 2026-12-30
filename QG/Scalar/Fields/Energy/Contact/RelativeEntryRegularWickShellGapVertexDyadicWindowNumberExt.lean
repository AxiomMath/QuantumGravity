import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

/-! Number blocks determine the bounded physical operator on the full Fock space. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

variable {H : Hilbert}

private theorem wickVertexDyadic_numberSeparation (S : Sectors H) (v : H.E)
    (h : ∀ n, countNumberSector S n v = 0) : v = 0 := by
  apply S.ext
  intro n
  have hw : S.wave n (countNumberSector S n v) =ᵐ[volume] S.wave n v :=
    (ShellObservable.number.spectral_event S {(n : ℝ)}
      (measurableSet_singleton _) n v).mono fun k hk => hk.trans (by simp [ShellObservable.number])
  rw [h n] at hw
  exact hw.symm

/-- No nonzero operator can have all its original Fock number blocks zero. -/
theorem wickVertexDyadic_numberExt (S : Sectors H) (T : Op H)
    (h : ∀ a b : ℕ, (countNumberSector S a).comp (T.comp (countNumberSector S b)) = 0) :
    T = 0 := by
  have hAdj (a : ℕ) (u : H.E) : T.adjoint (countNumberSector S a u) = 0 := by
    apply wickVertexDyadic_numberSeparation S
    intro b
    have ha := congrArg ContinuousLinearMap.adjoint (h a b)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      countNumberSector_adjoint, countNumberSector_adjoint, map_zero,
      ContinuousLinearMap.comp_assoc] at ha
    exact DFunLike.congr_fun ha u
  ext v
  change T v = 0
  apply wickVertexDyadic_numberSeparation S
  intro a
  apply ext_inner_left ℂ
  intro u
  rw [← ContinuousLinearMap.adjoint_inner_left, countNumberSector_adjoint,
    ← ContinuousLinearMap.adjoint_inner_left, hAdj, inner_zero_left, inner_zero_right]

/-- The original adjacent-number pattern of the signed shell survives both
ordered averages on every bounded energy window. -/
theorem wickVertexDyadic_windowNonadjacent {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {a b : ℕ} (h : ¬∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m)) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let A := U + U.adjoint
    let avg (X : Op H) := relativeEntry_countOrderedAverages E Sq wE wSq X
      wickVertexPlateauWindow_integrable
    (countNumberSector S a).comp ((avg A).comp (countNumberSector S b)) = 0 := by
  intro E Sq A avg
  have hRaw : (countNumberSector S a).comp (A.comp (countNumberSector S b)) = 0 := by
    ext v
    apply ext_inner_left ℂ
    intro u
    simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right]
    rw [← ContinuousLinearMap.adjoint_inner_left, countNumberSector_adjoint]
    unfold A
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (U (countNumberSector S a u)) (countNumberSector S b v), hU, hU,
      wickVertexDyadic_windowForm_number, wickVertexDyadic_windowForm_number]
    have h₁ : ¬∃ m : ℕ, a = 2+m ∧ b = 1+m := fun ⟨m, hm⟩ => h ⟨m, Or.inl hm⟩
    have h₂ : ¬∃ m : ℕ, b = 2+m ∧ a = 1+m := fun ⟨m, hm⟩ => h ⟨m, Or.inr hm.symm⟩
    simp [h₁, h₂]
  calc
    _ = avg ((countNumberSector S a).comp (A.comp (countNumberSector S b))) :=
      wickVertexDyadic_numberAverage_compression S c.hbar wE wSq A a b
    _ = 0 := by
      rw [hRaw]
      unfold avg relativeEntry_countOrderedAverages
      rw [relativeEntry_countAverage_zero, relativeEntry_countAverage_zero]

end QG.Scalar.Fields

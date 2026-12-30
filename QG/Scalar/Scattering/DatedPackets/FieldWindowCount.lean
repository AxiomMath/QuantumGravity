import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows

/-! Number and vacuum laws of the physical signed energy-window operators. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

variable {H : Hilbert}

private theorem fieldWindowCount_shell_block {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (a b : ℕ) (hab : ¬((a = b+1 ∧ 0 < b) ∨ (b = a+1 ∧ 0 < a))) :
    let A := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    (orderedCount S a).comp (A.comp (orderedCount S b)) = 0 := by
  have hUp (a b : ℕ) (h : ¬(a = b+1 ∧ 0 < b)) :
      (orderedCount S a).comp (U.comp (orderedCount S b)) = 0 := by
    have hNot : ¬∃ m : ℕ, a = 2+m ∧ b = 1+m := by
      rintro ⟨m, ha, hb⟩
      exact h ⟨by omega, by omega⟩
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right]
    rw [← orderedCount_adjoint S a, ContinuousLinearMap.adjoint_inner_right, hU]
    have hForm := wickVertexDyadic_windowForm_number C c R ρ s ℓ I S cap F D a b u v
    simpa only [orderedCount, countNumberSector, dite_eq_right hNot] using hForm
  have ha := hUp a b (fun h => hab (Or.inl h))
  have hb := congrArg ContinuousLinearMap.adjoint (hUp b a (fun h => hab (Or.inr h)))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    orderedCount_adjoint, orderedCount_adjoint, map_zero,
    ContinuousLinearMap.comp_assoc] at hb
  have hZero : (orderedCount S a).comp ((U + U.adjoint).comp (orderedCount S b)) = 0 := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ha, hb, add_zero]
  exact wickVertexDyadic_projectedShell_radialBlock S c.hbar wE wSq
    ShellObservable.number ShellObservable.number (measurableSet_singleton (a : ℝ))
    (measurableSet_singleton (b : ℝ)) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    _ hZero

/-- The projected upward window and its adjoint shift the number cutoff by
at most one, and both vacuum blocks vanish. -/
theorem fieldWindowCount_shell {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let A := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    (∀ r (u : H.E), u ∈ orderedLow S r → A u ∈ orderedLow S (r+1)) ∧
    (∀ u : H.E, orderedCount S 0 (A u) = 0) ∧ A S.vac = 0 := by
  intro A
  have hBlock (a b : ℕ) (hab : ¬((a = b+1 ∧ 0 < b) ∨ (b = a+1 ∧ 0 < a)))
      (u : H.E) : orderedCount S a (A (orderedCount S b u)) = 0 := by
    have h := fieldWindowCount_shell_block C c R ρ s ℓ I S cap F D wE wSq U hU a b hab
    exact DFunLike.congr_fun h u
  refine ⟨?_, ?_, ?_⟩
  · intro r u hu a ha
    rw [← orderedLow_sum S hu, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' := Finset.mem_range.mp hb
    exact hBlock a b (by omega) u
  · intro u
    let L := (orderedCount S 0).comp A
    have hs := L.hasSum (wickVertexDyadic_numberSector_sum S u)
    have hz : HasSum (fun b : ℕ => L (orderedCount S b u)) 0 := by
      refine hasSum_zero.congr_fun fun b => ?_
      exact hBlock 0 b (by omega) u
    exact hs.unique hz
  · have hVac : orderedCount S 0 S.vac = S.vac := by
      rw [← orderedPower_zero S 0]
      exact orderedCount_power S 0 0
    have hz : HasSum (fun a : ℕ => orderedCount S a (A S.vac)) 0 := by
      refine hasSum_zero.congr_fun fun a => ?_
      rw [← hVac]
      exact hBlock a 0 (by omega) S.vac
    exact (wickVertexDyadic_numberSector_sum S _).unique hz

/-- The count laws apply to each bounded generator of the literal
square-block colour prefix. -/
theorem fieldWindowCount_prefix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (C₁ C₂ : ℝ) (i : Fin 2) (U : ℕ → ℕ → Op H) :
    let s (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let T (j n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/s n) (C₂/(s n)^2)
      (U j n + (U j n).adjoint)
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, T j n
    (∀ j n u v, ⟪u, U j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (s n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
    (∀ M j r (u : H.E), u ∈ orderedLow S r → A M j u ∈ orderedLow S (r+1)) ∧
    (∀ M j (u : H.E), orderedCount S 0 (A M j u) = 0) ∧ (∀ M j, A M j S.vac = 0) := by
  intro s ℓ D T A hU
  have hT (j n : ℕ) :
      (∀ r (u : H.E), u ∈ orderedLow S r → T j n u ∈ orderedLow S (r+1)) ∧
      (∀ u : H.E, orderedCount S 0 (T j n u) = 0) ∧ T j n S.vac = 0 :=
    fieldWindowCount_shell C c R ρ (s n) (ℓ n) (I n) S (cap n) (F n) (D j)
      (C₁/s n) (C₂/(s n)^2) (U j n) (hU j n)
  refine ⟨?_, ?_, ?_⟩
  · intro M j r u hu
    dsimp only [A]
    rw [sum_apply]
    exact Submodule.sum_mem _ fun n _ => (hT j n).1 r u hu
  · intro M j u
    dsimp only [A]
    rw [sum_apply, map_sum]
    exact Finset.sum_eq_zero fun n _ => (hT j n).2.1 u
  · intro M j
    dsimp only [A]
    rw [sum_apply]
    exact Finset.sum_eq_zero fun n _ => (hT j n).2.2

end QG.Scalar.Scattering

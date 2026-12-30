import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

/-! Compatibility with the original fixed-sector ordered shell. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_numberWindow_commutes from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option maxHeartbeats 650000 in
/-- The full Fock energy-window shell has precisely the compressed
ordered fixed-sector shell in either direction of every adjacent
number block. The raw fixed-sector matrix form uses the original
cosine series and the same coefficient normalization. -/
theorem wickVertexDyadic_windowSectorCompare {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (m : ℕ) (wE wSq : ℝ)
    (U B : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (hB : ∀ u v,
      let W (u v : H.E) := ∑ t : WickVertexShellIndex I, ∑' n,
        wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v
      ⟪u, B v⟫_ℂ = W u v + conj (W v u)) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let Q := E.P (Iic D)
    let A := U + U.adjoint
    let avg (X : Op H) := relativeEntry_countOrderedAverages E Sq wE wSq X
      wickVertexPlateauWindow_integrable
    ∀ (a b : ℕ), (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
      (countNumberSector S a).comp ((avg A).comp (countNumberSector S b)) =
        (countNumberSector S a).comp ((Q.comp ((avg B).comp Q)).comp (countNumberSector S b)) := by
  intro E Sq Q A avg a b h
  let P (n : ℕ) := countNumberSector S n
  have hQ : Q.adjoint = Q := E.symm _ measurableSet_Iic
  let W (u v : H.E) := ∑ t : WickVertexShellIndex I, ∑' n,
    wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v
  have hAdj (u v : H.E) : ⟪u, A v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v +
        conj (wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D v u) := by
    unfold A
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (U u) v, hU, hU]
  have hWUp (u v : H.E) : W (Q (P (2+m) u)) (Q (P (1+m) v)) = W (Q u) (Q v) := by
    unfold W
    simp_rw [show Q = (S.fock c.hbar).energy.P (Iic D) from rfl, P,
      wickVertexDyadic_numberWindow_commutes, wickVertexDyadic_shellContact_number]
    simp
  have hWDown (u v : H.E) : W (Q (P (1+m) u)) (Q (P (2+m) v)) = 0 := by
    unfold W
    simp_rw [show Q = (S.fock c.hbar).energy.P (Iic D) from rfl, P,
      wickVertexDyadic_numberWindow_commutes, wickVertexDyadic_shellContact_number]
    simp
  have hUp (u v : H.E) :
      wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D (P (2+m) u) (P (1+m) v) =
        W (Q u) (Q v) := by
    dsimp only [P]
    rw [wickVertexDyadic_windowForm_number]
    have hYes : ∃ k : ℕ, 2+m = 2+k ∧ 1+m = 1+k := ⟨m, rfl, rfl⟩
    rw [dite_eq_left hYes]
    have hM : hYes.choose = m := by
      have hh := hYes.choose_spec.1
      omega
    rw [hM]
  have hDown (u v : H.E) :
      wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D (P (1+m) u) (P (2+m) v) = 0 := by
    dsimp only [P]
    rw [wickVertexDyadic_windowForm_number, dite_eq_right]
    rintro ⟨k, e, f⟩
    omega
  have hRaw : (P a).comp (A.comp (P b)) = (P a).comp ((Q.comp (B.comp Q)).comp (P b)) := by
    ext v
    apply ext_inner_left ℂ
    intro u
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (P a), ← ContinuousLinearMap.adjoint_inner_left (P a),
      countNumberSector_adjoint, ← ContinuousLinearMap.adjoint_inner_left Q, hQ, hAdj, hB]
    change _ = W (Q (P a u)) (Q (P b v)) + conj (W (Q (P b v)) (Q (P a u)))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hUp, hDown, hWUp, hWDown]
    · rw [hUp, hDown, hWUp, hWDown]
  calc
    _ = avg ((P a).comp (A.comp (P b))) :=
      wickVertexDyadic_numberAverage_compression S c.hbar wE wSq A a b
    _ = avg ((P a).comp ((Q.comp (B.comp Q)).comp (P b))) := congrArg avg hRaw
    _ = (P a).comp ((avg (Q.comp (B.comp Q))).comp (P b)) :=
      (wickVertexDyadic_numberAverage_compression S c.hbar wE wSq (Q.comp (B.comp Q)) a b).symm
    _ = _ := by
      have hAvg : Q.comp ((avg B).comp Q) = avg (Q.comp (B.comp Q)) :=
        wickVertexDyadic_windowAverage_compression S c.hbar wE wSq B
          measurableSet_Iic measurableSet_Iic
      rw [← hAvg]

end QG.Scalar.Fields

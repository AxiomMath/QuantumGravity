import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStep

/-! The ordered split and join paths in the marked momentum charts. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Fields

private theorem mark_cis_chain (r s : ℝ) (X Y u : ℂ) :
    cis s * (Y * (cis r * (X * u))) = cis (r+s) * (X*Y*u) := by
  have h : cis r * cis s = cis (r+s) := by
    simp only [cis,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [← h]
  ring

private def reverseArrow (reverse : Bool) (X : SoftMarkArrow) : SoftMarkArrow :=
  if reverse then { X with reverse := !X.reverse } else X

private theorem reverseArrow_value (reverse : Bool) (X : SoftMarkArrow) (c : Constants)
    (D : RareGapCut) (j : ℕ) (z : Space3 × Space3) :
    (reverseArrow reverse X).value c D j 1 z =
      X.value c D j 1 (if reverse then z.swap else z) := by
  cases reverse
  · rfl
  · cases h : X.reverse <;> simp [reverseArrow,SoftMarkArrow.value,h]

private theorem mark_daughters_vec (q : Shell 2) (p : Space3) :
    fastTreeDaughters q p = ![p,q 0-p,q 1] := by
  funext i
  fin_cases i <;> rfl

private def crossDaughters (reverse : Bool) (q : Shell 2) (p : Space3) : Shell 3 :=
  if reverse then ![q 1,p,q 0-p] else ![p,q 1,q 0-p]

private theorem crossDaughters_incident (reverse : Bool) (q : Shell 2) (p : Space3) :
    fastTreeIncident (crossDaughters reverse q p) = softMarkInput true q p := by
  cases reverse
  · rfl
  · funext i
    fin_cases i
    · exact add_comm _ _
    · rfl

private theorem mark_perm_cases (τ : Equiv.Perm (Fin 3)) :
    (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨
    (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) ∨
    (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) ∨
    (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) ∨
    (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨
    (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) := by
  have h : ∀ a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d →
      (a = 0 ∧ b = 1 ∧ d = 2) ∨ (a = 1 ∧ b = 0 ∧ d = 2) ∨
      (a = 0 ∧ b = 2 ∧ d = 1) ∨ (a = 2 ∧ b = 0 ∧ d = 1) ∨
      (a = 1 ∧ b = 2 ∧ d = 0) ∨ (a = 2 ∧ b = 1 ∧ d = 0) := by decide
  exact h _ _ _ (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
    (τ.injective.ne (by decide))

/-- Rejoining the original daughters is supported on the input label.
All other orders give the crossed contraction, with the corresponding slot order. -/
theorem softMark_cross (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (r s : ℕ → ℝ) (U : ℕ → Sector 2) (i : Spins 2) (σ : Equiv.Perm (Fin 2))
    (τ : Equiv.Perm (Fin 3)) :
    let W := softMarkJoin c D Y s (softMarkPerm τ (softMarkSplit c D X r (softMarkStart U i σ)))
    (∀ j q, (∀ π : Equiv.Perm (Fin 2), U j (q ∘ π) i = 0) → W j q = 0) ∨
      ∃ X' Y', W = softMarkContraction true c D X' Y' r s U i σ := by
  intro W
  have same (hτ : ∀ q p, fastTreeIncident (fastTreeDaughters q p ∘ τ) = q) :
      ∀ j q, (∀ π : Equiv.Perm (Fin 2), U j (q ∘ π) i = 0) → W j q = 0 := by
    intro j q hq
    simp [W,softMarkJoin,softMarkPerm,softMarkSplit,softMarkStart,hτ,hq σ]
  have crossed (swapSplit swapJoin : Bool)
      (hτ : ∀ (q : Shell 2) (p : Space3),
        fastTreeDaughters q (if swapJoin then q 0-p else p) ∘ τ =
          crossDaughters swapSplit q p) :
      W = softMarkContraction true c D (reverseArrow swapSplit X) (reverseArrow swapJoin Y)
        r s U i σ := by
    funext j q
    let G (p : Space3) := cis (s j * (‖q 0‖ - (‖p‖ + ‖q 0-p‖))) *
      (Y.value c D j 1 (p,q 0-p) *
        softMarkSplit c D X r (softMarkStart U i σ) j (fastTreeDaughters q p ∘ τ))
    have hChange : (∫ p, G p) = ∫ p, G (if swapJoin then q 0-p else p) := by
      cases swapJoin
      · rfl
      · exact (((volume : Measure Space3).measurePreserving_sub_left (q 0)).integral_comp
          ((Homeomorph.subLeft (q 0)).toMeasurableEquiv.measurableEmbedding) G).symm
    change (∫ p, G p) = _
    rw [hChange]
    unfold softMarkContraction
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp only [G]
    rw [hτ]
    simp only [softMarkSplit,softMarkStart,crossDaughters_incident,softMarkProduct,reverseArrow_value]
    have hSub : q 0 - (q 0-p) = p := by abel
    cases swapSplit <;> cases swapJoin <;>
      simp [crossDaughters,softMarkAngle,softMarkPair,hSub,add_comm (q 1) p,
        add_comm ‖q 1‖ ‖p‖,add_comm ‖q 0-p‖ ‖p‖,mark_cis_chain]
  rcases mark_perm_cases τ with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · left
    apply same
    intro q p
    funext k
    fin_cases k
    · change (fastTreeDaughters q p) (τ 0) + (fastTreeDaughters q p) (τ 1) = q 0
      rw [h0,h1,mark_daughters_vec]
      change p + (q 0-p) = q 0
      abel
    · change (fastTreeDaughters q p) (τ 2) = q 1
      rw [h2]
      rfl
  · left
    apply same
    intro q p
    funext k
    fin_cases k
    · change (fastTreeDaughters q p) (τ 0) + (fastTreeDaughters q p) (τ 1) = q 0
      rw [h0,h1,mark_daughters_vec]
      change q 0-p+p = q 0
      abel
    · change (fastTreeDaughters q p) (τ 2) = q 1
      rw [h2]
      rfl
  · refine Or.inr ⟨X,Y,crossed false false ?_⟩
    intro q p
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2]
  · refine Or.inr ⟨reverseArrow true X,Y,crossed true false ?_⟩
    intro q p
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2]
  · refine Or.inr ⟨X,reverseArrow true Y,crossed false true ?_⟩
    intro q p
    have hSub : q 0 - (q 0-p) = p := by abel
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2,hSub]
  · refine Or.inr ⟨reverseArrow true X,reverseArrow true Y,crossed true true ?_⟩
    intro q p
    have hSub : q 0 - (q 0-p) = p := by abel
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2,hSub]

/-- The join followed by a split through the one-leg sector gives the sum contraction. -/
theorem softMark_sum (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (r s : ℕ → ℝ) (U : ℕ → Sector 2) (i : Spins 2) (σ : Equiv.Perm (Fin 2))
    (τ : Equiv.Perm (Fin 1)) :
    softMarkSplit c D Y s (softMarkPerm τ (softMarkJoin c D X r (softMarkStart U i σ))) =
      softMarkContraction false c D X Y r s U i σ := by
  have hτ : τ = Equiv.refl (Fin 1) := Equiv.ext fun _ => Subsingleton.elim _ _
  subst τ
  have hInput (q : Shell 2) (p : Space3) :
      fastTreeDaughters (fastTreeIncident q) p = softMarkInput false q p := by
    funext k
    fin_cases k <;> rfl
  funext j q
  simp only [softMarkSplit,softMarkPerm,Equiv.coe_refl,Function.comp_id,softMarkJoin]
  rw [← integral_const_mul, ← integral_const_mul]
  unfold softMarkContraction
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [hInput]
  exact mark_cis_chain
    (r j * (‖q 0 + q 1‖ - (‖p‖ + ‖q 0 + q 1 - p‖)))
    (s j * (‖q 0‖ + ‖q 1‖ - ‖q 0 + q 1‖))
    (X.value c D j 1 (p,q 0 + q 1 - p)) (Y.value c D j 1 (q 0,q 1))
    (U j (softMarkInput false q p ∘ σ) i)

end QG.Scalar.Scattering

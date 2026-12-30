import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! Cutting an ordered insertion on both sides by the same moving gate. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

variable {H : Hilbert}

/-- The two-sided mass window of an insertion has an ordered quadratic
expansion on the common energy domain. The left and right graph prices use
the respective input orders of the literal operator composition. -/
theorem movingCore_ordered_sandwich {E : Spectrum H}
    (T U T₀ T₁ T₂ U₀ U₁ U₂ : Module.End ℂ (movingEnergyCore E))
    {m k l n : ℕ} {ε a b ar br B D : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (har : 0 ≤ ar) (hbr : 0 ≤ br) (hB : 0 ≤ B)
    (hT₀ : movingCoreBound T₀ m k a) (hT₁ : movingCoreBound T₁ m k a)
    (hT₂ : movingCoreBound T₂ m k a)
    (hT₀' : movingCoreBound T₀ l n a) (hT₁' : movingCoreBound T₁ l n a)
    (hT₂' : movingCoreBound T₂ l n a) (hT' : movingCoreBound T l n D)
    (hU₀ : movingCoreBound U₀ k l b) (hU₁ : movingCoreBound U₁ k l b)
    (hU₂ : movingCoreBound U₂ k l b) (hU : movingCoreBound U k l B)
    (hTr : movingCoreBound (T - (T₀ + (ε : ℂ) • T₁ + (ε : ℂ)^2 • T₂))
      m k (ar*ε^3))
    (hTr' : movingCoreBound (T - (T₀ + (ε : ℂ) • T₁ + (ε : ℂ)^2 • T₂))
      l n (ar*ε^3))
    (hUr : movingCoreBound (U - (U₀ + (ε : ℂ) • U₁ + (ε : ℂ)^2 • U₂))
      k l (br*ε^3)) :
    let S₀ := T₀*U₀*T₀
    let S₁ := T₀*U₀*T₁ + T₀*U₁*T₀ + T₁*U₀*T₀
    let S₂ := T₀*U₀*T₂ + T₀*U₁*T₁ + T₀*U₂*T₀ +
      T₁*U₀*T₁ + T₁*U₁*T₀ + T₂*U₀*T₀
    movingCoreBound (T*U*T - (S₀ + (ε : ℂ) • S₁ + (ε : ℂ)^2 • S₂))
      m n ((ar*(B*D) + 3*a*(br*D + 3*b*ar + 3*b*a) + 9*a*b*a) * ε^3) := by
  let R₀ := U₀*T₀
  let R₁ := U₀*T₁+U₁*T₀
  let R₂ := U₀*T₂+U₁*T₁+U₂*T₀
  have hR := movingCore_ordered_product U T U₀ U₁ U₂ T₀ T₁ T₂ hε hb ha hbr
    hU₀ hU₁ hU₂ hT₁' hT₂' hT' hUr hTr'
  have hR₁ : movingCoreBound R₁ k n (3*b*a) :=
    movingCoreBound_mono (by nlinarith [mul_nonneg hb ha])
      (movingCoreBound_add (movingCoreBound_mul hb hU₀ hT₁') (movingCoreBound_mul hb hU₁ hT₀'))
  have hR₂ : movingCoreBound R₂ k n (3*b*a) :=
    movingCoreBound_mono (le_of_eq (by ring))
      (movingCoreBound_add
        (movingCoreBound_add (movingCoreBound_mul hb hU₀ hT₂') (movingCoreBound_mul hb hU₁ hT₁'))
        (movingCoreBound_mul hb hU₂ hT₀'))
  have hTR := movingCore_ordered_product T (U*T) T₀ T₁ T₂ R₀ R₁ R₂ hε
    ha (mul_nonneg (mul_nonneg (by norm_num) hb) ha) har
    hT₀ hT₁ hT₂ hR₁ hR₂ (movingCoreBound_mul hB hU hT') hTr hR
  dsimp only
  have hS₁ : T₀*R₁ + T₁*R₀ = T₀*U₀*T₁ + T₀*U₁*T₀ + T₁*U₀*T₀ := by
    simp only [R₁,R₀]
    noncomm_ring
  have hS₂ : T₀*R₂ + T₁*R₁ + T₂*R₀ =
      T₀*U₀*T₂ + T₀*U₁*T₁ + T₀*U₂*T₀ + T₁*U₀*T₁ + T₁*U₁*T₀ + T₂*U₀*T₀ := by
    simp only [R₂,R₁,R₀]
    noncomm_ring
  rw [hS₁,hS₂] at hTR
  rw [mul_assoc T U T, mul_assoc T₀ U₀ T₀]
  apply movingCoreBound_mono _ hTR
  exact le_of_eq (by ring)

end QG.Scalar.Fields

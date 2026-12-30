import QG.Approximation.Regulators.PolynomialInsertion

/-! Right-to-left iteration on moving inputs. The same estimate applies to every suffix and to the empty word. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s : ℕ} {hbar R : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U

def productOrder (u : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | k+1, p => productOrder u k (stepOrder u p)

theorem le_productOrder (u k p : ℕ) (hu : 1 ≤ u) : p ≤ productOrder u k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    exact ((Nat.le_add_right p u).trans (stepOrder_le p hu).1).trans (ih (stepOrder u p))

theorem polynomial_products (w u k p : ℕ) (hu : 1 ≤ u) (C : ℝ) (D : ℕ → ℝ) (hr : 0 ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {δ T V E F}, CloseEnergy b w u C D δ T V E F →
      ∀ (B : Resolution g s) (l : List ProductLetter), l.length ≤ k → BoundedProduct B R l →
      ∀ {x y Y}, InPower b (productOrder u k p) y Y →
        InPower b (productOrder u k p) (x-y) (δ * Y) →
        ∃ z t, productGraph hh B U E l x z ∧ productGraph hh B U F l y t ∧
          InPower b p t (K * Y) ∧ InPower b p (z-t) (K * δ * Y) := by
  induction k generalizing p with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro δ T V E F h B l hl _ x y Y hy hx
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl),one_mul,one_mul]
    exact ⟨x,y,rfl,rfl,hy,hx⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := polynomial_step hh U w u p hu C D hr
    obtain ⟨I,hI,hi⟩ := polynomial_insertion hh U w u p hu C D R
    obtain ⟨K,hK,hk⟩ := ih (stepOrder u p)
    let M := max 1 ((A+I)*K)
    have hm : 1 ≤ M := le_max_left _ _
    have h₁ : (A+I)*K ≤ M := le_max_right _ _
    have h₂ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hI.le)
      (zero_le_one.trans hK)).trans h₁
    refine ⟨M,hm,?_⟩
    intro δ T V E F h B l hl hb x y Y hy hx
    have hδ := h.error.nonneg
    have hY := hy.nonneg
    cases l with
    | nil =>
      have hp := le_productOrder u (k+1) p hu
      exact ⟨x,y,rfl,rfl,(hy.weaken hp).mono (le_mul_of_one_le_left hY hm),
        (hx.weaken hp).mono (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hδ hm) hY)⟩
    | cons e l =>
      have he := hb e List.mem_cons_self
      obtain ⟨z,t,hz,ht,ht',hd⟩ := hk h B l (Nat.le_of_succ_le_succ hl)
        (fun j hj => hb _ (List.mem_cons_of_mem e hj)) hy hx
      obtain ⟨v,hv,hv'⟩ := ha h.old B e he ht'
      obtain ⟨q,hq,hq'⟩ := hi h B e he ht' hv
      obtain ⟨r,hr,hr'⟩ := ha h.new B e he hd
      have hs := productStep_add hr hq
      rw [sub_add_cancel] at hs
      refine ⟨r+q,v,⟨z,hz,hs⟩,⟨t,ht,hv⟩,hv'.mono ?_,?_⟩
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂ hY
      rw [add_sub_assoc]
      apply (hr'.add hq').mono
      exact (show A * (K * δ * Y) + I * δ * (K * Y) = (A+I) * K * δ * Y by ring).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hδ) hY)

end QG.Approximation

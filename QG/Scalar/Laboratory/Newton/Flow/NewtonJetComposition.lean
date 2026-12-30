import QG.Scalar.Laboratory.Newton.Flow.NewtonJets

/-! Strong derivative bounds under nonlinear and bounded linear composition. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory.NewtonJets

set_option autoImplicit false

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {x : E} {C D : ℝ}

/-- The nonlinear composition estimate uses the same bound for every
derivative order up to `k`. -/
theorem comp {f : E → F} {g : F → G}
    (hg : NewtonJets k (f x) g D) (hf : NewtonJets k x f C) :
    NewtonJets k x (g ∘ f) ((k.factorial : ℝ)*D*(max 1 C)^k) := by
  refine ⟨hg.smooth.comp hf.smooth, fun i hi => ?_⟩
  have hOne : 1 ≤ max 1 C := le_max_left _ _
  have hInner (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ (max 1 C)^j :=
    (hf.bound j (hji.trans hi)).trans
      ((le_max_right _ _).trans (le_self_pow₀ hOne (Nat.ne_of_gt hj)))
  calc
    _ ≤ (i.factorial : ℝ)*D*(max 1 C)^i :=
      norm_iteratedFDeriv_comp_le hg.smooth hf.smooth (by simp : (i : ℕ∞ω) ≤ ∞) x
        (fun j hj => hg.bound j (hj.trans hi)) hInner
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hg.nonneg)
      (pow_le_pow_right₀ hOne hi) (pow_nonneg (zero_le_one.trans hOne) _)
      (mul_nonneg (Nat.cast_nonneg _) hg.nonneg)

/-- Linear precomposition contributes only the powers of its operator norm. -/
theorem comp_linear {f : F → G} (L : E →L[ℝ] F) (h : NewtonJets k (L x) f C) :
    NewtonJets k x (f ∘ L) (C*(max 1 ‖L‖)^k) := by
  refine ⟨h.smooth.comp_continuousLinearMap, fun i hi => ?_⟩
  rw [L.iteratedFDeriv_comp_right (contDiff_infty.mp h.smooth i) x le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖^i := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ i f (L x)).norm_compContinuousLinearMap_le (fun _ => L)
    _ ≤ _ := mul_le_mul (h.bound i hi)
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi))
      (pow_nonneg (norm_nonneg _) _) h.nonneg

end QG.Scalar.Laboratory.NewtonJets

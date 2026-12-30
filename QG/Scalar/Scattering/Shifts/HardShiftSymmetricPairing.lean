import QG.Scalar.Scattering.Collision.Angular.PairHardLeading

/-! Pairing a fully symmetric test with the insertion of the separate
marked coordinate. The symmetrization can be removed inside the pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private theorem sectorContraction_integrable {n : ℕ} {v w : Sector n}
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume)
    (hw : ∀ i, MemLp (fun k => w k i) 2 volume) :
    Integrable (fun k => ∑ i, conj (v k i) * w k i) := by
  exact integrable_finsetSum _ fun i _ => (hv i).star.integrable_mul (hw i)

theorem sectorInner_symmetrize_right {n : ℕ} {v w : Sector n}
    (hv : SymmetricSector v) (hw : ∀ i, MemLp (fun k => w k i) 2 volume) :
    sectorInner v (symmetrize w) = sectorInner v w := by
  let f (σ : Equiv.Perm (Fin n)) (k : Shell n) :=
    ∑ i : Spins n, conj (v k i) * w (k ∘ σ) (i ∘ σ)
  have hf (σ : Equiv.Perm (Fin n)) : Integrable (f σ) :=
    sectorContraction_integrable hv.1
      (fun i => (hw (i ∘ σ)).comp_measurePreserving (Boson.shell_perm_preserving σ))
  have hInt (σ : Equiv.Perm (Fin n)) : (∫ k, f σ k) = sectorInner v w := by
    have hσ : MeasurePreserving (shellPermHomeomorph σ) volume volume := by
      have he : (shellPermHomeomorph σ : Shell n → Shell n) = fun k => k ∘ σ :=
        funext (shellPermHomeomorph_apply σ)
      rw [he]
      exact Boson.shell_perm_preserving σ
    have hR : sectorInner v w =
        ∫ k : Shell n, ∑ i : Spins n, conj (v (k ∘ σ) i) * w (k ∘ σ) i := by
      unfold sectorInner
      simpa only [shellPermHomeomorph_apply] using
        (hσ.integral_comp (shellPermHomeomorph σ).measurableEmbedding
          (fun k => ∑ i : Spins n, conj (v k i) * w k i)).symm
    rw [hR]
    apply integral_congr_ae
    filter_upwards [hv.2.1 σ] with k hk
    simp only [f]
    let e : Spins n ≃ Spins n := Equiv.arrowCongr σ.symm (Equiv.refl _)
    calc
      _ = (∑ i : Spins n, conj (v (k ∘ σ) (i ∘ σ)) * w (k ∘ σ) (i ∘ σ)) :=
        Finset.sum_congr rfl fun i _ => by rw [hk i]
      _ = _ := Equiv.sum_comp e (fun i => conj (v (k ∘ σ) i) * w (k ∘ σ) i)
  have h (k : Shell n) : (∑ i, conj (v k i) * symmetrize w k i) =
      (∑ σ : Equiv.Perm (Fin n), f σ k) / (n.factorial : ℂ) := by
    simp only [symmetrize, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [sectorInner, integral_congr_ae (Eventually.of_forall h), integral_div,
    integral_finsetSum _ (fun σ _ => hf σ)]
  simp only [hInt, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

theorem sectorInner_const_smul_right {n : ℕ} (v w : Sector n) (a : ℂ) :
    sectorInner v (a • w) = a * sectorInner v w := by
  simp only [sectorInner, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, integral_const_mul]

end QG.Scalar.Scattering

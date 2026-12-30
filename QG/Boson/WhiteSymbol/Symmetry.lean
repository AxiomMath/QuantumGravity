import QG.Boson.PlaneSquare

/-! Permuting momenta and components on the cubic momentum plane. -/

noncomputable section
open MeasureTheory

namespace QG.Boson.WhiteSymbol
open ScalarModel

def rotate (K : Shell 3 → Spins 3 → ℂ) (σ : Equiv.Perm (Fin 3))
    (k : Shell 3) (a : Spins 3) : ℂ :=
  K (k ∘ σ) (a ∘ σ)

theorem measurable_rotate {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ a, Measurable (fun k => K k a)) (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :
    Measurable (fun k => rotate K σ k a) :=
  (hK (a ∘ σ)).comp (Measurable.of_eval fun j => measurable_pi_apply (σ j))

theorem rotate_bound {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
    (hK : ∀ k a i, ‖K k a‖ ≤ M (k i)) (σ : Equiv.Perm (Fin 3))
    (k : Shell 3) (a : Spins 3) (i : Fin 3) : ‖rotate K σ k a‖ ≤ M (k i) := by
  simpa only [rotate, Function.comp_apply, Equiv.apply_symm_apply] using
    hK (k ∘ σ) (a ∘ σ) (σ.symm i)

def average (K : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), rotate K σ k a

theorem measurable_average {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ a, Measurable (fun k => K k a)) (a : Spins 3) :
    Measurable (fun k => average K k a) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun σ _ => measurable_rotate hK σ a)

theorem average_invariant (K : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3)
    (σ : Equiv.Perm (Fin 3)) : average K (k ∘ σ) (a ∘ σ) = average K k a := by
  unfold average
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin 3) => rotate K τ k a)

theorem average_bound {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
    (hK : ∀ k a i, ‖K k a‖ ≤ M (k i)) (k : Shell 3) (a : Spins 3) (i : Fin 3) :
    ‖average K k a‖ ≤ M (k i) := by
  have h : ‖∑ σ : Equiv.Perm (Fin 3), rotate K σ k a‖ ≤ 6 * M (k i) := by
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin 3), ‖rotate K σ k a‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 3), M (k i) :=
        Finset.sum_le_sum fun σ _ => rotate_bound hK σ k a i
      _ = _ := by norm_num [Fintype.card_perm]
  simp only [average, norm_mul]
  rw [show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num [norm_div]]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

private def permutePlane (σ : Equiv.Perm (Fin 3)) (p : Space3 × Space3) :
    Space3 × Space3 :=
  (planeTriple p (σ 0), planeTriple p (σ 1))

private theorem planeTriple_permute (σ : Equiv.Perm (Fin 3)) (p : Space3 × Space3) :
    planeTriple (permutePlane σ p) = planeTriple p ∘ σ := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · let k := planeTriple p
    have hz : ∑ i, k i = 0 := by
      simp only [Fin.sum_univ_three]
      change p.1 + p.2 + (-p.1 - p.2) = 0
      abel
    have hs := (Equiv.sum_comp σ k).trans hz
    rw [Fin.sum_univ_three] at hs
    change -k (σ 0) - k (σ 1) = k (σ 2)
    calc
      _ = -(k (σ 0) + k (σ 1)) := by abel
      _ = _ := by
        apply (neg_eq_iff_add_eq_zero).2
        exact hs

private def relabel (σ : Equiv.Perm (Fin 3)) : Spins 3 ≃ Spins 3 where
  toFun a := a ∘ σ
  invFun a := a ∘ σ.symm
  left_inv a := by funext j; simp
  right_inv a := by funext j; simp

private theorem spinTriple_slots (K : Shell 3 → Spins 3 → ℂ) (F : Fin 3 → Amp)
    (a : Spins 3) (p : Space3 × Space3) :
    spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2) p =
      K (planeTriple p) a * ∏ j, F j (planeTriple p j) (a j) := by
  simp only [spinTriple, Fin.prod_univ_three, mul_assoc]
  rfl

private theorem rotated_spinTriple (K : Shell 3 → Spins 3 → ℂ) (F : Fin 3 → Amp)
    (a : Spins 3) (σ : Equiv.Perm (Fin 3)) (p : Space3 × Space3) :
    spinTriple (a 0) (a 1) (a 2) (fun k => rotate K σ k a)
      (F (σ.symm 0)) (F (σ.symm 1)) (F (σ.symm 2)) p =
    spinTriple ((a ∘ σ) 0) ((a ∘ σ) 1) ((a ∘ σ) 2) (fun k => K k (a ∘ σ))
      (F 0) (F 1) (F 2) (permutePlane σ p) := by
  change spinTriple (a 0) (a 1) (a 2) (fun k => rotate K σ k a)
    ((F ∘ σ.symm) 0) ((F ∘ σ.symm) 1) ((F ∘ σ.symm) 2) p = _
  rw [spinTriple_slots, spinTriple_slots, planeTriple_permute]
  unfold rotate
  congr 1
  exact (Fintype.prod_equiv σ.symm
    (fun j => F (σ.symm j) (planeTriple p j) (a j))
    (fun j => F j ((planeTriple p ∘ σ) j) ((a ∘ σ) j))
    (fun j => by simp))

private theorem integral_comp_permutePlane {G : Space3 × Space3 → ℂ}
    (hG : Integrable G) (σ : Equiv.Perm (Fin 3)) :
    (∫ p, G (permutePlane σ p)) = ∫ p, G p := by
  have hp : MeasurePreserving (permutePlane σ) volume volume := plane_permute σ
  have h := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hG.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.symm

theorem integral_spinSum_rotate (K : Shell 3 → Spins 3 → ℂ) (F : Fin 3 → Amp)
    (hI : ∀ a : Spins 3, Integrable
      (spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2)))
    (σ : Equiv.Perm (Fin 3)) :
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => rotate K σ k a)
      (F (σ.symm 0)) (F (σ.symm 1)) (F (σ.symm 2)) p) =
      ∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2) p := by
  calc
    _ = ∑ a : Spins 3, ∫ p, spinTriple ((a ∘ σ) 0) ((a ∘ σ) 1) ((a ∘ σ) 2)
        (fun k => K k (a ∘ σ)) (F 0) (F 1) (F 2) p := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [rotated_spinTriple]
      exact integral_comp_permutePlane (hI (a ∘ σ)) σ
    _ = _ := (relabel σ).sum_comp fun a =>
      ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2) p

end QG.Boson.WhiteSymbol

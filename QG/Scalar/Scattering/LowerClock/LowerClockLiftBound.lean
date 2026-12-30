import QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound

/-! Transfer absolute joint contraction bounds to the canonical lift. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c}

theorem lowerClock_joint_contraction_le {r s n : ℕ} (p : Packets x)
    (K : KernelRS r s) (U : Shell n → Sector r) (V : Shell n → Sector s) (Q : ℝ)
    (h : ∀ (i : Spins r) (j : Spins s),
      let ρ := (volume : Measure (Shell n)).prod (p.measure r s)
      let f (z : Shell n × (Shell r × Shell s)) :=
        conj (V z.1 z.2.2 j) * K z.2.1 z.2.2 i j * U z.1 z.2.1 i
      Integrable f ρ ∧ (∫ z, ‖f z‖ ∂ρ) ≤ Q) :
    let ρ := (volume : Measure (Shell n)).prod (p.measure r s)
    let f (z : Shell n × (Shell r × Shell s)) := contraction K (U z.1) (V z.1) z.2
    Integrable f ρ ∧ (∫ z, ‖f z‖ ∂ρ) ≤ (Fintype.card (Spins r) : ℝ) * Fintype.card (Spins s) * Q := by
  intro ρ f
  let g (i : Spins r) (j : Spins s) (z : Shell n × (Shell r × Shell s)) :=
    conj (V z.1 z.2.2 j) * K z.2.1 z.2.2 i j * U z.1 z.2.1 i
  have hg i j : Integrable (g i j) ρ := (h i j).1
  have hf : Integrable f ρ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ z, ∑ i, ∑ j, ‖g i j z‖ ∂ρ :=
      integral_mono hf.norm (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hg i j).norm) (fun z =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _))
    _ = ∑ i, ∑ j, ∫ z, ‖g i j z‖ ∂ρ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hg i j).norm)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => (hg i j).norm)
    _ ≤ ∑ i : Spins r, ∑ j : Spins s, Q :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem lowerClock_norm_lifted_of_joint_bounds (p : Packets x) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (ϑ : Cutoff) (w : Option ℝ) (K : KernelRS r s)
    (n : ℕ) (u v : x.H.E) (Q : ℝ)
    (h : ∀ e : Spins n,
      let ρ := (volume : Measure (Shell n)).prod (p.measure r s)
      let L (z : Shell n × (Shell r × Shell s)) := contraction K
        (spectator x u z.1 e) (transform ϑ w (spectator x v z.1 e)) z.2
      let R (z : Shell n × (Shell r × Shell s)) := contraction K
        (transform ϑ w (spectator x u z.1 e)) (spectator x v z.1 e) z.2
      (Integrable L ρ ∧ (∫ z, ‖L z‖ ∂ρ) ≤ Q) ∧
      Integrable R ρ ∧ (∫ z, ‖R z‖ ∂ρ) ≤ Q) :
    ‖RadialForms.lifted x (RadialForms.active p ϑ w K) n u v‖ ≤
      RadialForms.coefficient r s n * (Fintype.card (Spins n) : ℝ) * (Q / 2) := by
  let μ := p.measure r s
  let ν : Measure (Shell n) := volume
  let : SigmaFinite μ := conservation_sigmaFinite (p.coarea r s hr hs)
  have hcoef : 0 ≤ RadialForms.coefficient r s n := by
    unfold RadialForms.coefficient
    positivity
  unfold RadialForms.lifted
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hcoef
  calc
    _ ≤ ∑ e : Spins n, Q / 2 := by
      refine Finset.sum_le_sum fun e _ => ?_
      obtain ⟨⟨hL, hLQ⟩, hR, hRQ⟩ := h e
      unfold RadialForms.active RadialForms.entry
      rw [integral_div, integral_sub hL.integral_prod_left hR.integral_prod_left,
        ← integral_prod _ hL, ← integral_prod _ hR, norm_div]
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      exact (norm_sub_le _ _).trans ((add_le_add
        ((norm_integral_le_integral_norm _).trans hLQ)
        ((norm_integral_le_integral_norm _).trans hRQ)).trans_eq (by ring))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Scattering

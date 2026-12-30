import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

/-! Sum a comparison on ordered matrix slots with the physical occupation
weight and the two actual lower-clock projections. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open Canonical.LowerClock (cut)

open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

variable {c : Constants} {x : Realized c} {r s n : ℕ}

def lateSpinCost (r s n : ℕ) : ℝ :=
  ‖(RadialForms.coefficient r s n : ℂ)‖ * Fintype.card (Spins n) *
    Fintype.card (Spins r) * Fintype.card (Spins s)

def lateLiftSum (B : ℝ) (L : ℕ) (T : Spins n → Spins r → Spins s → Op x.H) : Op x.H :=
  let P := cut x B L
  (RadialForms.coefficient r s n : ℂ) • ∑ a, ∑ i, ∑ j, P.adjoint * T a i j * P

theorem lateLiftSum_inner (B : ℝ) (L : ℕ) (T : Spins n → Spins r → Spins s → Op x.H)
    (u v : x.H.E) :
    ⟪v,lateLiftSum B L T u⟫_ℂ = (RadialForms.coefficient r s n : ℂ) *
      (∑ a, ∑ i, ∑ j, ⟪cut x B L v, T a i j (cut x B L u)⟫_ℂ) := by
  simp only [lateLiftSum,smul_apply,inner_smul_right,sum_apply,inner_sum,
    mul_apply_eq_comp,adjoint_inner_right]

private theorem lateLiftSum_free (B : ℝ) (L : ℕ) (T : Spins n → Spins r → Spins s → Op x.H)
    (t : ℝ) (u : x.H.E) :
    delayFreeConjugate x (lateLiftSum B L T) t u =
      lateLiftSum B L (fun a i j => delayFreeConjugate x (T a i j) t) u := by
  simp only [delayFreeConjugate_apply,lateLiftSum,smul_apply,sum_apply,mul_apply_eq_comp,
    lowerClock_cut_adjoint,_root_.map_sum,map_smul,lowerClock_cut_free]

theorem lateLiftSum_compare (B : ℝ) (L : ℕ) (T S : Spins n → Spins r → Spins s → Op x.H)
    (t : ℝ) (u : x.H.E) {D : ℝ}
    (h : ∀ a i j, ‖delayFreeConjugate x (T a i j) t (cut x B L u) -
      S a i j (cut x B L u)‖ ≤ D) :
    ‖delayFreeConjugate x (lateLiftSum B L T) t u - lateLiftSum B L S u‖ ≤
      lateSpinCost r s n * D := by
  rw [lateLiftSum_free]
  simp only [lateLiftSum,smul_apply,sum_apply,mul_apply_eq_comp,
    lowerClock_cut_adjoint,← smul_sub,← Finset.sum_sub_distrib,← map_sub,norm_smul]
  calc
    _ ≤ ‖(RadialForms.coefficient r s n : ℂ)‖ *
        ∑ _a : Spins n, ∑ _i : Spins r, ∑ _j : Spins s, D := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (lowerClock_cut_contract B L _).trans (h a i j)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,lateSpinCost]
      ring

end QG.Scalar.Scattering

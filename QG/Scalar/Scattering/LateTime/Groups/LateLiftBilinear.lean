import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! The late comparison tested against a second packet with its own radial jets. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotGenerator from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private lowerClock_slotForm from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private lateLiftSum_free from QG.Scalar.Scattering.LateTime.Groups.LateLiftSum

namespace LateLift

variable {c : Constants} {x : Realized c} {m l n : ℕ}
  {p : Packets x} {K : KernelRS (2+m) (2+l)} {B : ℝ}
  (H : LateLift p K B n) (ϑ : Cutoff) (w : ℝ) (L : ℕ)

/-- A bilinear comparison using radial jets of the two actual cut packets. -/
theorem compare_inner (hw : WidthValid (some w)) {t N : ℝ} (hN : 1 ≤ N)
    (ht : N^3 ≤ |t/c.hbar|) (u v : x.H.E) {D F : ℝ}
    (hD : ∀ a, LateRadialJets ϑ m n
      (activeSpectatorRestHalfDensity ϑ m n (LowerClock.cut x B L u) a) D)
    (hF : ∀ a, LateRadialJets ϑ l n
      (activeSpectatorRestHalfDensity ϑ l n (LowerClock.cut x B L v) a) F) :
    ‖⟪v, delayFreeConjugate x (H.active ϑ w L) t u - H.principal ϑ w L t u⟫_ℂ‖ ≤
      lateSpinCost (2+m) (2+l) n * (H.price * (‖u‖ * F + D * ‖v‖) / (4*N)) := by
  let P := LowerClock.cut x B L
  let M := lowerClock_cutKernel (gateActiveCap c B n) K
  have hslot (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) :
      ‖⟪P v, delayFreeConjugate x (lowerClock_slotGenerator p M ϑ w a i j (H.slot i j)) t (P u) -
        lateSlot p M ϑ w a i j (H.slot i j) t (P u)⟫_ℂ‖ ≤
        H.price * (‖u‖ * F + D * ‖v‖) / (4*N) := by
    let Q := lowerClock_slotForm p M n i j (H.slot i j)
    let U := lowerClock_rawColumn ϑ m n a i (P u)
    let V := lowerClock_rawColumn ϑ l n a j (P v)
    let dU := lowerClock_conjugateColumn ϑ w m n a i t (P u) - lateRadialColumn ϑ w m n a i t (P u)
    let dV := lowerClock_conjugateColumn ϑ w l n a j t (P v) - lateRadialColumn ϑ w l n a j t (P v)
    have hU : ‖U‖ ≤ ‖u‖ :=
      (lateRawColumn_le ϑ m n a i (P u)).trans (lowerClock_cut_contract B L u)
    have hV : ‖V‖ ≤ ‖v‖ :=
      (lateRawColumn_le ϑ l n a j (P v)).trans (lowerClock_cut_contract B L v)
    have hdU : ‖dU‖ ≤ D / N :=
      (lateRadialColumn_le ϑ w m n a i t (P u)).trans ((hD a).le hw hN ht)
    have hdV : ‖dV‖ ≤ F / N :=
      (lateRadialColumn_le ϑ w l n a j t (P v)).trans ((hF a).le hw hN ht)
    have hleft : ‖Q U dV‖ ≤ H.price * ‖u‖ * (F / N) :=
      ((H.slot i j U dV).2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hU H.nonneg) hdV
          (norm_nonneg _) (mul_nonneg H.nonneg (norm_nonneg _)))
    have hright : ‖Q dU V‖ ≤ H.price * (D / N) * ‖v‖ :=
      ((H.slot i j dU V).2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hdU H.nonneg) hV
          (norm_nonneg _) (mul_nonneg H.nonneg ((norm_nonneg _).trans hdU)))
    rw [lateSlot_error_inner p M ϑ w a i j (H.slot i j) t hw (P u) (P v)]
    change ‖(Q U dV - Q dU V) / 4‖ ≤ _
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hleft hright))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  rw [active, principal, inner_sub_right, lateLiftSum_free, lateLiftSum_inner, lateLiftSum_inner]
  simp only [← mul_sub, ← Finset.sum_sub_distrib, ← inner_sub_right, norm_mul]
  calc
    _ ≤ ‖(RadialForms.coefficient (2+m) (2+l) n : ℂ)‖ *
        ∑ _a : Spins n, ∑ _i : Spins (2+m), ∑ _j : Spins (2+l),
          H.price * (‖u‖ * F + D * ‖v‖) / (4*N) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact hslot a i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, lateSpinCost]
      ring

end LateLift

end QG.Scalar.Scattering

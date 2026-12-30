import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! Compare the conserving principal with a scalar multiple of the bare cut lift. -/

noncomputable section
open Filter ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotForm from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_cutSlotForm_entry lowerClock_cut_raw_left_zero
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

namespace LateLift

variable {c : Constants} {x : Realized c} {m l n : ℕ}
  {p : Packets x} {K : KernelRS (2+m) (2+l)} {B : ℝ}
  (H : LateLift p K B n) (ϑ : Cutoff) (w : ℝ) (L : ℕ)

/-- A uniform incoming column estimate controls the signed bare lift error. -/
theorem compare_sign (t : ℝ) (u v : x.H.E) (σ : ℂ) {D : ℝ}
    (hD : ∀ a i, ‖lateRadialColumn ϑ w m n a i t (LowerClock.cut x B L u) -
      σ • lowerClock_rawColumn ϑ m n a i (LowerClock.cut x B L u)‖ ≤ D) :
    ‖⟪v,H.principal ϑ w L t u⟫_ℂ - (-σ/2) * RadialForms.lifted x (RadialForms.entry p K) n
      (LowerClock.cut x B L u) (LowerClock.cut x B L v)‖ ≤
      lateSpinCost (2+m) (2+l) n * (H.price * D * ‖v‖ / 2) := by
  let P := LowerClock.cut x B L
  let M := lowerClock_cutKernel (gateActiveCap c B n) K
  let Q (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotForm p M n i j (H.slot i j)
  let U (a : Spins n) (i : Spins (2+m)) := lowerClock_rawColumn ϑ m n a i (P u)
  let V (a : Spins n) (j : Spins (2+l)) := lowerClock_rawColumn ϑ l n a j (P v)
  let R (a : Spins n) (i : Spins (2+m)) := lateRadialColumn ϑ w m n a i t (P u)
  have hentry : RadialForms.lifted x (RadialForms.entry p K) n (P u) (P v) =
      (RadialForms.coefficient (2+m) (2+l) n : ℂ) *
      ∑ a : Spins n, ∑ i, ∑ j, Q i j (U a i) (V a j) := by
    rw [RadialForms.lifted]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (lowerClock_cutSlotForm_entry p K (gateActiveCap c B n) _ _ _ _ (fun _ _ => H.price)
      H.slot (fun i => lowerClock_rawColumn_ae ϑ m n a i (P u))
      (fun j => lowerClock_rawColumn_ae ϑ l n a j (P v))
      ((lowerClock_cut_raw_left_zero p m l n L B u a).mono fun _ h hcap => Or.inl (h hcap))).2.symm
  have hslot (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) :
      ‖⟪P v,lateSlot p M ϑ w a i j (H.slot i j) t (P u)⟫_ℂ -
        (-σ/2) * Q i j (U a i) (V a j)‖ ≤ H.price * D * ‖v‖ / 2 := by
    have hV : ‖V a j‖ ≤ ‖v‖ :=
      (lateRawColumn_le ϑ l n a j (P v)).trans (lowerClock_cut_contract B L v)
    have hpair : ‖Q i j (R a i - σ • U a i) (V a j)‖ ≤ H.price * D * ‖v‖ :=
      ((H.slot i j (R a i - σ • U a i) (V a j)).2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hD a i) H.nonneg) hV
          (norm_nonneg _) (mul_nonneg H.nonneg ((norm_nonneg _).trans (hD a i))))
    have hdiff : (-1/2 : ℂ) * Q i j (R a i) (V a j) - (-σ/2) * Q i j (U a i) (V a j) =
        (-1/2 : ℂ) * Q i j (R a i - σ • U a i) (V a j) := by
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
      ring
    rw [lateSlot_inner]
    change ‖(-1/2 : ℂ) * Q i j (R a i) (V a j) - (-σ/2) * Q i j (U a i) (V a j)‖ ≤ _
    rw [hdiff, norm_mul, show ‖(-1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
    exact (mul_le_mul_of_nonneg_left hpair (by norm_num)).trans_eq (by ring)
  have hscaled : (-σ/2) * (∑ a : Spins n, ∑ i, ∑ j, Q i j (U a i) (V a j)) =
      ∑ a : Spins n, ∑ i, ∑ j, (-σ/2) * Q i j (U a i) (V a j) := by
    simp only [Finset.mul_sum]
  change ‖⟪v,H.principal ϑ w L t u⟫_ℂ -
    (-σ/2) * RadialForms.lifted x (RadialForms.entry p K) n (P u) (P v)‖ ≤ _
  rw [principal, lateLiftSum_inner, hentry, mul_left_comm (-σ/2), ← mul_sub, hscaled]
  simp only [← Finset.sum_sub_distrib, norm_mul]
  calc
    _ ≤ ‖(RadialForms.coefficient (2+m) (2+l) n : ℂ)‖ *
        ∑ _a : Spins n, ∑ _i : Spins (2+m), ∑ _j : Spins (2+l), H.price * D * ‖v‖ / 2 := by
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

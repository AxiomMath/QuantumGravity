import QG.Scalar.Scattering.LateTime.Groups.LateGroupVanish
import QG.Scalar.Scattering.LateTime.Groups.LateGroupColumnTrim

/-! Apply both bounded return maps after paying only for the part of
the incident column that misses the mass floor. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private late_pv_column from QG.Scalar.Scattering.LateTime.Groups.LateLiftPrice
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n N : ℕ}
    {K : KernelRS (2+m) (2+l)} {B δ w : ℝ}

private theorem late_group_raw_norm (x : Realized c) (ϑ : Cutoff) (B : ℝ) (N l n : ℕ)
    (a : Spins n) (j : Spins (2+l)) :
    ‖(lateGroupRaw x ϑ B N l n a j).adjoint‖ ≤ 1 := by
  rw [adjoint.norm_map]
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact (lateRawColumn_le ϑ l n a j (LowerClock.cut x B N u)).trans (lowerClock_cut_contract B N u)

private theorem late_group_column_norm (x : Realized c) (ϑ : Cutoff)
    (hw : WidthValid (some w)) (B : ℝ) (N l n : ℕ) (a : Spins n) (j : Spins (2+l)) :
    ‖(lateGroupColumn x ϑ B N l n a j w).adjoint‖ ≤ occupationRadialBound ϑ := by
  rw [adjoint.norm_map]
  apply opNorm_le_bound _ (occupationRadialBound_nonneg ϑ)
  intro u
  exact (late_pv_column ϑ hw a j (LowerClock.cut x B N u)).trans
    (mul_le_mul_of_nonneg_left (lowerClock_cut_contract B N u) (occupationRadialBound_nonneg ϑ))

private theorem late_group_entry_small (H : LateLift p K B n)
    (h : LateInactive K B δ) (ϑ : Cutoff) (hw : WidthValid (some w))
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) (u : x.H.E) {r : ℝ}
    (hu : ∃ v, ‖lateGroupRaw x ϑ B N m n a i u - v‖ ≤ r ∧ LateGroupMassFloor c δ v)
    (hv : ∃ v, ‖lateGroupColumn x ϑ B N m n a i w u - v‖ ≤ r ∧ LateGroupMassFloor c δ v) :
    ‖H.entry ϑ w N a i j u‖ ≤ (occupationRadialBound ϑ + 1) * (H.price * r) := by
  have h₁ := (lateGroupColumn x ϑ B N l n a j w).adjoint.le_of_opNorm_le
    (late_group_column_norm x ϑ hw B N l n a j) (H.angular i j (lateGroupRaw x ϑ B N m n a i u))
  have h₂ := (lateGroupRaw x ϑ B N l n a j).adjoint.le_of_opNorm_le
    (late_group_raw_norm x ϑ B N l n a j) (H.angular i j (lateGroupColumn x ϑ B N m n a i w u))
  rw [H.entry_eq ϑ hw,smul_apply,norm_smul,sub_apply,comp_apply,comp_apply,comp_apply,comp_apply]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/4:ℂ)‖ ≤ 1)).trans
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left (H.angular_small h i j hu) (occupationRadialBound_nonneg ϑ)))
    (h₂.trans (mul_le_mul_of_nonneg_left (H.angular_small h i j hv) zero_le_one)))

set_option maxHeartbeats 610000 in
theorem late_group_off_band (x : Realized c) (ϑ : Cutoff) (m l n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {t E D L B w : ℝ} {N : ℕ} {u : x.H.E}
      {p : Packets x} {K : KernelRS (2+m) (2+l)},
      0 ≤ D → 0 ≤ L → E < B → E ≤ c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2)) →
      2+m+n ≤ N → LateManyWave x N t E D L u → WidthValid (some w) →
      LateInactive K B (Real.exp (-1)*η^24) → ∀ H : LateLift p K B n,
        ‖H.active ϑ w N u‖ ≤ H.price * (C*D*η) := by
  obtain ⟨C,hC,htrim⟩ := late_group_column_trim x ϑ m n
  let R := occupationRadialBound ϑ + 1
  let M := lateSpinCost (2+m) (2+l) n
  have hR : 0 ≤ R := add_nonneg (occupationRadialBound_nonneg ϑ) zero_le_one
  have hM : 0 ≤ M := by unfold M lateSpinCost; positivity
  refine ⟨M*R*C,by positivity,?_⟩
  filter_upwards [htrim] with η hη t E D L B w N u p K hD hL hE hcap hN hu hw hin H
  have h := hη hD hL hE hcap hN hu
  change ‖((RadialForms.coefficient (2+m) (2+l) n : ℂ) •
    ∑ a, ∑ i, ∑ j, H.entry ϑ w N a i j) u‖ ≤ _
  simp only [smul_apply,sum_apply,norm_smul]
  calc
    _ ≤ ‖(RadialForms.coefficient (2+m) (2+l) n : ℂ)‖ *
        ∑ _a : Spins n, ∑ _i : Spins (2+m), ∑ _j : Spins (2+l), R * (H.price * (C*D*η)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact late_group_entry_small H hin ϑ hw a i j u (h a i).1 ((h a i).2 w hw)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,M,lateSpinCost]
      ring

end QG.Scalar.Scattering

import QG.Scalar.Integration.Experiments.RegisteredSquareCap
import QG.Scalar.Fields.Returns.Sharp.SharpPrincipalGuard
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

/-! `sp:V:placement`. The principal guard already enforces the required square threshold.
Only the copies spanning the auxiliary projection need a separate support test. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.SquareCap

open ScalarModel ScalarModel.BH Fields Scattering
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c} {J R : ℝ}

/-- The inactive part of the partition and every dropped leg only
lower the rounded square, including at the edges of all windows. -/
theorem guard_bound (s : Schedule) {n : ℕ} (k : Shell n) :
    Guard.square c s k ≤ ∑ i, frequency c (k i) ^ 2 := by
  let A := Guard.A c k
  let B := ∑ i, frequency c (k i) ^ 2
  let b := fun j => ∑ i, if Guard.band c j (k i) then (Guard.leg c (k i)) ^ 2 else 0
  have hfreq (i : Fin n) : 0 ≤ frequency c (k i) :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hA : 0 ≤ A := by
    unfold A Guard.A sumEnergy
    exact Finset.sum_nonneg fun i _ => rounded_nonneg (hfreq i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (j : ℕ) : 0 ≤ b j ∧ b j ≤ B := by
    constructor
    · exact Finset.sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl
    · apply Finset.sum_le_sum
      intro i _
      split
      · exact pow_le_pow_left₀ (rounded_nonneg (hfreq i)) (rounded_bounds (hfreq i)).2.1 2
      · exact sq_nonneg _
  have h := (s.inactive.2.2.2.2 A hA).mul_right B
  have hle (j : ℕ) : s.χ j A ^ 2 * b j ≤ s.χ j A ^ 2 * B :=
    mul_le_mul_of_nonneg_left (hb j).2 (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (hb j).1)
    hle h.summable
  calc
    Guard.square c s k ≤ ∑' j, s.χ j A ^ 2 * B := hs.tsum_le_tsum hle h.summable
    _ = (1 - s.lowχ A ^ 2) * B := h.tsum_eq
    _ ≤ B := mul_le_of_le_one_left hB (sub_le_self _ (sq_nonneg _))

theorem guard_zero {s : Schedule} (g : Guard.Cut x s J) (hJ : R^2 ≤ J)
    {v : x.H.E} (hv : SquareCap x R v) : g.Pg v = 0 := by
  apply sharp_principal_projection_zero g
  intro n
  filter_upwards [hv n] with k hk σ hn h
  exact (hk σ hn).not_ge (hJ.trans (h.2.2.2.trans (guard_bound s k)))

theorem placement {f : Factors x} {d : Canonical.BH.HighClock x f J}
    (E : FieldPrincipalEnclosure d) (hJ : R^2 ≤ J)
    (reserve : ∀ u ∈ E.generators, Canonical.BodyPlacement.Supported x u
      (fun _ k _ => R^2 ≤ ∑ i, frequency c (k i) ^ 2))
    {v : x.H.E} (hv : SquareCap x R v) : f.placement v = v := by
  apply E.rest v (guard_zero d.data.guard hJ hv)
  apply apply_eq_zero_of_inner (x := x) E.project.1
  exact fun w => closure_span_pairing_left (E.span w) fun u hu => hv.inner (reserve u hu)

end QG.Scalar.Integration.SquareCap

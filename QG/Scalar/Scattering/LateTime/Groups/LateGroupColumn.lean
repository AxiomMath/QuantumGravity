import QG.Scalar.Scattering.LateTime.Groups.LateGroupRaw
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSpinPass
import QG.Scalar.Scattering.LateTime.Groups.LateGroupScalarPass
import QG.Scalar.Scattering.LateTime.Groups.LatePassLinear

/-! The two positions of the principal value in an active slot use
the same physical cut and the same exponents for every valid width. -/

noncomputable section
open ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lowerClock_conjugateColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

set_option synthInstance.maxHeartbeats 150000

variable {c : Constants} (x : Realized c) (ϑ : Cutoff) {B : ℝ} {N m n : ℕ}

def lateGroupColumn (B : ℝ) (N m n : ℕ) (a : Spins n) (i : Spins (2+m)) (w : ℝ) :
    x.H.E →L[ℂ] LowerClockCartesianL2 m n :=
  (lowerClock_conjugateColumn ϑ w m n a i 0).comp (Canonical.LowerClock.cut x B N)

theorem late_group_column_eq (B : ℝ) (N m n : ℕ) (a : Spins n) (i : Spins (2+m)) (w : ℝ) :
    lateGroupColumn x ϑ B N m n a i w = ∑ k, ∑ j,
      (lateGroupSpin c true m n k i).comp ((lateGroupScalar c ϑ w m n).comp
        ((lateGroupSpin c false m n j k).comp (lateGroupRaw x ϑ B N m n a j))) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [lateGroupColumn,lateGroupRaw,comp_apply,sum_apply,late_group_conjugate]

set_option maxHeartbeats 800000 in
theorem late_group_column_pass (hB : 0 < B) (hN : 2+m+n ≤ N)
    (a : Spins n) (i : Spins (2+m)) :
    LatePass (LateManyWave x N) (LateGroupSum c m n)
      (fun w : {w : ℝ // WidthValid (some w)} => lateGroupColumn x ϑ B N m n a i w) ∧
    LatePass (LateGroupSum c m n) (LateManyWave x N)
      (fun w : {w : ℝ // WidthValid (some w)} => (lateGroupColumn x ϑ B N m n a i w).adjoint) := by
  let W := {w : ℝ // WidthValid (some w)}
  have hQ := LateGroupSum.linear c m n
  have hP := late_many_linear x N
  have hs (o : Bool) (k j : Spins (2+m)) :=
    ((late_group_spin_pass c o m n k j).toGroupSum.ofGroupModes hQ).reindex (fun _ : W => ())
  have hr := (late_group_scalar_pass c ϑ m n).toGroupSum.ofGroupModes hQ
  have hn : LatePass (LateGroupSum c m n) (LateGroupSum c m n)
      (fun w : W => -lateGroupScalar c ϑ w m n) := by
    simpa only [neg_one_smul] using hr.smul hQ (-1)
  constructor
  · simp only [late_group_column_eq]
    refine LatePass.sum _ hP.mono hQ fun k _ => LatePass.sum _ hP.mono hQ fun j _ => ?_
    have hraw := (late_group_raw_pass x ϑ hB hN a j).reindex (fun _ : W => ())
    exact (hs true k i).comp (hr.comp ((hs false j k).comp hraw hP.mono) hP.mono) hP.mono
  simp only [late_group_column_eq,_root_.map_sum,adjoint_comp,lateGroupSpin_adjoint,
    lateGroupScalar_adjoint]
  refine LatePass.sum _ hQ.mono hP fun k _ => LatePass.sum _ hQ.mono hP fun j _ => ?_
  have hret := (late_group_return_pass x ϑ hB hN a j).reindex (fun _ : W => ())
  exact (((hret.comp (hs false j k) hQ.mono).comp hn hQ.mono).comp (hs true k i) hQ.mono)

end QG.Scalar.Scattering

import QG.Canonical.LabTrials
import QG.Scalar.Laboratory.Controls.LabOpeningColumnNorm

/-! Exact column mass in the accepted flag and the retained rejection flag. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open ScalarModel.Lab (Compared Dials Opening Ordinary Pilot)
open Canonical.Timing (ComparedTrial Fresh)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {D : Ordinary A} {L₀ : Pilot ι} {W : Dials A L₀}
  {n : ℕ} {s t : ℝ} {tag : ℤ}

/-- The ordinary main comparison preserves the sum of the accept and
retained reject column squares. -/
theorem compared_two_flag_norm_sq {o : Opening A} (Q : Compared D o W n s tag t)
    (l : ScalarModel.Lab.Letter) (v : x.H.E) :
    ‖Q.row l none v‖ ^ 2 + ‖Q.row l (some l) v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Compared.row, Compared.row, ite_eq_left rfl]
  change ‖Q.write l (Q.meter.bounded (fun y => (Real.sin (Q.α y) : ℂ)) v)‖ ^ 2 +
    ‖Q.meter.bounded (fun y => (Real.cos (Q.α y) : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2
  rw [(Q.write l).norm_map]
  exact QG.Scalar.Laboratory.labOpening_sin_cos_norm_sq Q.meter Q.α ((Q.decides.1 0).continuous.measurable) v

/-- The same two retained flags account for the ordinary trial mass,
including when its input label is itself an option. -/
theorem comparedTrial_two_flag_norm_sq {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} {o : Fresh A press} (Q : ComparedTrial D o W n s tag t)
    (l : β) (v : x.H.E) :
    ‖Q.row l none v‖ ^ 2 + ‖Q.row l (some l) v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [ComparedTrial.row, ComparedTrial.row, ite_eq_left rfl]
  change ‖Q.write l (Q.meter.bounded (fun y => (Real.sin (Q.angle y) : ℂ)) v)‖ ^ 2 +
    ‖Q.meter.bounded (fun y => (Real.cos (Q.angle y) : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2
  rw [(Q.write l).norm_map]
  exact QG.Scalar.Laboratory.labOpening_sin_cos_norm_sq Q.meter Q.angle ((Q.smooth 0).continuous.measurable) v

private theorem flaggedColumn_square_sum {H : Hilbert} (τ : State H) (v : Bool × ℕ → H.E)
    (hv : ∀ i, ‖v (true, i)‖ ^ 2 + ‖v (false, i)‖ ^ 2 = ‖τ.vec i‖ ^ 2) :
    (∑' p, ENNReal.ofReal (‖v p‖ ^ 2)) = 1 := by
  calc
    _ = ∑' i : ℕ, ∑' f : Bool, ENNReal.ofReal (‖v (f, i)‖ ^ 2) := by
      rw [← (Equiv.prodComm ℕ Bool).tsum_eq, ENNReal.tsum_prod']
      rfl
    _ = ∑' i, ENNReal.ofReal (‖τ.vec i‖ ^ 2) := by
      refine tsum_congr fun i => ?_
      rw [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hv]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) τ.trace_one.summable,
        τ.trace_one.tsum_eq, ENNReal.ofReal_one]

/-- Unitary waits before and after a two-flag comparison preserve the
total mass of the state columns across those flags. -/
theorem unitary_two_flag_square_sum {H : Hilbert} {β : Type*} (τ : State H)
    (U W : Unitary H H) (Q : Option β → Op H) (l : β)
    (hQ : ∀ v, ‖Q none v‖ ^ 2 + ‖Q (some l) v‖ ^ 2 = ‖v‖ ^ 2) :
    (∑' p : Bool × ℕ, ENNReal.ofReal
      (‖W (Q (if p.1 then none else some l) (U (τ.vec p.2)))‖ ^ 2)) = 1 := by
  apply flaggedColumn_square_sum τ
  intro i
  simp only [ite_true, Bool.false_eq_true, ite_false, W.norm_map, hQ, U.norm_map]

end QG.Scalar.Measurements.Laboratory

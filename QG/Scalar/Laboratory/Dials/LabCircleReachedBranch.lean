import QG.Scalar.Laboratory.Dials.LabCircleZeroClock
import QG.Recognition.Uniform

/-! The original pulled-back opening columns are continuous and stay on
the same zero-clock factor under the opening's commutation law. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply Recognition
open ScalarModel.Lab (Ordinary Means Step)

open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison
open private labZeroClock_fixed_iff from QG.Scalar.Laboratory.Dials.LabCircleZeroClock

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem labCircle_fibre_symm_continuous {C : Circle D S ε y g t}
    (P : Trajectory C) (a : ℝ) (v : x.H.E) :
    Continuous (fun θ => (P.U θ a).symm v) := by
  refine continuous_iff_continuousAt.mpr fun α => tendsto_unitary_symm_apply (fun z => ?_) v
  exact ((P.continuous z).comp (continuous_id.prodMk continuous_const)).continuousAt

/-- The pulled-back seed in the original `follows` clause is continuous
for each opening flag, including missed and disabled branches. -/
theorem labCircle_reachedBranch_continuous {C : Circle D S ε y g t}
    (P : Trajectory C) (a : ℝ) (R : Op x.H) {v : ℝ → x.H.E} (hv : Continuous v) :
    Continuous (fun θ => (P.U θ a).symm (R (P.U θ a (v θ)))) := by
  apply continuousAction (fun θ => (P.U θ a).symm) (labCircle_fibre_symm_continuous P a)
  apply R.continuous.comp
  exact continuousAction (fun θ => P.U θ a)
    (fun z => (P.continuous z).comp (continuous_id.prodMk continuous_const)) hv

variable {r : ℕ} {T : Columns x.H (Clock r → ℕ)}

/-- A prescribed opening preserving the actual zero-clock multiplicity
space gives the exact post-opening seed for stock selection, on the same
clock trajectory as the incoming branch. -/
theorem labCircle_reachedBranch_mem_zeroClock {C : Circle D S ε y g t}
    (P : Trajectory C) {a θ : ℝ} (ha : a ∈ Icc (-S) (4*S)) (hθ : |θ| ≤ C.Δ)
    (R : Op x.H) (hR : Commute (projector (T.V 0)) R)
    (hC : ∀ z ∈ Icc (-S) a, Commute (projector (T.V 0)) (C.B (z/S+θ)))
    {v : x.H.E} (hv : v ∈ range (T.V 0)) :
    (P.U θ a).symm (R (P.U θ a v)) ∈ range (T.V 0) := by
  let Q := projector (T.V 0)
  let U := P.U θ a
  have hU (u : x.H.E) : Q (U u) = U (Q u) :=
    labCircle_operator_commutes_on_trajectory P hθ ha hC u
  have hUinv (u : x.H.E) : Q (U.symm u) = U.symm (Q u) := by
    apply U.injective
    rw [← hU, U.apply_symm_apply, U.apply_symm_apply]
  have hApply (u : x.H.E) : Q (R u) = R (Q u) := DFunLike.congr_fun hR.eq u
  have hV : Q v = v := (labZeroClock_fixed_iff (T := T) _).mpr hv
  apply (labZeroClock_fixed_iff (T := T) _).mp
  change Q (U.symm (R (U v))) = U.symm (R (U v))
  rw [hUinv, hApply, hU, hV]

end QG.Scalar.Laboratory

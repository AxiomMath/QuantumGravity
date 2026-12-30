import QG.Scalar.Scattering.PairComparison.PairClockCorrection
import QG.Scalar.Scattering.PairComparison.PairClockEnd

/-! The bounded angular replacement respects the same count filtration as
the total pair generator. Its action on split terms passes to the group. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (totalAction)
open private pairClock_totalAction_eq pairClockPerturbedGroup
  from QG.Scalar.Scattering.PairComparison.PairClockFlow
open private lowerClock_baseCountAction lowerClock_baseCompression_eq
  lowerClock_baseAction_count lowerClock_selfAdjoint_of_skew
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {w : ℕ → Option ℝ} {d : ActiveBands.Data} {B : ℝ}
    (hA : A.ratio = ratio) {g : GeneratorLaw p A false} {T : Carrier x ϑ w}
    (hT : star T.op = -T.op) (R : PairClockCorrection g T d B)

theorem PairClockCorrection.step :
    ∃ C ≥ (0 : ℝ), ∀ n (u : collisionCoreSubmodule x), finiteCount x n u →
      ∀ y, HasDerivAt (fun t => (pairClockFlow p A hA T hT B R.V R.skew).run t u) y 0 →
        finiteCount x (n+1) y ∧ ‖y‖ ≤ C * ((n:ℝ)+1) * ‖(u:x.H.E)‖ := by
  let L := pairOneStepCollisionLift p A hA
  let Z := lowerClock_baseCountAction L T hT B
  have hp := Z.C_pos
  refine ⟨2 * Z.C + ‖R.V‖, by positivity, fun n u hu y hy => ?_⟩
  rw [hy.unique (pairClockFlow_derivative p A hA g T hT B R.V R.skew u),
    pairClock_totalAction_eq p A hA]
  constructor
  · unfold finiteCount
    rw [map_add, lowerClock_baseAction_count _ _ _ _ hu, R.count hA u hu]
  · have hz := (Z.compression (n+1)).le_opNorm (u : x.H.E)
    rw [show Z.compression (n+1) u = _ from lowerClock_baseCompression_eq L T B u hu le_rfl,
      norm_smul, norm_neg, Complex.norm_I, one_mul] at hz
    refine (norm_add_le _ _).trans ((add_le_add hz (R.V.le_opNorm _)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (add_le_add_left (Z.norm_le (n+1)) _).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (norm_nonneg R.V) (Nat.cast_nonneg (α := ℝ) n)]

theorem PairClockCorrection.fieldFlow (out : Bool) (s : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((pairClockFlow p A hA T hT B R.V R.skew).run s)) := by
  let G := pairClockBaseGroup p A hA T hT B
  obtain ⟨hc, ha⟩ := fieldPairLowerBase p A hA T hT R.bands.energy.1.le G (fun _ => rfl) out
  have hv := lowerClock_selfAdjoint_of_skew (show star R.V = -R.V from R.skew)
  exact (fieldPerturb G _ hv hc ha ((R.field out).smul (-Complex.I))).2 s

end QG.Scalar.Scattering

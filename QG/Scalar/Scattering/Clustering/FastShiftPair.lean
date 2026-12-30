import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftNorm
import QG.Scalar.Scattering.Clustering.FastShiftSpin
import QG.Scalar.Scattering.Shifts.HardShiftPairEntry
import QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
import QG.Scalar.Scattering.Clustering.NoSpectators

/-! The count-two gated raising action and the radius of its emitted tensor. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

/-- On input supported through count two the gated raising operator
is the physical two-to-three block cut on both sides. -/
theorem fastShift_pair_eq {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) {u : x.H.E} (hu : finiteCount x 2 u) :
    hardShiftGatedRaising hB hb u =
      LowerClock.cut x B 3 (hardShiftPairOperator p hB hb (LowerClock.cut x B 3 u)) := by
  apply ext_inner_left ℂ
  intro v
  rw [Fields.rareReturn_hardShift_countTwo_raising_entry hB hb hu,
    ← (LowerClock.cut x B 3).adjoint_inner_left, lowerClock_cut_adjoint,
    hardShiftPairOperator_inner]
  have hCoefficient : RadialForms.coefficient 2 3 0 = 1 := by
    have hRoot : Real.sqrt (((2 : ℕ).factorial : ℝ) * ((3 : ℕ).factorial : ℝ)) ≠ 0 := by
      positivity
    simp only [RadialForms.coefficient, Nat.add_zero, Nat.factorial_zero, Nat.cast_one,
      one_mul, div_self hRoot]
  have hEmpty (r : ℕ) (w : x.H.E) :
      spectator (r := r) x w (Fin.elim0 : Shell 0) (Fin.elim0 : Spins 0) =
        invariant c (x.F.wave r w) := by
    simp only [spectator, append_empty]
    rfl
  rw [RadialForms.lifted, hCoefficient, Complex.ofReal_one, one_mul,
    Fintype.sum_eq_single (Fin.elim0 : Spins 0) (fun _ hi => (hi (Subsingleton.elim _ _)).elim),
    Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0), integral_dirac, hEmpty, hEmpty]

/-- In any nonzero output coefficient at count three, some tensor leg
lies within the fourth-power radius window in physical momentum. -/
theorem fastShift_pair_soft {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) {u : x.H.E} (hu : finiteCount x 2 u) :
    ∀ᵐ k ∂volume, ∀ j, x.F.wave 3 (hardShiftGatedRaising hB hb u) k j ≠ 0 →
      ∃ l, j l ≠ sc ∧
        ‖c.hbar • k l‖ ≤ (freeTotal c.hbar k).1 * ((freeTotal c.hbar k).1 / c.mass) ^ 4 := by
  rw [fastShift_pair_eq p hB hb hu]
  let U := LowerClock.cut x B 3 u
  filter_upwards [LowerClock.cut_wave x B 3 3 (hardShiftPairOperator p hB hb U),
    hardShiftPairOperator_wave p hB hb U] with k hCut hPair
  intro j hj
  have hRaised : HardShift.raise (hardShiftData c hB hb) (invariant c (x.F.wave 2 U))
      (c.hbar • k) j ≠ 0 := by
    intro hz
    apply hj
    change x.F.wave 3 (LowerClock.cut x B 3 (hardShiftPairOperator p hB hb U)) k j = 0
    rw [hCut, hPair]
    split_ifs <;> simp [cartesian, hz]
  simpa only [freeTotal_eq_total, Pi.smul_apply] using
    fastShift_raise_soft (hardShiftData c hB hb) (invariant c (x.F.wave 2 U)) (c.hbar • k) j hRaised

end QG.Scalar.Scattering

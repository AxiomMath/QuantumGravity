import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAlternatives
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral

/-! The clipped clock price on the canonical successful balance range. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.Recognition

namespace QG.Scalar.Evaporation

namespace BalanceRanges

open QG.ScalarModel.BH.IdleLaw (projectBetween)
open QG.Scalar.Microscopic (clockProjection_boundedCommutes)

variable {H : Hilbert} {ι : Type} (A : BalanceRanges H ι)

private def clockClip (R : ℝ) (y : Four) : ℝ :=
  max 0 (min (R^5) y.1)

private theorem clockClip_measurable (R : ℝ) : Measurable (clockClip R) :=
  measurable_const.max (measurable_const.min measurable_fst)

private theorem clockClip_nonneg (R : ℝ) (y : Four) : 0 ≤ clockClip R y :=
  le_max_left _ _

private theorem clockClip_le {R : ℝ} (hR : 0 ≤ R) (y : Four) :
    clockClip R y ≤ R^5 :=
  max_le (pow_nonneg hR _) (min_le_left _ _)

private theorem clockClip_borel {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBorel (fun y => (clockClip R y : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (clockClip_measurable R), R^5, fun y => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (clockClip_nonneg R y)]
  exact clockClip_le hR y

private theorem clockClip_root_borel {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBorel (fun y => (Real.sqrt (clockClip R y) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (clockClip_measurable R)), Real.sqrt (R^5), fun y => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (clockClip_le hR y)

private theorem afterProjection : IsStarProjection A.after :=
  ⟨A.after_project.2, A.after_project.1⟩

private theorem atomProjection (s : ι) (m : ℕ) : IsStarProjection (A.atom s m) :=
  ⟨(A.atom_project s m).2, (A.atom_project s m).1⟩

/-- Commutation with all atoms extends to their strong after sum. -/
theorem after_commutes_of_atoms (U : Op H) (h : ∀ s m, Commute (A.atom s m) U) :
    Commute A.after U := by
  apply ContinuousLinearMap.ext
  intro v
  change A.after (U v) = U (A.after v)
  apply (A.after_sum (U v)).unique
  refine ((A.after_sum v).mapL U).congr_fun fun q => ?_
  exact DFunLike.congr_fun (h q.1 q.2).eq v

private theorem atom_commutes_after (s : ι) (m : ℕ) : Commute (A.atom s m) A.after := by
  apply Commute.symm
  apply A.after_commutes_of_atoms
  intro j n
  by_cases h : (j,n) = (s,m)
  · cases h
    rfl
  · change A.atom j n * A.atom s m = A.atom s m * A.atom j n
    rw [A.distinct h, A.distinct (Ne.symm h)]

/-- The canonical clock price, including the exact order of clipping and compression. -/
def balanceClockPrice (clock : Spectral H Four) (R : ℝ) : Op H :=
  clock.bounded (fun y => (clockClip R y : ℂ)) * A.after

theorem balanceClockPrice_actual (clock : Spectral H Four) (R : ℝ) :
    A.balanceClockPrice clock R =
      clock.bounded (fun y => (↑(max 0 (min (R^5) y.1)) : ℂ)) * A.after := rfl

theorem balanceClockPrice_supported (clock : Spectral H Four) (R : ℝ) :
    A.balanceClockPrice clock R * A.after = A.balanceClockPrice clock R := by
  rw [balanceClockPrice, mul_assoc, A.after_project.2]

/-- The exact clipped price is positive and bounded on the after range. -/
theorem balanceClockPrice_read (clock : Spectral H Four) {R : ℝ} (hR : 0 ≤ R)
    (hcut : ∀ s m S, MeasurableSet S → Commute (A.atom s m) (clock.P S)) :
    projectBetween (A.balanceClockPrice clock R) A.after (R^5) := by
  let f : Four → ℂ := fun y => clockClip R y
  let g : Four → ℂ := fun y => Real.sqrt (clockClip R y)
  let C := clock.bounded f
  let D := clock.bounded g
  have hf : IsBoundedBorel f := clockClip_borel hR
  have hg : IsBoundedBorel g := clockClip_root_borel hR
  have hcutAfter (S : Set Four) (hS : MeasurableSet S) : Commute A.after (clock.P S) :=
    A.after_commutes_of_atoms _ (fun s m => hcut s m S hS)
  have hcomm : Commute A.after C :=
    clockProjection_boundedCommutes clock A.afterProjection hcutAfter hf
  have hroot : D.adjoint * D = C := by
    have hsq : star g * g = f := by
      funext y
      change conj (↑(Real.sqrt (clockClip R y)) : ℂ) * ↑(Real.sqrt (clockClip R y)) = ↑(clockClip R y)
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (clockClip_nonneg R y)]
    apply ContinuousLinearMap.ext
    intro v
    change D.adjoint (D v) = C v
    rw [show D.adjoint = clock.bounded (star g) from boundedAdj clock hg,
      boundedMul clock (bbStar hg) hg, hsq]
  have hfactor : (D * A.after).adjoint * (D * A.after) = A.balanceClockPrice clock R := by
    change star (D * A.after) * (D * A.after) = C * A.after
    rw [star_mul, A.after_project.1.star_eq]
    calc
      _ = (A.after * (D.adjoint * D)) * A.after := by
        change (A.after * D.adjoint) * (D * A.after) = _
        rw [mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [hroot, hcomm.eq, mul_assoc, A.after_project.2]
  have hp : (A.balanceClockPrice clock R).IsPositive :=
    hfactor ▸ ContinuousLinearMap.isPositive_adjoint_comp_self (D * A.after)
  refine ⟨hp.isSelfAdjoint, ContinuousLinearMap.nonneg_iff_isPositive.mpr hp,
    A.balanceClockPrice_supported clock R, ?_⟩
  have hC : ‖C‖ ≤ R^5 := by
    refine boundedNorm clock hf (pow_nonneg hR _) (fun y => ?_)
    change ‖(clockClip R y : ℂ)‖ ≤ R^5
    rw [Complex.norm_real, Real.norm_of_nonneg (clockClip_nonneg R y)]
    exact clockClip_le hR y
  change ‖C * A.after‖ ≤ R^5
  exact (norm_mul_le _ _).trans
    (((mul_le_mul_of_nonneg_left A.afterProjection.norm_le (norm_nonneg C)).trans_eq (mul_one _)).trans hC)

/-- An individual atom commutes with the clipped price when it reduces the supplied clock spectrum. -/
theorem balanceClockPrice_atom_commutes (clock : Spectral H Four) {R : ℝ} (hR : 0 ≤ R)
    (s : ι) (m : ℕ) (hcut : ∀ S, MeasurableSet S → Commute (A.atom s m) (clock.P S)) :
    Commute (A.atom s m) (A.balanceClockPrice clock R) := by
  have hc := clockProjection_boundedCommutes clock (A.atomProjection s m) hcut (clockClip_borel hR)
  exact hc.mul_right (A.atom_commutes_after s m)

end BalanceRanges


end QG.Scalar.Evaporation

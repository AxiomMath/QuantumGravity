import QG.Scalar.Scattering.LateTime.Angles.LateAngularInput

/-! The Cartesian row of a conserving principal term. The multiplier
uses the outgoing total, since the active input is on the same fibre.
The physical gate is redundant on the input wave. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private LowerClockSlotBound from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private lateRadialColumn_ae from QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot

variable {c : Constants} {x : Realized c} {m l n : ℕ} {E μ D B : ℝ}

def lateOutputSymbol (c : Constants) (ϑ : Cutoff) (w t : ℝ) (P : Four) : ℂ :=
  lateRadialSymbol ϑ w (t/c.hbar) (invariantMass P ^ 2 / P.1)

theorem measurable_lateOutputSymbol (c : Constants) (ϑ : Cutoff) (w t : ℝ) :
    Measurable (lateOutputSymbol c ϑ w t) := by
  obtain ⟨_,_,h⟩ := lateRadialSymbol_price ϑ
  apply (h w (t/c.hbar)).1.continuous.measurable.comp
    (f := fun P : Four => invariantMass P ^ 2 / P.1)
  unfold invariantMass minkowski
  fun_prop

def lateConservingRow (c : Constants) (ϑ : Cutoff) (w t : ℝ)
    (K : KernelRS (2+m) (2+l)) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
    (U : Sector (2+m+n)) (z : Shell n × Shell (2+l)) : ℂ :=
  (-1/2 : ℂ) * (lateOutputSymbol c ϑ w t (total (c.hbar • z.2)) *
    lateAngularRow c K i j (lateSlotInput U a i) z)

private theorem late_angular_mul (σ : Four → ℂ) (K : KernelRS (2+m) (2+l))
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l))
    {U : Sector (2+m+n)} (hj : LateWaveJet c U E μ D) (he : E ≤ B)
    (z : Shell n × Shell (2+l)) :
    lateAngularRow c (lowerClock_cutKernel B K) i j
      (fun y => σ (total (c.hbar • y.2)) * lateSlotInput U a i y) z =
    σ (total (c.hbar • z.2)) * lateAngularRow c K i j (lateSlotInput U a i) z := by
  simp only [lateAngularRow, ← mul_div_assoc, ← integral_const_mul]
  apply congrArg (· / (jac c (c.hbar • z.2) : ℂ))
  apply integral_congr_ae
  filter_upwards [ae_occupationFibreMeasure_total m (total (c.hbar • z.2))] with p hp
  by_cases h : (total p).1 ≤ B
  · simp only [lowerClock_cutKernel,ite_eq_left h,smul_inv_smul₀ c.quantum.ne']
    rw [hp]
    ring
  have hz : U (Fin.append (c.hbar⁻¹ • p) z.1) = 0 := by
    by_contra hn
    exact h ((total_le_freeTotal_append p z.1).trans ((hj.support _ hn).2.1.trans he))
  simp only [lateSlotInput,hz,Pi.zero_apply,mul_zero]

/-- The representative before the spin screen and the final occupation cut. -/
theorem late_conserving_row (p : Packets x) (ϑ : Cutoff) (w t : ℝ)
    {K : KernelRS (2+m) (2+l)} {u : x.H.E} {U : Sector (2+m+n)}
    (hu : x.F.wave (2+m+n) u =ᵐ[volume] U) (hj : LateWaveJet c U E μ D) (he : E ≤ B)
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hc : LowerClockSlotBound p (lowerClock_cutKernel B K) n i j C)
    (hk : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) :
    ⇑((-1/2 : ℂ) • fieldSlotOperator p (lowerClock_cutKernel B K) n i j hc
      (lateRadialColumn ϑ w m n a i t u)) =ᵐ[(volume : Measure (Shell n)).prod volume]
      lateConservingRow c ϑ w t K a i j U := by
  let σ := lateOutputSymbol c ϑ w t
  let f (y : Shell n × Shell (2+m)) := σ (total (c.hbar • y.2)) * lateSlotInput U a i y
  have hf : Measurable f := by
    have ht : Measurable (fun y : Shell n × Shell (2+m) => total (c.hbar • y.2)) := by
      unfold total nullVec
      fun_prop
    exact ((measurable_lateOutputSymbol c ϑ w t).comp ht).mul (hj.measurable_input a i)
  have hr : ⇑(lateRadialColumn ϑ w m n a i t u) =ᵐ[(volume : Measure (Shell n)).prod volume] f := by
    filter_upwards [lateRadialColumn_ae ϑ w m n a i u t,late_raw_input ϑ hu a i] with y hy hy'
    exact hy.trans (congrArg (σ (total (c.hbar • y.2)) * ·) hy')
  have hcut : Measurable (fun z : Shell (2+m) × Shell (2+l) =>
      lowerClock_cutKernel B K z.1 z.2 i j) := by
    refine Measurable.ite (measurableSet_le ?_ measurable_const) hk measurable_const
    unfold total nullVec
    fun_prop
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [late_angular_row p _ n i j hc hcut hf hr] with z hz
  exact congrArg ((-1/2 : ℂ) * ·) (hz.trans (late_angular_mul σ K a i j hj he z))

end QG.Scalar.Scattering

import QG.Scalar.Scattering.LateTime.Groups.LateGroupSlot
import QG.Scalar.Scattering.LateTime.Angles.LateAngularTerm

/-! The small incident ceiling removes the active gate exactly. The
conserving row retains the spectator energy and the physical margins. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n : ℕ}
    {K : KernelRS (2+m) (2+l)} {B E D L t δ ε κ : ℝ}
    {π : SignedPhasePartition (2+m+n)} {f : Shell n × Shell (2+m) → ℂ}
    {i : Spins (2+m)} {j : Spins (2+l)}

theorem LateLift.angular_row (H : LateLift p K B n)
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (hE : E ≤ gateActiveCap c B n) (hL : 0 ≤ L)
    (hf : LateGroupProfile c E D L f) {u : LowerClockCartesianL2 m n}
    (hu : ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f) :
    ⇑(H.angular i j u) =ᵐ[(volume : Measure (Shell n)).prod volume]
      lateAngularRow c K i j (lateGroupTerm c π t f) := by
  let e := gateActiveCap c B n
  have hcut : Measurable (fun z : Shell (2+m) × Shell (2+l) =>
      lowerClock_cutKernel e K z.1 z.2 i j) := by
    refine Measurable.ite (measurableSet_le ?_ measurable_const) hK measurable_const
    unfold total nullVec
    fun_prop
  refine (late_angular_row p _ n i j (H.slot i j) hcut (hf.measurable hL π t) hu).trans ?_
  refine Eventually.of_forall fun z => ?_
  dsimp only [lateAngularRow]
  apply congrArg (· / (jac c (c.hbar • z.2) : ℂ))
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  by_cases hw : (total w).1 ≤ gateActiveCap c B n
  · simp only [lowerClock_cutKernel,ite_eq_left hw]
  have hz : f (z.1,c.hbar⁻¹ • w) = 0 := by
    by_contra hn
    exact hw ((total_le_freeTotal_append w z.1).trans ((hf.support _ hn).2.trans hE))
  simp only [lateGroupTerm,hz,mul_zero]

theorem late_angular_row_ne {U : Shell n × Shell (2+m) → ℂ}
    {z : Shell n × Shell (2+l)} (h : lateAngularRow c K i j U z ≠ 0) :
    ∃ v, total v = total (c.hbar • z.2) ∧
      U (z.1,c.hbar⁻¹ • v) ≠ 0 ∧ K v (c.hbar • z.2) i j ≠ 0 := by
  by_contra! hz
  apply h
  unfold lateAngularRow
  dsimp only
  refine div_eq_zero_iff.mpr (Or.inl (integral_eq_zero_of_ae ?_))
  filter_upwards [ae_occupationFibreMeasure_total m (total (c.hbar • z.2))] with v hv
  rw [Pi.zero_apply]
  by_cases hu : U (z.1,c.hbar⁻¹ • v) = 0
  · rw [hu,mul_zero,mul_zero]
  rw [hz v hv hu,zero_mul]

theorem late_angular_support (hK : LateLabFloor κ K) (hκ : κ ∈ Ioc (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ c.hbar) (he : E ≤ 1)
    (hE : E ≤ c.hbar) (hf : LateGroupProfile c E D L f)
    (hr : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    {z : Shell n × Shell (2+l)} (hz : lateAngularRow c K i j (lateGroupTerm c π t f) z ≠ 0) :
    ‖z‖ ≤ 1 ∧ (freeTotal c.hbar (lateGroupLabel z)).1 ≤ E ∧
      LateLabRegion (κ*(ε^3)^8) E (c.hbar • z.2) := by
  obtain ⟨v,hv,hu,hk⟩ := late_angular_row_ne hz
  have hne := right_ne_zero_of_mul hu
  have hin := late_angular_margin hf hr hε hh hne
  have heq := (hf.support _ hne).2
  rw [late_group_label_energy] at heq
  simp only [smul_inv_smul₀ c.quantum.ne',hv] at heq
  have htot : (freeTotal c.hbar (lateGroupLabel z)).1 ≤ E := by
    rwa [late_group_label_energy]
  have hvf := hin.future (pow_pos hε.1 3)
  have hleg := hK _ _ hv hvf (hin.energy.trans he) i j hk
  have hle : κ * (ε^3)^8 ≤ invariantMass (total v) :=
    (mul_le_of_le_one_left (pow_nonneg (pow_nonneg hε.1.le _) _) hκ.2).trans
      ((pow_le_of_le_one (pow_nonneg hε.1.le _) (pow_le_one₀ hε.1.le hε.2)
        (by decide : 8 ≠ 0)).trans hin.mass)
  refine ⟨late_group_label_unit c (htot.trans hE),htot,⟨hv ▸ hin.energy,hv ▸ hle,fun a => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [hε.1]) hin.mass 8)
    hκ.1.le).trans (hleg a)

end QG.Scalar.Scattering

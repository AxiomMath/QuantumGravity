import QG.Scalar.Scattering.Reserves.ReserveProjectionDecay
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! The scalar kernel between two reserve profiles at a relative free date. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private reserve_profile_memLp from QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient
open private reserve_time_change reserve_profile_phase from QG.Scalar.Scattering.Reserves.ReserveFockPhase
open private reserve_read_apply reserve_read_fibre from QG.Scalar.Scattering.Reserves.ReserveProjectionDecay
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest
open private ae_occupationLogMassShell_cartesian restWave_of_shell_smul
  from QG.Scalar.Scattering.Radial.OccupationRadialPhase

variable {c : Constants} {x : Realized c} {M N : UpperMesh} {ϑ : Cutoff} {j k n : ℕ}

/-- The radial overlap at fixed spatial momentum, including the charge multiplier. -/
def fieldProfileKernel (p : Profile c M ϑ j) (q : Profile c N ϑ k)
    (A : Four → ℂ) (t : ℝ) (P : Space3) : ℂ :=
  ∫ y, cis (-(t / c.hbar) * (momentumAt ϑ P y).1) *
    ((p.value P y : ℂ) * (q.value P y : ℂ) * A (momentumAt ϑ P y))

theorem fieldProfileKernel_limits (p : Profile c M ϑ j) (q : Profile c N ϑ k)
    {A : Four → ℂ} (hA : IsBoundedBorel A) :
    (∀ t, Measurable (fieldProfileKernel p q A t)) ∧
      (∃ B : ℝ, ∀ t P, ‖fieldProfileKernel p q A t P‖ ≤ B) ∧
      ∀ P, Tendsto (fun t => fieldProfileKernel p q A t P) (cocompact ℝ) (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    let R (z : Space3 × ℝ) := momentumAt ϑ z.1 z.2
    have hR : Measurable R := by unfold R momentumAt massAt; fun_prop
    have hphase : Measurable (fun z => cis (-(t / c.hbar) * (R z).1)) := by
      unfold cis
      exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul hR.fst)))
    have hp := Complex.continuous_ofReal.measurable.comp p.measurable
    have hq := Complex.continuous_ofReal.measurable.comp q.measurable
    exact (hphase.mul ((hp.mul hq).mul (hA.1.comp hR))).stronglyMeasurable.integral_prod_right'.measurable
  · obtain ⟨B, hB, hbound⟩ := Recognition.bbBound hA
    refine ⟨B, fun t P => ?_⟩
    have hp := reserve_profile_memLp p P
    have hq := reserve_profile_memLp q P
    let a (y : ℝ) := ‖(p.value P y : ℂ)‖
    let b (y : ℝ) := ‖(q.value P y : ℂ)‖
    have hab : Integrable (fun y => a y * b y) := hp.1.norm.integrable_mul hq.1.norm
    have hmass : (∫ y, a y * b y) ≤ 1 := by
      refine (integral_mul_le_sqrt_integral_sq_mul hp.1.norm hq.1.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
      exact (mul_le_mul (Real.sqrt_le_sqrt hp.2) (Real.sqrt_le_sqrt hq.2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by rw [Real.sqrt_one, one_mul])
    unfold fieldProfileKernel
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    calc
      (∫ y, a y * b y * ‖A (momentumAt ϑ P y)‖) ≤ ∫ y, a y * b y * B :=
        integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) (hab.mul_const B)
          (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hbound _) (by positivity))
      _ = (∫ y, a y * b y) * B := integral_mul_const B _
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hmass hB
      _ = B := one_mul _
  · intro P
    exact (tendsto_logMass_oscillation ϑ P
      (fun y => (p.value P y : ℂ) * (q.value P y : ℂ) * A (momentumAt ϑ P y))).comp
      (reserve_time_change c)

private theorem occupationFockRestLp_charge_ae (ϑ : Cutoff) (n : ℕ) (i : Spins (2+n))
    {A : Four → ℂ} (hA : IsBoundedBorel A) (v : x.H.E) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      occupationFockRestLp c ϑ x.F n i (x.F.charge.bounded A v) z =
        A (momentumAt ϑ z.1.1 z.2) * occupationFockRestLp c ϑ x.F n i v z := by
  filter_upwards [ae_occupationLogMassShell_cartesian c ϑ n
    (fock_charge_bounded_wave x.F hA v (2+n)),
    occupationFockRestLp_ae c ϑ x.F n i (x.F.charge.bounded A v),
    occupationFockRestLp_ae c ϑ x.F n i v, ae_occupationLogMassProduct_restTotal n]
    with z hw hcharge hbase hrest
  have hT : freeTotal c.hbar (c.hbar⁻¹ • occupationLogMassShell ϑ z) =
      momentumAt ϑ z.1.1 z.2 := by
    rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne']
    exact total_shellAt_momentumAt ϑ z.1.2 hrest z.1.1 z.2
  rw [hT] at hw
  rw [hcharge, hbase]
  apply restWave_of_shell_smul
  unfold occupationLogMassShell at hw
  funext j
  simp only [invariant, hw, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (A _)]

/-- Reading a freely evolved reserve tensor against a second profile equals
reading the original profile after the spatial kernel acts on its charge. -/
theorem fieldProfileKernel_read (p : Profile c M ϑ j) (q : Profile c N ϑ k)
    {A : Four → ℂ} (hA : IsBoundedBorel A) (t : ℝ)
    {shapes : Space3 → Set (Shell (2+n))} {v : x.H.E}
    (hv : tensorRange x q shapes v) (i : Spins (2+n)) :
    reserveRadialCoefficient (n := n) p
        (occupationFockRestLp c ϑ x.F n i (x.F.free t (x.F.charge.bounded A v))) 0
      =ᵐ[reserveBaseMeasure n] reserveRadialCoefficient (n := n) q
        (occupationFockRestLp c ϑ x.F n i
          (x.F.charge.bounded (fun P => fieldProfileKernel p q A t P.2) v)) 0 := by
  let K := fieldProfileKernel p q A t
  let A' (P : Four) := K P.2
  let G : Lp ℂ 2 (occupationLogMassProduct n) :=
    occupationFockRestLp c ϑ x.F n i (x.F.charge.bounded A v)
  let H : Lp ℂ 2 (occupationLogMassProduct n) :=
    occupationFockRestLp c ϑ x.F n i (x.F.charge.bounded A' v)
  obtain ⟨hM, ⟨B, hB⟩, _⟩ := fieldProfileKernel_limits p q hA
  have hA' : IsBoundedBorel A' := ⟨(hM t).comp measurable_snd, B, fun P => hB t P.2⟩
  obtain ⟨b, hb⟩ := reserveRestFactor x q hv
  have hG : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n,
      G z = A (momentumAt ϑ z.1.1 z.2) * ((q.value z.1.1 z.2 : ℂ) * b z.1 i) := by
    filter_upwards [occupationFockRestLp_charge_ae ϑ n i hA v, hb] with z hcharge hfactor
    exact hcharge.trans (congrArg (_ * ·) (hfactor i))
  have hH : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n,
      H z = (q.value z.1.1 z.2 : ℂ) * (K z.1.1 * b z.1 i) := by
    filter_upwards [occupationFockRestLp_charge_ae ϑ n i hA' v, hb] with z hcharge hfactor
    rw [show H z = _ from hcharge, hfactor i]
    change K z.1.1 * ((q.value z.1.1 z.2 : ℂ) * b z.1 i) = _
    ring
  rw [occupationFockRestLp_free]
  refine (reserve_profile_phase p G (t / c.hbar)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hG, Measure.ae_ae_of_ae_prod hH] with z hGz hHz
  have hread : reserveRadialCoefficient (n := n) p G (-(t / c.hbar)) z = K z.1 * b z i := by
    unfold reserveRadialCoefficient K fieldProfileKernel
    rw [← integral_mul_const]
    refine integral_congr_ae (hGz.mono fun y hy => ?_)
    dsimp only
    rw [hy]
    ring
  change reserveRadialCoefficient (n := n) p G (-(t / c.hbar)) z =
    reserveRadialCoefficient (n := n) q H 0 z
  rw [hread]
  by_cases hP : eligible c N k z.1
  · exact (reserve_read_fibre q H z (K z.1 * b z i) hHz hP).symm
  · have hK : K z.1 = 0 := by simp [K, fieldProfileKernel, q.absent z.1 hP]
    have hzero : reserveRadialCoefficient (n := n) q H 0 z = 0 :=
      (reserve_read_apply (n := n) q H z).trans (by simp [q.absent z.1 hP])
    rw [hK, hzero, zero_mul]

end QG.Scalar.Scattering

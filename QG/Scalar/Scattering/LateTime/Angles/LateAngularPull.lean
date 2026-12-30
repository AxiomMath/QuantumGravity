import QG.Scalar.Scattering.LateTime.Angles.LateAngularBound
import QG.Scalar.Scattering.LateTime.Angles.LateShellTrack

/-! On a fixed fibre the two Jacobians can be estimated directly.
The coarea power is already in the conditional measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LateTreeBound lateTree_mul from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private lateOrdinary_ofReal_bound from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
open private LateLabDomain LateLabDomain.mk lateLab_jac_bound lateLab_jac_inv_bound
  from QG.Scalar.Scattering.LateTime.Angles.LateLabWeight
open private measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {r s m l n : ℕ} {K : KernelRS r s} {δ e B : ℝ}

/-- Restrict a Cartesian jet to the incident variable. -/
theorem LateLabJet.incoming {F : Shell r × Shell s → ℂ} {p : Shell r} {q : Shell s}
    (h : LateLabJet F (p,q) B) {J : ℝ} (hJ : B < J) :
    ∀ᶠ v in 𝓝 p, ‖F (p,q) - F (v,q)‖ ≤ J*‖p-v‖ := by
  have hm : LateMotion F (p,q) B := ⟨h.1,h.2.2⟩
  have hp : ContinuousAt (fun v => (v,q)) p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hp.eventually (hm.secant hJ)] with v hv
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)] using hv

def lateAngularPull (c : Constants) (K : KernelRS r s) : KernelRS r s :=
  fun p q i j => (jac c p : ℂ) * (((jac c q)⁻¹ : ℝ) : ℂ) * K p q i j

theorem measurable_lateAngularPull (c : Constants) {i : Spins r} {j : Spins s}
    (h : Measurable (fun z : Shell r × Shell s => K z.1 z.2 i j)) :
    Measurable (fun z : Shell r × Shell s => lateAngularPull c K z.1 z.2 i j) :=
  ((Complex.measurable_ofReal.comp ((measurable_jac c r).comp measurable_fst)).mul
    (Complex.measurable_ofReal.comp ((measurable_jac c s).comp measurable_snd).inv)).mul h

theorem late_angular_pull_row (c : Constants) (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) (U : Shell n × Shell (2+m) → ℂ)
    (z : Shell n × Shell (2+l)) :
    lateAngularRow c K i j U z =
      ∫ v, lateAngularPull c K v (c.hbar • z.2) i j * U (z.1,c.hbar⁻¹ • v)
        ∂occupationFibreMeasure m (total (c.hbar • z.2)) := by
  dsimp only [lateAngularRow]
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [lateAngularPull,Complex.ofReal_inv,div_eq_mul_inv]
  ring

theorem late_angular_pull_bound (c : Constants) (r s : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1:ℝ), ∀ {δ e B : ℝ} {K : KernelRS r s},
      δ ∈ Ioc (0:ℝ) 1 → e ≤ 1 → C/δ^b ≤ B → LateAngularBound K δ e B →
      LateAngularBound (lateAngularPull c K) δ e (4*B^2) := by
  let W (z : Shell r × Shell s) := (jac c z.1 : ℂ) * (((jac c z.2)⁻¹ : ℝ) : ℂ)
  have hw : LateTreeBound LateLabDomain (fun _ => W) :=
    lateTree_mul (lateOrdinary_ofReal_bound.mpr (lateLab_jac_bound c r s))
      (lateOrdinary_ofReal_bound.mpr (lateLab_jac_inv_bound c r s))
  obtain ⟨b,C,hC,h⟩ := hw
  refine ⟨b,C+1,by linarith,?_⟩
  intro δ e B K hδ he hB hk p q ht hq hp i j
  have hB₁ := (late_one_le_price hδ (show 1 ≤ C+1 by linarith)).trans hB
  have hB₀ := zero_lt_one.trans_le hB₁
  have hprice := (div_le_div_of_nonneg_right (le_add_of_nonneg_right (a:=C) zero_le_one)
    (pow_nonneg hδ.1.le b)).trans hB
  have hw' : LateLabJet W (p,q) B := by
    refine LateLabJet.mono (h δ hδ (p,q) (LateLabDomain.mk ht (hq.future hδ.1)
      (hq.energy.trans he) hq.mass ?_)) hprice
    rintro (a|a)
    · exact hp a
    exact hq.leg a
  obtain ⟨hK,hs⟩ := hk p q ht hq hp i j
  have hw₂ : ∀ᶠ v in 𝓝 p, ‖W (v,q)‖ < 2*B := by
    have hc : ContinuousAt (fun v => W (v,q)) p :=
      hw'.1.continuousAt.comp (f:=fun v => (v,q)) (continuousAt_id.prodMk continuousAt_const)
    exact hc.norm.eventually_lt continuousAt_const (hw'.2.1.trans_lt (by linarith))
  change ‖W (p,q)*K p q i j‖ ≤ _ ∧ ∀ᶠ v in 𝓝 p, total v = total q →
    ‖W (p,q)*K p q i j - W (v,q)*K v q i j‖ ≤ _
  refine ⟨?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hw'.2.1 hK (norm_nonneg _) hB₀.le).trans
      (by nlinarith only [sq_nonneg B])
  filter_upwards [hs,hw'.incoming (show B < 2*B by linarith),hw₂] with v hv hd hwv heq
  rw [show W (p,q)*K p q i j - W (v,q)*K v q i j =
    (W (p,q)-W (v,q))*K p q i j + W (v,q)*(K p q i j-K v q i j) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hd hK (norm_nonneg _) (by positivity))
    (mul_le_mul hwv.le (hv heq) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end QG.Scalar.Scattering

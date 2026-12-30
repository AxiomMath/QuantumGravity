import QG.Scalar.Scattering.Collision.Occupation.MarkedExitLogJetBounds
import QG.Scalar.Scattering.Collision.Occupation.BoundedMeasuredExitDerivative

/-! Actual log derivatives of the added-mark column in its two phase measures. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restLogTotal restLogTotal_future boundedRestKernelColumn_ae
  from QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives
open private markedExitEntry from QG.Scalar.Scattering.Collision.Occupation.MarkedExitLogJetBounds

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

private def markedExitMass (c : Constants) (x : ℝ) : ℝ :=
  c.vertex * Real.exp (logMassOfLogCollision c x)

private theorem continuous_markedExitMass (c : Constants) : Continuous (markedExitMass c) := by
  unfold markedExitMass logMassOfLogCollision
  fun_prop

private theorem markedExitMass_pos (c : Constants) (x : ℝ) : 0 < markedExitMass c x :=
  mul_pos (vertex_pos c) (Real.exp_pos _)

private def markedPointEnvelope (c : Constants) (C : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  3 * (C * Real.exp (logMassOfLogCollision c x)^3 *
    (1+Real.log (1/markedExitMass c x))^b / (markedExitMass c x)^6)

private theorem continuous_markedPointEnvelope (c : Constants) (C : ℝ) (b : ℕ) :
    Continuous (markedPointEnvelope c C b) := by
  have hz := continuous_markedExitMass c
  have hzp := markedExitMass_pos c
  have hlog : Continuous (fun x => 1+Real.log (1/markedExitMass c x)) :=
    continuous_const.add ((continuous_const.div hz (fun x => (hzp x).ne')).log
      (fun x => div_ne_zero one_ne_zero (hzp x).ne'))
  have hm : Continuous (fun x => Real.exp (logMassOfLogCollision c x)) := by
    unfold logMassOfLogCollision
    fun_prop
  exact continuous_const.mul (((continuous_const.mul (hm.pow 3)).mul (hlog.pow b)).div
    (hz.pow 6) (fun x => pow_ne_zero 6 (hzp x).ne'))

private theorem markedExitLogJet_bounded (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (hA : A.Rs ≤ 1/2) (hz : markedExitMass c x < 1) :
    ∃ B : ℝ, ∀ v, ‖markedExitLogJet A c k x v‖ ≤ B := by
  obtain ⟨C, _, b, hC⟩ := exists_markedExitLogJet_pointwise A c k hA
  exact ⟨markedPointEnvelope c C b x, hC x hz⟩

set_option maxHeartbeats 2400000 in
private theorem markedExitLogJet_measurable_fixed (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ) :
    Measurable (markedExitLogJet A c k x) :=
  (show Measurable (Function.uncurry (markedExitLogJet A c k)) from
    measurable_markedExitLogJet A c k).of_uncurry_left

/-- The distinguished jet of the added physical mark, with the outgoing
three-particle phase Jacobian already included. -/
def markedMeasuredExitLogJet (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (hA : A.Rs ≤ 1/2) : Lp (Lp ℂ 2 markedRestPhase) 2 angularPhase :=
  if hz : markedExitMass c x < 1 then
    boundedRestKernelColumn (markedExitLogJet_measurable_fixed A c k x)
      (markedExitLogJet_bounded A c k x hA hz).choose_spec
  else 0

private theorem markedMeasuredExitLogJet_ae (A : CollisionData) (c : Constants)
    (k : ℕ) (x : ℝ) (hA : A.Rs ≤ 1/2) (hz : markedExitMass c x < 1) :
    ∀ᵐ u ∂angularPhase, ∀ᵐ v ∂markedRestPhase,
      markedMeasuredExitLogJet A c k x hA u v = markedExitLogJet A c k x (u,v) := by
  unfold markedMeasuredExitLogJet
  rw [dite_eq_left hz]
  exact boundedRestKernelColumn_ae _ _

private theorem restLogTotal_mass (c : Constants) (x : ℝ) :
    invariantMass (restLogTotal c x) = Real.exp (logMassOfLogCollision c x) :=
  invariantMass_rest _ (Real.exp_nonneg _)

theorem markedMeasuredExitLogJet_zero (A : CollisionData) (c : Constants)
    (x : ℝ) (hA : A.Rs ≤ 1/2) :
    markedMeasuredExitLogJet A c 0 x hA = markedPhysicalRestColumnLp A c (restLogTotal c x) := by
  have he : c.vertex * invariantMass (restLogTotal c x) = markedExitMass c x := by
    rw [restLogTotal_mass]
    rfl
  by_cases hz : markedExitMass c x < 1
  · have hz' : c.vertex * invariantMass (restLogTotal c x) < 1 := he ▸ hz
    apply Lp.ext
    filter_upwards [markedMeasuredExitLogJet_ae A c 0 x hA hz,
      coe_markedPhysicalRestColumnLp A c hA (restLogTotal_future c x) hz'] with u hu hc
    apply Lp.ext
    filter_upwards [hu, markedPhysicalRestColumn_ae_eq A c hA (restLogTotal_future c x) hz' u]
      with v hv hv'
    rw [hc,hv,hv',markedExitLogJet,iteratedDeriv_zero, markedExitEntry]
  · have hn : ¬ (A.Rs ≤ 1/2 ∧ restLogTotal c x ∈ futureCone ∧
        c.vertex * invariantMass (restLogTotal c x) < 1) := fun h => hz (he ▸ h.2.2)
    rw [markedMeasuredExitLogJet, dite_eq_right hz, markedPhysicalRestColumnLp, dite_eq_right hn]

set_option maxHeartbeats 1500000 in
theorem hasDerivAt_markedMeasuredExitLogJet (A : CollisionData) (c : Constants)
    (k : ℕ) (x : ℝ) (hA : A.Rs ≤ 1/2) (hz : markedExitMass c x < 1) :
    HasDerivAt (fun y => markedMeasuredExitLogJet A c k y hA)
      (markedMeasuredExitLogJet A c (k+1) x hA) x := by
  obtain ⟨C, _, b, hC⟩ := exists_markedExitLogJet_pointwise A c (k+1) hA
  let E := markedPointEnvelope c C b
  have hN : ∀ᶠ y in 𝓝 x, markedExitMass c y < 1 :=
    (continuous_markedExitMass c).continuousAt.eventually (Iio_mem_nhds hz)
  have hE : ∀ᶠ y in 𝓝 x, E y < E x + 1 :=
    (continuous_markedPointEnvelope c C b).continuousAt.eventually (Iio_mem_nhds (lt_add_one (E x)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((hN.and hE) :
    {y | markedExitMass c y < 1 ∧ E y < E x + 1} ∈ 𝓝 x)
  have hI : Ioo (x-δ) (x+δ) ⊆ Metric.ball x δ := by
    intro y hy
    exact Metric.mem_ball.mpr (by
      rw [Real.dist_eq,abs_lt]; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have hX : x ∈ Ioo (x-δ) (x+δ) := ⟨by linarith,by linarith⟩
  have hB (y : ℝ) (hy : y ∈ Ioo (x-δ) (x+δ)) (v) :
      ‖markedExitLogJet A c (k+1) y v‖ ≤ E x+1 :=
    (hC y (hball (hI hy)).1 v).trans (hball (hI hy)).2.le
  let hm := markedExitLogJet_measurable_fixed A c
  have hd := hasDerivAt_measuredRestColumn_of_local_norm
    (g := fun y => markedMeasuredExitLogJet A c k y hA)
    (K := markedExitLogJet A c k) (J := markedExitLogJet A c (k+1))
    (μ := angularPhase) (ν := markedRestPhase) hX (hm k) (hm (k+1) x)
    (hN.mono fun y hy => markedMeasuredExitLogJet_ae A c k y hA hy)
    hB (fun y _ v => hasDerivAt_markedExitLogJet A c k y v)
  have he : markedMeasuredExitLogJet A c (k+1) x hA =
      boundedRestKernelColumn (μ := angularPhase) (ν := markedRestPhase) (hm (k+1) x) (hB x hX) := by
    apply Lp.ext
    filter_upwards [markedMeasuredExitLogJet_ae A c (k+1) x hA hz,
      boundedRestKernelColumn_ae (μ := angularPhase) (ν := markedRestPhase) (hm (k+1) x) (hB x hX)]
      with u hu hv
    apply Lp.ext
    filter_upwards [hu, hv] with v h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  exact hd

theorem hasDerivAt_markedPhysicalBareExit (A : CollisionData) (c : Constants)
    (x : ℝ) (hA : A.Rs ≤ 1/2) (hz : markedExitMass c x < 1) :
    HasDerivAt (fun y => markedPhysicalRestColumnLp A c (restLogTotal c y))
      (markedMeasuredExitLogJet A c 1 x hA) x := by
  simpa only [markedMeasuredExitLogJet_zero] using hasDerivAt_markedMeasuredExitLogJet A c 0 x hA hz

end QG.Scalar.Scattering

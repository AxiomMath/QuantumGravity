import QG.Scalar.Geometry.Dirichlet.ReducedSlope

/-! The unsourced action along differentiable auxiliary paths through the
stationary graph. The density argument is shared with the reduced slope. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

private theorem graph_action_analyticAt {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) :
    AnalyticAt ℝ B.A (coordinates 2 y, B.w (coordinates 2 y)) := by
  apply B.action_analytic
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hx := xNorm_nonneg 2 y
  exact (max_le ((coordinates_norm_le_xNorm hy.1).trans
    (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left hx)).trans_lt
      (B.graph_in_action y hy)

private theorem line_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → ℝ} {z : V} (hA : DifferentiableAt ℝ A z) (v : V) :
    HasDerivAt (fun t : ℝ => A (z + t • v)) (fderiv ℝ A z v) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  rw [one_smul] at h
  exact hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem realizeAux_line (p u : Auxiliary 2) (t : ℝ) :
    realizeAux (p + t • u) = realizeAux p + t • realizeAux u := by
  let S (i : AuxiliarySlot) := scalarDerivativeBCF [] (by simp) ∘L slot i
  have hr (i : AuxiliarySlot) : (⇑(S i (p + t • u)) : Function3) =
      ⇑(S i p) + t • ⇑(S i u) := by
    rw [map_add, map_smul]
    rfl
  exact Prod.ext (Prod.ext (hr (false, none)) (funext fun i => hr (false, some i)))
    (Prod.ext (hr (true, none)) (funext fun i => hr (true, some i)))

theorem auxFields_line_smooth {a v : Aux}
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f) (hv : QG.ScalarModel.variation v) (t : ℝ) :
    ∀ f ∈ auxFields (a + t • v), ∀ n : ℕ, ContDiff ℝ n f := by
  intro f hf n
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  have he : auxiliarySlot (a + t • v) i = auxiliarySlot a i + t • auxiliarySlot v i := by
    simpa only [zero_smul, add_zero] using auxiliarySlot_plane a v (0 : Aux) t 0 i
  rw [he]
  exact (ha _ (auxiliarySlot_mem a i) n).add ((hv _ (auxiliarySlot_mem v i)).2 n |>.const_smul t)

theorem stationary_action_aux_fderiv {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (u : Auxiliary 2) :
    fderiv ℝ B.A (coordinates 2 y, B.w (coordinates 2 y)) (0, u) = 0 := by
  let q := coordinates 2 y
  let p := B.w q
  have hAa := (graph_action_analyticAt B hy).differentiableAt
  have hstat := (B.constrained y hy hyS).1
  have hcompact (b : TestAux) (hb : compactAux b) :
      fderiv ℝ B.A (q, p) (0, includeAux 2 b) = 0 := by
    let j := includeAux 2 b
    have hline (t : ℝ) : ((q, p) : FieldInput) + t • ((0, j) : FieldInput) =
        (q, p + t • j) := Prod.ext (by simp) rfl
    have hreal (t : ℝ) : realizeAux (p + t • j) = B.lift y + t • testAux b := by
      rw [realizeAux_line, show realizeAux j = testAux b from realizeAux_test b]
      rfl
    have hc : Continuous (fun t : ℝ => xNorm 2 y + ‖p + t • j‖) := by fun_prop
    have hsmall₀ : xNorm 2 y + ‖p + (0 : ℝ) • j‖ < 2 * B.radius := by
      simpa only [zero_smul, add_zero] using B.graph_in_action y hy
    have hsmall := hc.continuousAt.eventually (gt_mem_nhds hsmall₀)
    have heq : (fun t : ℝ => Energy.action c y 0 (B.lift y + t • testAux b)) =ᶠ[𝓝 0]
        (fun t : ℝ => B.A (q, p + t • j)) := by
      filter_upwards [hsmall] with t ht
      have hs : ∀ f ∈ auxFields (realizeAux (p + t • j)), ∀ n : ℕ, ContDiff ℝ n f := by
        rw [hreal t]
        exact auxFields_line_smooth (fun f hf => (hstat.regular f hf).1) hb t
      rw [B.action_recovery y _ hyS ht hs, hreal t]
    have hder := line_fderiv (z := (q, p)) hAa ((0, j) : FieldInput)
    simp only [hline] at hder
    exact (hder.congr_of_eventuallyEq heq).unique (hstat.critical (testAux b) hb)
  let D := (fderiv ℝ B.A (q, p)).comp (ContinuousLinearMap.inr ℝ Phase (Auxiliary 2))
  have he : (fun a => D a) = (fun _ : Auxiliary 2 => 0) :=
    (dense_includeCompactAux 2).equalizer D.continuous continuous_const
      (funext fun b => hcompact b.val b.property)
  exact congrFun he u

/-- The full unsourced action is stationary along every differentiable
order-two auxiliary path through the selected lift at fixed free data. -/
theorem stationary_action_aux_path {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y)
    {p : ℝ → Auxiliary 2} (hp : p 0 = B.w (coordinates 2 y)) (hD : DifferentiableAt ℝ p 0)
    (hreg : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ f ∈ auxFields (realizeAux (p a)), ∀ k : ℕ, ContDiff ℝ k f) :
    HasDerivAt (fun a : ℝ => Energy.action c y 0 (realizeAux (p a))) 0 0 := by
  let q := coordinates 2 y
  have hp' : p 0 = B.w q := hp
  have hA : DifferentiableAt ℝ B.A (q, p 0) := by
    rw [hp']
    exact (graph_action_analyticAt B hy).differentiableAt
  have hpath : HasDerivAt (fun a : ℝ => (q, p a)) ((0, deriv p 0) : FieldInput) 0 :=
    (hasDerivAt_const _ q).prodMk hD.hasDerivAt
  have hcomp := hA.hasFDerivAt.comp_hasDerivAt 0 hpath
  have hzero : fderiv ℝ B.A (q, p 0) (0, deriv p 0) = 0 := by
    rw [hp']
    exact stationary_action_aux_fderiv B hy hyS (deriv p 0)
  rw [hzero] at hcomp
  apply hcomp.congr_of_eventuallyEq
  have hc : ContinuousAt (fun a : ℝ => xNorm 2 y + ‖p a‖) 0 :=
    hD.continuousAt.norm.const_add _
  have hsmall₀ : xNorm 2 y + ‖p 0‖ < 2 * B.radius := by rw [hp']; exact B.graph_in_action y hy
  filter_upwards [hreg, hc.eventually (gt_mem_nhds hsmall₀)] with a ha hsmall
  exact (B.action_recovery y (p a) hyS hsmall ha).symm

/-- Evaluating the lifted metric is jointly continuous in the order-two
auxiliary parameters and in space at fixed smooth free data. -/
theorem auxiliary_liftMetric_continuous {c : Constants} {y : Amp} (hy : SmoothEnergy y) :
    Continuous (fun z : Auxiliary 2 × Space3 => liftMetric c y (realizeAux z.1) z.2) := by
  have haux (i : AuxiliarySlot) :
      Continuous (fun z : Auxiliary 2 × Space3 => auxiliarySlot (realizeAux z.1) i z.2) := by
    simp only [auxiliarySlot_realizeAux]
    exact (((scalarDerivativeBCF [] (by simp)).comp (slot i)).continuous.comp continuous_fst).eval
      continuous_snd
  have h₀ : Continuous (fun z : Auxiliary 2 × Space3 => (realizeAux z.1).1.1 z.2) :=
    haux (false, none)
  have hN : Continuous (fun z : Auxiliary 2 × Space3 => 1 + (realizeAux z.1).2.1 z.2) :=
    (haux (true, none)).const_add _
  have hV (j : Axis) : Continuous (fun z : Auxiliary 2 × Space3 => (realizeAux z.1).2.2 j z.2) :=
    haux (true, some j)
  let h (z : Auxiliary 2 × Space3) := spatialMetric c y (realizeAux z.1) z.2
  let N (z : Auxiliary 2 × Space3) := 1 + (realizeAux z.1).2.1 z.2
  let V (z : Auxiliary 2 × Space3) (j : Axis) := (realizeAux z.1).2.2 j z.2
  have hh (i j : Axis) : Continuous (fun z => h z i j) := by
    have hP := (Energy.position_smooth hy (tt i j)).continuous.comp
      (continuous_snd : Continuous (Prod.snd : Auxiliary 2 × Space3 → Space3))
    change Continuous (fun z : Auxiliary 2 × Space3 =>
      (1 + (realizeAux z.1).1.1 z.2) * kr i j + c.kappa * position y (tt i j) z.2)
    exact ((h₀.const_add 1).mul_const _).add (hP.const_mul _)
  let B (z : Auxiliary 2 × Space3) (i : Axis) := ∑ j, h z i j * V z j
  have hB (i : Axis) : Continuous (fun z => B z i) := by
    dsimp only [B]
    fun_prop
  change Continuous (fun z => assemble (h z) (N z) (V z))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => hB j) j
    change Continuous (fun z => -(N z) ^ 2 + ∑ j, B z j * V z j)
    have hn : Continuous N := hN
    fun_prop
  · exact Fin.cases (hB i) (fun j => hh i j) j

end QG.Scalar.Fields

import QG.Scalar.Scattering.Collision.Generators.OrdinaryExitLogJetBounds
import QG.Scalar.Scattering.Collision.Occupation.BoundedMeasuredExitDerivative

/-! The ordinary log exit jets in the actual incident and outgoing L² norms. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restLogTotal restLogTotal_future boundedRestKernelColumn_ae
  from QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

private def ordinaryExitEnvelope (c : Constants) (n : ℕ) (C x : ℝ) : ℝ :=
  let z := c.vertex * Real.exp (logMassOfLogCollision c x)
  C*z^(n+2)*(max 1 (1+Real.log (1/z)))^((n+2)*(n+4))

private theorem continuous_ordinaryExitEnvelope (c : Constants) (n : ℕ) (C : ℝ) :
    Continuous (ordinaryExitEnvelope c n C) := by
  let z (x : ℝ) := c.vertex * Real.exp (logMassOfLogCollision c x)
  have hz : Continuous z := by unfold z logMassOfLogCollision; fun_prop
  have hJ : Continuous (fun x => 1 + Real.log (1/z x)) :=
    continuous_const.add ((continuous_const.div hz (fun x =>
      (mul_pos (vertex_pos c) (Real.exp_pos _)).ne')).log (fun x =>
        div_ne_zero one_ne_zero (mul_pos (vertex_pos c) (Real.exp_pos _)).ne'))
  exact (continuous_const.mul (hz.pow _)).mul ((continuous_const.max hJ).pow _)

private theorem ordinaryExitLogJet_bounded (A : CollisionData) (c : Constants) (n k : ℕ) (x : ℝ)
    (hR : A.R (2+(2+n)) ≤ Real.exp (-2)) :
    ∃ B : ℝ, ∀ v, ‖ordinaryExitLogJet A c n k x v‖ ≤ B := by
  obtain ⟨C, _, hC⟩ := exists_ordinaryExitLogJet_pointwise A n k
  exact ⟨ordinaryExitEnvelope c n C x, fun v => (hC A rfl hR c x v).1⟩

/-- The distinguished Hilbert-space jet of the ordinary exit on the
original incoming angular measure and outgoing unit-rest measure. -/
def ordinaryMeasuredExitLogJet (A : CollisionData) (c : Constants) (n k : ℕ) (x : ℝ)
    (hR : A.R (2+(2+n)) ≤ Real.exp (-2)) :
    Lp (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase :=
  boundedRestKernelColumn (measurable_ordinaryExitLogJet A c n k x)
    (ordinaryExitLogJet_bounded A c n k x hR).choose_spec

private theorem ordinaryMeasuredExitLogJet_ae (A : CollisionData) (c : Constants)
    (n k : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)) :
    ∀ᵐ u ∂angularPhase, ∀ᵐ v ∂ordinaryRestPhase n,
      ordinaryMeasuredExitLogJet A c n k x hR u v = ordinaryExitLogJet A c n k x (u,v) :=
  boundedRestKernelColumn_ae _ _

theorem ordinaryMeasuredExitLogJet_zero (A : CollisionData) (c : Constants)
    (n : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)) :
    ordinaryMeasuredExitLogJet A c n 0 x hR = ordinaryMixedRestColumnLp A c n (restLogTotal c x) := by
  apply Lp.ext
  filter_upwards [ordinaryMeasuredExitLogJet_ae A c n 0 x hR,
    coe_ordinaryMixedRestColumnLp A c n (restLogTotal_future c x)] with u hu hc
  apply Lp.ext
  filter_upwards [hu, ordinaryMixedRestColumn_ae_eq A c n (restLogTotal_future c x) u] with v hv hv'
  rw [hv, hc, hv', ordinaryExitLogJet_zero]

set_option maxHeartbeats 2500000 in
theorem hasDerivAt_ordinaryMeasuredExitLogJet (A : CollisionData) (c : Constants)
    (n k : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)) :
    HasDerivAt (fun y => ordinaryMeasuredExitLogJet A c n k y hR)
      (ordinaryMeasuredExitLogJet A c n (k+1) x hR) x := by
  obtain ⟨C, _, hC⟩ := exists_ordinaryExitLogJet_pointwise A n (k+1)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (x-1) (x+1)) (continuous_ordinaryExitEnvelope c n C).continuousOn
  have hE (y : ℝ) (hy : y ∈ Ioo (x-1) (x+1)) (v) :
      ‖ordinaryExitLogJet A c n (k+1) y v‖ ≤ B :=
    ((hC A rfl hR c y v).1).trans (hB ⟨y, Ioo_subset_Icc_self hy, rfl⟩)
  have hx : x ∈ Ioo (x-1) (x+1) := ⟨by linarith, by linarith⟩
  have hd := hasDerivAt_measuredRestColumn_of_local_norm
    (g := fun y => ordinaryMeasuredExitLogJet A c n k y hR)
    (K := ordinaryExitLogJet A c n k) (J := ordinaryExitLogJet A c n (k+1))
    (μ := angularPhase) (ν := ordinaryRestPhase n) hx
    (measurable_ordinaryExitLogJet A c n k) (measurable_ordinaryExitLogJet A c n (k+1) x)
    (Eventually.of_forall fun y => ordinaryMeasuredExitLogJet_ae A c n k y hR)
    hE (fun y _ v => hasDerivAt_ordinaryExitLogJet A c n k y v)
  have he : ordinaryMeasuredExitLogJet A c n (k+1) x hR =
      boundedRestKernelColumn (μ := angularPhase) (ν := ordinaryRestPhase n)
        (measurable_ordinaryExitLogJet A c n (k+1) x) (hE x hx) := by
    apply Lp.ext
    filter_upwards [ordinaryMeasuredExitLogJet_ae A c n (k+1) x hR,
      boundedRestKernelColumn_ae (μ := angularPhase) (ν := ordinaryRestPhase n)
        (measurable_ordinaryExitLogJet A c n (k+1) x) (hE x hx)] with u hu hv
    apply Lp.ext
    filter_upwards [hu, hv] with v h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  exact hd

theorem hasDerivAt_ordinaryPhysicalBareExit (A : CollisionData) (c : Constants)
    (n : ℕ) (x : ℝ) (hR : A.R (2+(2+n)) ≤ Real.exp (-2)) :
    HasDerivAt (fun y => ordinaryMixedRestColumnLp A c n (restLogTotal c y))
      (ordinaryMeasuredExitLogJet A c n 1 x hR) x := by
  simpa only [ordinaryMeasuredExitLogJet_zero] using hasDerivAt_ordinaryMeasuredExitLogJet A c n 0 x hR

set_option maxHeartbeats 2500000 in
/-- Whole angular and outgoing L² norms retain the fixed-degree estimate,
including vanishing when the differentiated window is outside its support. -/
theorem exists_ordinaryMeasuredExitLogJet_bound (A : CollisionData) (n k : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (A' : CollisionData), A'.χ = A.χ →
      ∀ (hR : A'.R (2+(2+n)) ≤ Real.exp (-2)) (c : Constants) (x : ℝ),
      ‖ordinaryMeasuredExitLogJet A' c n k x hR‖ ≤ ordinaryExitEnvelope c n E x ∧
      (ordinaryMeasuredExitLogJet A' c n k x hR ≠ 0 → 1 ≤ n ∧
        c.vertex * Real.exp (logMassOfLogCollision c x) < Real.exp 2 * A'.R (2+(2+n))) := by
  obtain ⟨C, hC0, hC⟩ := exists_ordinaryExitLogJet_pointwise A n k
  let V := Real.sqrt (angularPhase.real univ) * Real.sqrt ((ordinaryRestPhase n).real univ)
  refine ⟨V*C, by dsimp [V]; positivity, ?_⟩
  intro A' hχ hR c x
  have hP (v) := (hC A' hχ hR c x v).1
  have hN : 0 ≤ ordinaryExitEnvelope c n C x := by
    have hpos := vertex_pos c
    unfold ordinaryExitEnvelope
    positivity
  have hSame : ordinaryMeasuredExitLogJet A' c n k x hR =
      boundedRestKernelColumn (measurable_ordinaryExitLogJet A' c n k x) hP := by
    apply Lp.ext
    filter_upwards [ordinaryMeasuredExitLogJet_ae A' c n k x hR,
      boundedRestKernelColumn_ae (μ := angularPhase) (ν := ordinaryRestPhase n)
        (measurable_ordinaryExitLogJet A' c n k x) hP] with u hu hv
    apply Lp.ext
    filter_upwards [hu, hv] with v h₁ h₂
    exact h₁.trans h₂.symm
  refine ⟨?_,?_⟩
  · rw [hSame]
    exact (norm_boundedRestKernelColumn_le _ _ hN hP).trans_eq (by
      change V * ordinaryExitEnvelope c n C x = _
      unfold ordinaryExitEnvelope
      ring)
  · contrapose!
    intro h
    apply Lp.ext
    filter_upwards [ordinaryMeasuredExitLogJet_ae A' c n k x hR,
      Lp.coeFn_zero (E := Lp ℂ 2 (ordinaryRestPhase n)) (p := 2) (μ := angularPhase)] with u hu hz
    rw [hz, Pi.zero_apply]
    apply Lp.ext
    filter_upwards [hu, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ordinaryRestPhase n)] with v hv hw
    rw [hv, hw, Pi.zero_apply]
    by_contra hn
    obtain ⟨h1, h2⟩ := (hC A' hχ hR c x (u,v)).2 hn
    exact (h h1).not_gt h2

end QG.Scalar.Scattering

import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic

/-! Literal clock, shift and shear projections on the marked sphere. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock tangentMix rawEven φr)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private flatRicci_cutDerivative_angularProduct from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedSphereShiftRead (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Metric4)
    (p : QuotientPoint × Space3) : ℝ :=
  ∑ i : Axis, seedSphereShift D v i p * sphereGradient (H.atMode j) p.2 i

/-- The unweighted read is the physical shift divided by no angular factor. -/
theorem seedProjectedShift_eq (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Metric4)
    (r : ℝ) : seedProjectedShift D H j v r =
      (∫ n : Angle, seedSphereShiftRead D H j v ((0,r),n.val) ∂solid) / (r^2*angular j) := by
  simp only [seedProjectedShift, seedSphereShiftRead, seedSphereShift, neg_mul, Finset.sum_neg_distrib,
    integral_neg]

theorem seedSphere_shiftRead_contDiffAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {p : QuotientPoint × Space3} (hn : ‖p.2‖ = 1) {k : ℕ}
    (hk : k ≤ 3) (hm : ∀ i, ContDiffAt ℝ k (seedSphereShift D v i) p) :
    ContDiffAt ℝ k (seedSphereShiftRead D H j v) p := by
  have hn' : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  exact ContDiffAt.sum fun i _ => (hm i).mul
    (((sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn').of_le
      (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)).comp p contDiffAt_snd)

theorem seedSphere_shiftRead_cut (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {p : QuotientPoint × Space3} (hn : ‖p.2‖ = 1)
    (hm : ∀ i, DifferentiableAt ℝ (seedSphereShift D v i) p) :
    flatRicciCutDerivative (seedSphereShiftRead D H j v) p =
      ∑ i : Axis, flatRicciCutDerivative (seedSphereShift D v i) p * sphereGradient (H.atMode j) p.2 i := by
  have hn' : p.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hG (i : Axis) : DifferentiableAt ℝ (fun n : Space3 => sphereGradient (H.atMode j) n i) p.2 :=
    (sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn').differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (seedSphereShiftRead D H j v) p := by
    unfold seedSphereShiftRead
    exact DifferentiableAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hm i).fun_mul ((hG i).comp p differentiableAt_snd)
  exact (flatRicci_cutDerivative_hasDerivAt hd).unique
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (flatRicci_cutDerivative_hasDerivAt (hm i)).mul_const (sphereGradient (H.atMode j) p.2 i))

/-- The shifted angular block reads the canonical shape, even when the harmonic
trace-free Hessian vanishes in degrees zero and one. -/
theorem seedSphere_block_read (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Source)
    {r : ℝ} (hr : r ≠ 0) :
    (∫ n : Angle, dot3 (seedSphereBlock D v.1 ((0,r),n.val))
      (sphereHess (H.atMode j) n.val) ∂solid) =
      c.gamma * polarA c (angular j) * (rawEven D H v j r 0 / r) := by
  by_cases hj : j.degree < 2
  · have hA : polarA c (angular j) = 0 := by
      have h : j.degree = 0 ∨ j.degree = 1 := by omega
      rcases h with h | h <;> norm_num [angular,polarA,h]
    simp [seedSphere_low_hess H j hj, dot3, hA]
  · have hj' : (2 : ℝ) ≤ j.degree := by exact_mod_cast (show 2 ≤ j.degree by omega)
    let a := angular j
    let A := polarA c a
    have ha : 6 ≤ a := by
      dsimp [a,angular]
      nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
    have hγ := QG.Geometry.gamma_pos c
    have hA : A^2 = a*(a-2)/c.gamma := Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) hγ.le)
    have hScale (n : Angle) :
        dot3 (seedSphereBlock D v.1 ((0,r),n.val)) (sphereHess (H.atMode j) n.val) =
          (r^2)⁻¹ * dot3 (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val) := by
      change dot3 ((r^2)⁻¹ • _) _ = _
      simpa only [one_smul,mul_one] using dot3_scale ((r^2)⁻¹) 1
        (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val)
    rw [integral_congr_ae (.of_forall hScale), integral_const_mul]
    let I := ∫ n : Angle, dot3 (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val) ∂solid
    change (r^2)⁻¹ * I = c.gamma * A * (A * r * (I/(r^2*a*(a-2)))/r)
    have hAA : c.gamma * A^2 = a*(a-2) := by rw [hA]; field_simp [hγ.ne']
    calc
      _ = (c.gamma * A^2) * (I/(r^2*a*(a-2))) := by
        rw [hAA]; field_simp [hr, show a ≠ 0 by linarith, show a-2 ≠ 0 by linarith]
      _ = _ := by field_simp [hr]

/-- Differentiation of the clock projection is differentiation on the open
areal germ, including at the marked rim. -/
theorem seedSphere_clock_hasDerivAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ}
    (hFields : ∀ᶠ s in 𝓝 r, (0,s) ∈ D.patch ∧ ∀ n : Angle,
      ContDiffAt ℝ 1 (seedRicciLapse D v) ((0,s),n.val) ∧
        ContDiffAt ℝ 1 (seedRicciClock D v) ((0,s),n.val)) :
    HasDerivAt (seedProjectedClock D H j v)
      (readScalar H j (fun n => deriv (fun s => seedRicciClock D v ((0,s),n)) r)) r := by
  let Y := H.atMode j
  let F (p : QuotientPoint × Space3) := seedRicciClock D v p * Y p.2
  have hY (n : Space3) : ContDiffAt ℝ 1 Y n := (H.smooth j.degree j.component 1).contDiffAt
  have hg : (fun s => ∫ n : Angle, F ((0,s),n.val) ∂solid) =ᶠ[𝓝 r] seedProjectedClock D H j v := by
    filter_upwards [hFields] with s hs
    let L (n : Angle) := seedRicciLapse D v ((0,s),n.val) * Y n.val
    let K (n : Angle) := metricPair (v (radialMap D.q (0,s) n.val))
      (polarFrame D.q (0,s) n.val (1,0) 0) (polarFrame D.q (0,s) n.val (1,0) 0) * Y n.val
    have he (n : Angle) : F ((0,s),n.val) = (-s / D.k (0,s))*K n - D.V (0,s)*L n := by
      simp only [F,seedRicciClock,K,L]
      ring
    have hk := (D.chart.2.2.2 (0,s) hs.1).1.ne'
    have hr := (D.chart.2.2.2 (0,s) hs.1).2.1.ne'
    have hL : Integrable L solid := flatFace_integrableSphere_of_continuousAt fun n =>
      (((hs.2 n).1.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).mul (hY n.val).continuousAt)
    have hF : Integrable (fun n : Angle => F ((0,s),n.val)) solid :=
      flatFace_integrableSphere_of_continuousAt fun n =>
        (((hs.2 n).2.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).mul (hY n.val).continuousAt)
    have hK : Integrable K solid := by
      have hEq (n : Angle) : K n = (F ((0,s),n.val) + D.V (0,s)*L n) / (-s / D.k (0,s)) := by
        rw [he]
        field_simp [hk,hr]
        ring
      refine ((hF.add (hL.const_mul (D.V (0,s)))).div_const (-s/D.k (0,s))).congr ?_
      exact .of_forall fun n => (hEq n).symm
    rw [integral_congr_ae (.of_forall he), integral_sub (hK.const_mul _) (hL.const_mul _),
      integral_const_mul, integral_const_mul]
    unfold seedProjectedClock seedProjectedLapse readScalar
    change (-s/D.k (0,s)) * (∫ n : Angle, K n ∂solid) - D.V (0,s)*(∫ n : Angle, L n ∂solid) = _
    ring
  have hC (n : Angle) := (hFields.self_of_nhds.2 n).2
  refine ((flatRicciCut_integral_hasDerivAt (F := F) (fun n =>
    (hC n).mul ((hY n.val).comp (((0,r),n.val) : QuotientPoint × Space3) contDiffAt_snd))).congr_of_eventuallyEq hg.symm).congr_deriv ?_
  exact integral_congr_ae (.of_forall fun n => by
    change flatRicciCutDerivative (fun q => seedRicciClock D v q * Y q.2) ((0,r),n.val) =
      deriv (fun s => seedRicciClock D v ((0,s),n.val)) r * Y n.val
    rw [flatRicci_cutDerivative_angularProduct (hC n).differentiableAt_one (hY n.val).differentiableAt_one,
      (flatRicci_cutDerivative_hasDerivAt (hC n).differentiableAt_one).deriv])

/-- The physical shift read is differentiable at every positive cut, with the
canonical zero read in degree zero. -/
theorem seedSphere_shift_differentiableAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ} (hr : r ≠ 0)
    (hm : ∀ n : Angle, ∀ i, ContDiffAt ℝ 1 (seedSphereShift D v i) ((0,r),n.val)) :
    DifferentiableAt ℝ (seedProjectedShift D H j v) r := by
  let M (s : ℝ) := ∫ n : Angle, seedSphereShiftRead D H j v ((0,s),n.val) ∂solid
  have hM := flatRicciCut_integral_hasDerivAt (F := seedSphereShiftRead D H j v) (u := 0) (r := r)
    (fun n => seedSphere_shiftRead_contDiffAt D H j v (p := ((0,r),n.val)) (k := 1)
      (mem_sphere_zero_iff_norm.mp n.property) (by decide) (hm n))
  have he : seedProjectedShift D H j v = fun s => M s/s^2/angular j := by
    funext s
    rw [seedProjectedShift_eq,div_div]
  rw [he]
  exact ((hM.differentiableAt.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hr)).div_const _)

end QG.Scalar.Laboratory

import QG.Geometry.Constraints.RadialTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Fluxes on Euclidean coordinate spheres. Integration by parts with
radial tests first proves the divergence identity as a function of the
radius. Continuity gives the identity at every positive radius. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

theorem partialD_continuous {f : Function3} (h : ContDiff ℝ 1 f) (i : Axis) :
    Continuous (partialD f i) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem divergence_ibp {v : Vector3} {g : Function3} (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    Integrable (fun x => ∑ i, partialD g i x * v i x) ∧
      (∫ x, g x * divergence v x) = -(∫ x, ∑ i, partialD g i x * v i x) := by
  have hL (i : Axis) : Integrable (fun x => g x * partialD (v i) i x) :=
    (hg.continuous.mul (partialD_continuous (hv i) i)).integrable_of_hasCompactSupport hs.mul_right
  have hR (i : Axis) : Integrable (fun x => partialD g i x * v i x) :=
    ((partialD_continuous hg i).mul (hv i).continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (axis i)).mul_right
  refine ⟨integrable_finsetSum _ (fun i _ => hR i), ?_⟩
  simp only [divergence, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := v i)
      (v := axis i) (hR i) (hL i)
      ((hg.continuous.mul (hv i).continuous).integrable_of_hasCompactSupport hs.mul_right)
      (fun x _ => hg.differentiable one_ne_zero x)
      (fun x _ => (hv i).differentiable one_ne_zero x)

theorem surface_test {v : Vector3} (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hd : Integrable (divergence v)) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) (hp : tsupport φ ⊆ Ioi 0) :
    (∫ r, φ r * ∫ x in ball 0 r, divergence v x) = ∫ r, φ r * surfaceFlux v r := by
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hs
  obtain ⟨hg, he⟩ := divergence_ibp hv (radialTest_smooth hc hi hp) (radialTest_compact hs)
  rw [← radialTest_integral hd hi, he, polar_integral hg, ← integral_neg]
  have hr : (∫ r in Ioi (0 : ℝ), φ r * surfaceFlux v r) = ∫ r, φ r * surfaceFlux v r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r h
    rw [image_eq_zero_of_notMem_tsupport (mt (@hp r) h), zero_mul]
  rw [← hr]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr'
  have h (n : UnitSphere) :
      (∑ i, partialD (radialTest φ) i (r • n.val) * v i (r • n.val)) =
        -φ r * normalComponent v r n := by
    simp only [radialTest_sphere hc hi _ hr', normalComponent, Finset.mul_sum, mul_assoc]
  simp_rw [h, integral_const_mul, surfaceFlux]
  ring

theorem divergence_ball {v : Vector3} (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hd : Integrable (divergence v)) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball 0 r, divergence v x) = surfaceFlux v r := by
  let f := fun t => (∫ x in ball 0 t, divergence v x) - surfaceFlux v t
  have hc : Continuous f := (continuous_ball_integral hd).sub
    (continuous_surfaceFlux fun i => (hv i).continuous)
  have he : f =ᵐ[volume.restrict (Ioi 0)] (0 : ℝ → ℝ) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hs hp
    have ha := (hφ.continuous.fun_mul
      (continuous_ball_integral hd)).integrable_of_hasCompactSupport (μ := volume) hs.mul_right
    have hb := (hφ.continuous.fun_mul (continuous_surfaceFlux fun i =>
      (hv i).continuous)).integrable_of_hasCompactSupport (μ := volume) hs.mul_right
    simp only [smul_eq_mul, f, mul_sub]
    rw [integral_sub ha hb, surface_test hv hd hφ.continuous hs hp, sub_self]
  exact sub_eq_zero.mp
    (Measure.eqOn_open_of_ae_eq he isOpen_Ioi hc.continuousOn continuous_zero.continuousOn hr)

theorem surface_limit {v : Vector3} (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hd : Integrable (divergence v)) :
    Tendsto (surfaceFlux v) atTop (𝓝 (∫ x, divergence v x)) :=
  (ball_integral_limit hd).congr' ((eventually_gt_atTop 0).mono fun _ hr => divergence_ball hv hd hr)

theorem adm_surface (c : Constants) (z : Label) {p : Potentials} (hp : RegularPotential p) :
    Tendsto (fun r => surfaceFlux (admVector (metric c z p)) r / c.gamma)
      atTop (𝓝 (adm c p)) := by
  have hu := (hp.1 1).differentiable (by simp)
  have hd : divergence (admVector (metric c z p)) = fun x => -2 * grad2 p.u x :=
    funext fun x => admVector_div c z p x hu
  have hv (i : Axis) : ContDiff ℝ 1 (admVector (metric c z p) i) := by
    rw [show admVector (metric c z p) i = fun x => -2 * partialD p.u i x from
      funext fun x => admVector_metric c z p x (hu x) i]
    exact contDiff_const.mul (partialD_smooth (m := 1) (hp.1 2) i)
  have hi : Integrable (divergence (admVector (metric c z p))) := by
    rw [hd]
    exact hp.2.2.2.2.const_mul _
  have ht := (surface_limit hv hi).div_const c.gamma
  rw [hd, integral_const_mul, mul_div_right_comm] at ht
  exact ht

theorem momentum_surface {c : Constants} {z : Label} {p : Potentials} (hc : Constraints c z p)
    (hp : RegularPotential p) (hn : potentialNorm p < ∞) (i : Axis) :
    Tendsto (fun r => -2 * surfaceFlux (momentumVector (metric c z p) (piTensor c z p) i) r)
      atTop (𝓝 (momentum3 z i)) := by
  have hm (j k : Axis) : ContDiff ℝ 1 (fun x => metric c z p x j k) :=
    ((contDiff_const.add (hp.1 1)).mul contDiff_const).add
      (contDiff_const.mul ((z.1.1.val j k).smooth 1))
  have hY (j k : Axis) : ContDiff ℝ 1 (partialD (p.Y k) j) :=
    partialD_smooth (m := 1) (hp.2.1 k 2) j
  have hP (j k : Axis) : ContDiff ℝ 1 (fun x => piTensor c z p x j k) := by
    simp only [piTensor, Matrix.of_apply, div_eq_mul_inv]
    exact (((((z.2.1.val j k).smooth 1).mul contDiff_const).add (hY j k)).add (hY k j)).sub
      (contDiff_const.mul (ContDiff.sum fun l _ => hY l l))
  have hv (k : Axis) :
      ContDiff ℝ 1 (momentumVector (metric c z p) (piTensor c z p) i k) :=
    ContDiff.sum fun j _ => (hm i j).mul (hP j k)
  obtain ⟨hi, he⟩ := momentum_volume hc hp hn i
  have ht := (surface_limit hv hi).const_mul (-2)
  rw [neg_mul, he, neg_neg] at ht
  exact ht

end QG.Geometry

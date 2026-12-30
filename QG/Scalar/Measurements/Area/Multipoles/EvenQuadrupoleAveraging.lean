import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleVertexRead
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleCurvature
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleSolidAngle

/-! Differentiation of the physical polar read against solid angle. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private solidAngle_integral_hasDerivAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleSolidAngle
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private matchedRayDisplacement_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private continuous_polarQuadrupole_on_sphere from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleVertexRead
open private polarQuadrupole_screen_properties from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMatchedScreen

private theorem polarScreenCurvature_continuous (c : Constants) {z : Amp} (hz : Annular z)
    (I : Band) (H : Harmonics) (j : Fin 5) :
    Continuous (fun p : Angle × ℝ => p.2^2 *
      screenOpticalCurvature c z (2 * I.center-p.2,p.2 • p.1.val) (-1,p.1.val) p.1.val
        (tensorHarmonic H (polarQuadrupoleMode j) p.1.val)) := by
  let P (p : Angle × ℝ) : Four := (2 * I.center-p.2,p.2 • p.1.val)
  let K (p : Angle × ℝ) : Four := (-1,p.1.val)
  let h := fun i l x => freeMetricEntry c z x i l
  have hP : Continuous P :=
    (continuous_const.sub continuous_snd).prodMk
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hK : Continuous K := continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)
  have hS (i l : Axis) : Continuous (fun p : Angle × ℝ =>
      tensorHarmonic H (polarQuadrupoleMode j) p.1.val i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      ((continuous_polarQuadrupole_on_sphere H j).comp continuous_fst))
  have hCoord (i : Axis) : Continuous (fun p : Angle × ℝ => p.1.val i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hH (i l : Axis) : ContDiff ℝ 1 (fderiv ℝ (h i l)) :=
    (freeMetricEntry_contDiff c hz i l 2).fderiv_right (by norm_num)
  have hD (i l : Axis) : Continuous (fderiv ℝ (fderiv ℝ (h i l))) :=
    (hH i l).continuous_fderiv (by norm_num)
  have hEq (i l : Axis) (x V W : Four) :
      fderiv ℝ (fun y => fderiv ℝ (h i l) y V) x W =
        fderiv ℝ (fderiv ℝ (h i l)) x W V := by
    have hd := (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp x
      ((hH i l).differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt (fun y => fderiv ℝ (h i l) y V) _ x at hd
    rw [hd.fderiv]
    rfl
  change Continuous (fun p : Angle × ℝ => p.2^2 * ∑ i : Axis, ∑ l : Axis,
    tensorHarmonic H (polarQuadrupoleMode j) p.1.val i l *
      (fderiv ℝ (fun x => fderiv ℝ (h i l) x (K p)) (P p) (K p) -
        2 * (∑ j : Axis, p.1.val j *
          fderiv ℝ (fun x => fderiv ℝ (h l j) x (K p)) (P p) (unit4 i.succ)) +
        (∑ a : Axis, ∑ b : Axis, p.1.val a * p.1.val b *
          fderiv ℝ (fun x => fderiv ℝ (h a b) x (unit4 l.succ)) (P p) (unit4 i.succ))))
  simp_rw [hEq]
  have hSecond (i l : Axis) :
      Continuous (fun p => fderiv ℝ (fderiv ℝ (h i l)) (P p) (K p) (K p)) :=
    (((hD i l).comp hP).clm_apply hK).clm_apply hK
  have hMixed (i l j : Axis) :
      Continuous (fun p => p.1.val j *
        fderiv ℝ (fderiv ℝ (h l j)) (P p) (unit4 i.succ) (K p)) :=
    (hCoord j).mul ((((hD l j).comp hP).clm_apply continuous_const).clm_apply hK)
  have hSpatial (i l a b : Axis) :
      Continuous (fun p => p.1.val a * p.1.val b *
        fderiv ℝ (fderiv ℝ (h a b)) (P p) (unit4 i.succ) (unit4 l.succ)) :=
    ((hCoord a).mul (hCoord b)).mul
      ((((hD a b).comp hP).clm_apply continuous_const).clm_apply continuous_const)
  apply (continuous_snd.pow 2).mul
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (hS i l).mul (((hSecond i l).sub
      (continuous_const.mul (continuous_finsetSum _ fun j _ => hMixed i l j))).add
      (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hSpatial i l a b))

/-- The averaged optical derivative is the solid-angle integral of the
physical curvature on the original matched cone. -/
theorem polarQuadrupole_weightedStrain_hasDerivAt
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (H : Harmonics) (j : Fin 5) {r : ℝ} (hr : 0 < r) :
    let strain := matchedScreenStrain c H z U (polarQuadrupoleMode j)
    DifferentiableAt ℝ strain r ∧
      HasDerivAt (fun t => t^2 * deriv strain t)
        ((∫ n : Angle, r^2 *
          screenOpticalCurvature c z (2 * I.center-r,r • n.val) (-1,n.val) n.val
            (tensorHarmonic H (polarQuadrupoleMode j) n.val) ∂solid) / c.kappa) r := by
  intro strain
  let S (n : Angle) := tensorHarmonic H (polarQuadrupoleMode j) n.val
  let P (p : Angle × ℝ) : Four := (2 * I.center-p.2,p.2 • p.1.val)
  let K (p : Angle × ℝ) : Four := (-1,p.1.val)
  let σ (p : Angle × ℝ) :=
    dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) p.1.val p.2) 0) (S p.1)
  let V (p : Angle × ℝ) : Space3 × ℝ := (p.1.val,p.2)
  let X (i : Axis) (p : Angle × ℝ) : Space3 × ℝ := (screenAxis p.1.val i,0)
  let q (p : Angle × ℝ) := ∑ i : Axis, ∑ l : Axis, S p.1 i l * freeMetricEntry c z (P p) i l
  let q₁ (p : Angle × ℝ) := ∑ i : Axis, ∑ l : Axis,
    S p.1 i l * fderiv ℝ (fun x => freeMetricEntry c z x i l) (P p) (K p)
  let B (i : Axis) (p : Angle × ℝ) := fderiv ℝ (rayDisplacement U) (V p) (X i p)
  let B₁ (i : Axis) (p : Angle × ℝ) := fderiv ℝ (fderiv ℝ (rayDisplacement U)) (V p) (0,1) (X i p)
  let v (p : Angle × ℝ) := ∑ i : Axis, ∑ l : Axis, S p.1 i l * (B i p).2 l
  let v₁ (p : Angle × ℝ) := ∑ i : Axis, ∑ l : Axis, S p.1 i l * (B₁ i p).2 l
  let F (p : Angle × ℝ) := q p + 2 * v p / p.2
  let D (p : Angle × ℝ) := q₁ p + (2 * v₁ p * p.2 - 2 * v p) / p.2^2
  let C (p : Angle × ℝ) := p.2^2 * screenOpticalCurvature c z (P p) (K p) p.1.val (S p.1)
  let G : Set (Angle × ℝ) := {p | 0 < p.2}
  have hn (n : Angle) : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
  have hP : Continuous P :=
    (continuous_const.sub continuous_snd).prodMk
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hK : Continuous K := continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)
  have hV : Continuous V := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hX (i : Axis) : Continuous (X i) := by
    unfold X screenAxis
    exact (continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_const
  have hS (i l : Axis) : Continuous (fun p : Angle × ℝ => S p.1 i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      ((continuous_polarQuadrupole_on_sphere H j).comp continuous_fst))
  have hB (i : Axis) : ContinuousOn (B i) G := by
    intro p hp
    have hd : ContinuousAt (fderiv ℝ (rayDisplacement U)) (V p) :=
      (matchedRayDisplacement_contDiffAt hU p.1.val (hn p.1) hp 2).continuousAt_fderiv
        (by norm_num)
    have hc : ContinuousAt (fun p => fderiv ℝ (rayDisplacement U) (V p)) p :=
      hd.comp' hV.continuousAt
    exact (hc.clm_apply (hX i).continuousAt).continuousWithinAt
  have hB₁ (i : Axis) : ContinuousOn (B₁ i) G := by
    intro p hp
    have hd : ContDiffAt ℝ 2 (fderiv ℝ (rayDisplacement U)) (V p) :=
      (matchedRayDisplacement_contDiffAt hU p.1.val (hn p.1) hp 3).fderiv_right (by norm_num)
    exact ((((hd.continuousAt_fderiv (by norm_num)).comp' hV.continuousAt).clm_apply
      continuousAt_const).clm_apply (hX i).continuousAt).continuousWithinAt
  have hq : Continuous q := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (hS i l).mul ((freeMetricEntry_contDiff c hz i l 0).continuous.comp hP)
  have hq₁ : Continuous q₁ := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (hS i l).mul ((((freeMetricEntry_contDiff c hz i l 1).continuous_fderiv
      (by norm_num)).comp hP).clm_apply hK)
  have hv : ContinuousOn v G := continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
    (hS i l).continuousOn.mul ((QG.Scalar.Geometry.Gauge.coordinate l.succ).continuous.comp_continuousOn
      (hB i))
  have hv₁ : ContinuousOn v₁ G := continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
    (hS i l).continuousOn.mul ((QG.Scalar.Geometry.Gauge.coordinate l.succ).continuous.comp_continuousOn
      (hB₁ i))
  have hF : ContinuousOn F G := hq.continuousOn.add
    ((continuousOn_const.mul hv).div continuous_snd.continuousOn fun _ hp => (show _ < _ from hp).ne')
  have hD : ContinuousOn D G := hq₁.continuousOn.add
    ((((continuousOn_const.mul hv₁).mul continuous_snd.continuousOn).sub (continuousOn_const.mul hv)).div
      (continuous_snd.pow 2).continuousOn fun _ hp => pow_ne_zero _ (show _ < _ from hp).ne')
  have hQ (n : Angle) (t : ℝ) : HasDerivAt (fun u => q (n,u)) (q₁ (n,t)) t := by
    have hp : HasDerivAt (fun u => P (n,u)) (K (n,t)) t := by
      simpa only [P,K,zero_sub,one_smul, Pi.sub_apply] using ((hasDerivAt_const t (2 * I.center)).sub
        (hasDerivAt_id' t)).prodMk ((hasDerivAt_id' t).smul_const n.val)
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => by
      have h := ((freeMetricEntry_contDiff c hz i l 1).differentiable one_ne_zero (P (n,t)))
        |>.hasFDerivAt.comp_hasDerivAt t hp
      exact h.const_mul (S n i l)
  have hBV (n : Angle) (t : ℝ) (ht : 0 < t) (i : Axis) :
      HasDerivAt (fun u => B i (n,u)) (B₁ i (n,t)) t := by
    have hL : HasDerivAt (fun u : ℝ => V (n,u)) ((0,1) : Space3 × ℝ) t :=
      (hasDerivAt_const t n.val).prodMk (hasDerivAt_id' t)
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (rayDisplacement U)) (V (n,t)) :=
      (matchedRayDisplacement_contDiffAt hU n.val (hn n) ht 2).fderiv_right (by norm_num)
    simpa only [B, B₁, X, Function.comp_apply, map_zero, add_zero] using
      (((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hL).clm_apply
        (hasDerivAt_const t (X i (n,t))))
  have hVd (n : Angle) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => v (n,u)) (v₁ (n,t)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ =>
      ((QG.Scalar.Geometry.Gauge.coordinate l.succ).hasFDerivAt.comp_hasDerivAt t
        (hBV n t ht i)).const_mul (S n i l)
  have hFd (n : Angle) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => F (n,u)) (D (n,t)) t := by
    have hd := (hQ n t).add (((hVd n t ht).const_mul 2).fun_div (hasDerivAt_id' t) ht.ne')
    change HasDerivAt (fun u => F (n,u))
      (q₁ (n,t) + (2 * v₁ (n,t) * t - 2 * v (n,t) * 1) / t^2) t at hd
    simpa only [D,mul_one] using hd
  have hEq (n : Angle) (t : ℝ) (ht : 0 < t) : σ (n,t) = F (n,t) := by
    have he (i : Axis) : B i (n,t) =
        fderiv ℝ (fun m => rayDisplacement U (m,t)) n.val (screenAxis n.val i) := by
      have hL : HasFDerivAt (fun m : Space3 => (m,t))
          ((ContinuousLinearMap.id ℝ Space3).prod 0) n.val :=
        (hasFDerivAt_id n.val).prodMk (hasFDerivAt_const t n.val)
      have h := ((matchedRayDisplacement_contDiffAt hU n.val (hn n) ht 1).differentiableAt
        one_ne_zero).hasFDerivAt.comp n.val hL
      exact (congrArg (fun L : Space3 →L[ℝ] Four => L (screenAxis n.val i)) h.fderiv).symm
    change _ = q (n,t) + 2 * v (n,t) / t
    have hs := polarQuadrupole_matchedScreen_pointwise hz hU H j n ht
    change σ (n,t) = dot3 (Matrix.of (freeMetricEntry c z (P (n,t)))) (S n) +
      (2 / t) * ∑ i : Axis, ∑ l : Axis, S n i l *
        (fderiv ℝ (fun m => rayDisplacement U (m,t)) n.val (screenAxis n.val i)).2 l at hs
    have hqEq : dot3 (Matrix.of (freeMetricEntry c z (P (n,t)))) (S n) = q (n,t) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hs, hqEq]
    unfold v
    simp_rw [he]
    ring
  have hWeighted (n : Angle) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => u^2 * D (n,u)) (C (n,t)) t := by
    obtain ⟨hS₀,hPS,hSP,hTr⟩ :=
      polarQuadrupole_screen_properties H j (mem_sphere_zero_iff_norm.mp n.property)
    have hd := matchedSky_screenOpticalDerivative hz hU n hS₀ hPS hSP hTr ht
    have he : (fun u => u^2 * D (n,u)) =ᶠ[𝓝 t]
        (fun u => u^2 * deriv (fun v => σ (n,v)) u) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have h : (fun v => σ (n,v)) =ᶠ[𝓝 u] fun v => F (n,v) := by
        filter_upwards [Ioi_mem_nhds (show 0 < u from hu)] with v hv'
        exact hEq n v hv'
      rw [h.deriv_eq, (hFd n u hu).deriv]
    apply (hd.congr_of_eventuallyEq he).congr_deriv
    exact screenOpticalDerivative_eq_curvature c hz (P (n,t)) (K (n,t))
      (mem_sphere_zero_iff_norm.mp n.property) t hS₀ hPS
  have hAvg (t : ℝ) (ht : 0 < t) : HasDerivAt strain
      ((∫ n : Angle, D (n,t) ∂solid) / c.kappa) t := by
    apply ((solidAngle_integral_hasDerivAt ht hF hD hFd).div_const _).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u hu
    unfold strain matchedScreenStrain
    congr 1
    exact integral_congr_ae (ae_of_all _ fun n => hEq n u hu)
  refine ⟨(hAvg r hr).differentiableAt, ?_⟩
  have hC := solidAngle_integral_hasDerivAt hr ((continuous_snd.pow 2).continuousOn.mul hD)
    (polarScreenCurvature_continuous c hz I H j).continuousOn hWeighted
  apply (hC.div_const c.kappa).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  change t^2 * deriv strain t = (∫ n : Angle, t^2 * D (n,t) ∂solid) / c.kappa
  rw [integral_const_mul, (hAvg t ht).deriv, mul_div_assoc]


end QG.Scalar.Laboratory

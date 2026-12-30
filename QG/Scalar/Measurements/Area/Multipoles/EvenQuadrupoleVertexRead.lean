import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleVertex
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFlux

/-! The polar radius-weighted solid-angle read at the matched vertex. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private rayCap from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleVertex
open private polarQuadrupole_tensorHarmonic_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private theorem continuous_polarQuadrupole_on_sphere (H : Harmonics) (j : Fin 5) :
    Continuous (fun n : Angle => tensorHarmonic H (polarQuadrupoleMode j) n.val) := by
  let P (n : Angle) : Mat3 := Project n.val
  have hP : Continuous P := by
    apply continuous_pi fun i => continuous_pi fun l => ?_
    have he (n : Angle) : P n i l = (1 : Mat3) i l - n.val i * n.val l := by
      rw [show P n = _ from project_as_rank_one n.val (mem_sphere_zero_iff_norm.mp n.property)]
      rfl
    simp_rw [he]
    exact continuous_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_subtype_val))
  simp_rw [polarQuadrupole_tensorHarmonic_eq]
  let Q : Mat3 := (2 : ℝ) • quadrupoleMatrix H j
  change Continuous (fun n : Angle => Real.sqrt (1/12) •
    (P n * Q * P n - (trace (P n * Q) / 2) • P n))
  have hM : Continuous (fun n => P n * Q * P n) := (hP.mul continuous_const).mul hP
  have hT : Continuous (fun n => trace (P n * Q) / 2) := by
    unfold Matrix.trace
    apply Continuous.div_const
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (hP.mul continuous_const))
  have hRoot : Continuous (fun _ : Angle => Real.sqrt (1/12)) := continuous_const
  exact hRoot.smul (hM.sub (hT.smul hP))

/-- The radius-weighted polar strain is continuous through the common tip
on the original matched rays, for the canonical solid-angle measure. -/
theorem matchedSky_polarRadiusStrain_continuousOn
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (H : Harmonics) (j : Fin 5) :
    ContinuousOn (fun r => r * matchedScreenStrain c H z U (polarQuadrupoleMode j) r) (Ici 0) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let S (n : Angle) := tensorHarmonic H (polarQuadrupoleMode j) n.val
  let P (t : ℝ) (n : Angle) : Four := (2 * I.center-t,t • n.val)
  let B (t : ℝ) (n : Angle) (i l : Axis) :=
    (fderiv ℝ (fun m => rayDisplacement U (m,t)) n.val (screenAxis n.val i)).2 l
  let F (t : ℝ) (n : Angle) :=
    t * dot3 (Matrix.of (freeMetricEntry c z (P t n))) (S n) +
      2 * ∑ i : Axis, ∑ l : Axis, S n i l * B t n i l
  have he (t : ℝ) (ht : 0 ≤ t) : t * matchedScreenStrain c H z U (polarQuadrupoleMode j) t =
      (∫ n : Angle, F t n ∂solid) / c.kappa := by
    rcases ht.eq_or_lt with h₀ | ht
    · rw [← h₀]
      simp [F, B, matchedSky_screenDisplacement_tip_eq_zero hU]
    · unfold matchedScreenStrain
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      refine ae_of_all _ fun n => ?_
      change t * dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a)
        n.val t) 0) (S n) = F t n
      rw [polarQuadrupole_matchedScreen_pointwise hz hU H j n ht]
      change t * (dot3 (Matrix.of (freeMetricEntry c z (P t n))) (S n) +
        2 / t * (∑ i : Axis, ∑ l : Axis, S n i l * B t n i l)) = F t n
      unfold F
      field_simp [ht.ne']
  intro r hr
  let b := r+1
  have hb : 0 < b := by dsimp [b]; have : 0 ≤ r := hr; linarith
  have hRb : Icc (0 : ℝ) b ∈ 𝓝[Ici 0] r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show r < b by dsimp [b]; linarith))] with t ht htb
    exact ⟨ht,htb.le⟩
  have hCont : ContinuousOn (fun t => (∫ n : Angle, F t n ∂solid) / c.kappa) (Icc 0 b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.div_const
    let T := Icc (0 : ℝ) b
    let G (t : T) (n : Angle) := F t.val n
    have hS : Continuous S := continuous_polarQuadrupole_on_sphere H j
    have hP : Continuous (fun q : T × Angle => P q.1.val q.2) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))
    have hB (i l : Axis) : Continuous (fun q : T × Angle => B q.1.val q.2 i l) := by
      let M (q : T × Angle) : Space3 × ℝ := (q.2.val,q.1.val)
      have hM : Continuous M := (continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)
      have hC := matchedSky_screenDisplacement_continuousOn_cap hU hb i
      have h := hC.comp_continuous hM (fun q => ⟨by
        change 0 < ‖q.2.val‖
        rw [mem_sphere_zero_iff_norm.mp q.2.property]; norm_num,q.1.property⟩)
      exact (QG.Scalar.Geometry.Gauge.coordinate l.succ).continuous.comp h
    have hG : Continuous G.uncurry := by
      unfold G Function.uncurry F dot3
      apply Continuous.add
      · apply (continuous_subtype_val.comp continuous_fst).mul
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
          (((freeMetricEntry_contDiff c hz i l 0).continuous).comp hP).mul
            ((continuous_apply l).comp ((continuous_apply i).comp (hS.comp continuous_snd)))
      · exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
          ((continuous_apply l).comp ((continuous_apply i).comp (hS.comp continuous_snd))).mul
            (hB i l))
    simpa only [G, Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := solid) hG isCompact_univ
  exact ((hCont r ⟨hr,by dsimp [b]; linarith⟩).mono_of_mem_nhdsWithin hRb).congr_of_eventuallyEq (by
    filter_upwards [hRb] with t ht
    exact he t ht.1) (he r hr)


end QG.Scalar.Laboratory

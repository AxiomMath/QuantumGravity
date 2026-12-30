import QG.Scalar.Measurements.Stations.Rays.StationCapCanonicalPoint
import QG.Scalar.Measurements.Stations.Rays.StationCapResidual
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.Area.Traces.RadialEnergy

/-! Comparison of the integrated wave energy and canonical cut data. -/

noncomputable section

open MeasureTheory Set Matrix QG.Scalar.Laboratory
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

def stationCapData (b : ℝ) (n : ℕ) (f p : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..b, (p x)^2 + Area.Cone.degreeDensity n f x

theorem stationCapCanonical {N M : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ K ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {b : ℝ} {n : ℕ}
      {u v : ℝ × ℝ → ℝ},
    0 < b → 1 ≤ n → StationWaveControl b 0 N 0 u v →
    ∀ (A : ℝ × ℝ → Matrix ι ι ℝ) (Y : ℝ × ℝ → ι → ℝ),
    (∀ x ∈ Ioc 0 b, ContinuousAt A (0,x) ∧ ‖A (0,x)‖ ≤ M ∧ ContDiffAt ℝ 1 Y (0,x)) →
    let E := fun i x => stationWaveDensity (stationCapMass u n) (fun q => Y q i) (0,x)
    let P := fun i x => facePolarMomentum (A (0,x)) (Y (0,x)) (fderiv ℝ Y (0,x) (1,0)) i
    let I := ∑ i, ∫ x in (0:ℝ)..b, E i x
    let J := ∑ i, stationCapData b n (fun x => Y (0,x) i) (P i)
    (∀ i, IntervalIntegrable (E i) volume 0 b) →
    (∀ i, IntervalIntegrable (fun x => (P i x)^2 +
      Area.Cone.degreeDensity n (fun x => Y (0,x) i) x) volume 0 b) ∧
    0 ≤ J ∧ I ≤ K*J ∧ J ≤ K*I := by
  obtain ⟨K, hK, hCompare⟩ := stationCapCanonicalPoint hN hM
  refine ⟨K, hK, ?_⟩
  intro ι _ b n u v hb hn hControl A Y hFields E P I J hE
  let a : ℝ := (n:ℝ)*(n+1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hn'
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let g (i : ι) (x : ℝ) := Y (0,x) i
  let F (i : ι) (x : ℝ) := (P i x)^2 + Area.Cone.degreeDensity n (g i) x
  let Et (x : ℝ) := ∑ i, E i x
  let Ft (x : ℝ) := ∑ i, F i x
  have hPoint (x : ℝ) (hx : x ∈ Ioc 0 b) : Et x ≤ K * Ft x ∧ Ft x ≤ K * Et x := by
    obtain ⟨hxN, hkLow, hkHigh, _⟩ := hControl.bounds (0,x) le_rfl (by simpa only [zero_add] using hx.2)
      hx.1.le
    obtain ⟨_, hA, hY⟩ := hFields x hx
    let Yt := fderiv ℝ Y (0,x) (1,0)
    let Yx := fderiv ℝ Y (0,x) (0,1)
    have hComponent (i : ι) (d : ℝ × ℝ) :
        fderiv ℝ (fun q => Y q i) (0,x) d = (fderiv ℝ Y (0,x) d) i := by
      rw [fderiv_apply hY.differentiableAt_one i]
      rfl
    have ht (i : ι) : angularSliceDeriv (fun q => Y q i) (0,x) = Yt i :=
      (angularSliceDeriv_eq ((contDiffAt_pi.mp hY i).differentiableAt_one)).trans (hComponent i _)
    have hr (i : ι) : radialSliceDeriv (fun q => Y q i) (0,x) = Yx i :=
      (radialSliceDeriv_eq ((contDiffAt_pi.mp hY i).differentiableAt_one)).trans (hComponent i _)
    have hg (i : ι) : deriv (g i) x = Yx i := hr i
    have hWave : Et x = ∑ i, ((Yt i)^2 + (Yx i)^2 +
        (1 + a*(1+x^2*u (0,x))/x^2) * (Y (0,x) i)^2) := by
      simp only [Et, E, stationWaveDensity, ht, hr, stationCapMass, a]
    have hData : Ft x = ∑ i, ((facePolarMomentum (A (0,x)) (Y (0,x)) Yt i)^2 +
        ((Yx i)^2 + a*(Y (0,x) i / x)^2)) := by
      simp only [Ft, F, Area.Cone.degreeDensity, hg, P, Yt, a, g]
    rw [hWave, hData]
    exact hCompare ha hx.1 hxN hkLow hkHigh (A (0,x)) (Y (0,x)) Yt Yx hA
  have hF₀ (i : ι) (x : ℝ) : 0 ≤ F i x := by
    dsimp only [F, Area.Cone.degreeDensity]
    positivity
  have hFCont (i : ι) : ContinuousOn (F i) (Ioc 0 b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    obtain ⟨hA, _, hY⟩ := hFields x hx
    have hLine : ContDiffAt ℝ 1 (fun t : ℝ => ((0:ℝ),t)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have hA₀ := hA.comp' hLine.continuousAt
    have hY₀ := hY.continuousAt.comp' hLine.continuousAt
    have hTime : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ Y q (1,0)) (0,x) :=
      (hY.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have hMul : Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) => (p.1 *ᵥ p.2) i) :=
      (continuous_apply i).comp (continuous_fst.matrix_mulVec continuous_snd)
    have hP : ContinuousAt (P i) x :=
      ((continuous_apply i).continuousAt.comp' (hTime.comp' hLine.continuousAt)).sub
        (hMul.continuousAt.comp' (hA₀.prodMk hY₀))
    have hg : ContDiffAt ℝ 1 (g i) x := (contDiffAt_pi.mp hY i).comp x hLine
    have hd : ContinuousAt (deriv (g i)) x := by
      simpa only [fderiv_apply_one_eq_deriv] using
        (hg.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1:ℝ)))
    have hq : ContinuousAt (fun t : ℝ => g i t / t) x :=
      hg.continuousAt.div continuousAt_id hx.1.ne'
    exact (hP.pow 2).add ((hd.pow 2).add (continuousAt_const.mul (hq.pow 2)))
  have hSumInt {D : ι → ℝ → ℝ} (hD : ∀ i, IntervalIntegrable (D i) volume 0 b) :
      IntervalIntegrable (fun x => ∑ i, D i x) volume 0 b := by
    have heq : (∑ i, D i) = fun x => ∑ i, D i x := by
      funext x
      rw [Finset.sum_apply]
    rw [← heq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hD i)
  have hEt : IntervalIntegrable Et volume 0 b := hSumInt hE
  have hF (i : ι) : IntervalIntegrable (F i) volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    refine (hEt.const_mul K).1.mono' ((hFCont i).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hF₀ i x)]
    exact (Finset.single_le_sum (fun j _ => hF₀ j x) (Finset.mem_univ i)).trans (hPoint x hx).2
  have hFt : IntervalIntegrable Ft volume 0 b := hSumInt hF
  have hI : (∫ x in (0:ℝ)..b, Et x) = I :=
    intervalIntegral.integral_finsetSum (fun i _ => hE i)
  have hJ : (∫ x in (0:ℝ)..b, Ft x) = J :=
    intervalIntegral.integral_finsetSum (fun i _ => hF i)
  have hJ₀ : 0 ≤ J := by
    rw [← hJ]
    exact intervalIntegral.integral_nonneg_of_forall hb.le
      (fun x => Finset.sum_nonneg fun i _ => hF₀ i x)
  have hIJ := intervalIntegral.integral_mono_on_of_le_Ioo hb.le hEt (hFt.const_mul K)
    (fun x hx => (hPoint x (Ioo_subset_Ioc_self hx)).1)
  have hJI := intervalIntegral.integral_mono_on_of_le_Ioo hb.le hFt (hEt.const_mul K)
    (fun x hx => (hPoint x (Ioo_subset_Ioc_self hx)).2)
  rw [intervalIntegral.integral_const_mul, hI, hJ] at hIJ hJI
  exact ⟨hF, hJ₀, hIJ, hJI⟩

end QG.Scalar.Measurements.Stations

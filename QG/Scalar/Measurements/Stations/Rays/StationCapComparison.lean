import QG.Scalar.Measurements.Stations.Rays.StationCapCurrent
import QG.Scalar.Measurements.Stations.Waves.StationWaveReverse
import QG.Scalar.Measurements.Stations.Waves.StationWaveComparison

/-! Two-sided comparison of the cut energy and cap flux. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-- Each mode has integrable energies, and their sums control each other on the cut and cap. -/
theorem stationCapComparison {ι : Type} [Fintype ι] {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (W k : ℝ × ℝ → ℝ) (Y : ι → ℝ × ℝ → ℝ)
    (hk : ContinuousOn k (seedMasterGraphTriangle 1 R))
    (hw : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      k p = p.2^2 * W p ∧ ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p)
    (hy : ∀ i, ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ContDiffAt ℝ 2 (Y i) p)
    (ha : ∀ i, ∀ t ∈ Icc 0 R, ContDiffAt ℝ 1 (Y i) (t,0) ∧ Y i (t,0) = 0)
    (hr : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      ∑ i, (stationWaveResidual W (Y i) p)^2 ≤ C * ∑ i, stationWaveDensity W (Y i) p) :
    let E := fun i x => stationWaveDensity W (Y i) (0,x)
    let F := fun i x => (deriv (fun r => Y i (R-r,r)) x)^2 + W (R-x,x)*(Y i (R-x,x))^2
    let I := ∑ i, ∫ x in (0:ℝ)..R, E i x
    let J := ∑ i, ∫ x in (0:ℝ)..R, F i x
    (∀ i, IntervalIntegrable (E i) volume 0 R ∧ IntervalIntegrable (F i) volume 0 R ∧
      0 ≤ (∫ x in (0:ℝ)..R, E i x) ∧ 0 ≤ (∫ x in (0:ℝ)..R, F i x)) ∧
    I ≤ Real.exp ((2*C+1)*R) * J ∧ J ≤ Real.exp ((2*C+1)*R) * I := by
  intro E F I J
  let S := seedMasterGraphTriangle 1 R
  let density (p : ℝ × ℝ) := ∑ i, stationWaveDensity W (Y i) p
  let flux (p : ℝ × ℝ) := ∑ i, stationWaveFlux (Y i) p
  have hCut : MapsTo (fun x : ℝ => ((0:ℝ),x)) (Icc 0 R) S := fun _ hx =>
    ⟨hx,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hx.2)⟩
  have hCap : MapsTo (fun x : ℝ => (R-x,x)) (Icc 0 R) S := fun _ hx =>
    ⟨hx,sub_nonneg.mpr hx.2,(one_mul _).symm.le⟩
  have hCutCont : Continuous (fun x : ℝ => ((0:ℝ),x)) := continuous_const.prodMk continuous_id
  have hCapCont : Continuous (fun x : ℝ => (R-x,x)) :=
    (continuous_const.sub continuous_id).prodMk continuous_id
  have hY₁ (i : ι) (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 (Y i) p := by
    rcases hp.1.1.eq_or_lt with he | hpos
    · obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
      have heq : p = (p.1,0) := Prod.ext rfl he.symm
      rw [heq]
      exact (ha i p.1 ⟨ht,by linarith only [htx,he]⟩).1
    · exact (hy i p hp hpos).of_le (by norm_num)
  have hW (p : ℝ × ℝ) (hp : p ∈ S) (hpos : 0 < p.2) : 0 ≤ W p :=
    zero_le_one.trans (hw p hp hpos).2.2.1
  have hIntegrable {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
      (heq : ∀ x ∈ Ioc 0 R, g x = f x) : IntervalIntegrable f volume 0 R := by
    refine (hg.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    rw [uIoc_of_le hR.le]
    exact (ae_restrict_mem measurableSet_Ioc).mono heq
  have hOne (i : ι) : IntervalIntegrable (E i) volume 0 R ∧
      IntervalIntegrable (F i) volume 0 R ∧
      0 ≤ (∫ x in (0:ℝ)..R, E i x) ∧ 0 ≤ (∫ x in (0:ℝ)..R, F i x) := by
    obtain ⟨e₀,f₀,he₀,hf₀,_,hMatch⟩ := stationWaveAxis hR W (Y i) k hk
      (fun p hp hpos => (hw p hp hpos).1) (hY₁ i) (fun t ht => (ha i t ht).2)
    refine ⟨hIntegrable (he₀.comp hCutCont.continuousOn hCut) ?_,
      hIntegrable ((he₀.add hf₀).comp hCapCont.continuousOn hCap) ?_, ?_, ?_⟩
    · intro x hx
      exact (hMatch _ (hCut ⟨hx.1.le,hx.2⟩) hx.1).1
    · intro x hx
      have hp := hCap ⟨hx.1.le,hx.2⟩
      obtain ⟨he,hf⟩ := hMatch _ hp hx.1
      exact (congrArg₂ (· + ·) he hf).trans
        (stationWaveCurrent_trace W R x (hY₁ i _ hp).differentiableAt_one)
    · rw [intervalIntegral.integral_of_le hR.le]
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hPos := hW _ (hCut ⟨hx.1.le,hx.2⟩) hx.1
      dsimp only [E,stationWaveDensity]
      positivity
    · rw [intervalIntegral.integral_of_le hR.le]
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hPos := hW _ (hCap ⟨hx.1.le,hx.2⟩) hx.1
      dsimp only [F]
      positivity
  obtain ⟨E₀,F₀,hE₀,hF₀,hAxis,hMatch,hReg,hDiv,hTrace⟩ :=
    stationCapCurrent hR hC W k Y hk hw hy ha hr
  have hI : (∫ x in (0:ℝ)..R, density (0,x)) = I :=
    intervalIntegral.integral_finsetSum (fun i _ => (hOne i).1)
  have hJ : (∫ x in (0:ℝ)..R, density (R-x,x) + flux (R-x,x)) = J := by
    calc
      _ = ∫ x in (0:ℝ)..R, ∑ i, F i x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [uIoc_of_le hR.le] at hx
        exact (hTrace x hx).2
      _ = _ := intervalIntegral.integral_finsetSum (fun i _ => (hOne i).2.1)
  have hC' : 0 ≤ 2*C+1 := by positivity
  have hGraph (x : ℝ) (hx : x ∈ Ioc 0 R) : 0 ≤ density (R-x,x) + flux (R-x,x) :=
    (hTrace x hx).1
  refine ⟨hOne,?_⟩
  rw [← hI,← hJ]
  exact ⟨stationWaveComparison hR hC' density flux E₀ F₀ hE₀ hF₀ hAxis hMatch hReg hGraph
      (fun p hp hpos => (abs_le.mp (hDiv p hp hpos)).1),
    stationWaveReverse hR hC' density flux E₀ F₀ hE₀ hF₀ hAxis hMatch hReg hGraph
      (fun p hp hpos => (abs_le.mp (hDiv p hp hpos)).2)⟩

end QG.Scalar.Measurements.Stations

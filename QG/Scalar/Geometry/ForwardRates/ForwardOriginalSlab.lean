import QG.Scalar.Geometry.ForwardRates.ForwardADMRateBounds
import QG.Scalar.Geometry.ForwardRates.ForwardChartInputs
import QG.Scalar.Geometry.ForwardRates.ForwardMetricSlice

/-! Order-five continuity on the original order-six stationary chart. -/

noncomputable section
open MeasureTheory Set Matrix
open scoped Matrix.Norms.Elementwise
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open private scalarConfigurationRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
open private scalarMomentumRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime

set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

private theorem uniform_spatial_bound_finite {ι : Type*} [Fintype ι] {K : Set ℝ}
    {p : JetNorm} {F : ι → ℝ → Function3} (hF : ∀ i, UniformSpatialBound K p (F i)) :
    ∃ C ≥ (0 : ℝ), ∀ i s, s ∈ K → match p with
    | .sup => ∀ x, ‖F i s x‖ ≤ C
    | .l2 => MemLp (F i s) 2 volume ∧ lpNorm (F i s) 2 volume ≤ C := by
  classical
  choose C hC hBound using hF
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun i s hs => ?_⟩
  have hi : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  cases p
  · exact fun x => (hBound i s hs x).trans hi
  · exact ⟨(hBound i s hs).1, (hBound i s hs).2.trans hi⟩

private theorem forward_chart_momentum_jets {K : Set ℝ} {f : ℝ → Amp} {a : ℝ → Aux}
    {p : JetNorm} {n : ℕ}
    (hV : ∀ i j, UniformSpatialJets K p n (fun s => velocity (f s) (tt i j)))
    (hY : ∀ i j, UniformSpatialJets K p n (fun s => partialD ((a s).1.2 i) j))
    (i j : Axis) :
    UniformSpatialJets K p n (fun s x => spatialMomentum units (f s) (a s) x i j) := by
  simp only [spatialMomentum, Matrix.of_apply]
  exact ((((hV i j).divConst units.kappa).add (hY i j)).add (hY j i)).sub
    ((UniformSpatialJets.sum Finset.univ (fun k _ => hY k k)).scale (2 / 3 * kr i j))

/-- The only size inputs are the order-six free energy bound and the
common order-six stationary chart. All rate norms are spatial Lebesgue L². -/
theorem radial_forward_original_slab_rate_bounds
    {I K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {A : ℕ → ℝ} (hBranch : ∀ s ∈ K, Canonical.BH.onBranch (y s) (solve s (y s)) 6 d A (solve s))
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B) :
    ∃ C, ForwardSlabRateBounds K f solve C := by
  let a (s : ℝ) := solve s (f s)
  let H (s : ℝ) := spatialMetric units (f s) (a s)
  let P (s : ℝ) := spatialMomentum units (f s) (a s)
  let N (s : ℝ) : Function3 := 1 + (a s).2.1
  let V (s : ℝ) := (a s).2.2
  let z (s : ℝ) := Energy.data (f s)
  let p (s : ℝ) := Energy.potentials (a s)
  have hf (s : ℝ) (hs : s ∈ K) := (hSlab.2 s (hKI hs)).1.1
  have ha := forward_chart_auxiliary_jets hBranch hf (fun s hs => (hSlab.2 s (hKI hs)).1.2)
  have hPos := forward_free_position_jets hf hB hNorm
  have hVel := forward_free_velocity_jets hf hB hNorm
  have hN : UniformSpatialJets K .sup 1 N :=
    (UniformSpatialJets.constant K 1 1).add (ha (true,none)).1
  have hN₂ (i j : Axis) : UniformSpatialJets K .l2 0 (fun s => partialD (partialD (N s) j) i) := by
    apply (((ha (true,none)).2 j).diff i).congrOn
    intro s _
    have he : partialD (N s) j = partialD ((a s).2.1) j := by
      funext x
      change fderiv ℝ (fun w => 1 + (a s).2.1 w) x (axis j) = _
      rw [fderiv_const_add]
      rfl
    rw [he]
    rfl
  have hV (i : Axis) : UniformSpatialJets K .sup 1 (fun s => V s i) := (ha (true,some i)).1
  have hDV (i j : Axis) : UniformSpatialJets K .l2 1 (fun s => partialD (V s i) j) :=
    (ha (true,some i)).2 j
  have hH (i j : Axis) : UniformSpatialJets K .sup 1 (fun s x => H s x i j) := by
    simp only [H, spatialMetric, Matrix.of_apply]
    exact (((UniformSpatialJets.constant K 1 1).add (ha (false,none)).1).mulRight
      (UniformSpatialJets.constant K 1 (kr i j))).add ((hPos (tt i j)).1.scale units.kappa)
  have hDH (k i j : Axis) : UniformSpatialJets K .l2 1 (fun s => entryD (H s) k i j) := by
    apply ((((ha (false,none)).2 k).mulRight (UniformSpatialJets.constant K 1 (kr i j))).add
      (((hPos (tt i j)).2 k).scale units.kappa)).congrOn
    intro s hs
    funext x
    let U := (a s).1.1
    let Q := position (f s) (tt i j)
    have hU : DifferentiableAt ℝ U x :=
      ((ha (false,none)).1.smooth s hs 1).differentiable (by norm_num) x
    have hQ : DifferentiableAt ℝ Q x :=
      ((hPos (tt i j)).1.smooth s hs 1).differentiable (by norm_num) x
    have hLeft := (hU.const_add 1).mul_const (kr i j)
    have hRight := hQ.const_mul units.kappa
    change partialD U k x * kr i j + units.kappa * partialD Q k x =
      partialD (fun w => (1 + U w) * kr i j + units.kappa * Q w) k x
    simp only [partialD, fderiv_fun_add hLeft hRight, _root_.add_apply,
      fderiv_mul_const (hU.const_add 1), fderiv_const_mul hQ, fderiv_const_add,
      _root_.smul_apply, smul_eq_mul]
    ring
  have hP (i j : Axis) : UniformSpatialJets K .l2 1 (fun s x => P s x i j) :=
    forward_chart_momentum_jets (fun i j => (hVel (tt i j)).2) (fun i j => (ha (false,some i)).2 j) i j
  have hPb (i j : Axis) : UniformSpatialJets K .sup 0 (fun s x => P s x i j) :=
    forward_chart_momentum_jets (fun i j => (hVel (tt i j)).1)
      (fun i j => ((ha (false,some i)).1).diff j) i j
  have hLie (i j : Axis) : UniformSpatialJets K .sup 0
      (fun s x => metricLie (H s) (V s) x i j) := by
    simp only [metricLie, Matrix.of_apply, lieMetric]
    exact UniformSpatialJets.sum Finset.univ fun k _ =>
      ((((hV k).lower (by decide)).mulLeft ((hH i j).diff k)).add
        (((hH k j).lower (by decide)).mulLeft ((hV k).diff i))).add
        (((hH i k).lower (by decide)).mulLeft ((hV k).diff j))
  obtain ⟨C₁,hC₁,hNcap⟩ := hN.value
  obtain ⟨C₂,hC₂,hHcap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis) (fun ij => (hH ij.1 ij.2).value)
  obtain ⟨C₃,hC₃,hPcap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis) (fun ij => (hPb ij.1 ij.2).value)
  obtain ⟨C₄,hC₄,hLcap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis) (fun ij => (hLie ij.1 ij.2).value)
  have hSize (s : ℝ) (hs : s ∈ K) (x : Space3) :
      ‖(N s x, H s x, P s x, metricLie (H s) (V s) x)‖ ≤ C₁+C₂+C₃+C₄ := by
    have hH' : ‖H s x‖ ≤ C₂ := (Matrix.norm_le_iff hC₂).2 (fun i j => hHcap (i,j) s hs x)
    have hP' : ‖P s x‖ ≤ C₃ := (Matrix.norm_le_iff hC₃).2 (fun i j => hPcap (i,j) s hs x)
    have hL' : ‖metricLie (H s) (V s) x‖ ≤ C₄ :=
      (Matrix.norm_le_iff hC₄).2 (fun i j => hLcap (i,j) s hs x)
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨(hNcap s hs x).trans (by linarith), hH'.trans (by linarith),
      hP'.trans (by linarith), hL'.trans (by linarith)⟩
  obtain ⟨e,he,hFloor⟩ := radial_forward_slab_determinant_floor hK hc hKI hSlab hBranch hSize
  have hzH (s : ℝ) : (z s).metric units (p s) = H s := Energy.metric_data units (f s) (a s)
  have hzP (s : ℝ) : (z s).momentum units (p s) = P s := Energy.momentum_data units (f s) (a s)
  have hH' (i j : Axis) : UniformSpatialJets K .sup 1 (fun s x => (z s).metric units (p s) x i j) := by
    simpa only [hzH] using hH i j
  have hInput : ForwardADMJetBounds K (fun s => (z s).metric units (p s))
      (fun s => (z s).momentum units (p s)) N V (fun s => (z s).pi) (fun s => partialD (z s).phi) := by
    refine ⟨hH', ?_, hN, hN₂, hV, hDV, ?_, ?_, ((hVel sc).2).lower (by decide),
      (hVel sc).1, fun i => ((hPos sc).2 i).lower (by decide), fun i => (hPos sc).1.diff i⟩
    · simpa only [hzH] using hDH
    · simpa only [hzP] using hP
    · simpa only [hzP] using hPb
  have hFloor' : ∀ s ∈ K, ∀ x, e ≤ ((z s).metric units (p s) x).det := by
    simpa only [hzH] using hFloor
  obtain ⟨hMetricRate,hMomentumRate⟩ := forwardADMRateJets units z p N V hInput he hFloor'
  obtain ⟨hScalarRate,hScalarMomentumRate⟩ := forwardADMScalarRateJets units z p N V
    hH' hN hV (hVel sc).2 (hPos sc).2 he hFloor'
  have hTensorGradient (i j k : Axis) : UniformSpatialBound K .l2
      (fun s => partialD (forwardTensorConfigurationRate f solve s i j) k) := by
    let X (s : ℝ) (x : Space3) := generator units (z s) (p s) (N s) (V s) x
    have hTrace : UniformSpatialJets K .l2 1 (fun s x => (X s x).metric.trace) :=
      UniformSpatialJets.sum Finset.univ (fun i _ => hMetricRate i i)
    have hTF : UniformSpatialJets K .l2 1 (fun s => forwardTensorConfigurationRate f solve s i j) := by
      change UniformSpatialJets K .l2 1 (fun s x => units.kappa⁻¹ * traceFree (X s x).metric i j)
      simp only [traceFree, Matrix.of_apply]
      exact (((hMetricRate i j).sub ((hTrace.scale (kr i j)).divConst 3)).scale units.kappa⁻¹)
    exact (hTF.diff k).value
  obtain ⟨D₁,hD₁,hD₁'⟩ := uniform_spatial_bound_finite (ι := Axis × Axis × Axis)
    (fun ijk => hTensorGradient ijk.1 ijk.2.1 ijk.2.2)
  obtain ⟨D₂,hD₂,hD₂'⟩ := uniform_spatial_bound_finite (ι := Axis × Axis)
    (fun ij => (hMomentumRate ij.1 ij.2).value)
  obtain ⟨D₃,hD₃,hD₃'⟩ := uniform_spatial_bound_finite (fun k => (hScalarRate.diff k).value)
  obtain ⟨D₄,hD₄,hD₄'⟩ := hScalarMomentumRate.value
  obtain ⟨D₅,hD₅,hD₅'⟩ := uniform_spatial_bound_finite (ι := Axis × Axis × Axis)
    (fun ijk => (((hMetricRate ijk.1 ijk.2.1).scale units.kappa⁻¹).diff ijk.2.2).value)
  refine ⟨D₁+D₂+D₃+D₄+D₅, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs i j k
    exact ⟨(hD₁' (i,j,k) s hs).1, (hD₁' (i,j,k) s hs).2.trans (by linarith)⟩
  · intro s hs i j
    exact ⟨(hD₂' (i,j) s hs).1, (hD₂' (i,j) s hs).2.trans (by linarith)⟩
  · intro s hs k
    exact ⟨(hD₃' k s hs).1, (hD₃' k s hs).2.trans (by linarith)⟩
  · intro s hs
    exact ⟨(hD₄' s hs).1, (hD₄' s hs).2.trans (by linarith)⟩
  · intro s hs i j k
    exact ⟨(hD₅' (i,j,k) s hs).1, (hD₅' (i,j,k) s hs).2.trans (by linarith)⟩

/-- Strong order-five continuity of the same `RegularFlow.slab` trajectory
on a compact signed interval equipped with the common order-six chart. -/
theorem radial_forward_original_slab_orderFive
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {A : ℕ → ℝ} (hBranch : ∀ s ∈ K, Canonical.BH.onBranch (y s) (solve s (y s)) 6 d A (solve s))
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B) :
    ContinuousOn (fun t => coordinates 5 (f t)) K := by
  obtain ⟨C,hC⟩ := radial_forward_original_slab_rate_bounds hK hc hKI hSlab hBranch hB hNorm
  exact radial_forward_slab_orderFive_of_rate_bounds hI hc hKI hSlab hB hNorm hC

end QG.Scalar.Geometry.Dirichlet

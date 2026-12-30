import QG.Scalar.Geometry.ForwardRates.ForwardOriginalSlab
import QG.Scalar.Geometry.MassVariation.MassRayPrimalGradientInterpolation

/-! Temporal increments of the full metric and momentum density on the actual ADM slab. -/

noncomputable section
open MeasureTheory Set Matrix
open scoped Matrix.Norms.Elementwise ENNReal
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open private uniform_spatial_bound_finite forward_chart_momentum_jets from QG.Scalar.Geometry.ForwardRates.ForwardOriginalSlab
open private matrixProdRight matrixProdLeft dotJets from QG.Scalar.Geometry.ForwardRates.ForwardADMRateBounds
open private forward_momentum_joint from QG.Scalar.Geometry.ForwardRates.ForwardTensorMomentumTime
open private lpNorm_three_cube_le_of_sup from QG.Scalar.Geometry.MassVariation.MassRayPrimalGradientInterpolation

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

/-- The spatial fields used in the frozen overlap. The real entrywise
bounds refer to Lebesgue measure on the entire spatial domain. -/
def ForwardPrimalSlices (K : Set ℝ) (H P : ℝ → Metric3) (C : ℝ) : Prop :=
  ∀ t ∈ K, ∀ i j,
    (∀ x, ‖H t x i j‖ ≤ C) ∧
    (∀ k, MemLp (entryD (H t) k i j) 3 volume) ∧
    MemLp (fun x => P t x i j) 3 volume

/-- The original ADM slab has uniform dates-and-space control of the full
metric values and temporal control of the metric-gradient and momentum
entries in spatial Lebesgue L³. The metric values are uniformly Lipschitz
in time, and the cubes of the L³ norms grow at most quadratically in time. -/
theorem radial_forward_primal_increments
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {A : ℕ → ℝ} (hBranch : ∀ s ∈ K, Canonical.BH.onBranch (y s) (solve s (y s)) 6 d A (solve s))
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B) :
    let H (s : ℝ) := spatialMetric units (f s) (solve s (f s))
    let P (s : ℝ) := spatialMomentum units (f s) (solve s (f s))
    ∃ C ≥ (0 : ℝ), ForwardPrimalSlices K H P C ∧ ∀ t ∈ K, ∀ u ∈ K, ∀ i j,
      (∀ x, ‖H u x i j - H t x i j‖ ≤ C * |u-t|) ∧
      (∀ k, let G := entryD (H u) k i j - entryD (H t) k i j;
        MemLp G 3 volume ∧ lpNorm G 3 volume ^ (3 : ℕ) ≤ C * |u-t|^2) ∧
      (let M := fun x => P u x i j - P t x i j;
        MemLp M 3 volume ∧ lpNorm M 3 volume ^ (3 : ℕ) ≤ C * |u-t|^2) := by
  dsimp only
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
  obtain ⟨CapN,hCapN,hNcap⟩ := hN.value
  obtain ⟨CapH,hCapH,hHcap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis) (fun ij => (hH ij.1 ij.2).value)
  obtain ⟨CapP,hCapP,hPcap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis) (fun ij => (hPb ij.1 ij.2).value)
  obtain ⟨CapLie,hCapLie,hLcap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis) (fun ij => (hLie ij.1 ij.2).value)
  have hSize (s : ℝ) (hs : s ∈ K) (x : Space3) :
      ‖(N s x, H s x, P s x, metricLie (H s) (V s) x)‖ ≤ CapN+CapH+CapP+CapLie := by
    have hH' : ‖H s x‖ ≤ CapH := (Matrix.norm_le_iff hCapH).2 (fun i j => hHcap (i,j) s hs x)
    have hP' : ‖P s x‖ ≤ CapP := (Matrix.norm_le_iff hCapP).2 (fun i j => hPcap (i,j) s hs x)
    have hL' : ‖metricLie (H s) (V s) x‖ ≤ CapLie :=
      (Matrix.norm_le_iff hCapLie).2 (fun i j => hLcap (i,j) s hs x)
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
  have hMetricSup (i j : Axis) : UniformSpatialBound K .sup
      (fun s x => (generator units (z s) (p s) (N s) (V s) x).metric i j) := by
    obtain ⟨_, _, hvInv⟩ := uniform_metric_coefficients hH' he hFloor'
    let h (k l : Axis) := (hH' k l).lower (m := 0) (by decide)
    have hNormal := ((matrixProdRight (matrixProdLeft h hPb) h i j).sub
      (((dotJets h hPb).divConst 2).mulRight (h i j)))
    simp only [generator, Hamiltonian.speed, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, div_eq_mul_inv (2 * units.gamma)]
    simpa only [hzH, hzP] using (((hN.lower (m := 0) (by decide)).mulLeft
      (((hvInv.lower (m := 0) (by decide)).scale (2 * units.gamma)).mulLeft hNormal)).value.add
      (hLie i j).value)
  obtain ⟨C₁,hC₁,hCap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis)
    (fun ij => hMetricSup ij.1 ij.2)
  obtain ⟨C₂,hC₂,hGrad⟩ := uniform_spatial_bound_finite (ι := Axis × Axis × Axis)
    (fun ijk => ((hMetricRate ijk.1 ijk.2.1).diff ijk.2.2).value)
  obtain ⟨C₃,hC₃,hMom⟩ := uniform_spatial_bound_finite (ι := Axis × Axis)
    (fun ij => (hMomentumRate ij.1 ij.2).value)
  obtain ⟨M₁,hM₁,hGradCap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis × Axis)
    (fun ijk => ((hH ijk.1 ijk.2.1).diff ijk.2.2).value)
  have hThree {g : Function3} (h₂ : MemLp g 2 volume) {M L : ℝ}
      (hM : 0 ≤ M) (hBound : ∀ x, ‖g x‖ ≤ M) (hL : lpNorm g 2 volume ≤ L) :
      MemLp g 3 volume ∧ lpNorm g 3 volume ^ (3 : ℕ) ≤ M * L^2 := by
    have hint := (h₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul M
    have hint₃ : Integrable (fun x => ‖g x‖ ^ (3 : ℕ)) volume :=
      hint.mono' (h₂.aestronglyMeasurable.norm.pow _) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right (hBound x) (sq_nonneg _))
    have h₃ := (integrable_norm_rpow_iff h₂.aestronglyMeasurable
      (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)).mp (by simpa using hint₃)
    exact ⟨h₃, lpNorm_three_cube_le_of_sup h₂ h₃ hM hBound hL⟩
  obtain ⟨M₂,hM₂,hMomCap⟩ := uniform_spatial_bound_finite (ι := Axis × Axis)
    (fun ij => (hPb ij.1 ij.2).value)
  let C := C₁ + 2*M₁*C₂^2 + 2*M₂*C₃^2 + CapN + CapH + CapP + CapLie
  have hC₁C : C₁ ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg (by positivity : 0 ≤ 2*M₁) (sq_nonneg C₂),
      mul_nonneg (by positivity : 0 ≤ 2*M₂) (sq_nonneg C₃), hCapN, hCapH, hCapP, hCapLie]
  have hC₂C : 2*M₁*C₂^2 ≤ C := by
    dsimp [C]
    linarith only [hC₁, mul_nonneg (by positivity : 0 ≤ 2*M₂) (sq_nonneg C₃),
      hCapN, hCapH, hCapP, hCapLie]
  have hC₃C : 2*M₂*C₃^2 ≤ C := by
    dsimp [C]
    linarith only [hC₁, mul_nonneg (by positivity : 0 ≤ 2*M₁) (sq_nonneg C₂),
      hCapN, hCapH, hCapP, hCapLie]
  have hHC : CapH ≤ C := by
    dsimp [C]
    linarith only [hC₁, mul_nonneg (by positivity : 0 ≤ 2*M₁) (sq_nonneg C₂),
      mul_nonneg (by positivity : 0 ≤ 2*M₂) (sq_nonneg C₃), hCapN, hCapP, hCapLie]
  refine ⟨C, by dsimp only [C]; positivity, ?_, fun t ht u hu i j => ?_⟩
  · intro t ht i j
    have hp := (hP i j).value
    obtain ⟨_,_,hp⟩ := hp
    refine ⟨fun x => (hHcap (i,j) t ht x).trans hHC, fun k => ?_, ?_⟩
    · obtain ⟨_,_,hg⟩ := (hDH k i j).value
      exact (hThree (hg t ht).1 hM₁ (hGradCap (i,j,k) t ht) (hg t ht).2).1
    · exact (hThree (hp t ht).1 hM₂ (hMomCap (i,j) t ht) (hp t ht).2).1
  have hHTime (s : ℝ) (hs : s ∈ I) (x : Space3) :
      HasDerivAt (fun r => H r x i j)
        ((generator units (z s) (p s) (N s) (V s) x).metric i j) s := by
    simpa only [Energy.metric_data, H, a] using (((hSlab.2 s hs).2.2.2 x).1.1 i j).1
  have hHSmooth : ContDiffOn ℝ 2 (fun q : ℝ × Space3 => H q.1 q.2 i j) (I ×ˢ univ) := by
    simpa only [H, a, liftMetric, assemble, Matrix.of_apply, Fin.cases_succ, Nat.cast_ofNat] using (hSlab.1 2).1 i.succ j.succ
  refine ⟨fun x => ?_, fun k => ?_, ?_⟩
  · have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hHTime s (hKI hs) x).hasDerivWithinAt)
      (fun s hs => hCap (i,j) s hs x) ht hu
    exact h.trans (mul_le_mul_of_nonneg_right hC₁C (abs_nonneg _))
  · have h := radial_slab_l2_gradient_increment_of_rate hI hc hKI hHSmooth hHTime k hC₂
      (fun s hs => hGrad (i,j,k) s hs) ht hu
    have hSup (x : Space3) : ‖(entryD (H u) k i j - entryD (H t) k i j) x‖ ≤ 2*M₁ :=
      (norm_sub_le _ _).trans ((add_le_add (hGradCap (i,j,k) u hu x)
        (hGradCap (i,j,k) t ht x)).trans_eq (by ring))
    obtain ⟨hMem,hNorm₃⟩ := hThree h.1 (by positivity) hSup h.2
    refine ⟨hMem,hNorm₃.trans ?_⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC₂C (sq_nonneg _)
  · have h := radial_slab_l2_increment_of_rate hI hc hKI
      (forward_momentum_joint hI hSlab i j)
      (fun s hs x => by simpa only [Energy.momentum_data] using (((hSlab.2 s hs).2.2.2 x).1.1 i j).2)
      hC₃ (fun s hs => hMom (i,j) s hs) ht hu
    have hSup (x : Space3) : ‖P u x i j - P t x i j‖ ≤ 2*M₂ :=
      (norm_sub_le _ _).trans ((add_le_add (hMomCap (i,j) u hu x)
        (hMomCap (i,j) t ht x)).trans_eq (by ring))
    obtain ⟨hMem,hNorm₃⟩ := hThree h.1 (by positivity) hSup h.2
    refine ⟨hMem,hNorm₃.trans ?_⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC₃C (sq_nonneg _)

end QG.Scalar.Geometry.Dirichlet

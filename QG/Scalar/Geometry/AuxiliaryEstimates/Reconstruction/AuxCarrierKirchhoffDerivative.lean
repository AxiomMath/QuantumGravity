import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiating the physical Kirchhoff term on a signed time slab. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private abs_sub_le_of_mem_uIcc from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoff

private local instance kirchhoffDerivativeProbability : IsProbabilityMeasure carrierKirchhoffSphere := carrierKirchhoffSphere_probability

private theorem carrierKirchhoffSphere_restrict_unitBall :
    carrierKirchhoffSphere.restrict (closedBall 0 1) = carrierKirchhoffSphere :=
  Measure.restrict_eq_self_of_ae_mem (ae_norm_le_one_carrierKirchhoffSphere.mono
    fun ω hω => by simpa [mem_closedBall, dist_zero_right] using hω)

private theorem integrable_carrierKirchhoffSphere {g : Space3 → ℝ} (hg : Continuous g) :
    Integrable g carrierKirchhoffSphere := by
  rw [← carrierKirchhoffSphere_restrict_unitBall]
  exact hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

private theorem continuous_carrierKirchhoffSphereIntegral {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {g : X × Space3 → ℝ} (hg : Continuous g) :
    Continuous (fun x => ∫ ω, g (x,ω) ∂carrierKirchhoffSphere) := by
  rw [← carrierKirchhoffSphere_restrict_unitBall]
  exact continuous_parametric_integral_of_continuous
    (f := fun x ω => g (x,ω)) hg (isCompact_closedBall _ _)

private theorem hasDerivAt_carrierKirchhoffSphere_affine (F : Space3 → ℝ)
    (D : Space3 → Space3 →L[ℝ] ℝ) (hF : Continuous F) (hD : Continuous D)
    (hFD : ∀ y, HasFDerivAt F (D y) y) (y e : Space3 → Space3)
    (hy : Continuous y) (he : Continuous e) (a L N : ℝ) (hN : 0 ≤ N)
    (heL : ∀ ω, ‖ω‖ ≤ 1 → ‖e ω‖ ≤ L) (hDN : ∀ z, ‖D z‖ ≤ N) :
    HasDerivAt (fun τ => ∫ ω, F (y ω + τ • e ω) ∂carrierKirchhoffSphere)
      (∫ ω, D (y ω + a • e ω) (e ω) ∂carrierKirchhoffSphere) a := by
  have hFτ (τ : ℝ) : Continuous (fun ω => F (y ω + τ • e ω)) := by fun_prop
  have hDτ : Continuous (fun ω => D (y ω + a • e ω) (e ω)) := by fun_prop
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun τ ω => F (y ω + τ • e ω)) (F' := fun τ ω => D (y ω + τ • e ω) (e ω))
    (bound := fun _ => N * L) univ_mem (.of_forall fun τ => (hFτ τ).aestronglyMeasurable)
    (integrable_carrierKirchhoffSphere (hFτ a)) hDτ.aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · filter_upwards [ae_norm_le_one_carrierKirchhoffSphere] with ω hω
    intro τ _
    exact ((D _).le_opNorm _).trans (mul_le_mul (hDN _) (heL _ hω) (norm_nonneg _) hN)
  · refine .of_forall fun ω τ _ => ?_
    have hpath : HasDerivAt (fun b => y ω + b • e ω) (e ω) τ := by
      simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const (e ω)).const_add (y ω)
    exact (hFD _).comp_hasDerivAt τ hpath

private theorem hasDerivAt_carrierKirchhoff_frozen {J J' : ℝ × ℝ → ℝ} {s₀ : Set ℝ} {t a : ℝ}
    (hJ : Continuous J) (hJ' : Continuous J') (hs₀ : s₀ ∈ 𝓝 a)
    (M : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t))
    (hD : ∀ s ∈ uIcc 0 t, ∀ τ ∈ s₀, HasDerivAt (fun b => J (b,s)) (J' (τ,s)) τ)
    (hB : ∀ s ∈ uIcc 0 t, ∀ τ ∈ s₀, ‖J' (τ,s)‖ ≤ M s) :
    HasDerivAt (fun τ => ∫ s in 0..t, J (τ,s)) (∫ s in 0..t, J' (a,s)) a := by
  have hC (τ : ℝ) : Continuous (fun s => J (τ,s)) := hJ.comp (continuous_const.prodMk continuous_id)
  have hC' : Continuous (fun s => J' (a,s)) := hJ'.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ s => J (τ,s)) (F' := fun τ s => J' (τ,s)) hs₀
    (.of_forall fun τ => (hC τ).aestronglyMeasurable) ((hC a).intervalIntegrable _ _)
    hC'.aestronglyMeasurable (.of_forall fun s hs => hB s (uIoc_subset_uIcc hs))
    hM.intervalIntegrable (.of_forall fun s hs => hD s (uIoc_subset_uIcc hs))).2

/-- The first ordinary spatial derivative of the signed physical source
term is obtained by differentiating the source in the same direction. -/
theorem hasDerivAt_carrierKirchhoff_space (t : ℝ) (x e : Space3)
    (F : ℝ × Space3 → ℝ) (D : ℝ × Space3 → Space3 →L[ℝ] ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hFD : ∀ s y, HasFDerivAt (fun z => F (s,z)) (D (s,y)) y)
    (N : ℝ → ℝ) (hN : ContinuousOn N (uIcc 0 t))
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖D (s,y)‖ ≤ N s) :
    HasDerivAt (fun b : ℝ => ∫ s in 0..t, ∫ ω,
      (t-s) * F (s, x + b • e + (t-s) • ω) ∂carrierKirchhoffSphere)
      (∫ s in 0..t, ∫ ω, (t-s) *
        D (s, x + (t-s) • ω) e ∂carrierKirchhoffSphere) 0 := by
  let J (p : ℝ × ℝ) := ∫ ω, (t-p.2) *
    F (p.2, x + (t-p.2) • ω + p.1 • e) ∂carrierKirchhoffSphere
  let J' (p : ℝ × ℝ) := ∫ ω, (t-p.2) *
    D (p.2, x + (t-p.2) • ω + p.1 • e) e ∂carrierKirchhoffSphere
  have hJ : Continuous J := continuous_carrierKirchhoffSphereIntegral
    (g := fun q : (ℝ × ℝ) × Space3 =>
      (t-q.1.2) * F (q.1.2, x + (t-q.1.2) • q.2 + q.1.1 • e)) (by fun_prop)
  have hJ' : Continuous J' := continuous_carrierKirchhoffSphereIntegral
    (g := fun q : (ℝ × ℝ) × Space3 =>
      (t-q.1.2) * D (q.1.2, x + (t-q.1.2) • q.2 + q.1.1 • e) e) (by fun_prop)
  have h := hasDerivAt_carrierKirchhoff_frozen hJ hJ' (s₀ := univ) (a := 0) univ_mem
    (fun s => |t| * N s * ‖e‖) ((hN.const_mul _).mul_const _) ?_ ?_
  · convert h using 1
    · funext b
      simp only [J, add_right_comm x (b • e)]
    · simp only [J', zero_smul, add_zero]
  · intro s hs b _
    have hsN : 0 ≤ N s := (norm_nonneg (D (s,x))).trans (hDN s hs x)
    have h := hasDerivAt_carrierKirchhoffSphere_affine
      (fun z => F (s,z)) (fun z => D (s,z)) (by fun_prop) (by fun_prop) (hFD s)
      (fun ω => x + (t-s) • ω) (fun _ => e) (by fun_prop) continuous_const b ‖e‖ (N s)
      hsN (fun _ _ => le_rfl) (hDN s hs)
    simpa only [J, J', integral_const_mul] using h.const_mul (t-s)
  · intro s hs b _
    refine (norm_integral_le_of_norm_le_const (μ := carrierKirchhoffSphere)
      (C := |t| * (N s * ‖e‖)) ?_).trans_eq ?_
    · refine .of_forall fun ω => ?_
      rw [norm_mul, Real.norm_eq_abs (t-s)]
      exact mul_le_mul (abs_sub_le_of_mem_uIcc hs)
        ((D _).le_opNorm e |>.trans (mul_le_mul_of_nonneg_right (hDN s hs _) (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg _)
    · simp [measureReal_def, mul_assoc]

/-- The first time derivative is the sum of the spherical mean of the
source and its radial derivative. The kernel vanishes at the moving endpoint. -/
theorem hasDerivAt_carrierKirchhoff_time (t : ℝ) (x : Space3)
    (F : ℝ × Space3 → ℝ) (D : ℝ × Space3 → Space3 →L[ℝ] ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hFD : ∀ s y, HasFDerivAt (fun z => F (s,z)) (D (s,y)) y)
    (M N : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y, |F (s,y)| ≤ M s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖D (s,y)‖ ≤ N s) :
    HasDerivAt (fun τ => ∫ s in 0..τ, ∫ ω, (τ-s) *
      F (s, x + (τ-s) • ω) ∂carrierKirchhoffSphere)
      (∫ s in 0..t, ∫ ω, (F (s, x + (t-s) • ω) + (t-s) *
        D (s, x + (t-s) • ω) ω) ∂carrierKirchhoffSphere) t := by
  let J (p : ℝ × ℝ) := ∫ ω, (p.1-p.2) * F (p.2, x + (p.1-p.2) • ω) ∂carrierKirchhoffSphere
  let J' (p : ℝ × ℝ) := ∫ ω, (F (p.2, x + (p.1-p.2) • ω) +
    (p.1-p.2) * D (p.2, x + (p.1-p.2) • ω) ω) ∂carrierKirchhoffSphere
  have hJ : Continuous J := continuous_carrierKirchhoffSphereIntegral
    (g := fun q : (ℝ × ℝ) × Space3 =>
      (q.1.1-q.1.2) * F (q.1.2, x + (q.1.1-q.1.2) • q.2)) (by fun_prop)
  have hJ' : Continuous J' := continuous_carrierKirchhoffSphereIntegral
    (g := fun q : (ℝ × ℝ) × Space3 => F (q.1.2, x + (q.1.1-q.1.2) • q.2) +
      (q.1.1-q.1.2) * D (q.1.2, x + (q.1.1-q.1.2) • q.2) q.2) (by fun_prop)
  have hzero : J (t,t) = 0 := by simp [J]
  apply hasDerivAt_carrierKirchhoff_of_frozenEndpoint hJ hzero
  apply hasDerivAt_carrierKirchhoff_frozen hJ hJ' (ball_mem_nhds t zero_lt_one)
    (fun s => M s + (|t| + 1) * N s) (hM.add (hN.const_mul _))
  · intro s hs b _
    have hsN : 0 ≤ N s := (norm_nonneg (D (s,x))).trans (hDN s hs x)
    have hp (τ : ℝ) (ω : Space3) : x + (-s) • ω + τ • ω = x + (τ-s) • ω := by
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    have h := hasDerivAt_carrierKirchhoffSphere_affine
      (fun z => F (s,z)) (fun z => D (s,z)) (by fun_prop) (by fun_prop) (hFD s)
      (fun ω => x + (-s) • ω) id (by fun_prop) continuous_id b 1 (N s)
      hsN (fun _ hω => hω) (hDN s hs)
    simp only [id_eq, hp] at h
    have hf' := ((hasDerivAt_id' b).sub_const s).mul h
    have hi : Integrable (fun ω => F (s, x + (b-s) • ω)) carrierKirchhoffSphere :=
      integrable_carrierKirchhoffSphere (by fun_prop)
    have hd : Integrable (fun ω => (b-s) * D (s, x + (b-s) • ω) ω) carrierKirchhoffSphere :=
      integrable_carrierKirchhoffSphere (by fun_prop)
    simpa only [J, J', integral_add hi hd, integral_const_mul, one_mul, Pi.mul_def] using hf'
  · intro s hs b hb
    have hsN : 0 ≤ N s := (norm_nonneg (D (s,x))).trans (hDN s hs x)
    have hbs : |b - s| ≤ |t| + 1 := by
      rw [show b - s = (b - t) + (t - s) by ring]
      have hb' : |b-t| < 1 := by simpa only [mem_ball, Real.dist_eq] using hb
      exact (abs_add_le _ _).trans
        (by simpa only [add_comm] using add_le_add hb'.le (abs_sub_le_of_mem_uIcc hs))
    refine (norm_integral_le_of_norm_le_const (μ := carrierKirchhoffSphere)
      (C := M s + (|t| + 1) * N s) ?_).trans_eq ?_
    · filter_upwards [ae_norm_le_one_carrierKirchhoffSphere] with ω hω
      let z := x + (b-s) • ω
      calc
        ‖F (s,z) + (b-s) * D (s,z) ω‖ ≤ |F (s,z)| + |b-s| * ‖D (s,z) ω‖ := by
          simpa only [Real.norm_eq_abs, abs_mul] using norm_add_le (F (s,z)) ((b-s) * D (s,z) ω)
        _ ≤ M s + (|t| + 1) * N s := add_le_add (hFM s hs z)
          (mul_le_mul hbs (((D (s,z)).le_opNorm ω).trans
            ((mul_le_of_le_one_right (norm_nonneg _) hω).trans (hDN s hs z)))
            (norm_nonneg _) (by positivity))
    · simp [measureReal_def]

/-- The spatial derivative of the signed Kirchhoff term is bounded only
by the ordinary spatial derivative envelope of the source. -/
theorem abs_deriv_carrierKirchhoff_space_le {t T : ℝ} (ht : |t| ≤ T) (x e : Space3)
    (he : ‖e‖ ≤ 1) (F : ℝ × Space3 → ℝ) (D : ℝ × Space3 → Space3 →L[ℝ] ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hFD : ∀ s y, HasFDerivAt (fun z => F (s,z)) (D (s,y)) y)
    (N : ℝ → ℝ) (hN : ContinuousOn N (uIcc 0 t))
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖D (s,y)‖ ≤ N s) :
    |deriv (fun b : ℝ => ∫ s in 0..t, ∫ ω,
      (t-s) * F (s, x + b • e + (t-s) • ω) ∂carrierKirchhoffSphere) 0| ≤
      T * ∫ s in Ι 0 t, N s := by
  rw [(hasDerivAt_carrierKirchhoff_space t x e F D hF hD hFD N hN hDN).deriv]
  exact carrierKirchhoff_space_bound ht x e he D hD N hN hDN

/-- The time derivative has the signed bound from the forcing and its
ordinary spatial derivative on the same slab. -/
theorem abs_deriv_carrierKirchhoff_time_le {t T : ℝ} (ht : |t| ≤ T) (x : Space3)
    (F : ℝ × Space3 → ℝ) (D : ℝ × Space3 → Space3 →L[ℝ] ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hFD : ∀ s y, HasFDerivAt (fun z => F (s,z)) (D (s,y)) y)
    (M N : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y, |F (s,y)| ≤ M s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖D (s,y)‖ ≤ N s) :
    |deriv (fun τ => ∫ s in 0..τ, ∫ ω, (τ-s) *
      F (s, x + (τ-s) • ω) ∂carrierKirchhoffSphere) t| ≤
      ∫ s in Ι 0 t, (M s + T * N s) := by
  rw [(hasDerivAt_carrierKirchhoff_time t x F D hF hD hFD M N hM hN hFM hDN).deriv]
  exact carrierKirchhoff_time_bound ht x F D hF hD M N hM hN hFM hDN

end QG.Scalar.Geometry.AuxiliaryPrice

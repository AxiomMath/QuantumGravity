import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform log-radial derivative bounds for the marked scalar cutoff factors. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem eventuallyEq_chi_exp_clip (A : CollisionData) (a b : ℝ) :
    (fun h : ℝ => A.χ (Real.exp (b*h)*a)) =ᶠ[𝓝 0]
      fun h => A.χ (Real.exp (b*h)*min a 3) := by
  by_cases ha₃ : a ≤ 3
  · simp [min_eq_left ha₃]
  have hc (a' : ℝ) (h' : 2 < a') : ∀ᶠ h : ℝ in 𝓝 0, 2 < Real.exp (b*h)*a' := by
    have hf : ContinuousAt (fun h : ℝ => Real.exp (b*h)*a') 0 := by fun_prop
    exact hf (Ioi_mem_nhds (by simpa using h'))
  rw [min_eq_right (le_of_not_ge ha₃)]
  filter_upwards [hc a (by linarith), hc 3 (by norm_num)] with h hh hh'
  rw [A.step.2.2 _ hh.le, A.step.2.2 _ hh'.le]

private theorem eventuallyEq_chi_affine_clip (A : CollisionData) (a b : ℝ) :
    (fun h : ℝ => A.χ (a-h*b)) =ᶠ[𝓝 0]
      fun h => A.χ (min (max a 0) 3-h*b) := by
  have hc (a' : ℝ) : ContinuousAt (fun h : ℝ => a'-h*b) 0 := by fun_prop
  by_cases ha₀ : a ≤ 0
  · rw [max_eq_right ha₀, min_eq_left (by norm_num : (0 : ℝ) ≤ 3)]
    have p (a' : ℝ) (ha' : a' < 1) : ∀ᶠ h : ℝ in 𝓝 0, a'-h*b < 1 :=
      hc a' (Iio_mem_nhds (by simpa using ha'))
    filter_upwards [p a (by linarith), p 0 zero_lt_one] with h hp hq
    rw [A.step.2.1 _ hp.le, A.step.2.1 _ hq.le]
  rw [max_eq_left (le_of_not_ge ha₀)]
  by_cases ha₃ : a ≤ 3
  · simp [min_eq_left ha₃]
  rw [min_eq_right (le_of_not_ge ha₃)]
  have p (a' : ℝ) (ha' : 2 < a') : ∀ᶠ h : ℝ in 𝓝 0, 2 < a'-h*b :=
    hc a' (Ioi_mem_nhds (by simpa using ha'))
  filter_upwards [p a (by linarith), p 3 (by norm_num)] with h hp hq
  rw [A.step.2.2 _ hp.le, A.step.2.2 _ hq.le]

private abbrev MarkedCutoffParams (ι : Type*) := ℝ × (ℝ × ℝ) × (ι → ℝ) × (ι → ℝ)

private def markedCutoffFamily {ι : Type*} [Fintype ι] (A : CollisionData) (d : ℝ)
    (x : ℝ × MarkedCutoffParams ι) : ℝ :=
  Real.exp (d*x.1) * (1 - A.χ (Real.exp x.1 * x.2.1)) *
    A.χ (Real.exp (-6*x.1) * x.2.2.1.1) * A.χ (Real.exp (4*x.1) * x.2.2.1.2) *
      ∏ i, A.χ (x.2.2.2.1 i - x.1 * x.2.2.2.2 i)

private theorem contDiff_markedCutoffFamily {ι : Type*} [Fintype ι]
    (A : CollisionData) (d : ℝ) (k : ℕ) : ContDiff ℝ k (markedCutoffFamily (ι := ι) A d) := by
  unfold markedCutoffFamily
  have he : ContDiff ℝ k (fun x : ℝ × MarkedCutoffParams ι => Real.exp (d*x.1)) := by fun_prop
  refine (((he.mul (contDiff_const.sub ((A.smooth k).comp (by fun_prop)))).mul
    ((A.smooth k).comp (by fun_prop))).mul ((A.smooth k).comp (by fun_prop))).mul ?_
  exact contDiff_prod fun i _ => (A.smooth k).comp (by fun_prop)

/-- With nonnegative exponential intercepts and bounded angular slopes,
every log-radial derivative of the exact scalar cutoff form has one
uniform bound. All intercepts are permitted to vary. -/
theorem exists_bound_iteratedDeriv_markedCutoff {ι : Type*} [Fintype ι]
    (A : CollisionData) (d L : ℝ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ∀ (u v : ι → ℝ), (∀ i, v i ∈ Icc 0 L) →
        |iteratedDeriv k (fun h : ℝ => Real.exp (d*h) *
          (1 - A.χ (Real.exp h*a)) *
          A.χ (Real.exp (-6*h)*b) * A.χ (Real.exp (4*h)*c) *
          ∏ i, A.χ (u i-h*v i)) 0| ≤ K := by
  let F := markedCutoffFamily (ι := ι) A d
  let R : Set (MarkedCutoffParams ι) := Icc 0 3 ×ˢ (Icc 0 3 ×ˢ Icc 0 3) ×ˢ
    (Set.univ.pi fun _ => Icc 0 3) ×ˢ (Set.univ.pi fun _ => Icc 0 L)
  have hR : IsCompact R := isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)))
  have hF := contDiff_markedCutoffFamily (ι := ι) A d k
  let j : ℝ →L[ℝ] ℝ × MarkedCutoffParams ι := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let G (p : MarkedCutoffParams ι) : ℝ := ‖iteratedFDeriv ℝ k F (0,p)‖
  have hG : Continuous G := (hF.continuous_iteratedFDeriv (by simp)).comp
    (continuous_const.prodMk continuous_id) |>.norm
  obtain ⟨K, hK⟩ := hR.bddAbove_image hG.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro a b c ha hb hc u v hv
  let p : MarkedCutoffParams ι :=
    (min a 3, (min b 3, min c 3), (fun i => min (max (u i) 0) 3), v)
  have hp : p ∈ R := by
    refine ⟨⟨le_min ha (by norm_num), min_le_right _ _⟩, ?_, ?_, ?_⟩
    · exact ⟨⟨le_min hb (by norm_num), min_le_right _ _⟩, le_min hc (by norm_num), min_le_right _ _⟩
    · exact fun i _ => ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
    · exact fun i _ => hv i
  have ha' : (fun h : ℝ => A.χ (Real.exp h*a)) =ᶠ[𝓝 0]
      fun h => A.χ (Real.exp h*min a 3) := by
    simpa only [one_mul] using eventuallyEq_chi_exp_clip A a 1
  have hloc : (fun h : ℝ => Real.exp (d*h) *
      (1 - A.χ (Real.exp h*a)) * A.χ (Real.exp (-6*h)*b) * A.χ (Real.exp (4*h)*c) *
      ∏ i, A.χ (u i-h*v i)) =ᶠ[𝓝 0] fun h => F (j h + (0,p)) := by
    filter_upwards [ha', eventuallyEq_chi_exp_clip A b (-6), eventuallyEq_chi_exp_clip A c 4,
      (Filter.eventually_all_finset Finset.univ).mpr (fun i _ => eventuallyEq_chi_affine_clip A (u i) (v i))]
      with h ha' hb' hc' hu'
    simp only [F, markedCutoffFamily, j, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Prod.mk_add_mk, add_zero, zero_add, p]
    rw [ha', hb', hc', Finset.prod_congr rfl hu']
  rw [hloc.iteratedDeriv_eq k]
  let Fp : ℝ × MarkedCutoffParams ι → ℝ := fun x => F (x+(0,p))
  have hFp : ContDiff ℝ k Fp := hF.comp (by fun_prop)
  change |iteratedDeriv k (Fp ∘ j) 0| ≤ _
  rw [iteratedDeriv, j.iteratedFDeriv_comp_right hFp 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  change |iteratedFDeriv ℝ k (fun x => F (x+(0,p))) 0 (fun _ => j 1)| ≤ _
  rw [iteratedFDeriv_comp_add_right, zero_add, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k F (0,p)‖ * ∏ _ : Fin k, ‖j 1‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = G p := by
      have hj : ‖j 1‖ = 1 := by
        change ‖((1 : ℝ), (0 : MarkedCutoffParams ι))‖ = 1
        simp [Prod.norm_def]
      simp [hj, G]
    _ ≤ _ := (hK ⟨p, hp, rfl⟩).trans (le_max_left _ _)

end QG.Scalar.Scattering

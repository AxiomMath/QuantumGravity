import QG.Scalar.BlackHoles.Barriers.RadialWaves.RayVariation

/-! The scalar flow is differentiable in its initial label. The two-ray
integrating factor converges to the one-ray linearized flow. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

private theorem continuousOn_parametric_integral
    {X : Type*} [TopologicalSpace X] {U : Set X} {g : X → ℝ → ℝ} {a b : ℝ}
    (h : ContinuousOn (Function.uncurry g) (U ×ˢ uIcc a b)) :
    ContinuousOn (fun p => ∫ y in a..b, g p y) U := by
  have hm : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
  let c (y : ℝ) : ℝ := projIcc (min a b) (max a b) hm y
  let G (p : U) (y : ℝ) := g p (c y)
  have hcc : Continuous c :=
    (LipschitzWith.projIcc hm).continuous.subtype_val
  have hc : Continuous (Function.uncurry G) :=
    h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hcc.comp continuous_snd)) (fun p => ⟨p.1.2, (projIcc _ _ hm p.2).2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hc a b).congr ?_
  intro p
  refine intervalIntegral.integral_congr fun y hy => ?_
  change g p (c y) = g p y
  simp only [c, projIcc_of_mem _ hy]

def rayLabelRate (f u : ℝ × ℝ → ℝ) (s x D : ℝ) : ℝ :=
  Real.exp (∫ y in D..x, fderiv ℝ f (y,u (s,y)) (0,1))

/-- The derivative in the outer label is the solution of the scalar linear
variational equation. It is strictly positive even for long travel times. -/
theorem ray_hasDerivAt_label {f u : ℝ × ℝ → ℝ} {a b c D x₀ : ℝ} (hD : c < D) (h₀ : x₀ ∈ Icc c D)
    (hu : ContinuousOn u (Icc a b ×ˢ Icc c D))
    (hinit : ∀ s ∈ Icc a b, u (s,x₀) = s)
    (hode : ∀ s ∈ Icc a b, ∀ x ∈ Ioo c D,
      HasDerivAt (fun y => u (s,y)) (f (x,u (s,x))) x)
    (hf : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x ∈ Icc c D, ∀ t ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 1 f (x,u (r,x)+t*(u (s,x)-u (r,x))))
    {r x : ℝ} (hr : r ∈ Ioo a b) (hx : x ∈ Icc c D) :
    HasDerivAt (fun s => u (s,x)) (rayLabelRate f u r x x₀) r := by
  let K := Icc a b ×ˢ Icc c D
  have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
  let integrand (p : ℝ × ℝ) (t : ℝ) := raySecantIntegrand f
    (fun y => u (p.1,y)) (fun y => u (r,y)) (p.2,t)
  have hc : ContinuousOn (Function.uncurry integrand) (K ×ˢ uIcc 0 1) := by
    let T := K ×ˢ uIcc (0:ℝ) 1
    have hv : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => u (r,p.1.2)) T :=
      hu.comp (continuousOn_const.prodMk (continuousOn_snd.comp continuousOn_fst
        (mapsTo_univ _ _))) (fun p hp => ⟨hr',hp.1.2⟩)
    have hs : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => u p.1) T :=
      hu.comp continuousOn_fst (fun p hp => hp.1)
    have hp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.2,u (r,p.1.2)+p.2*(u p.1-u (r,p.1.2)))) T :=
      (continuous_snd.comp continuous_fst).continuousOn.prodMk
        (hv.add (continuousOn_snd.mul (hs.sub hv)))
    intro p hp'
    have ht : p.2 ∈ Icc 0 1 := by
      simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hp'.2
    have hdf := ((hf r hr' p.1.1 hp'.1.1 p.1.2 hp'.1.2 p.2 ht).fderiv_right
      (m := 0) (by norm_num)).continuousAt
    have hd' : ContinuousWithinAt (fun p : (ℝ × ℝ) × ℝ =>
        fderiv ℝ f (p.1.2,u (r,p.1.2)+p.2*(u p.1-u (r,p.1.2)))) T p :=
      hdf.comp_continuousWithinAt_of_eq (hp p hp') rfl
    exact hd'.clm_apply continuousWithinAt_const
  have hsec : ContinuousOn (fun p => ∫ t in (0:ℝ)..1, integrand p t) K :=
    continuousOn_parametric_integral hc
  let A (s : ℝ) := ∫ y in x₀..x, raySecant f (fun y => u (s,y)) (fun y => u (r,y)) y
  have hA : ContinuousOn A (Icc a b) := by
    apply continuousOn_parametric_integral
    exact hsec.mono (prod_mono_right (uIcc_subset_Icc h₀ hx))
  have hdiag : Real.exp (A r) = rayLabelRate f u r x x₀ := by
    have hpt (y : ℝ) : raySecant f (fun y => u (r,y)) (fun y => u (r,y)) y =
        fderiv ℝ f (y,u (r,y)) (0,1) := by
      simp [raySecant, raySecantIntegrand, raySecantPoint]
    simp only [A, rayLabelRate, hpt]
  rw [← hdiag, hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (Real.exp ∘ A) (𝓝[≠] r) (𝓝 (Real.exp (A r))) :=
    ((hA.continuousAt (Icc_mem_nhds hr.1 hr.2)).rexp.tendsto).mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2), self_mem_nhdsWithin]
    with s hs hsr
  have hcont (s : ℝ) (hs : s ∈ Icc a b) : ContinuousOn (fun y => u (s,y)) (Icc c D) :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hs,h⟩)
  have he := ray_difference hD h₀ (hcont s hs) (hcont r hr') (hode s hs) (hode r hr')
    (fun p hp => hf r hr' s hs p.1 hp.1 p.2 hp.2) x hx
  rw [hinit s hs, hinit r hr'] at he
  rw [slope_def_field, he]
  change Real.exp (A s) = (s-r)*Real.exp (A s)/(s-r)
  field_simp [sub_ne_zero.mpr hsr]

end QG.Scalar.Barriers

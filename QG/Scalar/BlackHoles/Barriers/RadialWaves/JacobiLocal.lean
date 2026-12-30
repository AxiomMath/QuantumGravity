import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocalDivergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Pointwise first variation of the radius Laplacian in the vacuum metric. -/

noncomputable section

open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

/-- A (C^2) family has the same mixed derivative in either order at the base point. -/
private theorem hasDerivAt_part_family {F : ℝ → Radial} {p : Plane}
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) (0,p)) (j : Idx) :
    HasDerivAt (fun t => part j (F t) p) (part j (fun q => deriv (fun t => F t q) 0) p) 0 := by
  let f : ℝ × Plane → ℝ := Function.uncurry F
  let x : ℝ × Plane := (0,p)
  let a : ℝ × Plane := (1,0)
  let e : ℝ × Plane := (0,planeUnit j)
  let L : Plane →L[ℝ] ℝ × Plane := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
  have hSlice (t : ℝ) (q : Plane) : HasFDerivAt (fun y : Plane => (t,y)) L q :=
    (hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)
  have hLine (q : Plane) : HasDerivAt (fun t : ℝ => (t,q)) a 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 q)
  have hLocal : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by norm_num)).mono (fun _ hz => hz.differentiableAt (by norm_num))
  have htLim : Tendsto (fun t : ℝ => (t,p)) (𝓝 0) (𝓝 x) :=
    (hLine p).continuousAt.tendsto
  have hpLim : Tendsto (fun q : Plane => ((0 : ℝ),q)) (𝓝 p) (𝓝 x) :=
    (hSlice 0 p).continuousAt.tendsto
  have hPart : (fun t => part j (F t) p) =ᶠ[𝓝 0] fun t => fderiv ℝ f (t,p) e := by
    filter_upwards [htLim.eventually hLocal] with t ht
    have h := ht.hasFDerivAt.comp p (hSlice t p)
    change fderiv ℝ (f ∘ fun y : Plane => (t,y)) p (planeUnit j) = _
    exact DFunLike.congr_fun h.fderiv (planeUnit j)
  have hTime : (fun q => deriv (fun t => F t q) 0) =ᶠ[𝓝 p] fun q => fderiv ℝ f (0,q) a := by
    filter_upwards [hpLim.eventually hLocal] with q hq
    exact (hq.hasFDerivAt.comp_hasDerivAt 0 (hLine q)).deriv
  have hDF : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hT : HasDerivAt (fun t => fderiv ℝ f (t,p) e) (fderiv ℝ (fderiv ℝ f) x a e) 0 := by
    have hd := hDF.hasFDerivAt.comp_hasDerivAt 0 (hLine p)
    have he := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0 hd
    exact he
  have hX := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp p
    (hDF.hasFDerivAt.comp p (hSlice 0 p))
  have hX' := hX.congr_of_eventuallyEq hTime
  have he : part j (fun q => deriv (fun t => F t q) 0) p = fderiv ℝ (fderiv ℝ f) x e a :=
    DFunLike.congr_fun hX'.fderiv (planeUnit j)
  rw [he, hf.isSymmSndFDerivAt (by norm_num) e a]
  exact hT.congr_of_eventuallyEq hPart

private theorem density_eq_one_of_det {g : Base} {p : Plane} (hd : (g p).det = -1) :
    density g p = 1 := by simp [density, hd]

private theorem variation_metric_hasDerivAt (g V : Base) (p : Plane) :
    HasDerivAt (fun t : ℝ => (g + t • V) p) (V p) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (V p)).const_add (g p)
  rw [one_smul] at h
  exact h

private theorem variation_density_hasDerivAt {g : Base} {p : Plane}
    (hg : (g p).det = -1) (hs : (g p).IsSymm) (V : Base) :
    HasDerivAt (fun t : ℝ => density (g + t • V) p) (volumeVariation g V p) 0 := by
  have hG := variation_metric_hasDerivAt g V p
  have hdet : (g p).det < 0 := by rw [hg]; norm_num
  have hD := block2_density_hasDerivAt hG (by simpa only [zero_smul, add_zero] using hdet)
    (by simpa only [zero_smul, add_zero] using hs)
  simp only [zero_smul, add_zero] at hD
  change HasDerivAt (fun t => density (g + t • V) p) (density g p * volumeVariation g V p) 0 at hD
  rw [density_eq_one_of_det hg, one_mul] at hD
  exact hD

private theorem variation_raised_hasDerivAt {g : Base} {p : Plane}
    (hg : IsUnit (g p)) (V : Base) {u : Radial} (hu : DifferentiableAt ℝ u p) (j : Idx) :
    HasDerivAt (fun t : ℝ => raised (g + t • V) (Prod.snd + t • u) p j)
      (raised g u p j - ((g p)⁻¹ * V p * (g p)⁻¹) j 1) 0 := by
  let A := (g p)⁻¹ * V p * (g p)⁻¹
  let q := fun t : ℝ => (g p + t • V p)⁻¹
  have hI := block2_inverse_variation hg (V p)
  have hCoeff (k : Idx) : HasDerivAt (fun t => q t j k) (-A j k) 0 := by
    have hE := (block2Entry j k).hasFDerivAt.comp_hasDerivAt 0 hI
    change HasDerivAt (block2Entry j k ∘ q) (block2Entry j k (-A)) 0 at hE
    rw [map_neg, block2Entry_apply] at hE
    exact hE
  have hPart (k : Idx) :
      HasDerivAt (fun t : ℝ => part k (Prod.snd + t • u) p) (part k u p) 0 := by
    simp_rw [part_add_smul differentiableAt_snd hu]
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (part k u p)).const_add (part k Prod.snd p)
    rw [one_mul] at h
    exact h
  have hR := HasDerivAt.sum (fun k (_ : k ∈ Finset.univ) => (hCoeff k).mul (hPart k))
  change HasDerivAt (fun t : ℝ => raised (g + t • V) (Prod.snd + t • u) p j)
    (raised g u p j - A j 1) 0
  convert hR using 1
  · funext t
    simp only [raised, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Pi.mul_apply, q]
  · simp [raised, Matrix.mulVec, dotProduct, q, Fin.sum_univ_two, part_radius_value]
    ring

private theorem variation_gradient_hasDerivAt {g : Base} {p : Plane}
    (hg : (g p).det = -1) (hs : (g p).IsSymm) (V : Base) {u : Radial}
    (hu : DifferentiableAt ℝ u p) (j : Idx) :
    HasDerivAt (fun t : ℝ => densitizedGradient (g + t • V) (Prod.snd + t • u) j p)
      (gradientVariation g V u j p) 0 := by
  have hU : IsUnit (g p) := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr (by rw [hg]; norm_num)
  have hd := variation_density_hasDerivAt hg hs V
  have hR := variation_raised_hasDerivAt hU V hu j
  have h := hd.mul hR
  change HasDerivAt (fun t : ℝ => densitizedGradient (g + t • V) (Prod.snd + t • u) j p)
    (gradientVariation g V u j p) 0
  convert h using 1
  · rfl
  · simp [gradientVariation, density_eq_one_of_det hg]
    ring

private theorem variation_gradient_smoothAt {g : Base} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hdet : (g p).det < 0)
    {V : Base} {u : Radial} (hV : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u) (j : Idx) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane => densitizedGradient (g + z.1 • V) (Prod.snd + z.1 • u) j z.2) (0,p) := by
  let x : ℝ × Plane := (0,p)
  let M : ℝ × Plane → Block2 := fun z => g z.2 + z.1 • V z.2
  have hM : ContDiffAt ℝ ∞ M x :=
    (hg.fun_comp x contDiffAt_snd).add
      (contDiffAt_fst.smul (hV.contDiffAt.fun_comp x contDiffAt_snd))
  have hM₀ : M x = g p := by simp [M, x]
  have hdetM : (M x).det < 0 := by rwa [hM₀]
  have hU : IsUnit (M x) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetM.ne)
  have hD := block2_density_smoothAt hM hdetM
  have hI := contDiffAt_block2_iff.mp (block2_inverse_smoothAt hM hU)
  have hPart (k : Idx) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Plane => part k (Prod.snd + z.1 • u) z.2) x := by
    have he (z : ℝ × Plane) :
        part k (Prod.snd + z.1 • u) z.2 = (if k = 0 then 0 else 1) + z.1 * part k u z.2 := by
      rw [part_add_smul differentiableAt_snd (hu.differentiable (by simp) z.2), part_radius_value]
    simp_rw [he]
    exact contDiffAt_const.add (contDiffAt_fst.mul
      ((relative_fderiv_smoothAt hu.contDiffAt (planeUnit k)).fun_comp x contDiffAt_snd))
  have hR : ContDiffAt ℝ ∞
      (fun z : ℝ × Plane => raised (g + z.1 • V) (Prod.snd + z.1 • u) z.2 j) x := by
    simp only [raised, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply]
    exact ContDiffAt.sum (fun k _ => (hI j k).mul (hPart k))
  exact hD.mul hR

/-- Variation of the radius Laplacian in a symmetric chart of locally
unit volume density. -/
theorem laplace_variation_at {g : Base} {p : Plane} (hg : ContDiffAt ℝ ∞ g p)
    (hDet : ∀ᶠ q in 𝓝 p, (g q).det = -1) (hSymG : ∀ q, (g q).IsSymm)
    (V : Base) (u : Radial) (h : ∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u)
    (hs : ∀ q, (V q).IsSymm) :
    HasDerivAt (fun t : ℝ => laplace (g+t • V) (Prod.snd+t • u) p)
      (planeDivergence (gradientVariation g V u) p - volumeVariation g V p * laplace g Prod.snd p) 0 := by
  let G : ℝ → Base := fun t => g + t • V
  let R : ℝ → Radial := fun t => Prod.snd + t • u
  let W (j : Idx) (t : ℝ) : Radial := densitizedGradient (G t) (R t) j
  let d : ℝ → ℝ := fun t => density (G t) p
  let L : ℝ → ℝ := fun t => planeDivergence (fun j => W j t) p
  have hV : ContDiff ℝ ∞ V := contDiff_infty.mpr (fun n => (h n).1)
  have hu : ContDiff ℝ ∞ u := contDiff_infty.mpr (fun n => (h n).2)
  have hG (t : ℝ) : ContDiffAt ℝ ∞ (G t) p :=
    hg.add (hV.contDiffAt.const_smul t)
  have hR (t : ℝ) : ContDiffAt ℝ ∞ (R t) p := contDiffAt_snd.add (hu.contDiffAt.const_smul t)
  have hSym (t : ℝ) (q : Plane) : (G t q).IsSymm :=
    (hSymG q).add ((hs q).smul t)
  have hG₀ : G 0 = g := by simp [G]
  have hR₀ : R 0 = Prod.snd := by simp [R]
  have hd₀ : d 0 = 1 := by rw [show d 0 = density (G 0) p from rfl, hG₀, density_eq_one_of_det hDet.self_of_nhds]
  have hDet₀ : (G 0 p).det < 0 := by rw [hG₀, hDet.self_of_nhds]; norm_num
  have hNeg : ∀ᶠ t in 𝓝 (0 : ℝ), (G t p).det < 0 := by
    have hT := variation_metric_hasDerivAt g V p
    have hD := block2_det_hasDerivAt hT hDet₀.ne (hSym 0 p)
    exact hD.continuousAt.eventually_lt continuousAt_const hDet₀
  have hW (j : Idx) :
      HasDerivAt (fun t => part j (W j t) p) (part j (gradientVariation g V u j) p) 0 := by
    have hSmooth : ContDiffAt ℝ ∞ (Function.uncurry (W j)) (0,p) :=
      variation_gradient_smoothAt hg (by rw [hG₀] at hDet₀; exact hDet₀) hV hu j
    have he : (fun q => deriv (fun t => W j t q) 0) =ᶠ[𝓝 p] gradientVariation g V u j :=
      hDet.mono fun q hq =>
        (variation_gradient_hasDerivAt hq (hSymG q) V (hu.differentiable (by simp) q) j).deriv
    have hMix := hasDerivAt_part_family (hSmooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) j
    rw [show part j (fun q => deriv (fun t => W j t q) 0) p =
      part j (gradientVariation g V u j) p by
        unfold part
        rw [he.fderiv_eq]] at hMix
    exact hMix
  have hL : HasDerivAt L (planeDivergence (gradientVariation g V u) p) 0 := by
    have hsum := HasDerivAt.sum (fun j (_ : j ∈ Finset.univ) => hW j)
    have he : L = ∑ j : Idx, fun t => part j (W j t) p := by
      funext t
      simp [L, planeDivergence, Finset.sum_apply]
    rw [he]
    exact hsum
  have hL₀ : L 0 = laplace g Prod.snd p := by
    have hE := laplace_density_divergence (hG 0) (hR 0) hDet₀ (hSym 0)
    change L 0 = _
    calc
      L 0 = density (G 0) p * laplace (G 0) (R 0) p := hE.symm
      _ = _ := by rw [hG₀, hR₀, density_eq_one_of_det hDet.self_of_nhds, one_mul]
  have hEq : (fun t => laplace (G t) (R t) p) =ᶠ[𝓝 0] (fun t => L t / d t) :=
    hNeg.mono fun t ht => by
      have hE := laplace_density_divergence (hG t) (hR t) ht (hSym t)
      have hdpos : 0 < d t := Real.sqrt_pos_of_pos (abs_pos.mpr ht.ne)
      exact (eq_div_iff hdpos.ne').mpr (by rw [mul_comm]; exact hE)
  have hd : HasDerivAt d (volumeVariation g V p) 0 := variation_density_hasDerivAt hDet.self_of_nhds (hSymG p) V
  have h' := (hL.div hd (by rw [hd₀]; norm_num)).congr_of_eventuallyEq hEq
  change HasDerivAt (fun t => laplace (G t) (R t) p)
    (planeDivergence (gradientVariation g V u) p - volumeVariation g V p * laplace g Prod.snd p) 0
  simpa only [hd₀, hL₀, mul_one, one_pow, div_one, mul_comm (laplace g Prod.snd p)] using h'

theorem laplace_variation {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5) {p : Plane}
    (hp : 0 < p.2) (V : Base) (u : Radial) (h : ∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u)
    (hs : ∀ q, (V q).IsSymm) :
    let g := vacMetric 1 b
    HasDerivAt (fun t : ℝ => laplace (g+t • V) (Prod.snd+t • u) p)
      (planeDivergence (gradientVariation g V u) p - volumeVariation g V p * laplace g Prod.snd p) 0 :=
  laplace_variation_at (relative_metric_smoothAt hb hp) (.of_forall (vacMetric_det_one_negative hb))
    vacMetric_symm V u h hs

end QG.Scalar.Barriers

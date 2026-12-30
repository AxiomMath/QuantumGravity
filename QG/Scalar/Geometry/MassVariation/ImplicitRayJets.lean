import QG.Scalar.Geometry.MassVariation.UniformFrechetBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Bounds through the third ray derivative from the vertical lower bound. -/

noncomputable section

open Filter Set Metric
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- On a represented stationary ray the order-two and order-three
derivatives are vertical. Differentiating the exact residual then
bounds them with the inverse price and the residual's second and
third derivatives. -/
theorem implicit_ray_norm_iteratedDeriv_two_three
    {F : E × A → A} {g : ℝ → E × A} {s C : ℝ}
    (hF : ContDiffAt ℝ 3 F (g s)) (hg : ContDiffAt ℝ 3 g s)
    (hzero : F ∘ g =ᶠ[𝓝 s] fun _ => 0)
    (hvert : ∀ u : A, ‖u‖ ≤ C * ‖fderiv ℝ F (g s) (0,u)‖)
    {B L : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h₂ : ‖iteratedFDeriv ℝ 2 F (g s)‖ ≤ B)
    (h₃ : ‖iteratedFDeriv ℝ 3 F (g s)‖ ≤ B)
    (hg₁ : ‖deriv g s‖ ≤ L)
    (hg₂ : (iteratedDeriv 2 g s).1 = 0)
    (hg₃ : (iteratedDeriv 3 g s).1 = 0) :
    ‖iteratedDeriv 2 g s‖ ≤ C * (B * L^2) ∧
      ‖iteratedDeriv 3 g s‖ ≤ C * (B * L^3 + 3 * (B * (C * (B * L^2)) * L)) := by
  let d := deriv g s
  let u := iteratedDeriv 2 g s
  let v := iteratedDeriv 3 g s
  let S := C * (B * L^2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hb (w : E × A) (hw : w.1 = 0) : ‖w‖ ≤ C * ‖fderiv ℝ F (g s) w‖ := by
    have he : w = (0, w.2) := Prod.ext hw rfl
    calc
      ‖w‖ = ‖w.2‖ := by nth_rw 1 [he]; simp [Prod.norm_def]
      _ ≤ _ := by rw [he]; exact hvert w.2
  have hm₂ := iteratedDeriv_vcomp_two (hF.of_le (by norm_num)) (hg.of_le (by norm_num))
  rw [hzero.iteratedDeriv_eq 2, iteratedDeriv_fun_const_zero] at hm₂
  have he₂ : fderiv ℝ F (g s) u = -(iteratedFDeriv ℝ 2 F (g s) fun _ => d) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact hm₂.symm
  have hU : ‖u‖ ≤ S := by
    refine (hb u hg₂).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [he₂, norm_neg]
    refine ((iteratedFDeriv ℝ 2 F (g s)).le_opNorm (fun _ => d)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hg₁ 2) (by positivity) hB
  have hm₃ := iteratedDeriv_vcomp_three hF hg
  rw [hzero.iteratedDeriv_eq 3, iteratedDeriv_fun_const_zero] at hm₃
  have he₃ : fderiv ℝ F (g s) v =
      -((iteratedFDeriv ℝ 3 F (g s) fun _ => d) +
        iteratedFDeriv ℝ 2 F (g s) ![u,d] + 2 • iteratedFDeriv ℝ 2 F (g s) ![d,u]) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact hm₃.symm
  have hA : ‖iteratedFDeriv ℝ 3 F (g s) (fun _ => d)‖ ≤ B * L^3 := by
    refine ((iteratedFDeriv ℝ 3 F (g s)).le_opNorm (fun _ => d)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul h₃ (pow_le_pow_left₀ (norm_nonneg _) hg₁ 3) (by positivity) hB
  have hB₁ : ‖iteratedFDeriv ℝ 2 F (g s) ![u,d]‖ ≤ B * S * L := by
    refine ((iteratedFDeriv ℝ 2 F (g s)).le_opNorm ![u,d]).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc]
    exact mul_le_mul h₂ (mul_le_mul hU hg₁ (norm_nonneg _) hS) (by positivity) hB
  have hB₂ : ‖iteratedFDeriv ℝ 2 F (g s) ![d,u]‖ ≤ B * S * L := by
    refine ((iteratedFDeriv ℝ 2 F (g s)).le_opNorm ![d,u]).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm ‖d‖, mul_assoc]
    exact mul_le_mul h₂ (mul_le_mul hU hg₁ (norm_nonneg _) hS) (by positivity) hB
  refine ⟨hU,(hb v hg₃).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [he₃,norm_neg]
  have hTwice : ‖(2 : ℕ) • iteratedFDeriv ℝ 2 F (g s) ![d,u]‖ ≤ 2 * (B * S * L) := by
    simpa only [two_smul, ← two_mul] using (norm_add_le _ _).trans (add_le_add hB₂ hB₂)
  calc
    _ ≤ B * L^3 + B * S * L + 2 * (B * S * L) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB₁)) hTwice)
    _ = _ := by dsimp only [S]; ring

/-- An order-two modulus transports the centre inverse estimate to a
nearby vertical derivative whenever the perturbation costs at most half. -/
theorem vertical_inverse_bound_of_perturbation
    {T₀ T : E × A →L[ℝ] A} {C ε : ℝ} (hC : 0 ≤ C)
    (hcentre : ∀ u : A, ‖u‖ ≤ C * ‖T₀ (0,u)‖)
    (hclose : ‖T - T₀‖ ≤ ε) (hsmall : C*ε ≤ 1/2) (u : A) :
    ‖u‖ ≤ (2*C) * ‖T (0,u)‖ := by
  have hDiff : ‖T (0,u) - T₀ (0,u)‖ ≤ ε * ‖u‖ := by
    rw [← sub_apply]
    refine ((T - T₀).le_opNorm (0,u)).trans ?_
    simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right hclose (norm_nonneg u)
  have hTri : ‖T₀ (0,u)‖ ≤ ‖T (0,u)‖ + ε*‖u‖ := by
    let v₀ := T₀ (0,u)
    let v := T (0,u)
    calc
      ‖v₀‖ = ‖v + (v₀ - v)‖ := by rw [add_comm v,sub_add_cancel]
      _ ≤ ‖v‖ + ‖v₀ - v‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev]; exact add_le_add (le_refl _) hDiff
  have hTmp := (hcentre u).trans (mul_le_mul_of_nonneg_left hTri hC)
  rw [mul_add, ← mul_assoc] at hTmp
  have hAbsorb := hTmp.trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)))
  linarith only [hAbsorb]

/-- An affine free component and a Lipschitz auxiliary graph give a
bound on the first ray derivative. The next two derivatives are vertical. -/
theorem affine_graph_ray_derivatives
    {Z : E → A} {U : Set E} {L : ℝ≥0} {v : E} {s : ℝ}
    (hU : IsOpen U) (hZ : ContDiffOn ℝ 3 Z U)
    (hLip : LipschitzOnWith L Z U) (hv : ‖v‖ ≤ 1) (hs : s • v ∈ U) :
    let g (u : ℝ) := (u • v,Z (u • v))
    ‖deriv g s‖ ≤ (L : ℝ)+1 ∧ (iteratedDeriv 2 g s).1 = 0 ∧
      (iteratedDeriv 3 g s).1 = 0 := by
  intro g
  let p (u : ℝ) := u • v
  have hp : ContDiff ℝ 3 p := contDiff_id.smul contDiff_const
  have hZAt := hZ.contDiffAt (hU.mem_nhds hs)
  have hg : ContDiffAt ℝ 3 g s := hp.contDiffAt.prodMk (hZAt.comp s hp.contDiffAt)
  have hDerP (u : ℝ) : HasDerivAt p v u := by
    simpa only [p, one_smul] using (hasDerivAt_id' u).smul_const v
  have hZd := (hZAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableAt_one
  have hg' : HasDerivAt g (v,fderiv ℝ Z (s • v) v) s :=
    (hDerP s).prodMk (hZd.hasFDerivAt.comp_hasDerivAt s (hDerP s))
  have hFirst : ‖deriv g s‖ ≤ (L : ℝ)+1 := by
    rw [hg'.deriv,Prod.norm_def,max_le_iff]
    refine ⟨hv.trans (by linarith [L.coe_nonneg]),((fderiv ℝ Z (s • v)).le_opNorm v).trans ?_⟩
    have hD := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hs) hLip
    calc
      _ ≤ (L : ℝ)*‖v‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ ≤ (L : ℝ) := mul_le_of_le_one_right L.coe_nonneg hv
      _ ≤ _ := by linarith
  have hHigher (j : ℕ) (hj : j+2 ≤ 3) : (iteratedDeriv (j+2) g s).1 = 0 := by
    let fst := ContinuousLinearMap.fst ℝ E A
    have heq := congrArg
      (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin (j+2) => ℝ) E => m (fun _ => 1))
      (fst.iteratedFDeriv_comp_left hg (i := j+2) (by exact_mod_cast hj))
    have heq' : iteratedDeriv (j+2) p s = (iteratedDeriv (j+2) g s).1 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      exact heq
    have hConst : deriv p = fun _ => v := funext fun u => (hDerP u).deriv
    rw [← heq', iteratedDeriv_succ', hConst]
    simp [iteratedDeriv_const]
  exact ⟨hFirst,hHigher 0 (by decide),hHigher 1 (by decide)⟩

end QG.Scalar.Geometry.Dirichlet

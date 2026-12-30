import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceHessian

/-! The exact ordered Hessian of the four exterior real features and
one projected quotient, with separately realized stochastic directions. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Fields

variable {H S : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The mixed Hessian is the derivative in the second slot of the
first differential applied to a fixed first slot. -/
private theorem physicalTrace_hessian_eval {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (x u v : H) :
    fderiv ℝ (fun w => fderiv ℝ f w u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
  have h := ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt
  have hApp := h.clm_apply (hasFDerivAt_const u x)
  have he : HasFDerivAt (fun w => fderiv ℝ f w u)
      ((fderiv ℝ (fderiv ℝ f) x).flip u) x := by
    simpa only [comp_zero, zero_add] using hApp
  rw [he.fderiv, flip_apply]

private theorem physicalTrace_product_second {f g : H → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x u v : H) :
    fderiv ℝ (fderiv ℝ (fun w => f w * g w)) x v u =
      f x * fderiv ℝ (fderiv ℝ g) x v u + g x * fderiv ℝ (fderiv ℝ f) x v u +
        fderiv ℝ f x u * fderiv ℝ g x v + fderiv ℝ f x v * fderiv ℝ g x u := by
  have hFn (w : H) := (hf.differentiable (by decide) w).hasFDerivAt
  have hGn (w : H) := (hg.differentiable (by decide) w).hasFDerivAt
  have hD (w : H) : fderiv ℝ (fun t => f t * g t) w u =
      f w * fderiv ℝ g w u + g w * fderiv ℝ f w u := by
    change fderiv ℝ (f * g) w u = _
    rw [((hFn w).mul (hGn w)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← physicalTrace_hessian_eval (hf.mul hg)]
  simp_rw [hD]
  have hFU := ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)
  have hGU := ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)
  change fderiv ℝ (f * (fun y => fderiv ℝ g y u) + g * (fun y => fderiv ℝ f y u)) x v = _
  rw [(((hFn x).mul hGU).add ((hGn x).mul hFU)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_zero, zero_add, flip_apply]
  ring

private theorem physicalTrace_exterior_first (l : Fin 4 → ℝ) (p : Fin 4 → H →L[ℝ] ℝ)
    (u : H) :
    fderiv ℝ (fun w => ∏ i, (l i + p i w)) 0 u =
      ∑ i, (∏ k ∈ Finset.univ.erase i, l k) * p i u := by
  have h (i : Fin 4) : HasFDerivAt (fun w => l i + p i w) (p i) (0 : H) :=
    (p i).hasFDerivAt.const_add (l i)
  rw [(HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => h i)).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, map_zero, add_zero]

private theorem physicalTrace_exterior_second (l : Fin 4 → ℝ) (p : Fin 4 → H →L[ℝ] ℝ)
    (u v : H) :
    fderiv ℝ (fderiv ℝ (fun w => ∏ i, (l i + p i w))) 0 v u =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, l k) * p i u * p j v := by
  let f (i : Fin 4) (w : H) := l i + p i w
  have hf (i : Fin 4) : ContDiff ℝ 2 (f i) := contDiff_const.add (p i).contDiff
  have hF (i : Fin 4) : fderiv ℝ (f i) = fun _ => p i := by
    funext w
    exact ((p i).hasFDerivAt.const_add (l i)).fderiv
  rw [registeredTrace_product_hessian Finset.univ f hf 0 u v]
  have hZero (i : Fin 4) : fderiv ℝ (fun _ : H => p i) 0 = 0 :=
    (hasFDerivAt_const (p i) (0 : H)).fderiv
  simp only [hF, f, map_zero, add_zero, hZero, zero_apply, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem physicalTrace_quotient_first (b : S → ℝ) (hb : ContDiff ℝ 2 b)
    (s : S) (Q : H →L[ℝ] S) (u : H) :
    fderiv ℝ (fun w => b (s + Q w)) 0 u = fderiv ℝ b s (Q u) := by
  have hb' : HasFDerivAt b (fderiv ℝ b s) (s + Q (0 : H)) := by
    simpa only [map_zero, add_zero] using (hb.differentiable (by decide) s).hasFDerivAt
  change fderiv ℝ (b ∘ fun w => s + Q w) 0 u = _
  rw [(hb'.comp (0 : H) (Q.hasFDerivAt.const_add s)).fderiv, comp_apply]

private theorem physicalTrace_quotient_second (b : S → ℝ) (hb : ContDiff ℝ 2 b)
    (s : S) (Q : H →L[ℝ] S) (u v : H) :
    fderiv ℝ (fderiv ℝ (fun w => b (s + Q w))) 0 v u =
      fderiv ℝ (fderiv ℝ b) s (Q v) (Q u) := by
  have hComp : ContDiff ℝ 2 (fun w => b (s + Q w)) := hb.comp (contDiff_const.add Q.contDiff)
  rw [← physicalTrace_hessian_eval hComp]
  have hf (w : H) : fderiv ℝ (fun w => b (s + Q w)) w u = fderiv ℝ b (s + Q w) (Q u) := by
    change fderiv ℝ (b ∘ fun w => s + Q w) w u = _
    rw [(((hb.differentiable (by decide) (s + Q w)).hasFDerivAt).comp w
      (Q.hasFDerivAt.const_add s)).fderiv, comp_apply]
  simp_rw [hf]
  have hDb : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) s) (s + Q (0 : H)) := by
    simpa only [map_zero, add_zero] using
      ((hb.fderiv_right (m := 1) (by decide)).differentiable (by decide) s).hasFDerivAt
  change fderiv ℝ ((fun t => fderiv ℝ b t (Q u)) ∘ fun w => s + Q w) 0 v = _
  rw [( (hDb.clm_apply (hasFDerivAt_const (Q u) (s + Q 0))).comp 0
    (Q.hasFDerivAt.const_add s)).fderiv]
  simp only [comp_apply, comp_zero, zero_add, flip_apply]

/-- The exact white-slot Hessian. The four undifferentiated factors use the
full deterministic input. Only the quotient is evaluated at its mesh label. -/
theorem physicalTrace_point_hessian (l : Fin 4 → ℝ) (p : Fin 4 → H →L[ℝ] ℝ)
    (b : S → ℝ) (hb : ContDiff ℝ 2 b) (s : S) (Q : H →L[ℝ] S) (u v : H) :
    fderiv ℝ (fderiv ℝ (fun w => (∏ i, (l i + p i w)) * b (s + Q w))) 0 v u =
      (∏ i, l i) * fderiv ℝ (fderiv ℝ b) s (Q v) (Q u) +
      (∑ i, (∏ k ∈ Finset.univ.erase i, l k) *
        (p i u * fderiv ℝ b s (Q v) + p i v * fderiv ℝ b s (Q u))) +
      (∑ i, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, l k) * b s * p i u * p j v) := by
  have hf : ContDiff ℝ 2 (fun w => ∏ i, (l i + p i w)) :=
    contDiff_prod fun i _ => contDiff_const.add (p i).contDiff
  have hg : ContDiff ℝ 2 (fun w => b (s + Q w)) := hb.comp (contDiff_const.add Q.contDiff)
  rw [physicalTrace_product_second hf hg, physicalTrace_exterior_first, physicalTrace_exterior_first,
    physicalTrace_exterior_second, physicalTrace_quotient_first b hb,
    physicalTrace_quotient_first b hb, physicalTrace_quotient_second b hb]
  simp only [map_zero, add_zero, Finset.mul_sum, Finset.sum_mul]
  have hA : ∀ i : Fin 4,
      (∏ k ∈ Finset.univ.erase i, l k) * p i u * fderiv ℝ b s (Q v) +
        (∏ k ∈ Finset.univ.erase i, l k) * p i v * fderiv ℝ b s (Q u) =
      (∏ k ∈ Finset.univ.erase i, l k) *
        (p i u * fderiv ℝ b s (Q v) + p i v * fderiv ℝ b s (Q u)) := by
    intro i
    ring
  have hB : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
        b s * ((∏ k ∈ (Finset.univ.erase i).erase j, l k) * p i u * p j v)) =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, l k) * b s * p i u * p j v := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hMixed : (∑ i : Fin 4,
        (∏ k ∈ Finset.univ.erase i, l k) * p i u * fderiv ℝ b s (Q v)) +
      (∑ i : Fin 4, (∏ k ∈ Finset.univ.erase i, l k) * p i v * fderiv ℝ b s (Q u)) =
      ∑ i : Fin 4, (∏ k ∈ Finset.univ.erase i, l k) *
        (p i u * fderiv ℝ b s (Q v) + p i v * fderiv ℝ b s (Q u)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hA i
  rw [← hB, ← hMixed]
  abel

end QG.Scalar.Fields

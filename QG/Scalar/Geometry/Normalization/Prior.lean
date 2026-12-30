import QG.ScalarModel.PassiveChanges

/-! Volume V · Transport of a finite prior. The chain rule is local and the two covariance
indices retain their order. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite ScalarModel.Transport

variable {k : ℕ} {C D : Data k → Data k} {z : Data k}

theorem secondChange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Data k → E} (hC : ContDiffAt ℝ 2 C z) (hg : ContDiffAt ℝ 2 g (C z))
    (u v : Data k) :
    fderiv ℝ (fderiv ℝ (g ∘ C)) z u v =
      fderiv ℝ g (C z) (fderiv ℝ (fderiv ℝ C) z u v) +
      fderiv ℝ (fderiv ℝ g) (C z) (fderiv ℝ C z u) (fderiv ℝ C z v) := by
  have dC := hC.differentiableAt (by norm_num)
  have ddC := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have near : fderiv ℝ (g ∘ C) =ᶠ[𝓝 z]
      fun p => ((fderiv ℝ g ∘ C) p).comp (fderiv ℝ C p) := by
    filter_upwards [hC.eventually (by norm_num),
      hC.continuousAt.eventually (hg.eventually (by norm_num))] with p h d
    exact fderiv_comp p (d.differentiableAt (by norm_num)) (h.differentiableAt (by norm_num))
  rw [near.fderiv_eq, fderiv_clm_comp (ddg.comp z dC) ddC, fderiv_comp z ddg dC]
  rfl

/-- Differentiate the local left inverse in the two ordered directions. -/
theorem inverseJets (hC : ContDiffAt ℝ 2 C z) (hD : ContDiffAt ℝ 2 D (C z))
    (left : ∀ᶠ p in 𝓝 z, D (C p) = p) (u v : Data k) :
    fderiv ℝ D (C z) (fderiv ℝ C z u) = u ∧
    fderiv ℝ D (C z) (fderiv ℝ (fderiv ℝ C) z u v) +
      fderiv ℝ (fderiv ℝ D) (C z) (fderiv ℝ C z u) (fderiv ℝ C z v) = 0 := by
  have back : D ∘ C =ᶠ[𝓝 z] id := left
  constructor
  · rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp z
      (hD.differentiableAt (by norm_num)) (hC.differentiableAt (by norm_num)),
      back.fderiv_eq, fderiv_id]
    rfl
  · rw [← secondChange hC hD, (back.fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [show fderiv ℝ (id : Data k → Data k) = fun _ => ContinuousLinearMap.id ℝ _ from
      funext fun _ => fderiv_id, fderiv_const_apply]
    rfl

theorem meanVector (hC : ContDiffAt ℝ 2 C z) (w : Data k) (H : Fin k → Fin k → ℝ) :
    newMean C z w H = fderiv ℝ C z w + (2 : ℝ)⁻¹ •
      ∑ i, ∑ j, H i j • fderiv ℝ (fderiv ℝ C) z (Pi.single i 1) (Pi.single j 1) := by
  ext i
  have dC := hC.differentiableAt (by norm_num)
  have ddC := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let P : Data k →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have near : fderiv ℝ (fun p => C p i) =ᶠ[𝓝 z] fun p => P.comp (fderiv ℝ C p) := by
    filter_upwards [hC.eventually (by norm_num)] with p h
    exact fderiv_apply (h.differentiableAt (by norm_num)) i
  simp only [newMean, adjustment, near.fderiv_eq, fderiv_clm_comp
    (differentiableAt_const P) ddC, fderiv_apply dC, fderiv_const_apply, P,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp [div_eq_mul_inv, mul_comm]

private def slot (i : Fin k) : Data k := Pi.single i 1

private theorem rowSum (A : Data k →L[ℝ] ℝ) (x : Data k) :
    A x = ∑ i, x i * A (slot i) := by
  have eq : ∑ i, x i • slot i = x := by
    ext i
    simp [slot, Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg A eq).symm

private theorem swapPairs (f : Fin k → Fin k → Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun p q : Fin k × Fin k => f p.1 p.2 q.1 q.2))

/-- Both orders of a mixed column enter with their original coefficients. -/
private theorem pushCovariance (B : Data k →L[ℝ] Data k →L[ℝ] ℝ)
    (C : Data k → Data k) (z : Data k) (H : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, B (slot i) (slot j) * newCovariance C z H i j =
      ∑ a, ∑ b, B (fderiv ℝ C z (slot a)) (fderiv ℝ C z (slot b)) * H a b := by
  simp only [newCovariance, Finset.mul_sum]
  rw [swapPairs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  let x := fderiv ℝ C z (slot a)
  let y := fderiv ℝ C z (slot b)
  have expand : B x y = ∑ i, x i * B (slot i) y := rowSum (B.flip y) x
  rw [expand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowSum (B (slot i)) y, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change B (slot i) (slot j) * (x i * H a b * y j) = _
  ring

theorem composedAdjustment {g : Data k → ℝ} (hC : ContDiffAt ℝ 2 C z) (hg : ContDiffAt ℝ 2 g (C z))
    (w : Data k) (H : Fin k → Fin k → ℝ) :
    adjustment g (C z) (newMean C z w H) (newCovariance C z H) =
      adjustment (g ∘ C) z w H := by
  have dC := hC.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  have covariance := pushCovariance (fderiv ℝ (fderiv ℝ g) (C z)) C z H
  unfold slot at covariance
  simp only [adjustment, covariance, meanVector hC, map_add, map_sum, map_smul, smul_eq_mul,
    secondChange hC hg, fderiv_comp z dg dC, ContinuousLinearMap.comp_apply, add_mul,
    Finset.sum_add_distrib]
  simp only [mul_comm (H _ _)]
  ring

theorem finitePlanePriorInvariant : Transport.priorInvariant := by
  intro k C D z hC hD left f hf w H
  have hg : ContDiffAt ℝ 2 (f ∘ D) (C z) :=
    ContDiffAt.comp _ (left.self_of_nhds.symm ▸ hf) hD
  have back : (f ∘ D) ∘ C =ᶠ[𝓝 z] f := left.mono fun p eq => congrArg f eq
  rw [composedAdjustment hC hg]
  simp only [adjustment, (back.fderiv (𝕜 := ℝ)).fderiv_eq, back.fderiv_eq]

/-- Express the finite table correction in new coordinates on the same probes. -/
theorem tableShift {c : Constants} {x : Realized c} {J δ a : ℝ}
    {P : ScalarModel.BH.Shape} {b : ScalarModel.BH.Geometry P δ} {A : ScalarModel.BH.Continuation b J}
    {W : Field x} {p : Prior} {n : ℕ} (T : Table p W A a n) (R t : ℝ) (v : Fin k → Amp)
    (f : Data k → ℝ) (hz : z = fun i => ell units (v i) (A.y t))
    (hC : ContDiffAt ℝ 2 C z) (hD : ContDiffAt ℝ 2 D (C z))
    (left : ∀ᶠ u in 𝓝 z, D (C u) = u) (hf : ContDiffAt ℝ 2 f z) :
    let w := fun i => change T R t (v i)
    let H := fun i j => covariance T R t (v i) (v j)
    shift T R t v f =
      adjustment (f ∘ D) (C z) (newMean C z w H) (newCovariance C z H) := by
  dsimp only
  rw [actualShift, finitePlanePriorInvariant k C D z hC hD left f hf, hz]

end QG.Scalar.Geometry

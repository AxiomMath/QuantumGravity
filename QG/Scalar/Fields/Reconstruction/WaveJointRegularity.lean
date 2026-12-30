import QG.Scalar.Fields.Reconstruction.WavePointwiseSolve

/-! Bootstrap joint regularity from the spatial jets and the pointwise
first-order system. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel

private def spaceLine (p : Four) (j : Axis) (r : ℝ) : Four :=
  (p.1, p.2 + r • axis j)

private theorem spaceLine_deriv (p : Four) (j : Axis) :
    HasDerivAt (spaceLine p j) (0, axis j) 0 := by
  let z : Four := (0, axis j)
  have h : HasDerivAt (fun r : ℝ => r • z) z 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const z
  have he : (fun r : ℝ => p + r • z) = spaceLine p j := by
    funext r
    apply Prod.ext <;> simp [z, spaceLine, Prod.fst_add, Prod.snd_add]
  rw [← he]
  exact h.const_add p

private def spacePartial (j : Axis) (f : Four → ℂ) (p : Four) : ℂ :=
  fderiv ℝ f p (0, axis j)

private theorem spacePartial_smooth {K : Set Four} (hK : IsOpen K) {f : Four → ℂ}
    (hf : ContDiffOn ℝ ∞ f K) (j : Axis) : ContDiffOn ℝ ∞ (spacePartial j f) K :=
  (hf.fderiv_of_isOpen hK (by simp)).clm_apply contDiffOn_const

private inductive WaveExpression (ι : Type*) (K : Set Four)
  | coefficient (f : Four → ℂ) (hf : ContDiffOn ℝ ∞ f K)
  | jet (w : List Axis) (i : ι)
  | add (u v : WaveExpression ι K)
  | mul (u v : WaveExpression ι K)

namespace WaveExpression
variable {ι : Type*} {K : Set Four}

private def eval (v : List Axis → ι → Four → ℂ) : WaveExpression ι K → Four → ℂ
  | .coefficient f _ => f
  | .jet w i => v w i
  | .add a b => fun p => eval v a p + eval v b p
  | .mul a b => fun p => eval v a p * eval v b p

private def differentiate (hK : IsOpen K) (j : Axis) : WaveExpression ι K → WaveExpression ι K
  | .coefficient f hf => .coefficient (spacePartial j f) (spacePartial_smooth hK hf j)
  | .jet w i => .jet (w ++ [j]) i
  | .add a b => .add (differentiate hK j a) (differentiate hK j b)
  | .mul a b => .add (.mul (differentiate hK j a) b) (.mul a (differentiate hK j b))

private theorem hasDerivAt_partial (hK : IsOpen K) (v : List Axis → ι → Four → ℂ)
    (hv : ∀ w i p, p ∈ K → ∀ j,
      HasDerivAt (v w i ∘ spaceLine p j) (v (w ++ [j]) i p) 0)
    (e : WaveExpression ι K) (p : Four) (hp : p ∈ K) (j : Axis) :
    HasDerivAt (eval v e ∘ spaceLine p j) (eval v (differentiate hK j e) p) 0 := by
  have he : spaceLine p j 0 = p := by simp [spaceLine]
  induction e with
  | coefficient f hf =>
    have h := ((hf.contDiffAt (hK.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h' : HasFDerivAt f (fderiv ℝ f p) (spaceLine p j 0) := by rw [he]; exact h
    simpa only [eval, differentiate, spacePartial] using (h'.comp_hasDerivAt 0 (spaceLine_deriv p j))
  | jet w i => exact hv w i p hp j
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb =>
    simpa only [eval, differentiate, Function.comp_def, he] using ha.fun_mul hb

private theorem contDiffOn_eval {n : ℕ} (v : List Axis → ι → Four → ℂ)
    (hv : ∀ w i, ContDiffOn ℝ n (v w i) K) (e : WaveExpression ι K) :
    ContDiffOn ℝ n (eval v e) K := by
  induction e with
  | coefficient f hf => exact hf.of_le (by simp)
  | jet w i => exact hv w i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

private theorem exists_sum {σ : Type*} (I : Finset σ) (v : List Axis → ι → Four → ℂ)
    (f : σ → Four → ℂ) (he : ∀ k ∈ I, ∃ e : WaveExpression ι K, eval v e = f k) :
    ∃ e : WaveExpression ι K, eval v e = fun p => ∑ k ∈ I, f k p := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨.coefficient 0 contDiffOn_const, funext fun p => by simp [eval]⟩
  | insert i I hi ih =>
    obtain ⟨e,he'⟩ := he i (Finset.mem_insert_self i I)
    obtain ⟨e',he''⟩ := ih (fun k hk => he k (Finset.mem_insert_of_mem hk))
    exact ⟨.add e e', funext fun p => by
      simp only [eval, he', he'', Finset.sum_insert hi]⟩

end WaveExpression

private def jointWaveDifferential (q : ℂ) (d : Axis → ℂ) : Four →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ Space3).smulRight q +
    ∑ j : Axis, ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).smulRight (d j)

private theorem jointWaveDifferential_contDiffOn {n : ℕ} {K : Set Four}
    {r : Four → ℂ} {d : Axis → Four → ℂ}
    (hr : ContDiffOn ℝ n r K) (hd : ∀ j, ContDiffOn ℝ n (d j) K) :
    ContDiffOn ℝ n (fun p => jointWaveDifferential (r p) (fun j => d j p)) K := by
  unfold jointWaveDifferential
  exact (contDiffOn_const.smulRight hr).add (ContDiffOn.sum fun j _ =>
    contDiffOn_const.smulRight (hd j))

private theorem contDiffOn_succ_of_wavePartials {K : Set ℝ} (hK : IsOpen K)
    {n : ℕ} {v r : Four → ℂ} {d : Axis → Four → ℂ}
    (hr : ContDiffOn ℝ n r (K ×ˢ univ)) (hd : ∀ j, ContDiffOn ℝ n (d j) (K ×ˢ univ))
    (ht : ∀ t ∈ K, ∀ x, HasDerivAt (fun r => v (r,x)) (r (t,x)) t)
    (hs : ∀ t ∈ K, Differentiable ℝ (fun x => v (t,x)))
    (hx : ∀ t ∈ K, ∀ x j, fderiv ℝ (fun y => v (t,y)) x (axis j) = d j (t,x)) :
    ContDiffOn ℝ (n+1 : ℕ) v (K ×ˢ univ) := by
  let S := K ×ˢ (univ : Set Space3)
  let T (p : Four) := (ContinuousLinearMap.id ℝ ℝ).smulRight (r p)
  let D (p : Four) := ∑ j : Axis,
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) j).smulRight (d j p)
  have hS : IsOpen S := hK.prod isOpen_univ
  have hcT : ContinuousOn T S :=
    (contDiffOn_const.smulRight hr : ContDiffOn ℝ n T S).continuousOn
  have hcD : ContinuousOn D S := (ContDiffOn.sum (fun j _ =>
    contDiffOn_const.smulRight (hd j)) : ContDiffOn ℝ n D S).continuousOn
  have hSpace (p : Four) (hp : p ∈ S) : HasFDerivAt (fun x => v (p.1,x)) (D p) p.2 := by
    refine ((hs p.1 hp.1 p.2).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun Axis ℝ).toBasis.ext
    intro j
    change fderiv ℝ (fun x => v (p.1,x)) p.2 (EuclideanSpace.basisFun Axis ℝ j) =
      D p (EuclideanSpace.basisFun Axis ℝ j)
    rw [EuclideanSpace.basisFun_apply]
    change fderiv ℝ (fun x => v (p.1,x)) p.2 (axis j) = D p (axis j)
    rw [hx p.1 hp.1 p.2]
    simp [D, axis]
  have hD (p : Four) (hp : p ∈ S) :
      HasFDerivAt v (jointWaveDifferential (r p) (fun j => d j p)) p := by
    have he : (T p).coprod (D p) = jointWaveDifferential (r p) (fun j => d j p) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [T, D, jointWaveDifferential]
    rw [← he]
    have hh := hS.mem_nhds hp
    exact (hasStrictFDerivAt_uncurry_coprod (f := fun t x => v (t,x))
      (f₁ := fun t x => T (t,x)) (f₂ := fun t x => D (t,x)) (u := p)
      (eventually_of_mem hh fun z hz => (ht z.1 hz.1 z.2).hasFDerivAt)
      (eventually_of_mem hh hSpace)
      ((hcT p hp).continuousAt hh) ((hcD p hp).continuousAt hh)).hasFDerivAt
  change ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) v S
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hS).2
    ⟨fun p hp => (hD p hp).differentiableAt.differentiableWithinAt, by simp,
      (jointWaveDifferential_contDiffOn hr hd).congr fun p hp => (hD p hp).fderiv⟩

/-- If all spatial jets satisfy the strong pointwise time equation,
smooth coefficients and forcing give jointly smooth spacetime jets. -/
theorem wave_spacetime_smooth_from_jets {ι : Type*} [Fintype ι] {K : Set ℝ} (hK : IsOpen K)
    (s : WaveSmoothSystem ι) (f : ι → Four → ℂ) (v r : List Axis → ι → Four → ℂ)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (fun p : Four => ((s.principal k i j).point [] p.1 p.2 : ℂ))
      (K ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p : Four => ((s.lower i j).point [] p.1 p.2 : ℂ))
      (K ×ˢ univ))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (K ×ˢ univ))
    (hVc : ∀ w i, ContinuousOn (v w i) (K ×ˢ univ))
    (hVx : ∀ t ∈ K, ∀ w i, Differentiable ℝ (fun x => v w i (t,x)))
    (hRx : ∀ t ∈ K, ∀ w i, Differentiable ℝ (fun x => r w i (t,x)))
    (hv : ∀ t ∈ K, ∀ w i j x, fderiv ℝ (fun y => v w i (t,y)) x (axis j) =
      v (w ++ [j]) i (t,x))
    (hr : ∀ t ∈ K, ∀ w i j x, fderiv ℝ (fun y => r w i (t,y)) x (axis j) =
      r (w ++ [j]) i (t,x))
    (ht : ∀ t ∈ K, ∀ w i x, HasDerivAt (fun τ => v w i (τ,x)) (r w i (t,x)) t)
    (he : ∀ i p, p ∈ K ×ˢ univ → r [] i p = s.pointRhs f v i p) :
    ∀ w i, ContDiffOn ℝ ∞ (v w i) (K ×ˢ univ) := by
  let S := K ×ˢ (univ : Set Space3)
  have hS : IsOpen S := hK.prod isOpen_univ
  have line {u : List Axis → ι → Four → ℂ}
      (hd : ∀ t ∈ K, ∀ w i, Differentiable ℝ (fun x => u w i (t,x)))
      (hu : ∀ t ∈ K, ∀ w i j x, fderiv ℝ (fun y => u w i (t,y)) x (axis j) = u (w ++ [j]) i (t,x))
      (w : List Axis) (i : ι) (p : Four) (hp : p ∈ S) (j : Axis) :
      HasDerivAt (u w i ∘ spaceLine p j) (u (w ++ [j]) i p) 0 := by
    have hm : HasDerivAt (fun z : ℝ => z • axis j) (axis j) 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (axis j)
    have hsp : HasDerivAt (fun z : ℝ => p.2 + z • axis j) (axis j) 0 := hm.const_add p.2
    have h' : HasFDerivAt (fun x => u w i (p.1,x)) (fderiv ℝ (fun x => u w i (p.1,x)) p.2)
        (p.2 + (0 : ℝ) • axis j) := by
      simpa only [zero_smul, add_zero] using (hd p.1 hp.1 w i p.2).hasFDerivAt
    have h := h'.comp_hasDerivAt 0 hsp
    simpa only [spaceLine, Function.comp_def, zero_smul, add_zero, hu p.1 hp.1] using h
  have init (i : ι) : ∃ e : WaveExpression ι S, WaveExpression.eval v e = s.pointRhs f v i := by
    obtain ⟨eA,hA'⟩ := WaveExpression.exists_sum Finset.univ v
      (fun (k : Axis) p => ∑ j, ((s.principal k i j).point [] p.1 p.2 : ℂ) * v [k] j p) (by
        intro k _
        apply WaveExpression.exists_sum Finset.univ v
        intro j _
        exact ⟨.mul (.coefficient _ (hA k i j)) (.jet [k] j), rfl⟩)
    obtain ⟨eB,hB'⟩ := WaveExpression.exists_sum Finset.univ v
      (fun j p => ((s.lower i j).point [] p.1 p.2 : ℂ) * v [] j p) (by
        intro j _
        exact ⟨.mul (.coefficient _ (hB i j)) (.jet [] j), rfl⟩)
    exact ⟨.add (.add eA eB) (.coefficient _ (hf i)), funext fun p => by
      simp only [WaveExpression.eval, hA', hB', WaveSmoothSystem.pointRhs]⟩
  have hExpr (w : List Axis) (i : ι) :
      ∃ e : WaveExpression ι S, EqOn (WaveExpression.eval v e) (r w i) S := by
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨e,he'⟩ := init i
      exact ⟨e, fun p hp => by rw [he', he i p hp]⟩
    | append_singleton w j ih =>
      obtain ⟨e,he⟩ := ih
      refine ⟨WaveExpression.differentiate hS j e, fun p hp => ?_⟩
      have ha := WaveExpression.hasDerivAt_partial hS v (line hVx hv) e p hp j
      have hb := line hRx hr w i p hp j
      have hg : (WaveExpression.eval v e ∘ spaceLine p j) =ᶠ[𝓝 0] (r w i ∘ spaceLine p j) :=
        Eventually.of_forall fun τ => he (show spaceLine p j τ ∈ S from ⟨hp.1, mem_univ _⟩)
      exact ha.unique (hb.congr_of_eventuallyEq hg)
  have hfinite (n : ℕ) : ∀ w i, ContDiffOn ℝ n (v w i) S := by
    induction n with
    | zero => exact fun w i => contDiffOn_zero.mpr (hVc w i)
    | succ n ih =>
      intro w i
      obtain ⟨e,he⟩ := hExpr w i
      have hregR : ContDiffOn ℝ n (r w i) S := (WaveExpression.contDiffOn_eval v ih e).congr
        (fun p hp => (he hp).symm)
      exact contDiffOn_succ_of_wavePartials hK hregR (fun j => ih (w ++ [j]) i)
        (fun t hti x => ht t hti w i x) (fun t hti => hVx t hti w i) (fun t hti x j => hv t hti w i j x)
  exact fun w i => contDiffOn_infty.mpr fun n => hfinite n w i

end QG.Scalar.Fields

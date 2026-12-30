import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Composition of directional jets through a finite tuple, including the
two weak test slots of the composed scalar. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev E := ↥freeSpace

private local instance {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace

private theorem tuple_jets {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {u : P} {B : ℝ} {f : ι → P → ℝ} (hB : 0 ≤ B) (hf : ∀ i, NewtonJets k u (f i) B) :
    NewtonJets k u (fun z i => f i z) B := by
  have hSmooth : ContDiff ℝ ∞ (fun z i => f i z) := contDiff_pi.mpr fun i => (hf i).smooth
  refine ⟨hSmooth, fun j hj => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro i
  let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hProj : iteratedFDeriv ℝ j (f i) u v = iteratedFDeriv ℝ j (fun z l => f l z) u v i :=
    DFunLike.congr_fun (proj.iteratedFDeriv_comp_left hSmooth.contDiffAt (by simp : (j : ℕ∞ω) ≤ ∞)) v
  rw [← hProj]
  exact ((iteratedFDeriv ℝ j (f i) u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hf i).bound j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private theorem tuple_apply_jets {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {u : P} {B D : ℝ}
    {F : P → X →L[ℝ] Y} {G : P → X} (hF : NewtonJets k u F B) (hG : NewtonJets k u G D) :
    NewtonJets k u (fun z => F z (G z)) ((2 : ℝ)^k * B * D) := by
  refine ⟨hF.smooth.clm_apply hG.smooth, fun j hj => ?_⟩
  apply (norm_iteratedFDeriv_clm_apply hF.smooth hG.smooth u (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B * D) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hF.bound i hik) (hG.bound (j - i) ((Nat.sub_le j i).trans hj))
          (norm_nonneg _) hF.nonneg) (Nat.cast_nonneg _)
    _ = (2 : ℝ)^j * B * D := by
      have hChoose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ)^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [← Finset.sum_mul, hChoose, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hF.nonneg) hG.nonneg

/-- A common inner price controls all three directional bounds after
composition with a finite-dimensional outer function. -/
theorem high_directional_tuple {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {u : P} {T : P →L[ℝ] E} {d : ℝ} {f : ι → E → ℝ},
      (∀ i, HighDirectionalJets k u T d (f i) B) →
      ∀ {g : (ι → ℝ) → ℝ} {M : ℝ},
        NewtonJets (k + 2) (fun i => f i (T u)) g M →
        HighDirectionalJets k u T d (fun z => g (fun i => f i z)) (C * M) := by
  let K := (k.factorial : ℝ) * (max 1 B)^k
  let Q := (2 : ℝ)^k * B
  let C := K * (1 + Q + Q ^ 2)
  have hFac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hK : 0 < K := by dsimp only [K]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro P _ _ u T d f hf g M hg
  let F (z : E) (i : ι) := f i z
  let V (v : E) (z : E) (i : ι) := fderiv ℝ (f i) z v
  let W (v w : E) (z : E) (i : ι) := fderiv ℝ (fderiv ℝ (f i)) z v w
  have hM := hg.nonneg
  have hPrice (a : ℝ) (ha : a ≤ 1 + Q + Q ^ 2) : K * M * a ≤ C * M :=
    (mul_le_mul_of_nonneg_left ha (mul_nonneg hK.le hM)).trans_eq (by dsimp only [C]; ring)
  have hF : ContDiff ℝ ∞ F := contDiff_pi.mpr fun i => (hf i).smooth
  have hV (w : E) : ContDiff ℝ ∞ (V w) := by
    apply contDiff_pi.mpr
    intro i
    exact ((hf i).smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hFDeriv (z v : E) : fderiv ℝ F z v = V v z := by
    rw [fderiv_pi (fun i => (hf i).smooth.differentiable (by simp) z)]
    rfl
  have hVDeriv (z v w : E) : fderiv ℝ (V w) z v = W v w z := by
    have h (i : ι) := newton_variation_hasFDerivAt (hf i).smooth z w
    rw [fderiv_pi (fun i => (h i).differentiableAt)]
    funext i
    simp only [W, ContinuousLinearMap.pi_apply, (h i).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hFirst (v : E) : (fun z => fderiv ℝ (g ∘ F) z v) =
      fun z => fderiv ℝ g (F z) (V v z) := by
    funext z
    rw [fderiv_comp z (hg.smooth.differentiable (by simp) (F z))
      (hF.differentiable (by simp) z), ContinuousLinearMap.comp_apply, hFDeriv]
  have hSecond (v w : E) : (fun z => fderiv ℝ (fderiv ℝ (g ∘ F)) z v w) =
      fun z => fderiv ℝ g (F z) (W v w z) +
        fderiv ℝ (fderiv ℝ g) (F z) (V v z) (V w z) := by
    funext z
    rw [← newton_variation_fderiv (hg.smooth.comp hF) z v w, hFirst]
    have hG := (((hg.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (F z)).hasFDerivAt).comp
      z (hF.differentiable (by simp) z).hasFDerivAt
    have hWeak := (hV w).differentiable (by simp) z
    have hApply := (hG.clm_apply hWeak.hasFDerivAt).fderiv
    simp only [Function.comp_apply] at hApply
    rw [hApply]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      hFDeriv, hVDeriv]
  have hInner : NewtonJets k u (F ∘ T) B := tuple_jets hB fun i => (hf i).value
  have hInner₁ (v : E) (hv : _) : NewtonJets k u (V v ∘ T) B :=
    tuple_jets hB fun i => (hf i).first v hv
  have hInner₂ (v w : E) (hv : _) (hw : _) : NewtonJets k u (W v w ∘ T) B :=
    tuple_jets hB fun i => (hf i).second v w hv hw
  have hg₀ : NewtonJets k (F (T u)) g M :=
    ⟨hg.smooth, fun j hj => hg.bound j (by omega)⟩
  have hg₁ : NewtonJets k (F (T u)) (fderiv ℝ g) M := by
    refine ⟨hg.smooth.fderiv_right (by simp), fun j hj => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hg.bound (j + 1) (by omega)
  have hg₂ : NewtonJets k (F (T u)) (fderiv ℝ (fderiv ℝ g)) M := by
    refine ⟨(hg.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp), fun j hj => ?_⟩
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hg.bound (j + 1 + 1) (by omega)
  have hKM : (k.factorial : ℝ) * M * (max 1 B)^k = K * M := by dsimp only [K]; ring
  have hOuter₀ : NewtonJets k u (g ∘ F ∘ T) (K * M) :=
    hKM ▸ NewtonJets.comp (x := u) (f := F ∘ T) hg₀ hInner
  have hOuter₁ : NewtonJets k u (fderiv ℝ g ∘ F ∘ T) (K * M) :=
    hKM ▸ NewtonJets.comp (x := u) (f := F ∘ T) hg₁ hInner
  have hOuter₂ : NewtonJets k u (fderiv ℝ (fderiv ℝ g) ∘ F ∘ T) (K * M) :=
    hKM ▸ NewtonJets.comp (x := u) (f := F ∘ T) hg₂ hInner
  refine ⟨hg.smooth.comp hF, hOuter₀.mono ?_, ?_, ?_⟩
  · simpa only [mul_one] using hPrice 1 (by linarith only [hQ, sq_nonneg Q])
  · intro v hv
    change NewtonJets k u ((fun z => fderiv ℝ (g ∘ F) z v) ∘ T) _
    rw [hFirst v]
    refine (tuple_apply_jets hOuter₁ (hInner₁ v hv)).mono ?_
    calc
      _ = K * M * Q := by dsimp only [Q]; ring
      _ ≤ _ := hPrice Q (by linarith only [sq_nonneg Q])
  · intro v w hv hw
    change NewtonJets k u ((fun z => fderiv ℝ (fderiv ℝ (g ∘ F)) z v w) ∘ T) _
    rw [hSecond v w]
    refine ((tuple_apply_jets hOuter₁ (hInner₂ v w hv hw)).add
      (tuple_apply_jets (tuple_apply_jets hOuter₂ (hInner₁ v hv)) (hInner₁ w hw))).mono ?_
    calc
      _ = K * M * (Q + Q ^ 2) := by dsimp only [Q]; ring
      _ ≤ _ := hPrice (Q + Q ^ 2) (by linarith)

/-- For a fixed smooth outer function the tuple of inner values stays
in a compact ball. This makes its derivative price uniform over all
allowed maps and weak testing directions. -/
theorem high_directional_compact {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (B : ℝ)
    (hB : 0 ≤ B) {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C > (0 : ℝ), ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {u : P} {T : P →L[ℝ] E} {d : ℝ} {f : ι → E → ℝ},
      (∀ i, HighDirectionalJets k u T d (f i) B) →
      HighDirectionalJets k u T d (fun z => g (fun i => f i z)) C := by
  obtain ⟨C, hC, run⟩ := high_directional_tuple (ι := ι) k B hB
  choose A hA using fun j : ℕ =>
    (isCompact_closedBall (0 : ι → ℝ) B).exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  let M := 1 + ∑ j ∈ Finset.range (k + 3), max (A j) 0
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro P _ _ u T d f hf
  have hInside : (fun i => f i (T u)) ∈ Metric.closedBall (0 : ι → ℝ) B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => (hf i).value.value
  refine run hf ⟨hg, fun j hj => ?_⟩
  have hSum : max (A j) 0 ≤ ∑ l ∈ Finset.range (k + 3), max (A l) 0 :=
    Finset.single_le_sum (fun l _ => le_max_right (A l) 0) (Finset.mem_range.mpr (by omega))
  exact (hA j _ hInside).trans ((le_max_left _ _).trans (hSum.trans (by dsimp only [M]; linarith)))

end QG.Scalar.Fields

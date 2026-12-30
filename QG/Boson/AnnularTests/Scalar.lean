import QG.Boson.TensorTests
import Mathlib.Analysis.Normed.Lp.SmoothApprox

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace QG.Boson
open ScalarModel

private abbrev MomentumL2 := Lp ℂ 2 (volume : Measure Space3)
private abbrev ShellL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private theorem norm_Lp_sq {X : Type*} [MeasureSpace X]
    (f : Lp ℂ 2 (volume : Measure X)) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    (↑(‖f‖ ^ 2) : ℂ) = (‖f‖ : ℂ) ^ 2 := Complex.ofReal_pow _ _
    _ = ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
    _ = ↑(∫ x, ‖f x‖ ^ 2) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).trans (Complex.ofReal_pow _ _).symm

private theorem memLp_scalarProduct {n : ℕ} (f : Fin n → MomentumL2) :
    MemLp (fun k : Shell n => ∏ j, f j (k j)) 2 volume := by
  have hm : AEStronglyMeasurable (fun k : Shell n => ∏ j, f j (k j)) volume :=
    Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
      (Lp.memLp (f j)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure Space3))
    (f := fun j k => ‖f j k‖ ^ 2) fun j => (Lp.memLp (f j)).integrable_norm_pow (by decide)

private def scalarProduct {n : ℕ} (f : Fin n → MomentumL2) : ShellL2 n :=
  (memLp_scalarProduct f).toLp _

private theorem scalarProduct_coe {n : ℕ} (f : Fin n → MomentumL2) :
    scalarProduct f =ᵐ[volume] fun k : Shell n => ∏ j, f j (k j) :=
  (memLp_scalarProduct f).coeFn_toLp

private theorem prod_eval_update {n : ℕ} [DecidableEq (Fin n)] (f : Fin n → MomentumL2) (i : Fin n)
    (x : MomentumL2) (k : Shell n) :
    (∏ j, Function.update f i x j (k j)) = x (k i) * ∏ j ∈ Finset.univ.erase i, f j (k j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

private def scalarMultilinear (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => MomentumL2) (ShellL2 n) where
  toFun := scalarProduct
  map_update_add' f i x y := by
    classical
    apply Lp.ext
    filter_upwards [scalarProduct_coe (Function.update f i (x + y)),
      scalarProduct_coe (Function.update f i x), scalarProduct_coe (Function.update f i y),
      Lp.coeFn_add (scalarProduct (Function.update f i x))
        (scalarProduct (Function.update f i y)),
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Space3))
        (i := i) |>.eventually (Lp.coeFn_add x y)] with k hxy hx hy hadd hleg
    rw [hxy, hadd]
    change _ = scalarProduct (Function.update f i x) k + scalarProduct (Function.update f i y) k
    rw [hx, hy, prod_eval_update, prod_eval_update, prod_eval_update]
    simpa only [Pi.add_apply, add_mul] using
      congrArg (fun z : ℂ => z * ∏ j ∈ Finset.univ.erase i, f j (k j)) hleg
  map_update_smul' f i c x := by
    classical
    apply Lp.ext
    filter_upwards [scalarProduct_coe (Function.update f i (c • x)),
      scalarProduct_coe (Function.update f i x),
      Lp.coeFn_smul c (scalarProduct (Function.update f i x)),
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Space3))
        (i := i) |>.eventually (Lp.coeFn_smul c x)] with k hcx hx hsmul hleg
    rw [hcx, hsmul]
    change _ = c * scalarProduct (Function.update f i x) k
    rw [hx, prod_eval_update, prod_eval_update, ← mul_assoc]
    exact congrArg (fun z : ℂ => z * ∏ j ∈ Finset.univ.erase i, f j (k j)) hleg

private def scalarTensor (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => MomentumL2) (ShellL2 n) :=
  (scalarMultilinear n).mkContinuous 1 fun f => by
    change ‖scalarProduct f‖ ≤ 1 * ∏ j, ‖f j‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _),
      norm_Lp_sq, ← Finset.prod_pow]
    calc
      (∫ k, ‖scalarProduct f k‖ ^ 2) =
          ∫ k : Shell n, ∏ j, ‖f j (k j)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [scalarProduct_coe f] with k hk
        rw [hk, norm_prod, ← Finset.prod_pow]
      _ = ∏ j, ‖f j‖ ^ 2 := by
        rw [integral_fintype_prod_volume_eq_prod (fun j : Fin n => fun x : Space3 => ‖f j x‖ ^ 2)]
        exact Finset.prod_congr rfl (fun j _ => (norm_Lp_sq (f j)).symm)
      _ ≤ _ := le_rfl

theorem scalar_tests_extend {n : ℕ} {g : Shell n → ℂ} (hg : MemLp g 2 volume)
    (h : ∀ b : Fin n → Space3 → ℂ, (∀ j, HasCompactSupport (b j)) →
      (∀ j, ContDiff ℝ ∞ (b j)) →
      (∫ k : Shell n, (∏ j, conj (b j (k j))) * g k) = 0)
    {b : Fin n → Space3 → ℂ} (hb : ∀ j, MemLp (b j) 2 volume) :
    (∫ k : Shell n, (∏ j, conj (b j (k j))) * g k) = 0 := by
  let p (f : Fin n → MomentumL2) : ℂ := ⟪scalarTensor n f, hg.toLp g⟫_ℂ
  have hpair (f : Fin n → MomentumL2) (c : Fin n → Space3 → ℂ)
      (hc : ∀ j, f j =ᵐ[volume] c j) :
      p f = ∫ k : Shell n, (∏ j, conj (c j (k j))) * g k := by
    unfold p
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [scalarProduct_coe f, hg.coeFn_toLp, Measure.ae_eq_pi hc] with k hf hgk hc'
    change ⟪scalarProduct f k, hg.toLp g k⟫_ℂ = _
    rw [RCLike.inner_apply', hf, hgk, map_prod]
    exact congrArg (· * g k) (Finset.prod_congr rfl fun j _ => congrArg conj (congrFun hc' j))
  have hclosed : IsClosed {f | p f = 0} :=
    isClosed_eq ((scalarTensor n).cont.inner continuous_const) continuous_const
  let S : Set MomentumL2 :=
    {f | ∃ c : Space3 → ℂ, f =ᵐ[volume] c ∧ HasCompactSupport c ∧ ContDiff ℝ ∞ c}
  have hdense : Dense (Set.univ.pi fun _ : Fin n => S) :=
    dense_pi Set.univ fun _ _ => Lp.dense_hasCompactSupport_contDiff (by decide)
  have hz : Set.univ.pi (fun _ : Fin n => S) ⊆ {f | p f = 0} := by
    intro f hf
    choose c hc hcc hcs using fun j => hf j (Set.mem_univ j)
    exact (hpair f c hc).trans (h c hcc hcs)
  have hall (f : Fin n → MomentumL2) : p f = 0 :=
    hclosed.closure_subset_iff.2 hz (hdense f)
  let f : Fin n → MomentumL2 := fun j => (hb j).toLp (b j)
  exact (hpair f b (fun j => (hb j).coeFn_toLp)).symm.trans (hall f)

end QG.Boson

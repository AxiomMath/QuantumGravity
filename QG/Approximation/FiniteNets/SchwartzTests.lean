import QG.Approximation.FiniteNets.DerivativeNet

/-! Any continuous linear test from the Fourier Schwartz space into a normed space has totally bounded image on balls of some stronger finite seminorm. -/

noncomputable section
open Set Filter
open scoped Topology NNReal OnePoint
namespace QG.Approximation
open ScalarModel

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem envelope_mono {k k' n n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') (f : SpectrumTest) :
    envelope k n f ≤ envelope k' n' f := by
  apply Seminorm.le_def.mp
  apply Finset.sup_le
  intro i hi
  exact Finset.le_sup (f := schwartzSeminormFamily ℝ Space3 ℂ)
    (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans ⟨hk,hn⟩))

theorem finite_schwartz_test (T : SpectrumTest →L[ℝ] V) :
    ∃ r : ℕ, ∀ K : Set SpectrumTest, ∀ M > 0, (∀ f ∈ K, envelope r r f ≤ M) →
      TotallyBounded (T '' K) := by
  classical
  obtain ⟨s,C,hC,h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space3 ℂ)
    ((normSeminorm ℝ V).comp T.toLinearMap) T.continuous.norm
  let r := (s.sup Prod.fst ⊔ s.sup Prod.snd)+1
  let W (i : s) := C(OnePoint Space3, Space3 [×i.val.2]→L[ℝ] ℂ)
  let F (f : SpectrumTest) (i : s) : W i := weightedDerivative f i.val
  refine ⟨r,fun K M hM hK => ?_⟩
  let hdim (n : ℕ) : FiniteDimensional ℝ (Space3 [×n]→L[ℝ] ℂ) := finite_derivative_space n
  let hco (n : ℕ) : CompleteSpace (Space3 [×n]→L[ℝ] ℂ) := FiniteDimensional.complete ℝ _
  let hw (i : s) : CompleteSpace (W i) := by unfold W; infer_instance
  have hf : TotallyBounded (F '' K) := by
    refine tb_function (S := K) (T := F) (V := W) ?_
    intro i
    have hk : i.val.1+1 ≤ r :=
      Nat.succ_le_succ (le_sup_of_le_left (Finset.le_sup (f := Prod.fst) i.property))
    have hn : i.val.2+1 ≤ r :=
      Nat.succ_le_succ (le_sup_of_le_right (Finset.le_sup (f := Prod.snd) i.property))
    exact weightedDerivative_tb hM (fun f h' => (envelope_mono hk hn f).trans (hK f h'))
  refine tb_lipschitz (S := K) (f := F) (g := T) hf (NNReal.coe_pos.mpr (pos_of_ne_zero hC)) ?_
  intro x _ y _
  rw [dist_eq_norm,← map_sub]
  have hle := Seminorm.le_def.mp h (x-y)
  rw [smul_apply, NNReal.smul_def,smul_eq_mul] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le dist_nonneg ?_)
    C.coe_nonneg)
  intro i hi
  rw [← weightedDerivative_dist]
  exact dist_le_pi_dist (F x) (F y) ⟨i,hi⟩

end QG.Approximation

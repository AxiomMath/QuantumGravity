import QG.Scalar.Laboratory.Newton.Flow.NewtonJetTest
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A weak bound on a strong gradient derivative with one weak input. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private weakNorm weakNorm_nonneg weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

private theorem swap_final_two {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : ContDiff ℝ ∞ G) {l : ℕ} (x : E) (z : Fin l → E) (u v : E) :
    iteratedFDeriv ℝ (l + 2) G x (Fin.snoc (Fin.snoc z u) v) =
      iteratedFDeriv ℝ (l + 2) G x (Fin.snoc (Fin.snoc z v) u) := by
  let D := fderiv ℝ (fderiv ℝ G)
  let ev (a b : E) : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a)
  have hD : ContDiff ℝ ∞ D :=
    (hG.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hEval (a b : E) : iteratedFDeriv ℝ l (ev a b ∘ D) x z = iteratedFDeriv ℝ l D x z a b := by
    rw [(ev a b).iteratedFDeriv_comp_left (contDiff_infty.mp hD l).contDiffAt le_rfl]
    rfl
  have hSwap : ev u v ∘ D = ev v u ∘ D := funext fun y =>
    (contDiff_infty.mp hG 2).contDiffAt.isSymmSndFDerivAt (by norm_num) u v
  simp only [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  change iteratedFDeriv ℝ l D x z u v = iteratedFDeriv ℝ l D x z v u
  rw [← hEval u v, ← hEval v u, hSwap]

/-- Move the designated direction to the end by applying second-derivative
symmetry after the other directions have been differentiated. -/
private theorem weak_slot_last (l : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F},
      ContDiff ℝ ∞ G → ∀ (x : E) (v : Fin (l + 1) → E) (i : Fin (l + 1)) {M : ℝ},
      (∀ j, j ≠ i → ‖v j‖ ≤ M) →
      ∃ z : Fin l → E, (∀ j, ‖z j‖ ≤ M) ∧
        iteratedFDeriv ℝ (l + 1) G x (Fin.snoc z (v i)) = iteratedFDeriv ℝ (l + 1) G x v := by
  induction l with
  | zero =>
    intro F _ _ G _ x v i M _
    have hi : i = Fin.last 0 := Fin.eq_zero i
    subst i
    refine ⟨Fin.init v, fun j => Fin.elim0 j, ?_⟩
    rw [Fin.snoc_init_self]
  | succ l ih =>
    intro F _ _ G hG x v i M
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hM
      refine ⟨Fin.init v, fun j => hM j.castSucc (Fin.castSucc_ne_last j), ?_⟩
      rw [Fin.snoc_init_self]
    · intro hM
      let b := v (Fin.last (l + 1))
      have hb : ‖b‖ ≤ M := hM _ (Fin.castSucc_ne_last i).symm
      have hInit (j : Fin (l + 1)) (hj : j ≠ i) : ‖Fin.init v j‖ ≤ M :=
        hM j.castSucc (fun he => hj (Fin.castSucc_injective _ he))
      obtain ⟨z, hz, he⟩ := ih (hG.fderiv_right (m := ∞) (by simp)) x (Fin.init v) i hInit
      let t : Fin (l + 1) → E := Fin.snoc z b
      have hSnoc (j : Fin (l + 1)) : ‖t j‖ ≤ M := by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa only [t, Fin.snoc_last] using hb
        · simpa only [t, Fin.snoc_castSucc] using hz j
      refine ⟨t, hSnoc, ?_⟩
      calc
        _ = iteratedFDeriv ℝ (l + 2) G x (Fin.snoc (Fin.snoc z (v i.castSucc)) b) :=
          swap_final_two hG x z b (v i.castSucc)
        _ = _ := by
          rw [iteratedFDeriv_succ_apply_right (m := Fin.snoc (Fin.snoc z (v i.castSucc)) b),
            iteratedFDeriv_succ_apply_right (m := v), Fin.init_snoc, Fin.snoc_last]
          exact congrArg (fun L : E →L[ℝ] F => L b) he

private theorem weak_jet_last {k l : ℕ} {x : E} {f : E → ℝ} {A B C M : ℝ}
    (hp : NewtonKernelPair f) (h : NewtonKernelJets k x f A B C) (hl : l ≤ k)
    (z : Fin l → E) (u : E) (hM : 0 ≤ M) (hz : ∀ j, ‖z j‖ ≤ M) :
    weakNorm (iteratedFDeriv ℝ (l + 1) (newtonGradient f) x (Fin.snoc z u)) ≤
      C * M^l * weakNorm u := by
  let U := iteratedFDeriv ℝ (l + 1) (newtonGradient f) x (Fin.snoc z u)
  change weakNorm U ≤ _
  have hBound := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    ((h.second u U).bound l hl) hz
  have hTest := newton_jet_test hp h z u U
  rw [← hTest, Real.norm_eq_abs, weakPair_self, abs_of_nonneg (by positivity)] at hBound
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hBound
  by_cases hU : weakNorm U = 0
  · rw [hU]
    exact mul_nonneg (mul_nonneg h.nonneg (pow_nonneg hM _)) (weakNorm_nonneg _)
  · have hU₀ : 0 < weakNorm U := lt_of_le_of_ne' (weakNorm_nonneg _) hU
    apply (mul_le_mul_iff_left₀ hU₀).mp
    calc
      weakNorm U * weakNorm U ≤ 2 * weakNorm U ^ 2 := by nlinarith [sq_nonneg (weakNorm U)]
      _ ≤ (C * weakNorm u * weakNorm U) * M^l := hBound
      _ = (C * M^l * weakNorm u) * weakNorm U := by ring

/-- One prescribed input is measured in the weak norm. All other inputs
are measured in the strong norm, with no loss from exchanging slots. -/
theorem newton_weak_jet {k n : ℕ} {x : E} {f : E → ℝ} {A B C M : ℝ}
    (hp : NewtonKernelPair f) (h : NewtonKernelJets k x f A B C) (hn : 1 ≤ n) (hk : n ≤ k + 1)
    (v : Fin n → E) (i : Fin n) (hM : 0 ≤ M) (hv : ∀ j, j ≠ i → ‖v j‖ ≤ M) :
    weakNorm (iteratedFDeriv ℝ n (newtonGradient f) x v) ≤ C * M^(n - 1) * weakNorm (v i) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ l =>
    obtain ⟨z, hz, he⟩ := weak_slot_last l h.gradient.smooth x v i hv
    rw [← he, Nat.succ_sub_one]
    exact weak_jet_last hp h (Nat.le_of_succ_le_succ hk) z (v i) hM hz

end QG.Scalar.Laboratory

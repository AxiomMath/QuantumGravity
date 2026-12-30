import QG.ScalarModel.Observables
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Fin

/-! The finite Taylor polynomial of a smooth scalar phase-space entry. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open scoped ContDiff

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

def pilotGrazingTaylor (F : Phase → ℂ) (r : ℕ) (p : Phase) : ℂ :=
  ∑ j ∈ Finset.range (r+1), (j.factorial:ℝ)⁻¹ •
    (iteratedFDeriv ℝ j F 0 (fun _ => p))

set_option synthInstance.maxHeartbeats 100000 in
private theorem grazingIteratedFDeriv_swap_first (F : Phase → ℂ) (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (x : Phase) (v : Fin (n + 2) → Phase) :
    iteratedFDeriv ℝ (n + 2) F x (v ∘ Equiv.swap 0 1) =
      iteratedFDeriv ℝ (n + 2) F x v := by
  let G := iteratedFDeriv ℝ n F
  have hG : ContDiff ℝ ∞ G := hF.iteratedFDeriv_right (by simp)
  have hSecond (w : Fin (n + 2) → Phase) :
      iteratedFDeriv ℝ (n + 2) F x w =
        fderiv ℝ (fderiv ℝ G) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Phase) ℂ).symm
    rw [iteratedFDeriv_succ_apply_left]
    let L := C.toContinuousLinearEquiv.toContinuousLinearMap
    change fderiv ℝ (L ∘ fderiv ℝ G) x (w 0) (Fin.tail w) = _
    have hD : DifferentiableAt ℝ (fderiv ℝ G) x :=
      (hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_comp x L.differentiableAt hD, L.fderiv]
    rfl
  have hTail : Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (n + 2)) 1)) =
      Fin.tail (Fin.tail v) := by
    funext j
    change v (Equiv.swap 0 1 j.succ.succ) = v j.succ.succ
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)]
  rw [hSecond, hSecond, hTail]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact congrArg (fun D : Phase [×n]→L[ℝ] ℂ => D (Fin.tail (Fin.tail v)))
    (hG.contDiffAt.isSymmSndFDerivAt (by simp) (v 1) (v 0))

/-- A real smooth iterated derivative is invariant under permutations of its directions. -/
private theorem grazingIteratedFDeriv_perm (F : Phase → ℂ) (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ∀ (x : Phase) (v : Fin n → Phase) (σ : Equiv.Perm (Fin n)),
      iteratedFDeriv ℝ n F x (v ∘ σ) = iteratedFDeriv ℝ n F x v := by
  induction n with
  | zero => intro x v σ; simp
  | succ n ih =>
    intro x v σ
    have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) x :=
      (hF.iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hTail (v₁ v₂ : Fin (n + 1) → Phase) (hHead : v₁ 0 = v₂ 0)
        (τ : Equiv.Perm (Fin n)) (hArgs : Fin.tail v₁ = Fin.tail v₂ ∘ τ) :
        iteratedFDeriv ℝ (n + 1) F x v₁ = iteratedFDeriv ℝ (n + 1) F x v₂ := by
      have hEval : (fun y => iteratedFDeriv ℝ n F y (Fin.tail v₁)) =
          fun y => iteratedFDeriv ℝ n F y (Fin.tail v₂) := by
        funext y
        rw [hArgs]
        exact ih y (Fin.tail v₂) τ
      rw [hDiff.iteratedFDeriv_succ_apply_left' (m := v₁),
        hDiff.iteratedFDeriv_succ_apply_left' (m := v₂), hHead, hEval]
    have hKeep (w : Fin (n + 1) → Phase) (τ : Equiv.Perm (Fin n)) :
        iteratedFDeriv ℝ (n + 1) F x (w ∘ Equiv.Perm.decomposeFin.symm (0, τ)) =
          iteratedFDeriv ℝ (n + 1) F x w := by
      apply hTail _ _ (by simp) τ
      funext j
      change w (Equiv.Perm.decomposeFin.symm (0, τ) j.succ) = w (τ j).succ
      simp
    obtain ⟨⟨j, τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    calc
      _ = iteratedFDeriv ℝ (n + 1) F x (v ∘ Equiv.swap 0 j) := by
        apply hTail _ _ (by simp) τ
        funext i
        exact congrArg v (Equiv.Perm.decomposeFin_symm_apply_succ τ j i)
      _ = _ := by
        cases j using Fin.cases with
        | zero => simp
        | succ j =>
          cases n with
          | zero => exact Fin.elim0 j
          | succ n =>
            let ρ : Equiv.Perm (Fin (n + 2)) :=
              Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 j)
            have hConj : Equiv.swap 0 j.succ = (ρ.symm.trans (Equiv.swap 0 1)).trans ρ := by
              rw [Equiv.symm_trans_swap_trans]
              simp [ρ]
            have hInv (w : Fin (n + 2) → Phase) :
                iteratedFDeriv ℝ (n + 2) F x (w ∘ ρ.symm) =
                  iteratedFDeriv ℝ (n + 2) F x w := by
              have h := (hKeep (w ∘ ρ.symm) (Equiv.swap 0 j)).symm
              change iteratedFDeriv ℝ (n + 2) F x (w ∘ ρ.symm) =
                iteratedFDeriv ℝ (n + 2) F x ((w ∘ ρ.symm) ∘ ρ) at h
              simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using h
            rw [hConj]
            change iteratedFDeriv ℝ (n + 2) F x (((v ∘ ρ) ∘ Equiv.swap 0 1) ∘ ρ.symm) = _
            rw [hInv, grazingIteratedFDeriv_swap_first F hF n x]
            exact hKeep v (Equiv.swap 0 j)

theorem pilotGrazingTaylor_jets (F : Phase → ℂ) (hF : ContDiff ℝ ∞ F) (r : ℕ) :
    ContDiff ℝ ∞ (pilotGrazingTaylor F r) ∧
    (∀ j ≤ r, iteratedFDeriv ℝ j (F - pilotGrazingTaylor F r) 0 = 0) ∧
    (∀ j > r, ∀ p, iteratedFDeriv ℝ j (pilotGrazingTaylor F r) p = 0) := by
  let P : FormalMultilinearSeries ℝ Phase ℂ := fun j =>
    if j ≤ r then (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F 0 else 0
  have hPower : HasFiniteFPowerSeriesOnBall (pilotGrazingTaylor F r) P 0 (r + 1) ⊤ := by
    refine HasFiniteFPowerSeriesOnBall.mk' (fun j hj => ite_eq_right (by omega)) (by simp) ?_
    intro p _
    rw [zero_add, pilotGrazingTaylor]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [show P j = (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F 0 by simp [P, hjr]]
    rfl
  have hSmooth : ContDiff ℝ ∞ (pilotGrazingTaylor F r) := by
    apply contDiff_iff_contDiffAt.mpr
    exact fun p => (hPower.cpolynomialAt_of_mem (by simp : p ∈ Metric.eball 0 ⊤)).contDiffAt
  refine ⟨hSmooth, ?_, ?_⟩
  · intro j hj
    have hJet : iteratedFDeriv ℝ j (pilotGrazingTaylor F r) 0 = iteratedFDeriv ℝ j F 0 := by
      ext v
      rw [hPower.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
      have hPerm (σ : Equiv.Perm (Fin j)) :
          iteratedFDeriv ℝ j F 0 (fun i => v (σ i)) = iteratedFDeriv ℝ j F 0 v :=
        grazingIteratedFDeriv_perm F hF j 0 v σ
      simp only [P, ite_eq_left hj, smul_apply, hPerm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀, one_smul]
      exact_mod_cast Nat.factorial_ne_zero j
    rw [iteratedFDeriv_sub_apply (hF.of_le (by simp)).contDiffAt
      (hSmooth.of_le (by simp)).contDiffAt, hJet, sub_self]
  · intro j hj p
    have hShift := hPower.changeOrigin (y := p) (by simp)
    rw [zero_add] at hShift
    ext v
    rw [hShift.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace,
      hShift.finite j (Nat.succ_le_of_lt hj)]
    simp

end QG.Scalar.Measurements.Stations

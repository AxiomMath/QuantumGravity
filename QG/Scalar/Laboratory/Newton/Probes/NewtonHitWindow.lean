import QG.Scalar.Laboratory.Newton.Probes.NewtonHitClips
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitProjected
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitShell

/-! One projected unwindowed shell for every energy window in the
physical splitting. Number compression commutes with all five actions. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private hit_square_inner from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private theorem hit_projected_compare (r : ℕ) (ħ wE wSq D : ℝ)
    (B U : Op completedHilbert) :
    let Q := newtonHitQ r
    let P := (completedSectors.fock ħ).energy.P (Iic D)
    let A := wickVertexDyadic_projectedShell completedSectors ħ wE wSq
    Q * U * Q = Q * (P * B * P) * Q →
    P * (Q * A (B+B.adjoint) * Q) * P = Q * A (U+U.adjoint) * Q := by
  intro Q P A h
  have hP : P.adjoint = P := (completedSectors.fock ħ).energy.symm _ measurableSet_Iic
  have hQ : Q.adjoint = Q := newtonHitQ_adj _
  have hPQ : P * Q = Q * P := (newton_hit_count_energy_commute r ħ
    (p := Iic D) measurableSet_Iic).eq.symm
  have hswap (T : Op completedHilbert) :
      P * (Q * T * Q) * P = Q * (P * T * P) * Q := by
    calc
      _ = (P*Q)*T*(Q*P) := by simp only [mul_assoc]
      _ = (Q*P)*T*(P*Q) := congrArg₂ (fun X Y : Op completedHilbert => X*T*Y) hPQ hPQ.symm
      _ = _ := by simp only [mul_assoc]
  have hEnergy : P * A (B+B.adjoint) * P = A (P * (B+B.adjoint) * P) := by
    rw [mul_assoc,mul_assoc]
    exact wickVertexDyadic_projectedShell_energyCompression completedSectors ħ wE wSq
      (p := Iic D) (q := Iic D) measurableSet_Iic measurableSet_Iic (B+B.adjoint)
  have hCount (T : Op completedHilbert) : Q * A T * Q = A (Q * T * Q) :=
    newton_hit_projectedShell_countCompression r ħ wE wSq T
  have hAdj : Q * U.adjoint * Q = Q * (P * B.adjoint * P) * Q := by
    simpa only [star_mul,ContinuousLinearMap.star_eq_adjoint,hP,hQ,mul_assoc]
      using congrArg star h
  rw [hswap,hEnergy,hCount,hCount]
  simp only [mul_add,add_mul,h,hAdj]

/-- This equality applies at every clip, including the growing one
in the definition of NewtonLocalRotation. A shell disjoint from V
gives zero contact after both signs and all physical projections. -/
theorem newton_hit_window {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ u ≤ 1/4, ρ u = 0) (hρ₁ : ∀ u ≥ 1, ρ u = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ v ∈ I, ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ)
    (n cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (wE wSq : ℝ) :
    let Q := newtonHitQ (n+1)
    let A := wickVertexDyadic_projectedShell completedSectors c.hbar wE wSq
    ∃ X : Op completedHilbert,
      (∀ (D : ℝ) (U : Op completedHilbert), (∀ x y, ⟪x,U y⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ s ℓ I completedSectors cap F D x y) →
        let P := (completedSectors.fock c.hbar).energy.P (Iic D)
        P * X * P = Q * A (U + U.adjoint) * Q) ∧
      ∀ (V : Set Space3), (∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V)) →
      ∀ M : Submodule ℂ (Op completedHilbert),
        ((wickVertexDyadic_annulus s ℓ ⊆ V ∧ M = newtonHitSpace V n) ∨
          (Disjoint (wickVertexDyadic_annulus s ℓ) V ∧ M = ⊥)) →
        NewtonHitContact V n M X := by
  intro Q A
  obtain ⟨B,hB,h⟩ := newton_hit_shell C c R hρ hρ₀ hρ₁ hs hℓ I hI n cap F hF
  refine ⟨Q * A (B+B.adjoint) * Q,?_,?_⟩
  · intro D U hU P
    apply hit_projected_compare
    have hP : P.adjoint = P := (completedSectors.fock c.hbar).energy.symm _ measurableSet_Iic
    have hFix (z : completedHilbert.E) : Q (P (Q z)) = P (Q z) := by
      have hC := newton_hit_count_energy_commute (n+1) c.hbar (p := Iic D) measurableSet_Iic
      have hQQ : Q * Q = Q := (newtonHitQ_mul (le_refl _)).1
      exact DFunLike.congr_fun (show Q*P*Q = P*Q by rw [hC.eq,mul_assoc,hQQ]) z
    ext y
    refine ext_inner_left ℂ fun x => ?_
    rw [hit_square_inner,hit_square_inner,hU]
    change _ = ⟪Q x,P (B (P (Q y)))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left,hP,hB _ _ (hFix x) (hFix y)]
    rfl
  intro V hV M region f hf hv
  have hM : M = newtonHitSpace V n ∨ M = ⊥ := region.imp And.right And.right
  rw [newtonHitLetter_square]
  exact NewtonHitContact.projected (h V M region) hM hV c.hbar wE wSq hf hv

end QG.Scalar.Laboratory

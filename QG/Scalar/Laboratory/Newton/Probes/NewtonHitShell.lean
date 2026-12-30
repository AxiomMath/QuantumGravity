import QG.Scalar.Laboratory.Newton.Probes.NewtonHitActive
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCube
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSeries

/-! Reconstruct the unwindowed shell on the enlarged number square.
The cosine and cube sums preserve the two signed contractions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {V : Set Space3} {n : ℕ} {M : Submodule ℂ (Op completedHilbert)}

private theorem hit_signed_sum {ι : Type} (I : Finset ι) (X : ι → Op completedHilbert)
    (h : ∀ i, NewtonHitContact V n M (X i) ∧ NewtonHitContact V n M (X i).adjoint) :
    NewtonHitContact V n M (∑ i ∈ I, X i) ∧ NewtonHitContact V n M (∑ i ∈ I, X i).adjoint := by
  constructor
  · intro f hf hV
    rw [newtonHitLetter_sum]
    exact Submodule.sum_mem _ fun i _ => (h i).1 hf hV
  · intro f hf hV
    rw [map_sum,newtonHitLetter_sum]
    exact Submodule.sum_mem _ fun i _ => (h i).2 hf hV

private theorem hit_signed_tsum {ι : Type} (X : ι → Op completedHilbert)
    (hX : Summable X) (hc : IsClosed (M : Set (Op completedHilbert)))
    (h : ∀ i, NewtonHitContact V n M (X i) ∧ NewtonHitContact V n M (X i).adjoint) :
    NewtonHitContact V n M (∑' i, X i) ∧ NewtonHitContact V n M (∑' i, X i).adjoint := by
  refine ⟨NewtonHitContact.limit hc (Eventually.of_forall fun I => (hit_signed_sum I X h).1)
    hX.hasSum,?_⟩
  have ht : Tendsto (fun I : Finset ι => (∑ i ∈ I, X i).adjoint) atTop
      (𝓝 (∑' i, X i).adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hX.hasSum
  intro f hf hV
  exact NewtonHitContact.limit hc (Eventually.of_forall fun I => (hit_signed_sum I X h).2) ht hf hV

private theorem hit_shell_inner {ι : Type} {X : ι → Op completedHilbert}
    (hX : Summable X) (x y : completedHilbert.E) :
    ⟪x,(∑' i, X i) y⟫_ℂ = ∑' i, ⟪x,X i y⟫_ℂ := by
  let ev : Op completedHilbert →L[ℂ] completedHilbert.E :=
    ContinuousLinearMap.apply ℂ completedHilbert.E y
  exact ((innerSL ℂ x).comp ev).map_tsum hX

/-- For all later energy clips the same operator suffices. The
annulus condition enters only when taking a commutator. -/
theorem newton_hit_shell {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ u ≤ 1/4, ρ u = 0) (hρ₁ : ∀ u ≥ 1, ρ u = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ v ∈ I, ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ)
    (n cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) :
    ∃ B : Op completedHilbert,
      (∀ x y, newtonHitQ (n+1) x = x → newtonHitQ (n+1) y = y →
        ⟪x,B y⟫_ℂ = ∑ t : WickVertexShellIndex I, ∑' j, ∑' m,
          wickVertexDyadic_shellContact C c R ρ s ℓ t completedSectors cap F j m x y) ∧
      ∀ (V : Set Space3) (M : Submodule ℂ (Op completedHilbert)),
        ((wickVertexDyadic_annulus s ℓ ⊆ V ∧ M = newtonHitSpace V n) ∨
          (Disjoint (wickVertexDyadic_annulus s ℓ) V ∧ M = ⊥)) →
        NewtonHitContact V n M (B + B.adjoint) := by
  let coeff (t : WickVertexShellIndex I) (j : Fin 9 → ℕ) :=
    (Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t j
  choose B hB hSum using fun t =>
    newton_hit_shell_series C c R hρ hρ₀ hρ₁ hs hℓ I hI t (n+1) cap F hF
  let X (t : WickVertexShellIndex I) (j : Fin 9 → ℕ) := coeff t j • B t j
  let Y (t : WickVertexShellIndex I) := ∑' j, X t j
  refine ⟨∑ t, Y t,?_,?_⟩
  · intro x y hx hy
    rw [sum_apply,inner_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show Y t = ∑' j, X t j from rfl,hit_shell_inner (show Summable (X t) from hSum t)]
    refine tsum_congr fun j => ?_
    rw [show X t j = coeff t j • B t j from rfl,smul_apply,inner_smul_right,hB t j x y hx hy]
    simp only [wickVertexDyadic_shellContact,tsum_mul_left,coeff]
  intro V M region
  have hc : IsClosed (M : Set (Op completedHilbert)) := by
    rcases region with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact newtonHitSpace_closed _ _
    · exact isClosed_singleton
  have hY (t : WickVertexShellIndex I) :
      NewtonHitContact V n M (Y t) ∧ NewtonHitContact V n M (Y t).adjoint := by
    refine hit_signed_tsum (X t) (hSum t) hc fun j => ?_
    let l := wickVertexCubeCoefficientLabels (fun i => (t.1 i).val.1)
      (fun i => (t.1 i).val.2) t.2.1 j
    have hadd (i : Fin 3) : wickVertexHalfOpenCube
        ((2 : ℝ)^(l i).ring * (1 / (N : ℝ))) (l i).cell.val ⊆ wickVertexDyadic_annulus s ℓ := by
      obtain ⟨k,hk,hk'⟩ := hI (t.1 i).val (t.1 i).property
      exact wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ) hs _ _ hk hk'
    have h := newton_hit_cube C l c.quantum.ne' region hadd cap F hF (B t j) (hB t j)
    refine ⟨NewtonHitContact.smul h.1 (coeff t j),?_⟩
    have he : (X t j).adjoint = star (coeff t j) • (B t j).adjoint := by
      rw [show X t j = coeff t j • B t j from rfl,
        ← ContinuousLinearMap.star_eq_adjoint,star_smul,ContinuousLinearMap.star_eq_adjoint]
    rw [he]
    intro f hf hv
    exact NewtonHitContact.smul h.2 _ hf hv
  obtain ⟨hUp,hDown⟩ := hit_signed_sum Finset.univ Y hY
  intro f hf hv
  exact NewtonHitContact.add hUp hDown hf hv

end QG.Scalar.Laboratory

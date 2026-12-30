import QG.Scalar.Scattering.Trees.Vertices.Coefficients
import QG.Scalar.Scattering.Trees.Vertices.Conjugation

/-! Linear calculus for the square-free coefficients of the action.
The derivative identities require smoothness only near the coefficient origin. -/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fintype ι] in
theorem coefficient_empty (f : (ι → ℝ) → V) : coefficient ∅ f = f 0 := by
  simp [coefficient]

omit [Fintype ι] in
theorem coefficient_const (A : Finset ι) (v : V) :
    coefficient A (fun _ => v) = if A = ∅ then v else 0 := by
  by_cases h : A = ∅
  · rw [h, coefficient_empty, ite_eq_left rfl]
  rw [ite_eq_right h]
  have hne : A.toList ≠ [] := by simpa using h
  suffices ∀ l : List ι, l ≠ [] → l.foldr coordinateDerivative (fun _ => v) = 0 from
    congrFun (this A.toList hne) 0
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro _
    rw [List.foldr_cons]
    by_cases hl : l = []
    · subst l
      funext t
      simp [coordinateDerivative]
    · rw [ih hl]
      funext t
      simp [coordinateDerivative, Pi.zero_def]

theorem coefficient_add (A : Finset ι) {f g : (ι → ℝ) → V}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient A (fun t => f t + g t) = coefficient A f + coefficient A g := by
  have aux (l : List ι) (t : ι → ℝ) (h₁ : ContDiffAt ℝ (l.length : ℕ∞ω) f t)
      (h₂ : ContDiffAt ℝ (l.length : ℕ∞ω) g t) :
      l.foldr coordinateDerivative (fun z => f z + g z) t =
        l.foldr coordinateDerivative f t + l.foldr coordinateDerivative g t := by
    induction l generalizing t with
    | nil => rfl
    | cons i l ih =>
      have hlocal {u : (ι → ℝ) → V} (hu : ContDiffAt ℝ ((i::l).length : ℕ∞ω) u t) :
          ∀ᶠ z in 𝓝 t, ContDiffAt ℝ (l.length : ℕ∞ω) u z :=
        (hu.of_le (by simp)).eventually (by simp)
      have hdiff {u : (ι → ℝ) → V} (hu : ContDiffAt ℝ ((i::l).length : ℕ∞ω) u t) :
          DifferentiableAt ℝ (l.foldr coordinateDerivative u) t :=
        (contDiffAt_foldr_coordinateDerivative (m := 1) l
          (by simpa [Nat.cast_succ, add_comm] using hu)).differentiableAt one_ne_zero
      have he : l.foldr coordinateDerivative (fun z => f z + g z) =ᶠ[𝓝 t]
          fun z => l.foldr coordinateDerivative f z + l.foldr coordinateDerivative g z :=
        ((hlocal h₁).and (hlocal h₂)).mono fun z hz => ih z hz.1 hz.2
      simp only [List.foldr_cons, coordinateDerivative, he.fderiv_eq,
        fderiv_fun_add (hdiff h₁) (hdiff h₂), add_apply]
  exact aux A.toList 0 (hf.of_le (by simp)) (hg.of_le (by simp))

theorem coefficient_sum {J : Type} (A : Finset ι) (S : Finset J) (F : J → (ι → ℝ) → V)
    (hf : ∀ i ∈ S, ContDiffAt ℝ ∞ (F i) 0) :
    coefficient A (fun t => ∑ i ∈ S, F i t) = ∑ i ∈ S, coefficient A (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coefficient_const]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hs := fun j (hj : j ∈ S) => hf j (Finset.mem_insert_of_mem hj)
    rw [coefficient_add A (hf _ (Finset.mem_insert_self _ _)) (ContDiffAt.sum hs), ih hs]

end QG.Scalar.Scattering

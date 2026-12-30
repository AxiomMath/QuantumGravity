import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering

/-- A finite family of band series with uniform errors has a uniform
error for its sum, with the main value supplied by the zero term. -/
theorem late_finite_vertex {ι : ℝ → Type*} (S : Finset ℕ) (hS : 0 ∈ S)
    (f : ∀ a : ℝ, ι a → ℕ → ℕ → ℂ) (g : ∀ a : ℝ, ι a → ℂ)
    (w : ∀ a : ℝ, ι a → ℝ) (hw : ∀ a i, 0 ≤ w a i)
    (h : ∀ n ∈ S, ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, ∃ y,
      HasSum (f a i n) y ∧ ‖y - (if n = 0 then g a i else 0)‖ ≤ C * w a i) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, ∃ y,
      HasSum (fun j => ∑ n ∈ S, f a i n j) y ∧ ‖y - g a i‖ ≤ C * w a i := by
  classical
  have hTerms (n : S) := h n n.property
  choose C hC hLimit using hTerms
  let M := S.attach.sup' ⟨⟨0, hS⟩, Finset.mem_attach _ _⟩ C
  have hMax (n : S) : C n ≤ M := Finset.le_sup' C (Finset.mem_attach _ _)
  have hM : 0 ≤ M := (hC ⟨0, hS⟩).trans (hMax ⟨0, hS⟩)
  refine ⟨(S.card : ℝ) * M, mul_nonneg (Nat.cast_nonneg _) hM, ?_⟩
  filter_upwards [(eventually_all_finset S.attach).mpr (fun n _ => hLimit n)] with a ha i
  have hPoint (n : S) := ha n (Finset.mem_attach _ _) i
  choose y hSum hError using hPoint
  refine ⟨∑ n ∈ S.attach, y n, ?_, ?_⟩
  · refine (hasSum_sum (s := S.attach) (f := fun n : S => f a i n) (a := y)
      (fun n _ => hSum n)).congr_fun fun j => ?_
    exact (Finset.sum_attach S (fun n => f a i n j)).symm
  · have hMain : (∑ n ∈ S.attach, if (n : ℕ) = 0 then g a i else 0) = g a i := by
      rw [Finset.sum_attach S (fun n => if n = 0 then g a i else 0),
        Finset.sum_eq_single_of_mem 0 hS]
      · simp
      · intro n _ hn
        simp only [hn, ↓reduceIte]
    rw [← hMain, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ S.attach, ‖y n - (if (n : ℕ) = 0 then g a i else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S.attach, M * w a i :=
        Finset.sum_le_sum fun n _ => (hError n).trans (mul_le_mul_of_nonneg_right (hMax n) (hw a i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_assoc]

end QG.Scalar.Scattering

import QG.ScalarModel.WordArray
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Trimming equal series tails and adding the resulting summable columns. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel

set_option autoImplicit false

theorem broad_series_trim {H : Hilbert} (keep : ℕ → Prop) [DecidablePred keep]
    (s : ℕ → ℝ) {L A : ℝ} (hLA : L ≤ A) (I : Finset ℕ)
    (hI : ∀ i, i ∈ I ↔ keep i ∧ s i ≤ A) (f g : ℕ → H.E) {x y : H.E}
    (hf : HasSum (fun i => if keep i then f i else 0) x)
    (hg : HasSum (fun i => if keep i ∧ L < s i then g i else 0) y)
    (heq : ∀ i, A < s i → f i = g i) :
    x-y = ∑ i ∈ I, f i - ∑ i ∈ I.filter (fun i => L < s i), g i := by
  let h (i : ℕ) := (if keep i then f i else 0) - (if keep i ∧ L < s i then g i else 0)
  have hFinite : HasSum h (∑ i ∈ I, h i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    by_cases hk : keep i
    · have hOutside : A < s i := lt_of_not_ge (fun hs => hi ((hI i).mpr ⟨hk, hs⟩))
      simp only [h, ite_eq_left hk, ite_eq_left (And.intro hk (hLA.trans_lt hOutside)),
        heq i hOutside, sub_self]
    · simp [h, hk]
  have hFirst : (∑ i ∈ I, if keep i then f i else 0) = ∑ i ∈ I, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left ((hI i).mp hi).1
  have hSecond : (∑ i ∈ I, if keep i ∧ L < s i then g i else 0) =
      ∑ i ∈ I.filter (fun i => L < s i), g i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i hi => by simp only [((hI i).mp hi).1, true_and]
  calc
    _ = ∑ i ∈ I, h i := (hf.sub hg).unique hFinite
    _ = _ := by dsimp only [h]; rw [Finset.sum_sub_distrib, hFirst, hSecond]

theorem broad_series_add {H : Hilbert} (f g q : ℕ → H.E) (U : Unitary H H)
    (hf : Summable f) (hg : Summable g) (hq : ∀ i, f i = U (g i+q i)) :
    Summable q ∧ ∑' i, f i = U ((∑' i, g i)+(∑' i, q i)) := by
  have hPull : Summable (fun i => g i+q i) :=
    (U.symm.toLinearIsometry.toContinuousLinearMap.summable hf).congr fun i => by
      change U.symm (f i) = g i+q i
      rw [hq i, U.symm_apply_apply]
  have hQ : Summable q := (hPull.sub hg).congr fun i => add_sub_cancel_left (g i) (q i)
  have hSum : HasSum f (U ((∑' i, g i)+(∑' i, q i))) :=
    (U.toLinearIsometry.toContinuousLinearMap.hasSum (hg.hasSum.add hQ.hasSum)).congr_fun hq
  exact ⟨hQ, hSum.tsum_eq⟩

end QG.Scalar.Dynamics.Radiation

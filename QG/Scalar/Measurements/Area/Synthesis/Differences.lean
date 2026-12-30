import QG.Scalar.Measurements.Area.Synthesis.ConditionalFactors
import Mathlib.Data.Nat.Choose.Sum

/-! The Boolean mixed difference of a quadratic exponential, expanded
over singleton and pair factors that together cover every difference leg. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {α ι : Type} [DecidableEq α]

/-- The unnormalized mixed forward difference at the Boolean vertices.
The step is included in the supplied vertex values. -/
def mixedDifference (J : Finset α) (f : Finset α → ℂ) : ℂ :=
  ∑ V ∈ J.powerset, (-1 : ℂ) ^ (J \ V).card * f V

private theorem cover_coefficient (J W : Finset α) (hW : W ⊆ J) :
    (∑ V ∈ J.powerset, if W ⊆ V then (-1 : ℂ) ^ (J \ V).card else 0) =
      if W = J then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hEq :
      (∑ V ∈ J.powerset.filter (fun V => W ⊆ V), (-1 : ℂ) ^ (J \ V).card) =
        ∑ V ∈ (J \ W).powerset, (-1 : ℂ) ^ V.card := by
    refine Finset.sum_bij (fun V _ => J \ V) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro V hV
      obtain ⟨_, hWV⟩ := Finset.mem_filter.mp hV
      apply Finset.mem_powerset.mpr
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
        fun hwa => (Finset.mem_sdiff.mp ha).2 (hWV hwa)⟩
    · intro V hV V' hV' hEq
      have hVJ := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
      have hV'J := Finset.mem_powerset.mp (Finset.mem_filter.mp hV').1
      rw [← Finset.sdiff_sdiff_eq_self hVJ, hEq, Finset.sdiff_sdiff_eq_self hV'J]
    · intro V hV
      have hSub := Finset.mem_powerset.mp hV
      have hVJ := hSub.trans Finset.sdiff_subset
      refine ⟨J \ V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hVJ⟩
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hW ha, fun hVa => (Finset.mem_sdiff.mp (hSub hVa)).2 ha⟩
  rw [hEq]
  by_cases h : W = J
  · simp [h]
  have hn : (J \ W).Nonempty := by
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp (fun h' => h (Finset.Subset.antisymm hW h'))
    exact ⟨j, Finset.mem_sdiff.mpr ⟨hj, hj'⟩⟩
  rw [ite_eq_right h]
  have hh := Finset.sum_powerset_neg_one_pow_card_of_nonempty hn
  exact_mod_cast hh

private theorem vertex_expansion [DecidableEq ι] (A : Finset ι) (support : ι → Finset α)
    (z : ι → ℂ) (V : Finset α) :
    Complex.exp (∑ a ∈ A.filter (fun a => support a ⊆ V), z a) =
      ∑ K ∈ A.powerset, if K.biUnion support ⊆ V then
        ∏ a ∈ K, (Complex.exp (z a) - 1) else 0 := by
  classical
  let h (a : ι) := if support a ⊆ V then Complex.exp (z a) - 1 else 0
  have hEval :
      (∏ a ∈ A, (1 + h a)) = Complex.exp (∑ a ∈ A.filter (fun a => support a ⊆ V), z a) := by
    rw [Complex.exp_sum, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : support a ⊆ V <;> simp [h, ha]
  rw [← hEval, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hK : K.biUnion support ⊆ V
  · rw [ite_eq_left hK]
    apply Finset.prod_congr rfl
    intro a ha
    exact ite_eq_left (fun _ hb => hK (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩))
  · rw [ite_eq_right hK]
    obtain ⟨j, hjK, hjV⟩ := Finset.not_subset.mp hK
    obtain ⟨a, ha, hj⟩ := Finset.mem_biUnion.mp hjK
    apply Finset.prod_eq_zero ha
    exact ite_eq_right (fun hA => hjV (hA hj))

/-- Inclusion–exclusion keeps exactly the products whose supports
cover all the difference legs. The support may be a singleton or a pair,
and the identity also holds for larger finite supports. -/
theorem mixedDifference_exp_eq [DecidableEq ι] (J : Finset α) (A : Finset ι)
    (support : ι → Finset α) (hSupport : ∀ a ∈ A, support a ⊆ J)
    (F₀ : ℂ) (z : ι → ℂ) :
    mixedDifference J (fun V =>
      Complex.exp (F₀ + ∑ a ∈ A.filter (fun a => support a ⊆ V), z a)) =
      Complex.exp F₀ * ∑ K ∈ A.powerset.filter (fun K => K.biUnion support = J),
        ∏ a ∈ K, (Complex.exp (z a) - 1) := by
  classical
  rw [mixedDifference, Finset.sum_filter]
  simp only [Complex.exp_add, vertex_expansion, mul_left_comm _ (Complex.exp F₀)]
  rw [← Finset.mul_sum]
  apply congrArg (Complex.exp F₀ * ·)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K hK
  let W := K.biUnion support
  have hW : W ⊆ J := by
    intro j hj
    obtain ⟨a, ha, hj⟩ := Finset.mem_biUnion.mp hj
    exact hSupport a (Finset.mem_powerset.mp hK ha) hj
  have hFact :
      (∑ V ∈ J.powerset, (-1 : ℂ) ^ (J \ V).card *
        (if W ⊆ V then ∏ a ∈ K, (Complex.exp (z a) - 1) else 0)) =
        (∑ V ∈ J.powerset, if W ⊆ V then (-1 : ℂ) ^ (J \ V).card else 0) *
          ∏ a ∈ K, (Complex.exp (z a) - 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro V _
    split <;> simp_all
  rw [hFact, cover_coefficient J W hW]
  split <;> simp_all

end QG.Scalar.Measurements.Area.Synthesis

namespace QG.Scalar.Measurements.Area.Synthesis

open Finset

/-- All nonempty singleton and unordered-pair supports on the selected
difference legs. Diagonal quadratic coefficients are singleton terms
on the Boolean vertices. -/
def singletonPairSupports {α : Type} [DecidableEq α] (J : Finset α) : Finset (Finset α) :=
  J.powerset.filter fun s => 1 ≤ s.card ∧ s.card ≤ 2

theorem singletonPairSupports_filter {α : Type} [DecidableEq α] (J V : Finset α)
    (hV : V ⊆ J) :
    (singletonPairSupports J).filter (fun s => s ⊆ V) = singletonPairSupports V := by
  ext s
  simp only [singletonPairSupports, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hV, h.2⟩, h.1⟩⟩

end QG.Scalar.Measurements.Area.Synthesis

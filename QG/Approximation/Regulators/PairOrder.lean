import QG.Approximation.Regulators.SectionPolynomials
import QG.Approximation.Regulators.PolynomialWidth
import QG.Approximation.Regulators.BlockChecks
import QG.Approximation.Regulators.PerturbEntries

/-! All intervening even endpoints admit uniform constants over the full divided error balls. The last term supplies the coercive floor. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n w k : ℕ} {hbar B : ℝ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}

theorem EntryOrder.sum {ι : Type*} {s : Finset ι} {T : ι → CoreOp n}
    (hB : 0 ≤ B) (he : ∀ l ∈ s, EntryOrder w k B (coreEntry hh U (T l))) :
    EntryOrder w k (∑ _ ∈ s, B) (coreEntry hh U (∑ l ∈ s, T l)) := by
  refine ⟨sum_nonneg fun _ _ => hB,?_,?_⟩
  · intro i j h
    rw [coreEntry_sum] at h
    obtain ⟨l,hl,hl'⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (he l hl).width i j hl'
  intro i j
  rw [coreEntry_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun l hl => (he l hl).bound _ _)

theorem coreEntry_perturb (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (T V : CoreOp n) (μ : ℝ) :
    coreEntry hh U (T + μ • V) =
      perturbEntries (coreEntry hh U T) (coreEntry hh U V) μ := by
  funext i j
  have he : μ • V = (μ:ℂ) • V := by
    apply LinearMap.ext
    intro p
    rw [LinearMap.smul_apply,LinearMap.smul_apply,Complex.coe_smul]
  rw [he,coreEntry_add,coreEntry_smul]
  rfl

theorem wall_order (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (hn : 0 < n) (k : ℕ) :
    ∃ w C, 0 ≤ C ∧ WeightedOrder w ((hbar/2)^k) C (occupationPower n k)
      (coreEntry hh U (radialOp hbar k)) := by
  obtain ⟨w,C,hC,he⟩ := list_order hh U k (coeffNorm_nonneg (radialLayer n (2*k)))
  have ho := he _ (fun a ha => (radialLayer_degree _ _ a ha).le) le_rfl
  rw [radialLayer_even] at ho
  exact ⟨w,C,hC,coercive_order hh U ho (radial_lower hh U hn k)⟩

variable {J d D : ℕ}

def pairSum (hbar : ℝ) (J d : ℕ) (e : ℕ → SymbolPoly n) : CoreOp n :=
  ∑ j ∈ Ioc (J/2) (d/2), (radialOp hbar j + pairError hbar e j)

theorem pairs_order (c : Constants) (A : Counts) (hJ : Even J) (hd : Even d)
    (hj : J < d) (hu : d ≤ D) :
    ∃ w C, 0 ≤ C ∧ ∀ e, Within c A J D e →
      WeightedOrder w ((1/2)*(c.hbar/2)^(d/2)) C (occupationPower (A.g+A.s) (d/2))
        (coreEntry c.quantum (coordinates _) (pairSum c.hbar J d e)) := by
  let S := Ioc (J/2) (d/2)
  let F := fun j => coeffNorm (radialLayer (A.g+A.s) (2*j)) + (1+1)
  have hF (j) : 0 ≤ F j := add_nonneg (coeffNorm_nonneg _) (by norm_num)
  obtain ⟨w,C,hC,hQ⟩ := list_order c.quantum (coordinates (A.g+A.s)) (d/2)
    (show 0 ≤ ∑ j ∈ S, F j from sum_nonneg fun j _ => hF j)
  refine ⟨w,∑ _ ∈ S, C,sum_nonneg fun _ _ => hC,fun e he => ?_⟩
  have hJ' := Nat.two_mul_div_two_of_even hJ
  have hd' := Nat.two_mul_div_two_of_even hd
  have aux (j : ℕ) (h : j ∈ S) :
      AtWidth c A.g A.s A.both (2*j-1) (e (2*j-1)) ∧
      AtWidth c A.g A.s A.both (2*j) (e (2*j)) := by
    obtain ⟨_,_⟩ := mem_Ioc.mp h
    exact ⟨he _ (mem_Ioc.mpr (by omega)),he _ (mem_Ioc.mpr (by omega))⟩
  apply coercive_order
  · apply EntryOrder.sum hC
    intro j h
    obtain ⟨ho,he'⟩ := aux j h
    have hl : j ≤ d/2 := (mem_Ioc.mp h).2
    rw [← radialLayer_even, pairError, ← quant_append]
    apply hQ
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact (radialLayer_degree _ _ a h).trans_le (by omega)
      rcases List.mem_append.mp h with h|h
      · exact (ho.degree a h).trans_le (by omega)
      exact (he'.degree a h).trans_le (by omega)
    rw [coeff_append,coeff_append]
    exact (add_le_add le_rfl (add_le_add (ho.bound.trans (tolerance_le ..))
      (he'.bound.trans (tolerance_le ..)))).trans (single_le_sum (f := F) (fun i _ => hF i) h)
  intro p
  have hf (j) (h : j ∈ S) := divided_pair (e := e)
    (Nat.zero_lt_of_lt (mem_Ioc.mp h).1) (aux j h).1 (aux j h).2
  have hm : d/2 ∈ S := mem_Ioc.mpr ⟨by omega,le_rfl⟩
  rw [pairSum,map_sum]
  exact ((hf _ hm).coercive A.both p).trans
    (single_le_sum (fun j h => (hf j h).nonneg p) hm)

end QG.Approximation

import QG.Scalar.Scattering.Trees.Expansion.FastTreePhase
import QG.Scalar.Scattering.Trees.Expansion.FastTreeLeg
import QG.Scalar.Scattering.Trees.Vertices.FastFiveLimit

/-! The free phases telescope to the difference of the two deficits at
the cut. Each external leg has coefficient one of the two signed dates,
even when that leg passes through the cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

def fastTreeEnergy (I : Finset (Fin 7)) (k : Shell 4) : ℝ :=
  ∑ i ∈ I, ‖fastTreeLeg i k‖

private def mark (I : Finset (Fin 7)) (i : Fin 7) : ℝ := if i ∈ I then 1 else 0

private theorem mark_sum (I : Finset (Fin 7)) (k : Shell 4) :
    (∑ i, mark I i * ‖fastTreeLeg i k‖) = fastTreeEnergy I k := by
  simp only [mark, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- U and V are the external ends, C the intermediate occupation.
Only the incidence of the first leaf is needed for divergence. -/
theorem fastTree_dates
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) (out : Bool)
    (U V C : Finset (Fin 7)) (h₂ : 2 ∈ U ↔ 2 ∉ V)
    (f : ℕ → Shell 4 → ℂ) (hf : ∀ j, AEMeasurable (f j) volume)
    {M : Shell 4 → ℝ} (hM : Integrable M)
    (hbound : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s → ∃ a : ℕ → ℕ, StrictMono a ∧
      ∃ g : Shell 4 → ℂ, ∀ᵐ k ∂volume, Tendsto (fun j => f (s (a j)) k) atTop (𝓝 (g k))) :
    let r := fun j => a j * (if out then (t j).outgoing else (t j).incoming)
    let s := fun j => a j * (if out then (t j).incoming else (t j).outgoing)
    Tendsto (fun j => ∫ k, cis (r j * (fastTreeEnergy C k - fastTreeEnergy U k) -
      s j * (fastTreeEnergy C k - fastTreeEnergy V k)) * f j k) atTop (𝓝 0) := by
  intro r s
  let W (j : ℕ) (i : Fin 7) :=
    r j * (mark C i - mark U i) - s j * (mark C i - mark V i)
  have hd : Tendsto (fun j => |r j|) atTop atTop ∧ Tendsto (fun j => |s j|) atTop atTop := by
    obtain ⟨hi,ho⟩ := fastDates_both ht
    have hi' := tendsto_atTop_mono (fun j => neg_le_abs (a j * (t j).incoming))
      (tendsto_neg_atBot_atTop.comp hi)
    have ho' := tendsto_atTop_mono (fun j => le_abs_self (a j * (t j).outgoing)) ho
    cases out
    · exact ⟨hi',ho'⟩
    · exact ⟨ho',hi'⟩
  have hW : Tendsto (fun j => ‖W j‖) atTop atTop := by
    have h : Tendsto (fun j => |W j 2|) atTop atTop := by
      by_cases hu : (2 : Fin 7) ∈ U
      · have hv := h₂.mp hu
        by_cases hc : (2 : Fin 7) ∈ C
        · simpa [W, mark, hu, hv, hc] using hd.2
        · simpa [W, mark, hu, hv, hc] using hd.1
      · have hv := not_not.mp (mt h₂.mpr hu)
        by_cases hc : (2 : Fin 7) ∈ C
        · simpa [W, mark, hu, hv, hc] using hd.1
        · simpa [W, mark, hu, hv, hc] using hd.2
    exact tendsto_atTop_mono (fun j => (Real.norm_eq_abs _).symm.le.trans
      (norm_le_pi_norm (W j) 2)) h
  have he (j : ℕ) (k : Shell 4) :
      (∑ i, W j i * ‖fastTreeLeg i k‖) = r j * (fastTreeEnergy C k - fastTreeEnergy U k) -
        s j * (fastTreeEnergy C k - fastTreeEnergy V k) := by
    simp only [← mark_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [W]; ring
  simpa only [he] using fastTree_phase fastTreeLeg fastTreeLeg_surjective
    fastTreeLeg_witness W hW f hf hM hbound hsub

end QG.Scalar.Scattering

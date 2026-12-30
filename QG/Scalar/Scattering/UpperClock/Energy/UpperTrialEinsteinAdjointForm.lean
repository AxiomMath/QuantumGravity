import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjointKernel
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm

/-! The adjoint kernel defines a continuous strong trilinear form. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol
open private trialShearSpin_integrable_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm
open private rotated_spinTriple permutePlane from QG.Boson.WhiteSymbol.Symmetry

private def lastSmall (k : Shell 3) : Prop := ‖k 2‖ ≤ ‖k 0‖ ∧ ‖k 2‖ ≤ ‖k 1‖

private theorem lastSmall_measurable : MeasurableSet {k | lastSmall k} :=
  (measurableSet_le (measurable_pi_apply 2).norm (measurable_pi_apply 0).norm).inter
    (measurableSet_le (measurable_pi_apply 2).norm (measurable_pi_apply 1).norm)

private def lastPermutation : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def inputWeightPart (K : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  {k | lastSmall k}ᶜ.indicator (fun q => K q a) k

private def outputWeightPart (K : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  {k | lastSmall k}.indicator (fun q => K q a) k

private theorem inputWeightPart_bound {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
    (hM₀ : ∀ k, 0 ≤ M k)
    (hbound : ∀ k a s, (∀ j, ‖k s‖ ≤ ‖k j‖) → ‖K k a‖ ≤ M (k s))
    (k : Shell 3) (a : Spins 3) :
    ‖inputWeightPart K k a‖ ≤ if ‖k 0‖ ≤ ‖k 1‖ then M (k 0) else M (k 1) := by
  by_cases hk : lastSmall k
  · rw [inputWeightPart, Set.indicator_of_notMem (by simpa using hk), norm_zero]
    split_ifs <;> exact hM₀ _
  · rw [inputWeightPart, Set.indicator_of_mem (by simpa using hk)]
    split_ifs with h
    · apply hbound k a 0
      have h₂ : ‖k 0‖ ≤ ‖k 2‖ := by
        apply le_of_not_ge
        intro h₂
        exact hk ⟨h₂, h₂.trans h⟩
      intro j
      fin_cases j
      · exact le_rfl
      · exact h
      · exact h₂
    · apply hbound k a 1
      have h₁ := le_of_not_ge h
      have h₂ : ‖k 1‖ ≤ ‖k 2‖ := by
        apply le_of_not_ge
        intro h₂
        exact hk ⟨h₂.trans h₁, h₂⟩
      intro j
      fin_cases j
      · exact h₁
      · exact le_rfl
      · exact h₂

private theorem outputWeightPart_bound {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
    (hM₀ : ∀ k, 0 ≤ M k)
    (hbound : ∀ k a s, (∀ j, ‖k s‖ ≤ ‖k j‖) → ‖K k a‖ ≤ M (k s))
    (k : Shell 3) (a : Spins 3) :
    ‖rotate (outputWeightPart K) lastPermutation k a‖ ≤
      if ‖k 0‖ ≤ ‖k 1‖ then M (k 0) else M (k 1) := by
  by_cases hk : lastSmall (k ∘ lastPermutation)
  · have hm := hbound (k ∘ lastPermutation) (a ∘ lastPermutation) 2 (fun j => by
      fin_cases j
      · exact hk.1
      · exact hk.2
      · exact le_rfl)
    rw [rotate, outputWeightPart, Set.indicator_of_mem (show k ∘ lastPermutation ∈ {q | lastSmall q} from hk)]
    have hm' : ‖K (k ∘ lastPermutation) (a ∘ lastPermutation)‖ ≤ M (k 1) := by
      simpa [lastPermutation, Function.comp_apply] using hm
    split_ifs with h
    · have he : (k ∘ lastPermutation) 0 = k 0 := by
        change k (lastPermutation 0) = k 0
        rw [show lastPermutation 0 = 0 by decide]
      have h₂ : ‖(k ∘ lastPermutation) 0‖ ≤ ‖(k ∘ lastPermutation) 2‖ := by
        simpa only [he, Function.comp_apply, show lastPermutation 2 = 1 by decide] using h
      have hn := hbound (k ∘ lastPermutation) (a ∘ lastPermutation) 0 (fun j => by
        fin_cases j
        · exact le_rfl
        · exact h₂.trans hk.2
        · exact h₂)
      rwa [he] at hn
    · exact hm'
  · rw [rotate, outputWeightPart, Set.indicator_of_notMem (show k ∘ lastPermutation ∉ {q | lastSmall q} from hk), norm_zero]
    split_ifs <;> exact hM₀ _

section Form

variable {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
variable (hK : ∀ a, Measurable (fun k => K k a)) (hM : MemLp M 2 volume)
  (hM₀ : ∀ k, 0 ≤ M k)
  (hbound : ∀ k a s, (∀ j, ‖k s‖ ≤ ‖k j‖) → ‖K k a‖ ≤ M (k s))

include hK in
private theorem inputWeightPart_measurable (a : Spins 3) :
    Measurable (fun k => inputWeightPart K k a) :=
  (hK a).indicator lastSmall_measurable.compl

include hK in
private theorem outputWeightPart_measurable (a : Spins 3) :
    Measurable (fun k => rotate (outputWeightPart K) lastPermutation k a) :=
  measurable_rotate (fun b => (hK b).indicator lastSmall_measurable) lastPermutation a

/-- Use the existing input-weight form twice. The second term changes
coordinates on the conserving plane to put the output weight on an input. -/
def trialShearAdjointForm : (realFrameSpace [×3]→L[ℝ] ℝ) :=
  trialShearStrongForm (inputWeightPart_measurable hK) hM hM₀ (inputWeightPart_bound hM₀ hbound) +
    ContinuousMultilinearMap.domDomCongr lastPermutation
      (trialShearStrongForm (outputWeightPart_measurable hK) hM hM₀ (outputWeightPart_bound hM₀ hbound))

theorem trialShearAdjointForm_apply (v : Fin 3 → realFrameSpace) :
    trialShearAdjointForm hK hM hM₀ hbound v =
      (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) p).re := by
  let F (j : Fin 3) := frameRep (v j)
  let L := inputWeightPart K
  let U := outputWeightPart K
  let V := rotate U lastPermutation
  have hr : rotate V lastPermutation = U := by
    funext k a
    change U ((k ∘ lastPermutation) ∘ lastPermutation)
      ((a ∘ lastPermutation) ∘ lastPermutation) = U k a
    have h : ∀ j, lastPermutation (lastPermutation j) = j := by decide
    exact congrArg₂ U (funext fun j => congrArg k (h j)) (funext fun j => congrArg a (h j))
  have hI (a : Spins 3) : Integrable
      (spinTriple (a 0) (a 1) (a 2) (fun k => L k a) (F 0) (F 1) (F 2)) :=
    (trialShearSpin_integrable_bound (inputWeightPart_measurable hK a) hM hM₀
      (fun k => inputWeightPart_bound hM₀ hbound k a) _ _ _
      (frameRep_real _).1 (frameRep_real _).1 (frameRep_real _).1).1
  have hJ (a : Spins 3) : Integrable
      (spinTriple (a 0) (a 1) (a 2) (fun k => V k a)
        ((F ∘ lastPermutation) 0) ((F ∘ lastPermutation) 1) ((F ∘ lastPermutation) 2)) :=
    (trialShearSpin_integrable_bound (outputWeightPart_measurable hK a) hM hM₀
      (fun k => outputWeightPart_bound hM₀ hbound k a) _ _ _
      (frameRep_real _).1 (frameRep_real _).1 (frameRep_real _).1).1
  have hU (a : Spins 3) : Integrable
      (spinTriple (a 0) (a 1) (a 2) (fun k => U k a) (F 0) (F 1) (F 2)) := by
    have he (j : Fin 3) : (F ∘ lastPermutation) (lastPermutation.symm j) = F j := by simp
    have hn := (plane_permute lastPermutation).integrable_comp_of_integrable (hJ (a ∘ lastPermutation))
    apply hn.congr
    filter_upwards with p
    have hh := (rotated_spinTriple V (F ∘ lastPermutation) a lastPermutation p).symm
    rw [he, he, he, hr] at hh
    exact hh
  have hsum := (integral_spinSum_rotate V (F ∘ lastPermutation) hJ lastPermutation).symm
  have he (j : Fin 3) : (F ∘ lastPermutation) (lastPermutation.symm j) = F j := by simp
  rw [hr] at hsum
  simp only [he] at hsum
  rw [trialShearAdjointForm, add_apply,
    ContinuousMultilinearMap.domDomCongr_apply, trialShearStrongForm_apply, trialShearStrongForm_apply]
  change (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => L k a)
    (F 0) (F 1) (F 2) p).re +
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => V k a)
      ((F ∘ lastPermutation) 0) ((F ∘ lastPermutation) 1) ((F ∘ lastPermutation) 2) p).re = _
  rw [hsum, ← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_add (hI a) (hU a)]
  apply integral_congr_ae
  filter_upwards with p
  have hk : K (planeTriple p) a = L (planeTriple p) a + U (planeTriple p) a := by
    by_cases h : lastSmall (planeTriple p) <;> simp [L, U, inputWeightPart, outputWeightPart, h]
  simp only [spinTriple, hk, add_mul, F]

end Form

end QG.Scalar.Scattering

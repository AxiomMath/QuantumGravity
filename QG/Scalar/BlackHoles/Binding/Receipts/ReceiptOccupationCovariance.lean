import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCoherentVariance

/-! Centered receipt energy from the first and factorial occupation moments. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.ReceiptOccupationCovariance

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Witness
open ReceiptMemoryRead (unitPrice column resolution_law)
open ReceiptCoherentVariance (reducedLaw_eq_resolution)
open private occupation_price_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private directSumNorm from QG.Spectral.SumGraph

section WeightedMoments

variable {d : ℕ}

/-- The weighted centered second moment of the countable occupation law.
The supplied mixed moments include the full off-diagonal covariance. -/
theorem weighted_secondMoment (q : (Fin d → ℕ) → ℝ) (p m : Fin d → ℝ)
    (C : Fin d → Fin d → ℝ) (target : ℝ) (h₀ : HasSum q 1)
    (h₁ : ∀ i, HasSum (fun n => (n i : ℝ) * q n) (m i))
    (h₂ : ∀ i j, HasSum (fun n => (n i : ℝ) * (n j : ℝ) * q n) (m i * m j + C i j)) :
    HasSum (fun n => ((∑ i, p i * (n i : ℝ)) - target)^2 * q n)
      ((∑ i, ∑ j, p i * p j * C i j) + ((∑ i, p i * m i) - target)^2) := by
  let a := fun n : Fin d → ℕ => ∑ i, p i * (n i : ℝ)
  let b := ∑ i, p i * m i
  let V := ∑ i, ∑ j, p i * p j * C i j
  have hFirst : HasSum (fun n => a n * q n) b := by
    convert hasSum_sum (s := Finset.univ) (fun i _ => (h₁ i).mul_left (p i)) using 1
    funext n
    simp only [a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hSecond : HasSum (fun n => (a n)^2 * q n) (b^2 + V) := by
    convert hasSum_sum (s := Finset.univ) (fun i _ =>
      hasSum_sum (s := Finset.univ) (fun j _ => (h₂ i j).mul_left (p i * p j))) using 1
    · funext n
      simp only [a]
      rw [pow_two, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · unfold b V
      rw [pow_two, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  convert (hSecond.sub (hFirst.mul_left (2*target))).add (h₀.mul_left (target^2)) using 1
  · funext n
    change (a n - target)^2 * q n = (a n)^2 * q n -
      (2*target) * (a n * q n) + target^2 * q n
    ring
  · change V + (b - target)^2 = (b^2 + V) - (2*target) * b + target^2 * 1
    ring

/-- Restore the number commutator on the diagonal from normally ordered
factorial moments. This formula also covers a vanishing occupation. -/
theorem mixedMoment_of_factorial (q : (Fin d → ℕ) → ℝ) (m : Fin d → ℝ)
    (C : Fin d → Fin d → ℝ)
    (h₁ : ∀ i, HasSum (fun n => (n i : ℝ) * q n) (m i))
    (hF : ∀ i j, HasSum (fun n =>
        (n i : ℝ) * ((n j : ℝ) - if i = j then 1 else 0) * q n)
        (m i * m j + C i j)) (i j : Fin d) :
    HasSum (fun n => (n i : ℝ) * (n j : ℝ) * q n)
      (m i * m j + (C i j + if i = j then m i else 0)) := by
  by_cases he : i = j
  · subst j
    simpa only [ite_true, add_assoc] using ((hF i i).add (h₁ i)).congr_fun (fun n => by
      simp only [ite_true]
      ring)
  · simpa only [ite_eq_right he, sub_zero, add_zero] using hF i j

end WeightedMoments

section Receipt

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a b : ℝ} {L : Catch s R T a b} {H : Harmonics} (W : Swap x H L)

/-- The occupation probabilities on a unit joint output, retaining all
field spectators and all occupations with coinciding prices. -/
def occupationProb (v : W.kit.H.E) (n : Fin L.count → ℕ) : ℝ :=
  ‖column W v n‖^2

theorem occupationProb_hasSum {v : W.kit.H.E} (hv : ‖v‖ = 1) :
    HasSum (occupationProb W v) 1 := by
  have h := directSumNorm (ReceiptFreeCharge.coordinates W.kit.split (swapBasis W)) v
  rw [hv, one_pow] at h
  exact h

/-- Exact reduced-memory second moment for any joint vector with the
displayed first and normally ordered factorial moments. -/
theorem reduced_secondMoment_of_factorial {v : W.kit.H.E} {τ : State W.kit.equipment}
    (hτ : VectorInput W.kit.split.right.pull v τ)
    (m : Fin L.count → ℝ) (C : Fin L.count → Fin L.count → ℝ) (target : ℝ)
    (h₁ : ∀ i, HasSum (fun n => (n i : ℝ) * occupationProb W v n) (m i))
    (hF : ∀ i j, HasSum (fun n =>
        (n i : ℝ) * ((n j : ℝ) - if i = j then 1 else 0) * occupationProb W v n)
        (m i * m j + C i j)) :
    let p := unitPrice L c
    let center := ∑ i, p i * m i
    (∫⁻ e, ENNReal.ofReal ((e - target)^2) ∂stateLaw τ W.kit.A) =
      ENNReal.ofReal ((∑ i, ∑ j, p i * p j * (C i j + if i = j then m i else 0)) + (center - target)^2) := by
  let p := unitPrice L c
  let center := ∑ i, p i * m i
  let V := (∑ i, ∑ j, p i * p j * (C i j + if i = j then m i else 0)) + (center - target)^2
  have hs : HasSum (fun n =>
      (c.mass * L.charge n - target)^2 * occupationProb W v n) V := by
    simpa only [p, center, V, occupation_price_eq] using
      weighted_secondMoment (occupationProb W v) p m
        (fun i j => C i j + if i = j then m i else 0) target (occupationProb_hasSum W hτ.1) h₁ (mixedMoment_of_factorial _ _ _ h₁ hF)
  change HasSum (fun n => (c.mass * L.charge n - target)^2 * ‖column W v n‖^2) V at hs
  change (∫⁻ e, ENNReal.ofReal ((e - target)^2) ∂stateLaw τ W.kit.A) = ENNReal.ofReal V
  rw [reducedLaw_eq_resolution W hτ, resolution_law, lintegral_sum_measure, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hs.summable]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

end Receipt

end QG.Scalar.Binding.ReceiptOccupationCovariance

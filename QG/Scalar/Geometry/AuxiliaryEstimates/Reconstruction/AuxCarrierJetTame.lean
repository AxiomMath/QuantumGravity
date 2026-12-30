import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetRecurrence

/-! The physical tame product applied to ordered derivative families.
Taking a maximum over the finitely many words at each order preserves
the sharp adjacent recurrence. -/

noncomputable section
open MeasureTheory QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance carrierJetTamePeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private abbrev jetMeasure : Measure (CarrierPhase × Space3) := carrierPhaseProbability.prod volume

/-- Ordered jets with their original physical representative. -/
abbrev CarrierOrderedJet := (s : ℕ) → (Fin s → Index) → CarrierPhase × Space3 → ℝ

/-- Maximum of the physical jet norms over all ordered words. -/
def carrierOrderedJetNorm (J : CarrierOrderedJet) (m n : ℕ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun I : Fin n → Index =>
    lpNorm (J n I) (carrierJetExponent m n) jetMeasure

private theorem lpNorm_le_carrierOrderedJetNorm (J : CarrierOrderedJet) (m n : ℕ)
    (I : Fin n → Index) :
    lpNorm (J n I) (carrierJetExponent m n) jetMeasure ≤ carrierOrderedJetNorm J m n :=
  Finset.le_sup' (fun w : Fin n → Index => lpNorm (J n w) (carrierJetExponent m n) jetMeasure) (Finset.mem_univ I)

private theorem carrierOrderedJetNorm_nonneg (J : CarrierOrderedJet) (m n : ℕ) :
    0 ≤ carrierOrderedJetNorm J m n :=
  lpNorm_nonneg.trans (lpNorm_le_carrierOrderedJetNorm J m n 0)

/-- The pointwise compatibility needed here is the usual repeated
derivative rule. It is stated on the same three consecutive slots to
handle both a spatial direction and the periodic angular derivative. -/
def CarrierOrderedJetCompatible (J : CarrierOrderedJet) (m : ℕ) : Prop :=
  ∀ n, n+2 ≤ m → ∀ I : Fin (n+1) → Index,
    CarrierAdjacentJets (J n (Fin.tail I)) (J (n+1) I) (J (n+2) (Fin.cons (I 0) I))

theorem carrierOrderedJetNorm_adjacent (J : CarrierOrderedJet) (m : ℕ)
    (hJ : CarrierOrderedJetCompatible J m)
    (h₂ : ∀ n ≤ m, ∀ I, MemLp (J n I) 2 jetMeasure)
    (hSup : ∀ n ≤ m, ∀ I, ∃ B : ℝ, ∀ᵐ x ∂jetMeasure, ‖J n I x‖ ≤ B)
    (n : ℕ) (hn : n+2 ≤ m) :
    carrierOrderedJetNorm J m (n+1) ^ 2 ≤
      (2 * (m : ℝ)) * carrierOrderedJetNorm J m n * carrierOrderedJetNorm J m (n+2) := by
  let B := (2 * (m : ℝ)) * carrierOrderedJetNorm J m n * carrierOrderedJetNorm J m (n+2)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) (carrierOrderedJetNorm_nonneg J m n))
    (carrierOrderedJetNorm_nonneg J m (n+2))
  have hsqrt : carrierOrderedJetNorm J m (n+1) ≤ Real.sqrt B := by
    apply Finset.sup'_le
    intro I _
    obtain ⟨U,hU⟩ := hSup n (by omega) (Fin.tail I)
    obtain ⟨V,hV⟩ := hSup (n+1) (by omega) I
    obtain ⟨W,hW⟩ := hSup (n+2) hn (Fin.cons (I 0) I)
    have h := lpNorm_carrierAdjacentJets_sq_le (m := m) (j := n+1)
      (by omega) (by omega) (hJ n hn I) (h₂ n (by omega) _) (h₂ (n+1) (by omega) _)
      (h₂ (n+2) hn _) hU hV hW
    simp only [Nat.add_sub_cancel] at h
    apply (sq_le_sq₀ lpNorm_nonneg (Real.sqrt_nonneg B)).mp
    rw [Real.sq_sqrt hB]
    exact h.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (lpNorm_le_carrierOrderedJetNorm J m n _) (by positivity))
      (lpNorm_le_carrierOrderedJetNorm J m (n+2) _) lpNorm_nonneg (by
        exact mul_nonneg (by positivity) (carrierOrderedJetNorm_nonneg J m n)))
  have hPow := pow_le_pow_left₀ (carrierOrderedJetNorm_nonneg J m (n+1)) hsqrt 2
  rwa [Real.sq_sqrt hB] at hPow

/-- A Leibniz product of two actual ordered jets costs the two endpoints.
For the commutator the same theorem is applied to first derivative
families, with the remaining order on both factors totaling m. -/
theorem eLpNorm_carrierOrderedJet_mul_le (J L : CarrierOrderedJet) {m j k : ℕ}
    (hm : 0 < m) (hjk : j+k = m)
    (hJ : CarrierOrderedJetCompatible J m) (hL : CarrierOrderedJetCompatible L m)
    (hJ₂ : ∀ n ≤ m, ∀ I, MemLp (J n I) 2 jetMeasure)
    (hL₂ : ∀ n ≤ m, ∀ I, MemLp (L n I) 2 jetMeasure)
    (hJSup : ∀ n ≤ m, ∀ I, ∃ B : ℝ, ∀ᵐ x ∂jetMeasure, ‖J n I x‖ ≤ B)
    (hLSup : ∀ n ≤ m, ∀ I, ∃ B : ℝ, ∀ᵐ x ∂jetMeasure, ‖L n I x‖ ≤ B)
    (I : Fin j → Index) (N : Fin k → Index) :
    eLpNorm (J j I * L k N) 2 jetMeasure ≤ ENNReal.ofReal
      (Real.exp (Real.log (2 * (m : ℝ)) * (m : ℝ)^2) *
        (carrierOrderedJetNorm J m 0 * carrierOrderedJetNorm L m m +
          carrierOrderedJetNorm J m m * carrierOrderedJetNorm L m 0)) := by
  refine eLpNorm_carrier_tame_mul hm hjk (by exact_mod_cast (show 1 ≤ 2*m by omega))
    (carrierOrderedJetNorm_nonneg J m) (carrierOrderedJetNorm_nonneg L m)
    (carrierOrderedJetNorm_adjacent J m hJ hJ₂ hJSup) (carrierOrderedJetNorm_adjacent L m hL hL₂ hLSup)
    (hJ₂ j (by omega) I).aestronglyMeasurable (hL₂ k (by omega) N).aestronglyMeasurable ?_ ?_
  · obtain ⟨B,hB⟩ := hJSup j (by omega) I
    have h := carrier_memLp_of_bounded_two (jetExponent_two_le (j := j) hm (by omega)) (hJ₂ j (by omega) I) hB
    rw [← ofReal_lpNorm h]
    exact ENNReal.ofReal_le_ofReal (lpNorm_le_carrierOrderedJetNorm J m j I)
  · obtain ⟨B,hB⟩ := hLSup k (by omega) N
    have h := carrier_memLp_of_bounded_two (jetExponent_two_le (j := k) hm (by omega)) (hL₂ k (by omega) N) hB
    rw [← ofReal_lpNorm h]
    exact ENNReal.ofReal_le_ofReal (lpNorm_le_carrierOrderedJetNorm L m k N)

end QG.Scalar.Geometry.AuxiliaryPrice

import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingTransfer

/-! Restrict the uniform working transfer to the actual bare and
post-offer column presentations. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (centres bareColumn)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q : ℕ} {δ : ℝ}
  {U : StockBand A j δ} {rows : Set (Op x.H)} {τ ρ : State x.H}
  {G : Unitary x.H x.H} {R : Op U.D.rem} {B a t stop : ℝ}

/-- A bare column has the identity row and zero signed duration, so the
comparison uses only its single raw wait. -/
theorem WorkingTransfer.before_columns (hTransfer : WorkingTransfer U q rows τ G R B)
    (hBefore : before U q t ρ τ) (ht : t ≤ 4 * physicalS j)
    (ha : a ∈ Icc (-physicalS j) t) :
    centreColumnError (bareColumn ρ j a) (fun i => flightPhase j a • G
      (workingSpectator U.D.toColumns R (lowWait U centres (a + physicalS j) (τ.vec i)))) ≤
      ENNReal.ofReal B := by
  have hZero : |(0 : ℝ)| ≤ 5 * physicalS j := by
    rw [abs_zero]
    unfold physicalS
    positivity
  have hCost : costThrough U q a (bareColumn ρ j a) (afterRow U τ 1 a 0) := by
    rw [afterRow_one]
    exact hBefore a ha
  have hWait : lowWait U centres 0 = 1 := by simp [lowWait]
  have hId (v : x.H.E) : (1 : Op x.H) v = v := rfl
  simpa only [hWait, hId] using
    hTransfer 1 (mem_insert _ _) a ⟨ha.1, ha.2.trans ht⟩ 0 hZero a (bareColumn ρ j a) hCost

/-- A post-offer comparison uses its original row and both raw waits at
the actual offer and read dates. -/
theorem WorkingTransfer.post_columns (hTransfer : WorkingTransfer U q rows τ G R B)
    {Q : Op x.H} (hQ : Q ∈ rows) (ht : t ∈ Icc (-physicalS j) (4 * physicalS j))
    (hStop : stop ≤ 4 * physicalS j) (ha : a ∈ Icc t stop) (v : ℕ → x.H.E)
    (hCost : costThrough U q a v
      (fun i X => lowWait U X (a - t) (Q (lowColumn U τ t i X)))) :
    centreColumnError v (fun i => flightPhase j a • G (workingSpectator U.D.toColumns R
      (lowWait U centres (a - t) (Q (lowWait U centres (t + physicalS j) (τ.vec i)))))) ≤
      ENNReal.ofReal B := by
  have hRow : Q ∈ returns rows := Or.inr (Or.inl hQ)
  have hSpan : |a - t| ≤ 5 * physicalS j := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]
    linarith only [ht.1, ha.2, hStop]
  exact hTransfer Q hRow t ht (a - t) hSpan a v hCost

end QG.Scalar.Measurements.Laboratory

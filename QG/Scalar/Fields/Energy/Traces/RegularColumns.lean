import QG.Scalar.Fields.Operators.ProjectedColumns
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite collections of positive and negative column families in one spectral form. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel

variable {H : Hilbert}

private def columnIndex (n : ℕ) [NeZero n] : ℕ ≃ Fin n × ℕ :=
  (Nat.divModEquiv n).trans (Equiv.prodComm ℕ (Fin n))

private def interleaveColumns {n : ℕ} [NeZero n] (U : Fin n → ℕ → Op H) (j : ℕ) : Op H :=
  U (columnIndex n j).1 (columnIndex n j).2

private theorem interleaveColumns_summable {n : ℕ} [NeZero n]
    (U : Fin n → ℕ → Op H) (v : H.E) :
    Summable (fun j => ‖interleaveColumns U j v‖ ^ 2) ↔
      ∀ i, Summable (fun j => ‖U i j v‖ ^ 2) := by
  let f (p : Fin n × ℕ) := ‖U p.1 p.2 v‖ ^ 2
  change Summable (f ∘ columnIndex n) ↔ _
  rw [(columnIndex n).summable_iff, summable_prod_of_nonneg (fun _ => sq_nonneg _)]
  exact and_iff_left (hasSum_fintype (fun i => ∑' j, f (i, j))).summable

private theorem interleaveColumns_tsum {n : ℕ} [NeZero n] (U : Fin n → ℕ → Op H) (v : H.E)
    (hv : ∀ i, Summable (fun j => ‖U i j v‖ ^ 2)) :
    (∑' j, ‖interleaveColumns U j v‖ ^ 2) = ∑ i, ∑' j, ‖U i j v‖ ^ 2 := by
  let f (p : Fin n × ℕ) := ‖U p.1 p.2 v‖ ^ 2
  have hf : Summable f := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨hv, (hasSum_fintype (fun i => ∑' j, f (i, j))).summable⟩
  change (∑' j, f (columnIndex n j)) = _
  rw [(columnIndex n).tsum_eq f, hf.tsum_prod' hv, tsum_fintype]

/-- Combine finite collections of bounded columns on the same initial projection. -/
theorem finiteProjectedColumnsSpectrum {m n : ℕ} [NeZero m] [NeZero n]
    (U : Fin m → ℕ → Op H) (V : Fin n → ℕ → Op H) (P : Op H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P)
    (hUP : ∀ i j, U i j * P = U i j) (hVP : ∀ i j, V i j * P = V i j)
    {D : Set H.E} (hd : Dense D) (hD : ∀ v ∈ D, ∀ i, Summable (fun j => ‖U i j v‖ ^ 2))
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (hV : ∀ v : H.E, (∀ i, Summable (fun j => ‖U i j v‖ ^ 2)) →
      (∀ i, Summable (fun j => ‖V i j v‖ ^ 2)) ∧
        (∑ i, ∑' j, ‖V i j v‖ ^ 2) ≤ a * ∑ i, ∑' j, ‖U i j v‖ ^ 2) :
    ∃ C : Spectrum H, C.nonnegative ∧
      (∀ v : H.E, v ∈ C.root.domain ↔ ∀ i, Summable (fun j => ‖U i j v‖ ^ 2)) ∧
      (∀ v ∈ C.root.domain, rawMean C v =
        (∑ i, ∑' j, ‖U i j v‖ ^ 2) - (∑ i, ∑' j, ‖V i j v‖ ^ 2)) ∧
      (∀ s : Set ℝ, MeasurableSet s → Commute P (C.P s)) ∧
      C.P {0} * (1 - P) = 1 - P ∧
      ∀ v w, Graph C.root v w → ‖w‖ ^ 2 ≤ ∑ i, ∑' j, ‖U i j v‖ ^ 2 := by
  have hd' : Dense {v : H.E | Summable (fun j => ‖interleaveColumns U j v‖ ^ 2)} :=
    hd.mono fun v hv => (interleaveColumns_summable U v).mpr (hD v hv)
  have hV' (v : H.E) (hv : Summable (fun j => ‖interleaveColumns U j v‖ ^ 2)) :
      Summable (fun j => ‖interleaveColumns V j v‖ ^ 2) ∧
        (∑' j, ‖interleaveColumns V j v‖ ^ 2) ≤ a * ∑' j, ‖interleaveColumns U j v‖ ^ 2 := by
    have hU := (interleaveColumns_summable U v).mp hv
    obtain ⟨hVsum, hbound⟩ := hV v hU
    refine ⟨(interleaveColumns_summable V v).mpr hVsum, ?_⟩
    rw [interleaveColumns_tsum V v hVsum, interleaveColumns_tsum U v hU]
    exact hbound
  obtain ⟨C, hn, hdom, hmean, hcomm, hzero, hnorm⟩ :=
    projectedColumnsSpectrum (interleaveColumns U) (interleaveColumns V) P hP hPP
      (fun j => hUP (columnIndex m j).1 (columnIndex m j).2)
      (fun j => hVP (columnIndex n j).1 (columnIndex n j).2)
      hd' ha ha₁ hV'
  have hdom' (v : H.E) := (hdom v).trans (interleaveColumns_summable U v)
  refine ⟨C, hn, hdom', ?_, hcomm, hzero, ?_⟩
  · intro v hv
    have hU := (hdom' v).mp hv
    rw [hmean v hv, interleaveColumns_tsum U v hU, interleaveColumns_tsum V v (hV v hU).1]
  · intro v w h
    simpa only [interleaveColumns_tsum U v ((hdom' v).mp h.choose)] using hnorm v w h

/-- The regular compression form with four positive and two negative column families. -/
theorem fourPositiveTwoNegativeSpectrum (U₀ U₁ U₂ U₃ V₀ V₁ : ℕ → Op H) (P : Op H)
    (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P)
    (hU₀ : ∀ j, U₀ j * P = U₀ j) (hU₁ : ∀ j, U₁ j * P = U₁ j)
    (hU₂ : ∀ j, U₂ j * P = U₂ j) (hU₃ : ∀ j, U₃ j * P = U₃ j)
    (hV₀ : ∀ j, V₀ j * P = V₀ j) (hV₁ : ∀ j, V₁ j * P = V₁ j)
    {D : Set H.E} (hd : Dense D)
    (hD : ∀ v ∈ D, Summable (fun j => ‖U₀ j v‖ ^ 2) ∧ Summable (fun j => ‖U₁ j v‖ ^ 2) ∧
      Summable (fun j => ‖U₂ j v‖ ^ 2) ∧ Summable (fun j => ‖U₃ j v‖ ^ 2))
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (hV : ∀ v : H.E, (Summable (fun j => ‖U₀ j v‖ ^ 2) ∧ Summable (fun j => ‖U₁ j v‖ ^ 2) ∧
      Summable (fun j => ‖U₂ j v‖ ^ 2) ∧ Summable (fun j => ‖U₃ j v‖ ^ 2)) →
      Summable (fun j => ‖V₀ j v‖ ^ 2) ∧ Summable (fun j => ‖V₁ j v‖ ^ 2) ∧
        (∑' j, ‖V₀ j v‖ ^ 2) + (∑' j, ‖V₁ j v‖ ^ 2) ≤
          a * ((∑' j, ‖U₀ j v‖ ^ 2) + (∑' j, ‖U₁ j v‖ ^ 2) +
            (∑' j, ‖U₂ j v‖ ^ 2) + (∑' j, ‖U₃ j v‖ ^ 2))) :
    ∃ C : Spectrum H, C.nonnegative ∧
      (∀ v : H.E, v ∈ C.root.domain ↔
        Summable (fun j => ‖U₀ j v‖ ^ 2) ∧ Summable (fun j => ‖U₁ j v‖ ^ 2) ∧
        Summable (fun j => ‖U₂ j v‖ ^ 2) ∧ Summable (fun j => ‖U₃ j v‖ ^ 2)) ∧
      (∀ v ∈ C.root.domain, rawMean C v =
        ((∑' j, ‖U₀ j v‖ ^ 2) + (∑' j, ‖U₁ j v‖ ^ 2) + (∑' j, ‖U₂ j v‖ ^ 2) +
          (∑' j, ‖U₃ j v‖ ^ 2)) - ((∑' j, ‖V₀ j v‖ ^ 2) + (∑' j, ‖V₁ j v‖ ^ 2))) ∧
      (∀ s : Set ℝ, MeasurableSet s → Commute P (C.P s)) ∧
      C.P {0} * (1 - P) = 1 - P ∧
      ∀ v w, Graph C.root v w → ‖w‖ ^ 2 ≤
        (∑' j, ‖U₀ j v‖ ^ 2) + (∑' j, ‖U₁ j v‖ ^ 2) + (∑' j, ‖U₂ j v‖ ^ 2) +
          (∑' j, ‖U₃ j v‖ ^ 2) := by
  let U : Fin 4 → ℕ → Op H := ![U₀, U₁, U₂, U₃]
  let V : Fin 2 → ℕ → Op H := ![V₀, V₁]
  have hUP (i j) : U i j * P = U i j := by
    fin_cases i <;> first | exact hU₀ j | exact hU₁ j | exact hU₂ j | exact hU₃ j
  have hVP (i j) : V i j * P = V i j := by
    fin_cases i <;> first | exact hV₀ j | exact hV₁ j
  have hUsum (v : H.E) : (∀ i, Summable (fun j => ‖U i j v‖ ^ 2)) ↔
      Summable (fun j => ‖U₀ j v‖ ^ 2) ∧ Summable (fun j => ‖U₁ j v‖ ^ 2) ∧
        Summable (fun j => ‖U₂ j v‖ ^ 2) ∧ Summable (fun j => ‖U₃ j v‖ ^ 2) := by
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h₀, h₁, h₂, h₃⟩ i
      fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  have hUprice (v : H.E) : (∑ i, ∑' j, ‖U i j v‖ ^ 2) =
      (∑' j, ‖U₀ j v‖ ^ 2) + (∑' j, ‖U₁ j v‖ ^ 2) + (∑' j, ‖U₂ j v‖ ^ 2) +
        (∑' j, ‖U₃ j v‖ ^ 2) := by
    rw [Fin.sum_univ_four]
    rfl
  have hVprice (v : H.E) : (∑ i, ∑' j, ‖V i j v‖ ^ 2) =
      (∑' j, ‖V₀ j v‖ ^ 2) + (∑' j, ‖V₁ j v‖ ^ 2) := by
    rw [Fin.sum_univ_two]
    rfl
  have hV' (v : H.E) (hv : ∀ i, Summable (fun j => ‖U i j v‖ ^ 2)) :
      (∀ i, Summable (fun j => ‖V i j v‖ ^ 2)) ∧
        (∑ i, ∑' j, ‖V i j v‖ ^ 2) ≤ a * ∑ i, ∑' j, ‖U i j v‖ ^ 2 := by
    obtain ⟨h₀, h₁, h⟩ := hV v ((hUsum v).mp hv)
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact h₀ | exact h₁
    · rwa [hUprice, hVprice]
  simpa only [hUsum, hUprice, hVprice] using
    finiteProjectedColumnsSpectrum U V P hP hPP hUP hVP hd
      (fun v hv => (hUsum v).mpr (hD v hv)) ha ha₁ hV'

end QG.Scalar.Fields

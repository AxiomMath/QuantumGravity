import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtWickReadings

noncomputable section

open Filter MeasureTheory
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral QG.Boson

namespace QG.Scalar.Binding.ReceiptCaughtWickReadings

/-- The upper error in the square reading from comparison on one bounded
test, using a fourth moment of the actual law. -/
theorem square_reading_le_of_clipped {Y : Type} [MeasurableSpace Y]
    (actual reference : Measure Y) [IsFiniteMeasure actual] [IsFiniteMeasure reference]
    {p : Y → ℝ} (hp : Measurable p) {B C ε : ℝ} (hB : 0 < B)
    (hFourth : Integrable (fun a => p a ^ (4 : ℕ)) actual)
    (hFourthBound : (∫ a, p a ^ (4 : ℕ) ∂actual) ≤ C)
    (hReference : Integrable (fun a => p a ^ (2 : ℕ)) reference)
    (hClipped : (∫ a, min (p a ^ (2 : ℕ)) B ∂actual) ≤
      (∫ a, min (p a ^ (2 : ℕ)) B ∂reference) + ε) :
    (∫ a, p a ^ (2 : ℕ) ∂actual) ≤ (∫ a, p a ^ (2 : ℕ) ∂reference) + ε + C / B := by
  let k := fun a => min (p a ^ (2 : ℕ)) B
  have hk : Measurable k := (hp.pow_const 2).min measurable_const
  have clippedInt (ν : Measure Y) [IsFiniteMeasure ν] : Integrable k ν :=
    (integrable_const B).mono' hk.aestronglyMeasurable (ae_of_all _ fun a => by
      change ‖min (p a ^ (2 : ℕ)) B‖ ≤ B
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hB.le)]
      exact min_le_right _ _)
  have hSecond : Integrable (fun a => p a ^ (2 : ℕ)) actual :=
    ((integrable_const (1 : ℝ)).add hFourth).mono'
      (hp.pow_const 2).aestronglyMeasurable (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change p a ^ 2 ≤ 1 + p a ^ 4
        nlinarith [sq_nonneg (p a ^ 2 - 1)])
  have hTail (a : Y) : p a ^ (2 : ℕ) - k a ≤ p a ^ (4 : ℕ) / B := by
    change p a ^ (2 : ℕ) - min (p a ^ (2 : ℕ)) B ≤ _
    by_cases h : p a ^ (2 : ℕ) ≤ B
    · rw [min_eq_left h, sub_self]
      positivity
    · rw [min_eq_right (le_of_not_ge h), le_div_iff₀ hB]
      have hm := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg (p a))
      nlinarith [mul_nonneg hB.le hB.le]
  have hGap := integral_mono_ae (hSecond.sub (clippedInt actual))
    (hFourth.div_const B) (ae_of_all _ hTail)
  change (∫ a, p a ^ (2 : ℕ) - k a ∂actual) ≤ (∫ a, p a ^ (4 : ℕ) / B ∂actual) at hGap
  rw [integral_sub hSecond (clippedInt actual), integral_div] at hGap
  have hComp : (∫ a, k a ∂reference) ≤ ∫ a, p a ^ (2 : ℕ) ∂reference :=
    integral_mono_ae (clippedInt reference) hReference (ae_of_all _ fun a => min_le_left (p a ^ 2) B)
  have hBound := div_le_div_of_nonneg_right hFourthBound hB.le
  change (∫ a, k a ∂actual) ≤ (∫ a, k a ∂reference) + ε at hClipped
  linarith

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics}

open ReceiptPrecursorChargeRate (occupationCoordinates)

/-- Bounded tests compare the Stone square to a reference second-moment
limit with the same fourth-moment error at every prefix. -/
theorem wick_prefix_square_bound_of_clipped (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (P : WickForm) (v : W.kit.H.E)
    (reference : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsFiniteMeasure (reference n)]
    {B C ε q : ℝ} (hB : 0 < B)
    (hFourth : ∀ n, Integrable (fun a => P.poly b n a ^ (4 : ℕ)) ((caughtCylinder W S b n).law v) ∧
      (∫ a, P.poly b n a ^ (4 : ℕ) ∂(caughtCylinder W S b n).law v) ≤ C)
    (hReference : ∀ n, Integrable (fun a => P.poly b n a ^ (2 : ℕ)) (reference n))
    (hClipped : ∀ n, (∫ a, min (P.poly b n a ^ (2 : ℕ)) B ∂(caughtCylinder W S b n).law v) ≤
      (∫ a, min (P.poly b n a ^ (2 : ℕ)) B ∂reference n) + ε)
    (hLimit : Tendsto (fun n => ∫ a, P.poly b n a ^ (2 : ℕ) ∂reference n) atTop (𝓝 q)) :
    ∃ w : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph (P.stoneSpectrum S b).operator (x.J.symm (occupationCoordinates W v i)) (w i)) ∧
      ‖w‖ ^ 2 ≤ q + ε + C / B := by
  obtain ⟨w, hw, ht⟩ := wick_prefix_square_limit W S b P v hFourth
  refine ⟨w, hw, le_of_tendsto_of_tendsto' ht ((hLimit.add
    (tendsto_const_nhds (x := ε))).add (tendsto_const_nhds (x := C / B))) ?_⟩
  intro n
  let := (caughtCylinder W S b n).finite v
  exact square_reading_le_of_clipped ((caughtCylinder W S b n).law v) (reference n)
    (P.measurable b n) hB (hFourth n).1 (hFourth n).2 (hReference n) (hClipped n)


end QG.Scalar.Binding.ReceiptCaughtWickReadings

import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp


/-- Group composition terms by total inverse order. -/
theorem flight_frame_triangle_product (z : ℂ) (n : ℕ) (H : ℕ → ℕ → ℕ → Op) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      z^(2*(i+j)) • (∑ r ∈ Finset.range (n-(i+j)), z^(2*r) • H i j r)) =
    ∑ r ∈ Finset.range n, z^(2*r) •
      (∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
        if i+j ≤ r then H i j (r-(i+j)) else 0) := by
  classical
  calc
    _ = ∑ a ∈ (Finset.range n).sigma (fun i =>
          (Finset.range n).sigma fun j => Finset.range (n - (i + j))),
          z ^ (2 * (a.1 + a.2.1 + a.2.2)) • H a.1 a.2.1 a.2.2 := by
      simp only [Finset.sum_sigma, Finset.smul_sum, smul_smul, Nat.mul_add, pow_add]
    _ = ∑ b ∈ (Finset.range n).sigma (fun r =>
          (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter fun p => p.1 + p.2 ≤ r),
          z ^ (2 * b.1) • H b.2.1 b.2.2 (b.1 - (b.2.1 + b.2.2)) := by
      refine Finset.sum_nbij'
        (fun a => ⟨a.1 + a.2.1 + a.2.2, a.1, a.2.1⟩)
        (fun b => ⟨b.2.1, b.2.2, b.1 - (b.2.1 + b.2.2)⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i, j, k⟩ ha
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          at ha ⊢
        omega
      · rintro ⟨r, i, j⟩ hb
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          at hb ⊢
        omega
      · rintro ⟨i, j, k⟩ _
        simp
      · rintro ⟨r, i, j⟩ hb
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          at hb
        have h : i + j + (r - (i + j)) = r := by omega
        simpa only using congrArg (fun s => (⟨s, (i, j)⟩ : Σ _ : ℕ, ℕ × ℕ)) h
      · rintro ⟨i, j, k⟩ _
        simp
    _ = _ := by
      simp only [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product, Finset.smul_sum,
        smul_ite_zero]

end QG.Scalar.Fields

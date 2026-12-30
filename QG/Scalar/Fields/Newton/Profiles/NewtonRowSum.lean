import QG.Scalar.Fields.Newton.Profiles.NewtonRowAssembly

/-! Reconstruction of the first-charge output with a summable row error. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel

namespace QG.Scalar.Fields

open Scattering (coarseRowTrialCharge)

set_option autoImplicit false

/-- A summable bound on the errors from the reference vector's row coordinates
gives the same total bound for the assembled first-charge output. -/
theorem newton_row_sum {H : Hilbert} (A : Spectral H Four)
    (F : QG.Scalar.Binding.FixedRowHilbertSum H) (hFixed : F.fixed = 1)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four) (q : ℕ → ℝ) (u w : H.E)
    (hEvents : ∀ (i : ℕ) U, MeasurableSet U →
      F.coordinates (A.P U u) (some i) =
        (R (some i)).P (coarseRowTrialCharge q i ⁻¹' U) (F.coordinates u (some i)))
    (g : ℕ → ℝ) (hg : Summable g) (N : ℝ)
    (hRows : ∀ i : ℕ, ∃ z : (F.block (some i)).E,
      Graph ((R (some i)).mult fun p => ((coarseRowTrialCharge q i p).1 : ℂ))
        (F.coordinates u (some i)) z ∧ ‖z.val - F.row i w‖ ≤ g i * N) :
    ∃ y, Graph (A.mult fun p => (p.1 : ℂ)) u y ∧ ‖y - w‖ ≤ (∑' i, g i) * N := by
  choose z hGraph hBound using hRows
  let err (i : ℕ) : H.E := (z i).val - F.row i w
  have hNorm : Summable (fun i => ‖err i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg (err i)) hBound (hg.mul_right N)
  have hSupported (j : ℕ) : ∃ v : H.E, F.row j v = err j := by
    obtain ⟨v, hv⟩ := (z j).property
    change F.row j v = (z j).val at hv
    refine ⟨v - w, ?_⟩
    rw [map_sub, hv]
  let y := w + ∑' j, err j
  have hCoord (i : ℕ) : F.coordinates y (some i) = z i := by
    obtain ⟨v, hv⟩ := hSupported i
    have hOwn : F.row i (err i) = err i := by
      rw [← hv]
      exact DFunLike.congr_fun (F.rowProjection i).isIdempotentElem.eq v
    have hSingle : HasSum (fun j => F.row i (err j)) (F.row i (err i)) := by
      apply hasSum_single i
      intro j hj
      obtain ⟨v', hv'⟩ := hSupported j
      rw [← hv']
      change (F.row i * F.row j) v' = 0
      rw [F.apart (Ne.symm hj), zero_apply]
    have hSum : F.row i (∑' j, err j) = err i :=
      ((hNorm.of_norm.hasSum.mapL (F.row i)).unique hSingle).trans hOwn
    apply Subtype.ext
    rw [F.coordinates_some]
    change F.row i (w + ∑' j, err j) = (z i).val
    rw [map_add, hSum]
    exact add_sub_cancel _ _
  refine ⟨y, newton_row_assembly A F hFixed R q u y hEvents (fun i => hCoord i ▸ hGraph i), ?_⟩
  calc
    ‖y - w‖ = ‖∑' i, err i‖ := by
      change ‖w + (∑' i, err i) - w‖ = _
      rw [add_sub_cancel_left]
    _ ≤ ∑' i, ‖err i‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' i, g i * N := hNorm.tsum_le_tsum hBound (hg.mul_right N)
    _ = (∑' i, g i) * N := tsum_mul_right

end QG.Scalar.Fields

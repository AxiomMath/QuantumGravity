import QG.Scalar.Geometry.Flow.Duhamel

/-! A common smooth energy representative for signed integrals in the
weighted Fourier coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

private def lowerToZero : ℕ → Phase →L[ℝ] Phase
  | 0 => ContinuousLinearMap.id ℝ Phase
  | m + 1 => lowerToZero m ∘L scaleBase

private theorem lowerToZero_coordinates {a : Amp} {m : ℕ} (ha : X m a) :
    lowerToZero m (coordinates m a) = coordinates 0 a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change lowerToZero m (scaleBase (coordinates (m + 1) a)) = _
    rw [← coordinates_lower ha]
    exact ih (QG.Scalar.Geometry.lower_X (Nat.le_succ m) ha).1

/-- The sign and the time bounds are the same at every weighted order. -/
theorem smooth_phase_integral {f : ℝ → Amp} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, SmoothEnergy (f t))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ f) (uIcc a b)) :
    ∃ v : Amp, SmoothEnergy v ∧
      ∀ m, coordinates m v = ∫ t in a..b, coordinates m (f t) := by
  let p (m : ℕ) := ∫ t in a..b, coordinates m (f t)
  have hreal (m : ℕ) : ∃ v : Amp, X m v ∧ coordinates m v = p m := by
    apply freeSpace_realize_order
    have he : freeProjection (p m) = p m := by
      change freeProjection (∫ t in a..b, (coordinates m ∘ f) t) = _
      rw [← freeProjection.intervalIntegral_comp_comm ((hc m).intervalIntegrable)]
      exact intervalIntegral.integral_congr fun t ht =>
        freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order (hf t ht m))
    rw [← he]
    exact freeProjection_mem _
  choose v hv using hreal
  have h0 (m : ℕ) : coordinates 0 (v m) = coordinates 0 (v 0) := by
    rw [← lowerToZero_coordinates (hv m).1, (hv m).2, (hv 0).2]
    change lowerToZero m (∫ t in a..b, (coordinates m ∘ f) t) = _
    rw [← (lowerToZero m).intervalIntegral_comp_comm ((hc m).intervalIntegrable)]
    exact intervalIntegral.integral_congr fun t ht => lowerToZero_coordinates (hf t ht m)
  have he (m : ℕ) : v m =ᵐ[volume] v 0 :=
    Canonical.SmallBranch.ae_eq_of_coordinates_eq (QG.Scalar.Geometry.lower_X (Nat.zero_le m) (hv m).1).1
      (hv 0).1 (h0 m)
  have hS (m : ℕ) : X m (v 0) := x_of_ae (hv m).1 (he m)
  exact ⟨v 0, hS, fun m =>
    (Canonical.SmallBranch.coordinates_congr (hv m).1 (hS m) (he m)).symm.trans (hv m).2⟩

end QG.Scalar.Fields

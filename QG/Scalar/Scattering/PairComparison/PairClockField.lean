import QG.Scalar.Scattering.LowerClock.FieldBaseSlots
import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! Field transport for the bounded compression of the original pair prescription. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical

open private fieldBaseOriginalMark from QG.Scalar.Scattering.LowerClock.FieldBaseSlots
open private lowerClock_pairSlot_bound lowerClock_markSlot_bound
  lowerClock_cutSlot_swapped lowerClock_zeroSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The unadjusted pair and the original mark with its adjoint supply all the slot bounds. -/
theorem fieldPairSlots (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    {D : ℝ} (_hD : 0 ≤ D) : FieldSlotBounds p (prescribedBlock A c false) D := by
  intro m l n
  by_cases h₂₂ : m = 0 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h₂₂
    have hm := measurable_pairKernel A c false
    have hs := pairFibreSchurBound_of_energy_normalized
      (pairFibreSchurBound_energyNormalized A c false D)
    have h (i j : Spins 2) := pairWeightedMarginals_of_fibreSchur p _ hm hs i j
    choose C L hCL using h
    exact ⟨fun i j => Real.sqrt (C i j) * Real.sqrt (L i j), fun i j =>
      lowerClock_pairSlot_bound p _ hm D n i j (hCL i j)⟩
  obtain ⟨R, hR, hmark⟩ := fieldBaseOriginalMark p A hA D
  by_cases h₂₃ : m = 0 ∧ l = 1
  · obtain ⟨rfl, rfl⟩ := h₂₃
    rw [show prescribedBlock A c false 2 3 = marked A c false by simp [prescribedBlock]]
    exact ⟨fun _ _ => R, fun i j =>
      lowerClock_markSlot_bound p (marked A c false) D n i j hR (hmark i j)⟩
  by_cases h₃₂ : m = 1 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h₃₂
    rw [show prescribedBlock A c false 3 2 = fun q k j i => conj (marked A c false k q i j) by
      funext q k j i
      simp [prescribedBlock]]
    exact ⟨fun _ _ => R, fun i j =>
      lowerClock_cutSlot_swapped p (m := 0) (l := 1) (marked A c false) D j i
        (lowerClock_markSlot_bound p (marked A c false) D n j i hR (hmark j i))⟩
  have hZero : prescribedBlock A c false (2 + m) (2 + l) = 0 := by
    simp (disch := omega) only [prescribedBlock, Bool.false_eq_true, ite_false]
  rw [hZero]
  exact ⟨fun _ _ => 0, lowerClock_zeroSlot_bound p m l n D⟩

/-- The pair compression transports split field families at either time end. -/
theorem fieldPairCompression (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (ϑ : LogMass.Cutoff) {D : ℝ} (hD : 0 ≤ D) (N : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (pairCompression p A hA D N) := by
  apply ((fieldPairSlots p A hA hD).core ϑ N out).action
  intro u v
  let C := collisionCompressionCut x D N
  change ⟪v, C (pairLiftCoreOperator p A hA (compressionInput x D N u))⟫_ℂ = _
  rw [← C.adjoint_inner_left,
    show C.adjoint = C from (collisionCompressionCut_selfAdjoint x D N).adjoint_eq]
  exact pairLiftCoreOperator_inner p A hA (compressionInput x D N u) (compressionInput x D N v)

end QG.Scalar.Scattering

import QG.Scalar.Laboratory.Paths.PathPhysicalRotation
import QG.Scalar.Laboratory.Resets.SelectedResetJoined

/-! Agreement on the coordinate subgroups gives agreement on every joint
Weyl when both representations use the same midpoint phase. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Witness Recognition Oscillator Approximation

open private selectedFieldIndex selectedFieldIndex_apply selectFieldCoordinates_read
  from QG.Scalar.Laboratory.Resets.SelectedResetRotation
open private pathCoordinates pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket

private theorem pathCoordinates_single (i : Paths.Slot) (t : ℝ) :
    pathCoordinates (Pi.single i t) = t • EuclideanSpace.basisFun (Fin 4) ℝ (pathSlotIndex.symm i) := by
  apply PiLp.ext
  intro j
  simp only [pathCoordinates, WithLp.ofLp_toLp, Function.comp_apply, Pi.single_apply,
    PiLp.smul_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hj : j = pathSlotIndex.symm i
  · simp [hj]
  · have hNe : pathSlotIndex j ≠ i := by
      intro h
      exact hj (pathSlotIndex.apply_eq_iff_eq.mp (h.trans (pathSlotIndex.apply_symm_apply i).symm))
    simp [hj, hNe]

private theorem selectFieldCoordinates_single {n : ℕ} (i : Fin 4 ↪ Fin n) (j : Fin 4) (t : ℝ) :
    selectFieldCoordinates i (joinCoord (t • EuclideanSpace.basisFun (Fin 4) ℝ j) 0) =
      t • EuclideanSpace.basisFun (Fin n) ℝ (i j) := by
  apply PiLp.ext
  intro k
  obtain ⟨a, rfl⟩ := (selectedFieldIndex i).surjective k
  simp only [selectFieldCoordinates_read, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, PiLp.single_apply]
  cases a using Fin.addCases with
  | left a =>
    simp only [joinCoord_left, selectedFieldIndex_apply, PiLp.smul_apply, PiLp.single_apply]
    simp [i.injective.eq_iff]
  | right a =>
    rw [joinCoord_right]
    have h : i j ≠ selectedFieldIndex i (Fin.natAdd 4 a) := by
      rw [← selectedFieldIndex_apply i j, (selectedFieldIndex i).injective.ne_iff]
      intro hj
      have hval := congrArg Fin.val hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [Ne.symm h]


private theorem axisSum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (∑ i, Pi.single i (a i)) = a := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Two Weyl families whose product laws have the same nonzero phase agree
on all labels if they agree on the indicated one-parameter axes. -/
theorem pathWeyl_eq_of_axes {H : Hilbert} (A B : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) → Op H)
    (g : ((Paths.Slot → ℝ) × (Paths.Slot → ℝ)) → ((Paths.Slot → ℝ) × (Paths.Slot → ℝ)) → ℂ)
    (h0 : A 0 = B 0) (hg : ∀ a b, g a b ≠ 0)
    (hA : ∀ a b, A a * A b = g a b • A (a+b))
    (hB : ∀ a b, B a * B b = g a b • B (a+b))
    (hp : ∀ i t, A (Pi.single i t, 0) = B (Pi.single i t, 0))
    (hq : ∀ i t, A (0, Pi.single i t) = B (0, Pi.single i t)) :
    A = B := by
  let D : AddSubmonoid ((Paths.Slot → ℝ) × (Paths.Slot → ℝ)) := {
    carrier := {v | A v = B v}
    zero_mem' := h0
    add_mem' {u v} hu hv := by
      change A u = B u at hu
      change A v = B v at hv
      change A (u+v) = B (u+v)
      apply smul_right_injective (Op H) (hg u v)
      change g u v • A (u+v) = g u v • B (u+v)
      rw [← hA u v, ← hB u v, hu, hv] }
  funext v
  rcases v with ⟨a,b⟩
  change (a,b) ∈ D
  have hsumA : (∑ i, (Pi.single i (a i), (0 : Paths.Slot → ℝ))) = (a,0) := by
    apply Prod.ext
    · change AddMonoidHom.fst _ _ (∑ i, (Pi.single i (a i), (0 : Paths.Slot → ℝ))) = _
      rw [map_sum]
      change (∑ i, Pi.single i (a i)) = a
      exact axisSum a
    · change AddMonoidHom.snd _ _ (∑ i, (Pi.single i (a i), (0 : Paths.Slot → ℝ))) = _
      rw [map_sum]
      simp
  have hsumB : (∑ i, ((0 : Paths.Slot → ℝ), Pi.single i (b i))) = (0,b) := by
    apply Prod.ext
    · change AddMonoidHom.fst _ _ (∑ i, ((0 : Paths.Slot → ℝ), Pi.single i (b i))) = _
      rw [map_sum]
      simp
    · change AddMonoidHom.snd _ _ (∑ i, ((0 : Paths.Slot → ℝ), Pi.single i (b i))) = _
      rw [map_sum]
      change (∑ i, Pi.single i (b i)) = b
      exact axisSum b
  have ha : (a,0) ∈ D := hsumA ▸ D.sum_mem (fun i _ => hp i (a i))
  have hb : (0,b) ∈ D := hsumB ▸ D.sum_mem (fun i _ => hq i (b i))
  have h := D.add_mem ha hb
  simpa using h

end QG.Scalar.Laboratory

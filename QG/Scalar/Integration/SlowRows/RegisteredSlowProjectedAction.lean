import QG.Scalar.Integration.SlowRows.RegisteredSlowProductAction
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactLow
import QG.Scalar.Integration.SlowRows.RegisteredSlowJoinSymmetry
import QG.Scalar.Integration.SlowRows.RegisteredSlowSymmetryFlight
import QG.Scalar.Integration.SlowRows.RegisteredSlowSymmetryPrice
import QG.Scalar.Integration.SlowRows.RegisteredSlowAnnularEvents

/-! Physical averaging of a finite prefix, followed by sharp annular
compression. The complex scalar is inside the mate projection. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Fields Boson Scattering
open Scattering.RadialRegistration (base)
open private slow_price_symmetry_compression from QG.Scalar.Integration.SlowRows.RegisteredSlowSymmetryPrice

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_symmetry_total (T : Op completedHilbert) (d : ℕ) :
    wickVertexDyadic_physicalSymmetry completedSectors T * particleCut completedSectors d =
      wickVertexDyadic_physicalSymmetry completedSectors (T * particleCut completedSectors d) := by
  let N := ShellObservable.number.spectral completedSectors
  have h : N.P univ * (wickVertexDyadic_physicalSymmetry completedSectors T *
      particleCut completedSectors d) =
      wickVertexDyadic_physicalSymmetry completedSectors (N.P univ * (T * particleCut completedSectors d)) :=
    wickVertexDyadic_physicalSymmetry_compression completedSectors ShellObservable.number
      ShellObservable.number MeasurableSet.univ measurableSet_Iic
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) T
  rw [N.unit, one_mul, one_mul] at h
  exact h

private theorem slow_projected_prefix (c : Constants) (X : Op completedHilbert)
    {d L : ℕ} (hL : (d+3)*d+3 ≤ L)
    (hJoin : SlowJoinRule (base c) completedSectors L X)
    (hLow : (∀ r u, u ∈ orderedLow completedSectors r → X u ∈ orderedLow completedSectors (r+3)) ∧
      X completedSectors.vac = 0 ∧ ∀ u, orderedCount completedSectors 0 (X u) = 0)
    (hFlight : ∀ t v, X (fieldFlight (base c) t v) = fieldFlight (base c) t (X v))
    (z : ℂ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
      (wickVertexDyadic_physicalSymmetry completedSectors (z • X) * particleCut completedSectors d) := by
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  have hFly : ∀ t v, (z • X) (fieldFlight (base c) t v) = fieldFlight (base c) t ((z • X) v) := by
    intro t v
    exact (congrArg (fun w : (base c).H.E => z • w) (hFlight t v)).trans
      ((fieldFlight (base c) t).map_smul z (X v)).symm
  obtain ⟨hB, hV, hZ⟩ := slow_contact_prefix_symmetry_low completedSectors (z • X)
    (fun r u hu => (orderedLow completedSectors (r+3)).smul_mem z (hLow.1 r u hu))
    (by rw [smul_apply, hLow.2.1, smul_zero])
    (fun u => by rw [smul_apply, map_smul, hLow.2.2, smul_zero])
  have hZJoin := @SlowJoinRule.smul c (base c) completedSectors L X hJoin z
  have hSym := @SlowJoinRule.symmetry c (base c) completedSectors L (z • X) hZJoin hF
  have hComm := @slow_symmetry_flight c (base c) completedSectors hF (z • X) hFly
  exact @SlowJoinRule.prefix c (wickVertexDyadic_physicalSymmetry completedSectors (z • X)) L d
    hSym hL hB hV hZ hComm out

/-- The projection can be evaluated on the total prefix before using
the sharp input and output annular supports in either orientation. -/
theorem slow_projected_action (c : Constants) (lo hi : ℝ) (k m n : ℕ)
    (X Y : Op completedHilbert) {d L : ℕ} (hL : (d+3)*d+3 ≤ L)
    (hJoin : SlowJoinRule (base c) completedSectors L X)
    (hLow : (∀ r u, u ∈ orderedLow completedSectors r → X u ∈ orderedLow completedSectors (r+3)) ∧
      X completedSectors.vac = 0 ∧ ∀ u, orderedCount completedSectors 0 (X u) = 0)
    (hFlight : ∀ t v, X (fieldFlight (base c) t v) = fieldFlight (base c) t (X v))
    (hCut : let P (j : ℕ) := (slowAnnularCount c lo hi k).P {(j : ℝ)}
      Y * particleCut completedSectors d = P m * X * P n * particleCut completedSectors d)
    (z : ℂ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
      (wickVertexDyadic_physicalSymmetry completedSectors (z • Y) * particleCut completedSectors d) := by
  let P (j : ℕ) := (slowAnnularCount c lo hi k).P {(j : ℝ)}
  have hComm : Commute (P n) (particleCut completedSectors d) :=
    slow_annular_number c lo hi k (measurableSet_singleton _) d
  have hSym : P m * (wickVertexDyadic_physicalSymmetry completedSectors (z • X) * P n) =
      wickVertexDyadic_physicalSymmetry completedSectors (P m * ((z • X) * P n)) :=
    slow_price_symmetry_compression c lo hi k (measurableSet_singleton _) (measurableSet_singleton _) _
  have hXY : (z • Y) * particleCut completedSectors d =
      P m * ((z • X) * P n) * particleCut completedSectors d := by
    dsimp only at hCut
    rw [smul_mul_assoc, hCut, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc (P m) X]
  have he : wickVertexDyadic_physicalSymmetry completedSectors (z • Y) *
      particleCut completedSectors d = P m *
        ((wickVertexDyadic_physicalSymmetry completedSectors (z • X) *
          particleCut completedSectors d) * P n) := by
    rw [slow_symmetry_total, hXY, ← slow_symmetry_total, ← hSym, mul_assoc, mul_assoc, hComm.eq,
      ← mul_assoc _ (particleCut completedSectors d)]
  apply (congrArg (fun A : Op completedHilbert =>
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) A) he).mpr
  exact (slow_annular_group c lo hi k (measurableSet_singleton _) out).comp
    ((slow_projected_prefix c X hL hJoin hLow hFlight z out).comp
      (slow_annular_field c lo hi k (measurableSet_singleton _) out))

end QG.Scalar.Integration.RegisteredSplitting

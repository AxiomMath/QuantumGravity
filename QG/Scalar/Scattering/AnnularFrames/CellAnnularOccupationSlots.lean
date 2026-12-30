import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationSplit

/-! Appending ordered active slots, for both momenta and spin labels. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

open private appendMomentum from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

private def activeFirstIndex (a n : ℕ) : Fin (2+a) ⊕ Fin n ≃ Fin (2+(a+n)) :=
  finSumFinEquiv.trans (finCongr (Nat.add_assoc 2 a n))

/-- The concatenation in which the given active slots come first. -/
def occupationSlotEquiv (a n : ℕ) (V : Type*) [MeasurableSpace V] :
    ((Fin n → V) × (Fin (2+a) → V)) ≃ᵐ (Fin (2+(a+n)) → V) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2+a) ⊕ Fin n => V)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => V) (activeFirstIndex a n)))

theorem occupationSlotEquiv_apply (a n : ℕ) {V : Type*} [MeasurableSpace V]
    (z : (Fin n → V) × (Fin (2+a) → V)) :
    occupationSlotEquiv a n V z = appendMomentum a n z.2 z.1 := by
  funext i
  obtain ⟨j, rfl⟩ := (activeFirstIndex a n).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ => V) (activeFirstIndex a n)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2+a) ⊕ Fin n => V)).symm (z.2, z.1))
    (activeFirstIndex a n j) =
      Fin.append z.2 z.1 (Fin.cast (Nat.add_assoc 2 a n).symm (activeFirstIndex a n j))
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have hc : Fin.cast (Nat.add_assoc 2 a n).symm (activeFirstIndex a n j) = finSumFinEquiv j :=
    (finCongr (Nat.add_assoc 2 a n)).symm_apply_apply (finSumFinEquiv j)
  rw [hc]
  cases j <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

theorem occupationSlotEquiv_measurePreserving (a n : ℕ) (P : Four) :
    MeasurePreserving (occupationSlotEquiv a n Space3) (occupationSplitMeasure a n P)
      (occupationFibreMeasure (a+n) P) := by
  have h : ⇑(occupationSlotEquiv a n Space3) = occupationSplitAppend a n :=
    funext (occupationSlotEquiv_apply a n)
  rw [h]
  exact occupationSplitAppend_measurePreserving a n P

local instance : MeasurableSpace Component := ⊤
local instance : MeasurableSingletonClass Component := ⟨fun _ => trivial⟩

/-- Splitting off the spectator spin labels preserves the literal counting weights. -/
theorem occupationSpinSlots_measurePreserving (a n : ℕ) :
    MeasurePreserving (occupationSlotEquiv a n Component)
      ((Measure.count : Measure (Spins n)).prod (Measure.count : Measure (Spins (2+a))))
      (Measure.count : Measure (Spins (2+(a+n)))) := by
  let e := occupationSlotEquiv a n Component
  refine ⟨e.measurable, Measure.ext_of_singleton fun z => ?_⟩
  rw [Measure.map_apply e.measurable (measurableSet_singleton z)]
  have hz : e ⁻¹' {z} = {e.symm z} := by
    ext p
    change e p = z ↔ p = e.symm z
    exact e.toEquiv.eq_symm_apply.symm
  rw [hz, ← Set.singleton_prod_singleton, Measure.prod_prod]
  simp

end QG.Scalar.Scattering.AnnularFrame

import QG.Scalar.BlackHoles.Records.Memory.Units
import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates

/-! Factor a logical matrix unit into the ordered units on individual bands. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.RecordTape QG.Recognition QG.Spectral
open QG.Scalar.Records (ket_inner mu_ket)

set_option autoImplicit false

variable {ι α : Type} [Fintype ι] [Fintype α] {n : ℕ}

def stationLogicalUnit (e : ι ≃ (Fin n → α)) (j : Fin n) (a b : α) : Op (Register ι) :=
  ∑ i : ι, ⟪ket (e i j), ket b⟫_ℂ • mu (e.symm (Function.update (e i) j a)) i

theorem stationLogicalUnit_apply (e : ι ≃ (Fin n → α)) (j : Fin n) (a b : α) (i : ι) :
    stationLogicalUnit e j a b (ket i) =
      if e i j = b then ket (e.symm (Function.update (e i) j a)) else 0 := by
  unfold stationLogicalUnit
  rw [sum_apply, Finset.sum_eq_single i]
  · rw [smul_apply, mu_ket, ite_eq_left rfl, ket_inner]
    split <;> simp
  · intro k _ hk
    rw [smul_apply, mu_ket, ite_eq_right hk, smul_zero]
  · simp

private theorem stationLogicalUnits_list (e : ι ≃ (Fin n → α)) (i h k : ι)
    (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun j => stationLogicalUnit e j (e i j) (e h j)).prod (ket k) =
      if ∀ j ∈ l, e k j = e h j then
        ket (e.symm (fun j => if j ∈ l then e i j else e k j)) else 0 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl]
    by_cases hTail : ∀ j ∈ l, e k j = e h j
    · rw [ite_eq_left hTail, stationLogicalUnit_apply, e.apply_symm_apply]
      simp only [hr, ite_false]
      by_cases hHead : e k r = e h r
      · have hAll : ∀ q ∈ r :: l, e k q = e h q := List.forall_mem_cons.mpr ⟨hHead,hTail⟩
        rw [ite_eq_left hHead, ite_eq_left hAll]
        apply congrArg (fun word => ket (e.symm word))
        funext q
        by_cases hq : q = r
        · subst q
          simp
        · simp [hq]
      · have hAll : ¬∀ q ∈ r :: l, e k q = e h q := fun hAll => hHead (List.forall_mem_cons.mp hAll).1
        rw [ite_eq_right hHead, ite_eq_right hAll]
    · rw [ite_eq_right hTail, map_zero]
      exact (ite_eq_right (fun hAll => hTail fun j hj => hAll j (List.mem_cons_of_mem _ hj))).symm

theorem stationLogicalUnits (e : ι ≃ (Fin n → α)) (i h : ι) :
    ((Finset.univ : Finset (Fin n)).toList.map fun j =>
      stationLogicalUnit e j (e i j) (e h j)).prod = mu i h := by
  apply onTotal (basisTotal (stationRegisterBasis ι))
  intro k
  rw [stationRegisterBasis_ket, stationLogicalUnits_list e i h k _
    (Finset.nodup_toList _), mu_ket]
  simp only [Finset.mem_toList, Finset.mem_univ, true_implies, ite_true, e.symm_apply_apply]
  have he : (∀ j, e k j = e h j) ↔ h = k :=
    ⟨fun eq => (e.injective (funext eq)).symm, fun eq => by subst k; intro j; rfl⟩
  exact if_congr he rfl rfl

end QG.Scalar.Measurements.Stations

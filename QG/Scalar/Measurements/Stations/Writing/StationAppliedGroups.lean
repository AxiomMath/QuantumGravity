import QG.Scalar.Measurements.Stations.Writing.StationAppliedLetterRange
import QG.Scalar.Measurements.Stations.Writing.StationAppliedLetter
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-! Writer-group projections and their behavior on arbitrary laboratory splits. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem stationAppliedGroups {N : ℕ} (k : Scale N) (d : Fin k.s → Unit) :
    let H := StationEquipment k.Ports (Key k) (Fin k.s) Unit
    let B := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit
    let a := k.level
    ∃ (Q : Fin k.s → Op H) (P : k.Ports → Op H) (F : Key k → Op H),
      (∀ i, (Q i).adjoint = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, Commute (Q i) (Q j)) ∧
      (∀ i b, Q i (stationLetterWord (Key := Key k) d a b) = stationLetterWord d a b) ∧
      (∀ v : H.E, (∀ i, Q i v = v) →
        ∃ z : k.Codewords → ℂ, v = ∑ b, z b • stationLetterWord (Key := Key k) d a b) ∧
      (∀ i (m : k.Ports → ℕ) (y : Key k → Bool) (s : Fin k.s → Unit),
        P i (B ((m,y),s)) =
          if m i = a then B ((m,y),s)
          else if m i = 0 ∨ m i = 2*a then
            (1/2:ℂ) • (B ((Function.update m i 0,y),s) + B ((Function.update m i (2*a),y),s))
          else 0) ∧
      (∀ j (m : k.Ports → ℕ) (y : Key k → Bool) (s : Fin k.s → Unit),
        F j (B ((m,y),s)) = if y j then B ((m,y),s) else 0) ∧
      ∀ (i : Fin k.s) (I J : Hilbert) (R : Split H I J) (X : Op J),
        (∀ p : k.Ports, p.2.1 = i → Commute X (R.left.pull (P p))) →
        (∀ j : Key k, j.1 = i → Commute X (R.left.pull (F j))) →
        Commute X (R.left.pull (Q i)) := by
  intro H B a
  have ha : 0 < a := by dsimp only [a]; have h := k.large; omega
  obtain ⟨P, hPProj, hPComm, hPBasis, hPWord⟩ :=
    stationAppliedLetter (ι := k.Ports) (K := Key k) (G := Fin k.s) (D := Unit) ha
  have hDec :
      (fun p q : k.Ports => Classical.propDecidable (p = q)) =
        (inferInstance : DecidableEq k.Ports) := Subsingleton.elim _ _
  have hSite (i : k.Ports) (m : k.Ports → ℕ) (y : Key k → Bool) (s : Fin k.s → Unit) :
      P i (B ((m,y),s)) =
        if m i = a then B ((m,y),s)
        else if m i = 0 ∨ m i = 2*a then
          (1/2:ℂ) • (B ((Function.update m i 0,y),s) + B ((Function.update m i (2*a),y),s))
        else 0 := by
    have h := hPBasis i m y s
    rw [hDec] at h
    exact h
  let F (j : Key k) : Op H :=
    stationColumnProjection (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit)
      {q | q.2 j = true}
  have hFBasis (j : Key k) (m : k.Ports → ℕ) (y : Key k → Bool) (s : Fin k.s → Unit) :
      F j (B ((m,y),s)) = if y j then B ((m,y),s) else 0 := by
    change F j (stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((m,y),s)) = _
    rw [← stationEquipmentColumns_ket (m,y) s]
    have hProj := stationColumnProjection_apply
      (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit) {q | q.2 j = true} (m,y) (ket s)
    cases hy : y j <;> simpa only [Set.mem_ofPred_eq, hy, Bool.false_eq_true, ite_true, ite_false] using hProj
  have hFProj (j : Key k) : (F j).adjoint = F j ∧ F j * F j = F j := by
    refine ⟨(stationColumnProjection_selfAdjoint
      (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit) {q | q.2 j = true}).adjoint_eq, ?_⟩
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    cases hy : y j <;> simp [hFBasis, hy]
  have hFF (j j' : Key k) : Commute (F j) (F j') := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    cases hy : y j <;> cases hy' : y j' <;> simp [hFBasis, hy, hy']
  have hPF (p : k.Ports) (j : Key k) : Commute (P p) (F j) := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    cases hy : y j <;> by_cases hA : m p = a <;>
      by_cases hSide : m p = 0 ∨ m p = 2*a <;> simp [hSite, hFBasis, hy, hA, hSide]
  have hFWord (j : Key k) (b : k.Codewords) :
      F j (stationLetterWord (Key := Key k) d a b) = stationLetterWord d a b := by
    simp only [stationLetterWord, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro r _
    apply congrArg (fun v : H.E => stationLetterWeight a b r • v)
    change F j (B ((stationLetterNumber a r,fun _ => true),d)) =
      B ((stationLetterNumber a r,fun _ => true),d)
    exact (hFBasis j _ _ _).trans (ite_eq_left rfl)
  let tag := k.Ports ⊕ Key k
  let group : tag → Fin k.s := Sum.elim (fun p => p.2.1) (fun j => j.1)
  let As : tag → Op H := Sum.elim P F
  let members (i : Fin k.s) : List tag := (Finset.univ.filter (fun t => group t = i)).toList
  let Q (i : Fin k.s) : Op H := ((members i).map As).prod
  have hMember (i : Fin k.s) (t : tag) : t ∈ members i ↔ group t = i := by simp [members]
  have hAsProj (t : tag) : star (As t) = As t ∧ As t * As t = As t := by
    cases t with
    | inl p => exact hPProj p
    | inr j => exact hFProj j
  have hAsComm (t u : tag) : Commute (As t) (As u) := by
    cases t <;> cases u
    · exact hPComm _ _
    · exact hPF _ _
    · exact (hPF _ _).symm
    · exact hFF _ _
  have hTailComm (t : tag) (l : List tag) : Commute (As t) (l.map As).prod := by
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hA
    exact hAsComm t u
  have hProdProj (l : List tag) :
      star (l.map As).prod = (l.map As).prod ∧ (l.map As).prod * (l.map As).prod = (l.map As).prod := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons]
      constructor
      · rw [star_mul, ih.1, (hAsProj t).1, (hTailComm t l).symm.eq]
      · rw [(hTailComm t l).symm.mul_mul_mul_comm, (hAsProj t).2, ih.2]
  have hQComm (i j : Fin k.s) : Commute (Q i) (Q j) := by
    apply Commute.list_prod_left
    intro A hA
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hA
    exact hTailComm t (members j)
  have hProdFix (l : List tag) (v : H.E) (hf : ∀ t ∈ l, As t v = v) :
      (l.map As).prod v = v := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [ih (fun u hu => hf u (List.mem_cons_of_mem _ hu)), hf t List.mem_cons_self]
  have hAbsorb (l : List tag) (t : tag) (ht : t ∈ l) :
      As t * (l.map As).prod = (l.map As).prod := by
    induction l with
    | nil => simp at ht
    | cons u l ih =>
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [← mul_assoc, (hAsProj t).2]
      · rw [← mul_assoc, (hAsComm t u).eq, mul_assoc, ih ht]
  refine ⟨Q, P, F, fun i => hProdProj (members i), hQComm, ?_, ?_, hSite, hFBasis, ?_⟩
  · intro i b
    apply hProdFix
    intro t _
    cases t with
    | inl p => exact hPWord p d b
    | inr j => exact hFWord j b
  · intro v hf
    have hFix (t : tag) : As t v = v := by
      have h := hAbsorb (members (group t)) t ((hMember _ _).mpr rfl)
      change As t * Q (group t) = Q (group t) at h
      simpa only [mul_apply_eq_comp, hf] using DFunLike.congr_fun h v
    have hSupport (m : k.Ports → ℕ) (y : Key k → Bool) (s : Fin k.s → Unit)
        (hLabel : ¬ (y = (fun _ => true) ∧ s = d)) : ⟪B ((m,y),s),v⟫_ℂ = 0 := by
      have hs : s = d := Subsingleton.elim s d
      have hy : y ≠ (fun _ => true) := fun hy => hLabel ⟨hy,hs⟩
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      have hFalse : y j = false := by simpa using hj
      have hFixFlag : F j v = v := hFix (Sum.inr j)
      calc
        ⟪B ((m,y),s),v⟫_ℂ = ⟪B ((m,y),s),F j v⟫_ℂ := by rw [hFixFlag]
        _ = ⟪F j (B ((m,y),s)),v⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, (hFProj j).1]
        _ = 0 := by simp [hFBasis, hFalse]
    have hRange := stationAppliedLetterRange ha d P (fun p => (hPProj p).1) hPBasis v
      (fun p => hFix (Sum.inl p)) hSupport
    rw [hDec] at hRange
    exact hRange
  · intro i I J R X hXP hXF
    let lift : Op H →* Op J :=
      { toFun := R.left.pull
        map_one' := R.left.total
        map_mul' := by
          intro A B
          apply onTotal (pairTotal R)
          rintro ⟨v,w⟩
          simp only [mul_apply_eq_comp, R.first] }
    change Commute X (lift ((members i).map As).prod)
    rw [map_list_prod, List.map_map]
    apply Commute.list_prod_right
    intro C hC
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hC
    have hGroup := (hMember i t).mp ht
    cases t with
    | inl p => exact hXP p hGroup
    | inr j => exact hXF j hGroup

end QG.Scalar.Measurements.Stations

import QG.Scalar.Measurements.Stations.Recovery.StationEncodedWords
import QG.Scalar.Measurements.Stations.Writing.StationBattery
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
import QG.Scalar.Measurements.Stations.Writing.StationFlagLevels

/-! One-site letter projections on the full equipment. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {ι K G D : Type} [Fintype ι] [Fintype K] [Fintype G] [Fintype D]

private def letterSitePerm {α : Type} (i : ι) (e : Equiv.Perm α) : Equiv.Perm (ι → α) :=
  Equiv.piCongrRight (fun j => if j = i then e else Equiv.refl α)

omit [Fintype ι] in
private theorem letterSitePerm_apply {α : Type} (i j : ι) (e : Equiv.Perm α) (m : ι → α) :
    letterSitePerm i e m j = if j = i then e (m j) else m j := by
  by_cases h : j = i <;> simp [letterSitePerm, Equiv.piCongrRight, h]

omit [Fintype ι] in
private theorem letterSitePerm_update {α : Type} (i : ι) (e : Equiv.Perm α) (m : ι → α) :
    letterSitePerm i e m = Function.update m i (e (m i)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [letterSitePerm_apply]
  · simp [letterSitePerm_apply, h]

theorem stationAppliedLetter {a : ℕ} (ha : 0 < a) :
    let H := StationEquipment ι K G D
    let B := stationEquipmentBasis ι K G D
    ∃ P : ι → Op H,
      (∀ i, (P i).adjoint = P i ∧ P i * P i = P i) ∧
      (∀ i j, Commute (P i) (P j)) ∧
      (∀ i (m : ι → ℕ) (y : K → Bool) (s : G → D),
        P i (B ((m,y),s)) =
          if m i = a then B ((m,y),s)
          else if m i = 0 ∨ m i = 2*a then
            (1/2:ℂ) • (B ((Function.update m i 0,y),s) + B ((Function.update m i (2*a),y),s))
          else 0) ∧
      ∀ i (s : G → D) (b : ι → Bit),
        P i (stationLetterWord (Key := K) s a b) = stationLetterWord s a b := by
  intro H B
  let allowed (n : ℕ) : Prop := n = 0 ∨ n = a ∨ n = 2*a
  let swap := Equiv.swap (0 : ℕ) (2*a)
  let move (i : ι) := letterSitePerm i swap
  let perm (i : ι) : Equiv.Perm (StationBatteryTag ι K G D) :=
    ((move i).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)
  let U (i : ι) := stationBasisRelabel B B (perm i)
  let V (i : ι) : Op H := unitaryOp (U i)
  let C (i : ι) : Op H := stationColumnProjection (stationEquipmentColumns ι K G D)
    {q | allowed (q.1 i)}
  let E (i : ι) : Op H := (1/2 : ℂ) • (1 + V i)
  let P (i : ι) := E i * C i
  have ha₀ : a ≠ 0 := ha.ne'
  have ha₂ : a ≠ 2*a := by omega
  have h₂₀ : 2*a ≠ 0 := by omega
  have hSwap (n : ℕ) : allowed (swap n) ↔ allowed n := by
    by_cases h₀ : n = 0
    · subst n
      simp [allowed, swap, ha₀, h₂₀]
    by_cases h₂ : n = 2*a
    · subst n
      simp [allowed, swap, ha₀, h₂₀]
    simp [allowed, swap, Equiv.swap_apply_def, h₀, h₂]
  have hMove (i j : ι) (m : ι → ℕ) : allowed (move i m j) ↔ allowed (m j) := by
    by_cases h : j = i <;> simp [move, letterSitePerm_apply, h, hSwap]
  have hV (i : ι) (m : ι → ℕ) (y : K → Bool) (s : G → D) :
      V i (B ((m,y),s)) = B ((move i m,y),s) :=
    stationBasisRelabel_apply B B (perm i) ((m,y),s)
  have hC (i : ι) (m : ι → ℕ) (y : K → Bool) (s : G → D) :
      C i (B ((m,y),s)) = if allowed (m i) then B ((m,y),s) else 0 := by
    rw [← stationEquipmentColumns_ket (m,y) s]
    have hProj := stationColumnProjection_apply (stationEquipmentColumns ι K G D)
      {q | allowed (q.1 i)} (m,y) (ket s)
    by_cases hn : allowed (m i) <;>
      simpa only [Set.mem_ofPred_eq, hn, ite_true, ite_false] using hProj
  have hVSq (i : ι) : V i * V i = 1 := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    simp only [mul_apply_eq_comp, hV, one_apply_eq_self]
    have hFixed : move i (move i m) = m := by
      funext j
      by_cases h : j = i <;> simp [move, letterSitePerm_apply, h, swap]
    rw [hFixed]
  have hVAdj (i : ι) : star (V i) = V i := by
    change (unitaryOp (U i)).adjoint = _
    have hAdj : (unitaryOp (U i)).adjoint = unitaryOp (U i).symm := (U i).adjoint_eq_symm
    rw [hAdj]
    apply onTotal (basisTotal B)
    intro q
    change (U i).symm (B q) = U i (B q)
    apply (U i).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun (hVSq i) (B q)).symm
  have hCSq (i : ι) : C i * C i = C i := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    by_cases hi : allowed (m i) <;> simp [hC, hi]
  have hCAdj (i : ι) : star (C i) = C i :=
    (stationColumnProjection_selfAdjoint (stationEquipmentColumns ι K G D)
      {q | allowed (q.1 i)}).star_eq
  have hVV (i j : ι) : Commute (V i) (V j) := by
    by_cases hij : i = j
    · subst j
      exact Commute.refl _
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    simp only [mul_apply_eq_comp, hV]
    have hComm : move i (move j m) = move j (move i m) := by
      funext k
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [move, letterSitePerm_apply]
    rw [hComm]
  have hCV (i j : ι) : Commute (C i) (V j) := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    by_cases hi : allowed (m i) <;>
      simp [hC, hV, hMove, hi]
  have hCC (i j : ι) : Commute (C i) (C j) := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨m,y⟩,s⟩
    by_cases hi : allowed (m i) <;> by_cases hj : allowed (m j) <;>
      simp [hC, hi, hj]
  have hEC (i j : ι) : Commute (E i) (C j) :=
    ((Commute.one_left _).add_left (hCV j i).symm).smul_left _
  have hEE (i j : ι) : Commute (E i) (E j) := by
    have hEV : Commute (E i) (V j) := ((Commute.one_left _).add_left (hVV i j)).smul_left _
    exact ((Commute.one_right _).add_right hEV).smul_right _
  have hESq (i : ι) : E i * E i = E i := by
    dsimp only [E]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
      one_mul, mul_one, one_mul, hVSq]
    module
  have hEAdj (i : ι) : star (E i) = E i := by
    simp [E, star_smul, star_add, hVAdj]
  have hBasis (i : ι) (m : ι → ℕ) (y : K → Bool) (s : G → D) :
      P i (B ((m,y),s)) =
        if m i = a then B ((m,y),s)
        else if m i = 0 ∨ m i = 2*a then
          (1/2:ℂ) • (B ((Function.update m i 0,y),s) + B ((Function.update m i (2*a),y),s))
        else 0 := by
    simp only [P, E, mul_apply_eq_comp, hC]
    by_cases hi : m i = a
    · have hFixed : move i m = m := by
        dsimp only [move]
        rw [letterSitePerm_update, Function.update_eq_self_iff]
        simp [hi, swap, Equiv.swap_apply_def, ha₀, ha₂]
      simp only [hi, ite_true, allowed, true_or, or_true, smul_apply,
        add_apply, one_apply_eq_self, hV, hFixed]
      module
    by_cases h₀ : m i = 0
    · have hMove₀ : move i m = Function.update m i (2*a) := by
        simp [move, letterSitePerm_update, h₀, swap]
      have hUpdate : Function.update m i 0 = m := Function.update_eq_self_iff.mpr h₀.symm
      simp [h₀, ha₀.symm, allowed, hV, hMove₀, hUpdate]
    by_cases h₂ : m i = 2*a
    · have hMove₂ : move i m = Function.update m i 0 := by
        simp [move, letterSitePerm_update, h₂, swap]
      have hUpdate : Function.update m i (2*a) = m := Function.update_eq_self_iff.mpr h₂.symm
      simp [h₂, ha₂.symm, allowed, hV, hMove₂, hUpdate, add_comm]
    simp [allowed, hi, h₀, h₂]
  have hNumAllowed (r : StationLetterIndex ι) (i : ι) : allowed (stationLetterNumber a r i) := by
    generalize h : r i = j
    fin_cases j <;> simp [stationLetterNumber, h, allowed, show a*2 = 2*a by omega]
  let idx (i : ι) := letterSitePerm i (Equiv.swap (0 : Fin 3) 2)
  have hNum (i : ι) (r : StationLetterIndex ι) :
      stationLetterNumber a (idx i r) = move i (stationLetterNumber a r) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [idx, move, letterSitePerm_apply, stationLetterNumber]
      generalize r i = q
      fin_cases q <;> simp [swap, Equiv.swap_apply_def, ha₀, ha₂, show a*2 = 2*a by omega]
    · simp [idx, move, letterSitePerm_apply, h, stationLetterNumber]
  have hCoeff (b : Bit) (n : ℕ) : letterCoeff a b (swap n) = letterCoeff a b n := by
    by_cases h₀ : n = 0
    · subst n
      fin_cases b <;> simp [swap, letterCoeff, ha₀, ha₀.symm, ha₂.symm, h₂₀]
    by_cases h₂ : n = 2*a
    · subst n
      fin_cases b <;> simp [swap, letterCoeff, ha₀, ha₀.symm, ha₂.symm, h₂₀]
    simp [swap, Equiv.swap_apply_def, h₀, h₂]
  have hWeight (i : ι) (b : ι → Bit) (r : StationLetterIndex ι) :
      stationLetterWeight a b (idx i r) = stationLetterWeight a b r := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hNum]
    by_cases h : j = i <;> simp [move, letterSitePerm_apply, h, hCoeff]
  have hCWord (i : ι) (s : G → D) (b : ι → Bit) :
      C i (stationLetterWord (Key := K) s a b) = stationLetterWord s a b := by
    simp [stationLetterWord, stationLetterKet, hC, hNumAllowed, B]
  have hVWord (i : ι) (s : G → D) (b : ι → Bit) :
      V i (stationLetterWord (Key := K) s a b) = stationLetterWord s a b := by
    simp only [stationLetterWord, map_sum, map_smul]
    calc
      _ = ∑ r : StationLetterIndex ι, stationLetterWeight a b (idx i r) •
          stationLetterKet (Key := K) s a (idx i r) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hWeight]
        apply congrArg (fun v => stationLetterWeight a b r • v)
        change V i (B ((stationLetterNumber a r, fun _ => true),s)) =
          B ((stationLetterNumber a (idx i r), fun _ => true),s)
        rw [hV, hNum]
      _ = _ := Equiv.sum_comp (idx i)
        (fun r => stationLetterWeight a b r • stationLetterKet (Key := K) s a r)
  refine ⟨P, ?_, ?_, hBasis, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [← ContinuousLinearMap.star_eq_adjoint]
      simp only [P, star_mul, hCAdj, hEAdj, (hEC i i).symm.eq]
    · change (E i * C i) * (E i * C i) = E i * C i
      rw [(hEC i i).symm.mul_mul_mul_comm, hESq, hCSq]
  · intro i j
    exact ((hEE i j).mul_right (hEC i j)).mul_left
      ((hEC j i).symm.mul_right (hCC i j))
  · intro i s b
    simp only [P, E, mul_apply_eq_comp, hCWord, smul_apply,
      add_apply, one_apply_eq_self, hVWord]
    module

end QG.Scalar.Measurements.Stations

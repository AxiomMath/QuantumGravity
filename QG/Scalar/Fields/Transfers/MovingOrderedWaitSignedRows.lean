import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountBudget

/-! Finite signed decomposition and its summed norm price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering QG.Spectral
open Canonical.CellRegion Canonical.RadialDelay

variable {H : Hilbert} {N : Spectrum H}

/-- A finite decomposition into exact shifts of the same number spectrum.
The width and sum of norms are independent upper bounds. -/
def SignedCountRows (N : Spectrum H) (T : Op H) (width price : ℝ) : Prop :=
  ∃ L : List (ℤ × Op H), (L.map Prod.snd).sum = T ∧
    (∀ z ∈ L, |(z.1 : ℝ)| ≤ width ∧
      ∀ b, N.P (Iic (b+(z.1 : ℝ))) * z.2 = z.2 * N.P (Iic b)) ∧
    (L.map fun z => ‖z.2‖).sum ≤ price

namespace SignedCountRows

variable {T U : Op H} {w w' C C' : ℝ}

theorem single (T : Op H) (d : ℤ) (hw : |(d : ℝ)| ≤ w) (hC : ‖T‖ ≤ C)
    (hT : ∀ b, N.P (Iic (b+(d : ℝ))) * T = T * N.P (Iic b)) :
    SignedCountRows N T w C := by
  exact ⟨[(d,T)], by simp, by simp [hw, hT], by simpa using hC⟩

theorem diagonal (T : Op H) (hT : ∀ b, Commute (N.P (Iic b)) T) (hC : ‖T‖ ≤ C) :
    SignedCountRows N T 0 C :=
  single T 0 (by simp) hC (by simpa only [Int.cast_zero, add_zero] using fun b => (hT b).eq)

theorem zero (N : Spectrum H) (w : ℝ) : SignedCountRows N 0 w 0 :=
  ⟨[], rfl, by simp, le_rfl⟩

theorem mono (hT : SignedCountRows N T w C) (hw : w ≤ w') (hC : C ≤ C') :
    SignedCountRows N T w' C' := by
  obtain ⟨L, hL, hShift, hPrice⟩ := hT
  exact ⟨L, hL, fun z hz => ⟨(hShift z hz).1.trans hw, (hShift z hz).2⟩, hPrice.trans hC⟩

theorem add (hT : SignedCountRows N T w C) (hU : SignedCountRows N U w C') :
    SignedCountRows N (T+U) w (C+C') := by
  obtain ⟨L, hL, hShift, hPrice⟩ := hT
  obtain ⟨M, hM, hShift', hPrice'⟩ := hU
  refine ⟨L ++ M, by simp [hL, hM], ?_, ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (hShift z) (hShift' z)
  · simpa only [List.map_append, List.sum_append] using add_le_add hPrice hPrice'

theorem smul (hT : SignedCountRows N T w C) (a : ℝ) :
    SignedCountRows N (a • T) w (|a| * C) := by
  obtain ⟨L, hL, hShift, hPrice⟩ := hT
  refine ⟨L.map (fun z => (z.1,a • z.2)), ?_, ?_, ?_⟩
  · rw [← hL, List.smul_sum]
    simp only [List.map_map, Function.comp_def]
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    refine ⟨(hShift y hy).1, fun b => ?_⟩
    simp only [mul_smul_comm, smul_mul_assoc, (hShift y hy).2 b]
  · simp only [List.map_map, Function.comp_def, norm_smul, Real.norm_eq_abs, List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left hPrice (abs_nonneg _)

private theorem list_norm_sum_nonneg (L : List (ℤ × Op H)) : 0 ≤ (L.map fun z => ‖z.2‖).sum :=
  List.sum_nonneg fun z hz => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    exact norm_nonneg _

theorem mul (hT : SignedCountRows N T w C) (hU : SignedCountRows N U w' C') :
    SignedCountRows N (T*U) (w+w') (C*C') := by
  obtain ⟨L,hL,hShift,hPrice⟩ := hT
  obtain ⟨M,hM,hShift',hPrice'⟩ := hU
  let p (a b : ℤ × Op H) : ℤ × Op H := (a.1+b.1,a.2*b.2)
  refine ⟨L.flatMap fun a => M.map (p a), ?_, ?_, ?_⟩
  · rw [← hL, ← hM]
    clear hL hM hShift hShift' hPrice hPrice'
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul, ih, List.map_map]
      congr 1
      exact List.sum_map_mul_left (r := a.2) (f := Prod.snd) (l := M)
  · intro z hz
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    have hwidth : |((a.1+b.1 : ℤ) : ℝ)| ≤ w+w' := by
      rw [Int.cast_add]
      exact (abs_add_le ..).trans (add_le_add (hShift a ha).1 (hShift' b hb).1)
    refine ⟨hwidth,fun e => ?_⟩
    change N.P (Iic (e+((a.1+b.1 : ℤ) : ℝ))) * (a.2*b.2) = (a.2*b.2) * N.P (Iic e)
    rw [Int.cast_add, show e+((a.1 : ℝ)+(b.1 : ℝ)) = e+(b.1 : ℝ)+(a.1 : ℝ) by ring,
      ← mul_assoc, (hShift a ha).2, mul_assoc, (hShift' b hb).2, ← mul_assoc]
  · refine (?_ : _ ≤ (L.map fun z => ‖z.2‖).sum * (M.map fun z => ‖z.2‖).sum).trans
      (mul_le_mul hPrice hPrice' (list_norm_sum_nonneg M) ((list_norm_sum_nonneg L).trans hPrice))
    clear hL hM hShift hShift' hPrice hPrice'
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul]
      apply add_le_add _ ih
      simp only [List.map_map, Function.comp_def, p, ← List.sum_map_mul_left]
      exact List.sum_le_sum fun b _ => norm_mul_le a.2 b.2

theorem sub (hT : SignedCountRows N T w C) (hU : SignedCountRows N U w C') :
    SignedCountRows N (T-U) w (C+C') := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul, sub_eq_add_neg] using hT.add (hU.smul (-1))

theorem pow (hT : SignedCountRows N T w C) (m : ℕ) :
    SignedCountRows N (T^m) (m*w) (C^m) := by
  induction m with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, pow_zero] using
      diagonal (1 : Op H) (fun b => Commute.one_right (N.P (Iic b))) ContinuousLinearMap.norm_id_le
  | succ m ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hT

theorem sum {ι : Type*} (s : Finset ι) (T : ι → Op H) (price : ι → ℝ)
    (hT : ∀ i ∈ s, SignedCountRows N (T i) w (price i)) :
    SignedCountRows N (∑ i ∈ s, T i) w (∑ i ∈ s, price i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero N w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

theorem aeval (hT : SignedCountRows N T w C) (hw : 0 ≤ w) (p : ℝ[X]) :
    SignedCountRows N (Polynomial.aeval T p) (p.natDegree*w)
      (∑ n ∈ Finset.range (p.natDegree+1), |p.coeff n| * C^n) := by
  rw [Polynomial.aeval_eq_sum_range]
  apply sum
  intro n hn
  exact ((hT.pow n).smul (p.coeff n)).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hn)) hw) le_rfl

/-- An exterior projection can be applied to each row of the
decomposition, preserving the price and giving each row the same floor. -/
theorem summable_defects (S : Sectors H) (h : ℝ) (W : Windows) {a : ℝ} (ha : 0 < a)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r) (A : ℕ → Op H) (δ C : ℕ → ℝ)
    (hA : ∀ i, SignedCountRows (S.fock h).number (A i) (δ i) (C i))
    (hSupport : ∀ i, A i * (S.fock h).number.P (Ici (trialOccupationFloor W a i)) = A i)
    (hδ : ∀ i, 0 ≤ δ i) {q K D : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2)
    (hGrow : ∀ᶠ i : ℕ in atTop, δ i ≤ D*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop, C i ≤ K*scale i) (m : ℕ) :
    let N := (S.fock h).number
    ∃ B : ℕ → Op H, (∀ i, A i * graphInverse N m = graphInverse N m * B i) ∧
      Summable fun i => ‖B i-A i‖ := by
  intro N
  choose L hL hShift hNorm using hA
  let P (i : ℕ) := N.P (Ici (trialOccupationFloor W a i))
  let s (i : ℕ) := Finset.range (L i).length
  let row (i k : ℕ) := (L i)[k]?.getD (0,0)
  let T (i k : ℕ) := (row i k).2 * P i
  let d (i k : ℕ) := (row i k).1
  have hIn (i k : ℕ) (hk : k ∈ s i) : row i k ∈ L i := by
    have hi : k < (L i).length := Finset.mem_range.mp hk
    simpa only [row, List.getElem?_eq_getElem hi, Option.getD_some] using
      List.getElem_mem (l := L i) (n := k) hi
  have hP (i : ℕ) : ‖P i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(fromSpectral N).P (Ici (trialOccupationFloor W a i)) v‖ ≤ 1*‖v‖
    simpa only [one_mul] using (fromSpectral N).toEvents.contract measurableSet_Ici v
  have hIdem (i : ℕ) : P i * P i = P i := by
    dsimp only [P]
    rw [← N.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]
  have hComm (i : ℕ) (b : ℝ) : Commute (N.P (Iic b)) (P i) := by
    change N.P (Iic b) * P i = P i * N.P (Iic b)
    dsimp only [P]
    rw [← N.inter _ _ measurableSet_Iic measurableSet_Ici, inter_comm,
      N.inter _ _ measurableSet_Ici measurableSet_Iic]
  have hSum (i : ℕ) {M : Type} [AddCommMonoid M] (f : ℤ × Op H → M) :
      ∑ k ∈ s i, f (row i k) = ((L i).map f).sum := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext k
    simp only [row, List.getElem?_eq_getElem k.isLt, Option.getD_some]
  have hEq (i : ℕ) : (∑ k ∈ s i, T i k) = A i := by
    simp only [T, ← Finset.sum_mul, hSum i Prod.snd, hL]
    exact hSupport i
  have hTotal : ∀ᶠ i : ℕ in atTop, (∑ k ∈ s i, ‖T i k‖) ≤ K*scale i := by
    filter_upwards [hPrice] with i hi
    calc
      _ ≤ ∑ k ∈ s i, ‖(row i k).2‖ := Finset.sum_le_sum fun k _ =>
        (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hP i))
      _ ≤ _ := (hSum i (fun z => ‖z.2‖)).trans_le ((hNorm i).trans hi)
  obtain ⟨B,hB,hSummable⟩ := trial_summable_number_defects S h W ha hStage s T d
    (fun i k hk b => by
      change N.P (Iic (b+(d i k : ℝ))) * ((row i k).2 * P i) =
        ((row i k).2 * P i) * N.P (Iic b)
      rw [← mul_assoc, (hShift i _ (hIn i k hk)).2 b, mul_assoc, (hComm i b).eq, ← mul_assoc])
    (fun i k _ => by change ((row i k).2 * P i) * P i = _; rw [mul_assoc,hIdem])
    δ hδ (fun i k hk => (hShift i _ (hIn i k hk)).1) hq hq₂ hGrow hTotal m
  exact ⟨B,fun i => by rw [← hEq i]; exact hB i, by simpa only [hEq] using hSummable⟩

end SignedCountRows

end QG.Scalar.Fields

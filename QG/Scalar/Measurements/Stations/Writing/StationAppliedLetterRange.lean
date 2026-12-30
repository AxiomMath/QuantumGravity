import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Writing.StationAppliedLetter

/-! The joint fixed range of the one-site letter projections. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {ι K G D : Type} [Fintype ι] [Fintype K] [Fintype G] [Fintype D]

open private stationLetterWord_column from QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock

theorem stationAppliedLetterRange {a : ℕ} (ha : 0 < a) (d : G → D) :
    let H := StationEquipment ι K G D
    let B := stationEquipmentBasis ι K G D
    ∀ P : ι → Op H,
      (∀ i, (P i).adjoint = P i) →
      (∀ i (m : ι → ℕ) (y : K → Bool) (s : G → D),
        P i (B ((m,y),s)) =
          if m i = a then B ((m,y),s)
          else if m i = 0 ∨ m i = 2*a then
            (1/2:ℂ) • (B ((Function.update m i 0,y),s) + B ((Function.update m i (2*a),y),s))
          else 0) →
      ∀ v : H.E, (∀ i, P i v = v) →
      (∀ (m : ι → ℕ) (y : K → Bool) (s : G → D), ¬ (y = (fun _ => true) ∧ s = d) →
        ⟪B ((m,y),s),v⟫_ℂ = 0) →
      ∃ z : (ι → Bit) → ℂ, v = ∑ b, z b • stationLetterWord (Key := K) d a b := by
  intro H B P hAdj hBasis v hFix hSupport
  let flags : K → Bool := fun _ => true
  let n₀ (b : ι → Bit) (i : ι) : ℕ := if b i = 0 then a else 0
  let c (b : ι → Bit) : ℂ := ((∏ i, letterCoeff a (b i) (n₀ b i) : ℝ) : ℂ)
  let word (b : ι → Bit) : H.E := stationLetterWord (Key := K) d a b
  let z (b : ι → Bit) : ℂ := ⟪B ((n₀ b,flags),d),v⟫_ℂ / c b
  let W : H.E := ∑ b, z b • word b
  let u := v - W
  let coeff (n : ι → ℕ) : ℂ := ⟪B ((n,flags),d),u⟫_ℂ
  have ha₀ : a ≠ 0 := ha.ne'
  have ha₂ : a ≠ 2*a := by omega
  obtain ⟨P', _, _, hBasis', hFix'⟩ := stationAppliedLetter (ι := ι) (K := K) (G := G) (D := D) ha
  have hP (i : ι) : P i = P' i := by
    apply onTotal (basisTotal B)
    rintro ⟨⟨n,y⟩,s⟩
    exact (hBasis i n y s).trans (hBasis' i n y s).symm
  have hWFix (i : ι) : P i W = W := by
    rw [hP]
    simp [W, word, hFix']
  have huFix (i : ι) : P i u = u := by simp [u, hFix, hWFix]
  have hColumn (n : ι → ℕ) (y : K → Bool) (s : G → D) (b : ι → Bit) :
      ⟪B ((n,y),s),word b⟫_ℂ = if y = flags ∧ s = d then
        ((∏ i, letterCoeff a (b i) (n i) : ℝ) : ℂ) else 0 := by
    change ⟪stationEquipmentBasis ι K G D ((n,y),s),stationLetterWord (Key := K) d a b⟫_ℂ = _
    rw [← stationEquipmentColumns_ket, stationLetterWord_column d ha]
    have hKet : ⟪ket s,ket d⟫_ℂ = if s = d then 1 else 0 := by
      rw [← stationRegisterBasis_ket s, ← stationRegisterBasis_ket d]
      by_cases hs : s = d <;>
        simpa only [hs, ite_true, ite_false] using
          stationBasis_inner (stationRegisterBasis (G → D)) s d
    rw [hKet]
    change (if y = flags then _ else _) = _
    by_cases hy : y = flags <;> by_cases hs : s = d <;> simp [hy, hs]
  have hc (b : ι → Bit) : c b ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases h : b i = 0
    · simp [n₀, h, letterCoeff]
    · simp [n₀, h, letterCoeff]
  have hWrong (t r : Bit) (hne : t ≠ r) : letterCoeff a r (if t = 0 then a else 0) = 0 := by
    fin_cases t <;> fin_cases r <;> simp [letterCoeff, ha₀, ha₀.symm, ha₂] at hne ⊢
  have hRow (b r : ι → Bit) :
      ⟪B ((n₀ b,flags),d),word r⟫_ℂ = if r = b then c b else 0 := by
    rw [hColumn, ite_eq_left ⟨rfl,rfl⟩]
    by_cases he : r = b
    · subst r
      rw [ite_eq_left rfl]
    · rw [ite_eq_right he, Complex.ofReal_eq_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hWrong (b i) (r i) hi.symm)
  have hAt₀ (b : ι → Bit) : coeff (n₀ b) = 0 := by
    simp only [coeff, u, inner_sub_right, W, inner_sum, inner_smul_right, hRow,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, z]
    rw [div_mul_cancel₀ _ (hc b), sub_self]
  have hSite (i : ι) (n : ι → ℕ) :
      coeff n = if n i = a then coeff n else if n i = 0 ∨ n i = 2*a then
        (1/2 : ℂ) * (coeff (Function.update n i 0) + coeff (Function.update n i (2*a)))
        else 0 := by
    have hEntry : coeff n = ⟪P i (B ((n,flags),d)),u⟫_ℂ := by
      calc
        coeff n = ⟪B ((n,flags),d),P i u⟫_ℂ :=
          congrArg (fun w : H.E => ⟪B ((n,flags),d),w⟫_ℂ) (huFix i).symm
        _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
    rw [hEntry, hBasis]
    by_cases hA : n i = a
    · simp [hA]
    · by_cases hSides : n i = 0 ∨ n i = 2*a
      · simp [hA, hSides, coeff]
        ring
      · simp [hA, hSides]
  have hReplace (i : ι) (n : ι → ℕ) (h₂ : n i = 2*a) :
      coeff (Function.update n i 0) = coeff n := by
    have hUpdate : Function.update n i (2*a) = n := Function.update_eq_self_iff.mpr h₂.symm
    have h := hSite i n
    simp [h₂, ha₂.symm, hUpdate] at h
    linear_combination -2 * h
  have hZero (n : ι → ℕ) : coeff n = 0 := by
    by_cases hOcc : ∀ i, n i = a ∨ (n i = 0 ∨ n i = 2*a)
    · let reduced (t : Finset ι) (j : ι) : ℕ := if j ∈ t ∧ n j = 2*a then 0 else n j
      have hReduced (t : Finset ι) : coeff (reduced t) = coeff n := by
        induction t using Finset.induction_on with
        | empty =>
          have hEmpty : reduced ∅ = n := by
            funext j
            simp [reduced]
          rw [hEmpty]
        | @insert i t hi ih =>
          by_cases h₂ : n i = 2*a
          · have hUpdate : reduced (insert i t) = Function.update (reduced t) i 0 := by
              funext j
              by_cases hji : j = i <;> simp [reduced, hji, h₂]
            rw [hUpdate, hReplace i (reduced t) (by simp [reduced, hi, h₂]), ih]
          · have hSame : reduced (insert i t) = reduced t := by
              funext j
              by_cases hji : j = i <;> simp [reduced, hji, h₂]
            rw [hSame, ih]
      let b : ι → Bit := fun i => if n i = a then 0 else 1
      have hReduceAll : reduced Finset.univ = n₀ b := by
        funext i
        rcases hOcc i with hi | hi | hi <;>
          simp [reduced, n₀, b, hi, ha₀.symm, ha₂, ha₂.symm]
      exact (hReduced Finset.univ).symm.trans (congrArg coeff hReduceAll |>.trans (hAt₀ b))
    · obtain ⟨i,hi⟩ := not_forall.mp hOcc
      have hA : n i ≠ a := fun h => hi (Or.inl h)
      have hSides : ¬ (n i = 0 ∨ n i = 2*a) := fun h => hi (Or.inr h)
      simpa only [hA, hSides, ite_false] using hSite i n
  refine ⟨z, ?_⟩
  change v = W
  apply eqByTotal (basisTotal B)
  rintro ⟨⟨n,y⟩,s⟩
  by_cases hLabel : y = flags ∧ s = d
  · obtain ⟨rfl,rfl⟩ := hLabel
    exact sub_eq_zero.mp (by simpa only [coeff, u, inner_sub_right] using hZero n)
  · rw [hSupport n y s hLabel]
    simp only [W, inner_sum, inner_smul_right, hColumn, ite_eq_right hLabel,
      mul_zero, Finset.sum_const_zero]

end QG.Scalar.Measurements.Stations

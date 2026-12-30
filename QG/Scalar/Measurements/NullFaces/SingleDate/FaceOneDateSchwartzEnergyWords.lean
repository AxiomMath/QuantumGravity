import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSchwartzRemovalMass
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicGraphRows

/-! Higher coordinate energy bounds from one marked removal in each word. -/

noncomputable section

open QG.ScalarModel QG.Oscillator QG.Spectral
open QG.Recognition (freq freqMeas)
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private shiftedCountPower from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRemovalCount
open private occupationCoeff from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSchwartzRemovalMass
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber

variable {n : ℕ}

private theorem countWordsMass_eq (f : SchwartzMap (Coord n) ℂ) (s d : ℕ)
    (a : Occupation n → ℝ) (ha : ∀ v, 0 ≤ a v) (q : Occupation n → ℕ)
    (words : ℕ → List (Fin n → ℝ))
    (hSymbol : ∀ r v, oneDateRemovalWordsSymbol (words r) (fun _ => 1) v =
      a v * ((q v).descFactorial r : ℝ)) :
    ∑ j ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (j + 1),
      ENNReal.ofReal (oneDateRemovalCountCoeff s d j r) * oneDateSchwartzRemovalWordsSq (words r) f =
        oneDateSchwartzOccupationMass (fun v => a v * ((s : ℝ) + q v)^d) f := by
  simp_rw [oneDateSchwartzRemovalWordsSq_eq, oneDateSchwartzOccupationMass, hSymbol,
    ← ENNReal.tsum_mul_left]
  simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro v
  rw [shiftedCountPower, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg (ha v) (Finset.sum_nonneg fun r _ =>
      mul_nonneg (oneDateRemovalCountCoeff_nonneg s d j r) (Nat.cast_nonneg _))),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (ha v)
    (mul_nonneg (oneDateRemovalCountCoeff_nonneg s d j r) (Nat.cast_nonneg _))), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [ENNReal.ofReal_mul (ha v), ENNReal.ofReal_mul (ha v),
    ENNReal.ofReal_mul (oneDateRemovalCountCoeff_nonneg s d j r)]
  simp only [mul_assoc]
  exact mul_left_comm _ _ _

private theorem occupationEnergy_le (m : ℕ) (hm : 0 < m) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (v : Occupation n) :
    (1 + ∑ i, w i * (v i : ℝ))^(2*m) ≤ (1 + (level v : ℝ))^(2*m) *
      (1 + ∑ i, (w i)^(2*m) * (v i : ℝ)) := by
  let ι := Σ i : Fin n, Fin (v i)
  let e := Fintype.equivFin ι
  have hCard : Fintype.card ι = level v := by simp [ι, Fintype.card_sigma, level]
  have hSum (g : Fin n → ℝ) :
      ∑ i, g (e.symm i).1 = ∑ i, g i * (v i : ℝ) := by
    calc
      _ = ∑ i : ι, g i.1 := e.symm.sum_comp _
      _ = _ := by simp [ι, Fintype.sum_sigma, mul_comm]
  have h := oneDateShiftedEnergy_pow_le m hm (fun i => w (e.symm i).1) (fun i => hw _)
  rw [hSum w, hSum (fun i => (w i)^(2*m)), hCard] at h
  exact h

/-- On the full coordinate Schwartz class the higher additive energy
moment is bounded by the finite count expansion and its singly marked
rows. The two sums use words of lengths at most twice the order and
twice the order plus one, respectively. -/
theorem oneDateSchwartzEnergyMoment_of_words (m : ℕ) (hm : 0 < m) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*m)) f ≤
      (∑ j ∈ Finset.range (2*m + 1), ∑ r ∈ Finset.range (j + 1),
        ENNReal.ofReal (oneDateRemovalCountCoeff 1 (2*m) j r) *
          oneDateSchwartzRemovalWordsSq (List.replicate r (fun _ : Fin n => 1)) f) +
      (∑ j ∈ Finset.range (2*m + 1), ∑ r ∈ Finset.range (j + 1),
        ENNReal.ofReal (oneDateRemovalCountCoeff 2 (2*m) j r) *
          oneDateSchwartzRemovalWordsSq ((fun i => (w i)^m) ::
            List.replicate r (fun _ : Fin n => 1)) f) := by
  let a (v : Occupation n) := ∑ i, ((w i)^m)^2 * (v i : ℝ)
  have ha (v : Occupation n) : 0 ≤ a v :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [countWordsMass_eq f 1 (2*m) (fun _ => 1) (fun _ => zero_le_one) level _ (by
    intro r v
    simp [oneDateRemovalWordsSymbol_falling])]
  rw [countWordsMass_eq f 2 (2*m) a ha (fun v => level v - 1) _
    (fun r v => oneDateRemovalWordsSymbol_marked_falling r _ v)]
  simp only [oneDateSchwartzOccupationMass, Nat.cast_one, Nat.cast_ofNat, one_mul, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro v
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (ha v) (by positivity))]
  apply mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have h := occupationEnergy_le m hm w hw v
  have hSum : a v = ∑ i, (w i)^(2*m) * (v i : ℝ) := by simp [a, ← pow_mul, Nat.mul_comm m 2]
  rw [← hSum, mul_add, mul_one, mul_comm _ (a v)] at h
  refine h.trans (add_le_add_right ?_ _)
  by_cases hv : level v = 0
  · have hi (i : Fin n) : v i = 0 := by
      have hSingle := Finset.single_le_sum (f := v) (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
      change v i ≤ level v at hSingle
      omega
    simp [a, hi]
  · have he : (1 + (level v : ℝ)) = 2 + ((level v - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [he]

/-- A bounded squared occupation moment supplies the maximal diagonal
graph and retains the same norm price. -/
theorem oneDateSchwartzOccupationGraph_of_mass (a : Occupation n → ℝ)
    (f : SchwartzMap (Coord n) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hMass : oneDateSchwartzOccupationMass (fun v => (a v)^2) f ≤ ENNReal.ofReal (C^2)) :
    ∃ y, Graph (basisSpectrum (occupationGrid n) a).operator (coordL2 f) y ∧ ‖y‖ ≤ C := by
  let b := occupationGrid n
  let u : (QG.Approximation.oscillatorSpace n).E := coordL2 f
  let q (v : Occupation n) := ‖freq (a v) * b.repr u v‖^2
  have hq (v : Occupation n) : q v =
      (a v)^2 * ‖occupationCoeff f v‖^2 := by
    have hRep : b.repr u v = occupationCoeff f v := b.repr_apply_apply u v
    have hProd := congrArg (fun z : ℂ => ‖freq (a v) * z‖^2) hRep
    calc
      _ = ‖freq (a v) * occupationCoeff f v‖^2 := hProd
      _ = _ := by simp [freq, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hMass' : (∑' v, ENNReal.ofReal (q v)) ≤ ENNReal.ofReal (C^2) := by
    simpa only [oneDateSchwartzOccupationMass, hq, ENNReal.ofReal_mul (sq_nonneg _)] using hMass
  have hfin : (∑' v, ENNReal.ofReal (q v)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass'
  have hsum : Summable q := by
    exact (ENNReal.summable_toReal hfin).congr fun v => ENNReal.toReal_ofReal (show 0 ≤ q v from sq_nonneg _)
  obtain ⟨y, hy⟩ := graphExists.mp ((basisDomain b a freqMeas u).mpr hsum)
  have hNorm := basisMoment b a freqMeas hy
  change HasSum q (‖y‖^2) at hNorm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => sq_nonneg _) hsum, hNorm.tsum_eq] at hMass'
  exact ⟨y, hy, (sq_le_sq₀ (norm_nonneg _) hC).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hMass')⟩

private theorem weightedOccupation_le (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i)
    (v : Occupation n) (d : ℕ) (hd : 0 < d) :
    (∑ i, (w i)^d * (v i : ℝ)) ≤ (∑ i, w i * (v i : ℝ))^d := by
  let A := ∑ i, w i * (v i : ℝ)
  have hw₀ (i : Fin n) : 0 ≤ w i := zero_le_one.trans (hw i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (Nat.cast_nonneg _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  calc
    _ ≤ ∑ i, A^k * (w i * (v i : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · simp [hi]
      · have hv : (1 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        have hiA : w i ≤ A :=
          (le_mul_of_one_le_right (hw₀ i) hv).trans
            (Finset.single_le_sum (fun j _ => mul_nonneg (hw₀ j) (Nat.cast_nonneg _)) (Finset.mem_univ i))
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw₀ i) hiA k)
          (mul_nonneg (hw₀ i) (Nat.cast_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, pow_succ]

/-- An original input word with one designated momentum weight uses
one power of the weighted occupation sum and the ordinary count
price for the remaining removals, including at an interior slot. -/
theorem oneDateSchwartzRemovalWords_marked_le (l r m : ℕ) (hm : 0 < m)
    (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) (f : SchwartzMap (Coord n) ℂ) :
    oneDateSchwartzRemovalWordsSq
      (List.replicate l (fun _ => 1) ++ ((fun i => (w i)^m) :: List.replicate r (fun _ => 1))) f ≤
    oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*m + (l+r))) f := by
  rw [oneDateSchwartzRemovalWordsSq_eq]
  unfold oneDateSchwartzOccupationMass
  apply ENNReal.tsum_le_tsum
  intro v
  apply mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have h := oneDateRemovalWordsSymbol_marked_at l r (fun i => (w i)^m) v
  simp only [← pow_mul, Nat.mul_comm m 2] at h
  apply h.trans
  let A := ∑ i, w i * (v i : ℝ)
  have hv : (level v : ℝ) ≤ A := by
    rw [level, Nat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (hw i))
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hv
  change (∑ i, (w i)^(2*m) * (v i : ℝ)) * (level v : ℝ)^(l+r) ≤ (1 + A)^(2*m + (l+r))
  rw [pow_add (1 + A) (2*m) (l+r)]
  refine mul_le_mul ?_ ?_ (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)
  · exact (weightedOccupation_le w hw v (2*m) (by omega)).trans
      (pow_le_pow_left₀ hA (le_add_of_nonneg_left zero_le_one) _)
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hv.trans (le_add_of_nonneg_left zero_le_one)) _

end QG.Scalar.Laboratory

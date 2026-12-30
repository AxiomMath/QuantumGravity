import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrderWeights

/-! Annihilator-left products of the actual fixed-sector divided ladders. -/

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector countNumberSector_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private flatten_at flatten_inj flatten_step from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOneSlot
open private antiWeight from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrderWeights
open private calibrationMonomial from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoherentLadder
open private coherentBasis coherent_span_of_entries from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPhysicalSpan

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)

/-- The ordered word is read on a single joint list of physical modes. -/
def responseCalibrationWordCount (L : List (Σ j, Fin (dim j))) : ∀ j, Occupation (dim j) :=
  fun j i => L.count ⟨j, i⟩

omit [Fintype J] in
private theorem word_count_cons (L : List (Σ j, Fin (dim j))) (a : ∀ j, Occupation (dim j))
    (j : J) (i : Fin (dim j)) :
    a + responseCalibrationWordCount dim (⟨j, i⟩ :: L) =
      responseCalibrationOccupationRaise dim (a + responseCalibrationWordCount dim L) j i := by
  funext k l
  by_cases h : k = j
  · subst k
    rw [responseCalibrationOccupationRaise, Function.update_self]
    by_cases hil : l = i
    · subst l
      simp [responseCalibrationWordCount, Nat.add_assoc]
    · have hs : (⟨j,i⟩ : Σ j, Fin (dim j)) ≠ ⟨j,l⟩ := by simp [Ne.symm hil]
      simp [responseCalibrationWordCount, hil, hs]
  · have hs : (⟨j,i⟩ : Σ j, Fin (dim j)) ≠ ⟨k,l⟩ := fun he => h (congrArg Sigma.fst he).symm
    rw [responseCalibrationOccupationRaise, Function.update_of_ne h]
    simp [responseCalibrationWordCount, hs]

private def wordWeight (a : ∀ j, Occupation (dim j)) (r : ℝ) (L : List (Σ j, Fin (dim j))) : ℝ :=
  ∏ w : Σ j, Fin (dim j), r⁻¹ ^ (L.count w) * Real.sqrt ((a w.1 w.2 + 1).ascFactorial (L.count w))

private theorem word_weight_cons (a : ∀ j, Occupation (dim j)) (r : ℝ)
    (L : List (Σ j, Fin (dim j))) (j : J) (i : Fin (dim j)) :
    wordWeight dim a r (⟨j, i⟩ :: L) =
      (Real.sqrt ((a j i + L.count ⟨j, i⟩ : ℕ) + 1) / r) * wordWeight dim a r L := by
  let k : Σ j, Fin (dim j) := ⟨j, i⟩
  change wordWeight dim a r (k :: L) = _
  unfold wordWeight
  have hTail :
      (∏ w ∈ Finset.univ.erase k, r⁻¹ ^ ((k :: L).count w) *
        Real.sqrt ((a w.1 w.2 + 1).ascFactorial ((k :: L).count w))) =
      ∏ w ∈ Finset.univ.erase k, r⁻¹ ^ (L.count w) * Real.sqrt ((a w.1 w.2 + 1).ascFactorial (L.count w)) := by
    apply Finset.prod_congr rfl
    intro w hw
    simp [Ne.symm (Finset.ne_of_mem_erase hw)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), hTail]
  simp only [List.count_cons, beq_self_eq_true, ite_true,
    pow_succ, Nat.ascFactorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  dsimp only [k]
  rw [div_eq_mul_inv]
  push_cast
  ring


private theorem prod_word_count (L : List (Σ j, Fin (dim j))) (f : (Σ j, Fin (dim j)) → ℂ) :
    (L.map f).prod = ∏ w, f w ^ L.count w := by
  rw [Finset.prod_list_map_count]
  exact Finset.prod_subset (Finset.subset_univ _) fun w _ hw => by
    rw [List.count_eq_zero_of_not_mem (by simpa using hw), pow_zero]

/-- Dividing each of the listed coherent slots gives exactly the
joint monomial used in the Gaussian matrix formula. -/
theorem responseCalibration_word_symbol (P Q : List (Σ j, Fin (dim j))) (r : ℝ)
    (z : ∀ j, Fin (dim j) → ℂ) :
    responseCalibrationDividedMonomial (fun j => Fin (dim j)) (responseCalibrationWordCount dim P)
      (responseCalibrationWordCount dim Q) r z =
      (P.map (fun w => z w.1 w.2 / (r : ℂ))).prod *
        (Q.map (fun w => conj (z w.1 w.2) / (r : ℂ))).prod := by
  rw [prod_word_count, prod_word_count, ← Finset.prod_mul_distrib]
  unfold responseCalibrationDividedMonomial responseCalibrationWordCount calibrationMonomial
  rw [← Fintype.sum_sigma' (fun j i => P.count ⟨j, i⟩ + Q.count ⟨j, i⟩),
    ← Fintype.prod_sigma' (fun j i => z j i ^ P.count ⟨j, i⟩ * conj (z j i) ^ Q.count ⟨j, i⟩),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  simp only [pow_add, div_eq_mul_inv, inv_pow]
  ring

private theorem sum_word_count (L : List (Σ j, Fin (dim j))) :
    ∑ w : Σ j, Fin (dim j), L.count w = L.length := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, List.length_cons, ih]

theorem responseCalibration_word_degree (P Q : List (Σ j, Fin (dim j))) :
    ∑ j, ∑ i, (responseCalibrationWordCount dim P j i + responseCalibrationWordCount dim Q j i) =
      P.length + Q.length := by
  rw [← Fintype.sum_sigma' (fun j i => responseCalibrationWordCount dim P j i +
    responseCalibrationWordCount dim Q j i), Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_word_count dim P) (sum_word_count dim Q)

section Physical
variable {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

/-- Composition of the actual divided adjoint removals. The total
particle sector advances after each letter in the original operator. -/
def responseCalibrationCreateWord (m : ℕ) (r : ℝ) : List (Σ j, Fin (dim j)) → Op H
  | [] => countNumberSector S m
  | k :: L =>
      (((r⁻¹ : ℝ) : ℂ) • (relativeEntry_countAnnihilation S (m + L.length)
        (relativeEntry_countProbe_memLp (he (ρ k)) 0)).adjoint).comp
        (responseCalibrationCreateWord m r L)


omit [Fintype J] [DecidableEq J] in
theorem responseCalibration_create_word_input (m : ℕ) (r : ℝ) (L : List (Σ j, Fin (dim j))) :
    (responseCalibrationCreateWord dim S e he ρ m r L).comp (countNumberSector S m) =
      responseCalibrationCreateWord dim S e he ρ m r L := by
  induction L with
  | nil =>
    change (countNumberSector S m) * (countNumberSector S m) = countNumberSector S m
    unfold countNumberSector
    rw [← (ShellObservable.number.spectral S).inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
      Set.inter_self]
  | cons k L ih =>
    simp only [responseCalibrationCreateWord]
    rw [ContinuousLinearMap.comp_assoc, ih]

private theorem create_fixed_total (m : ℕ) (i : Fin d) (v : H.E) :
    let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he i) 0)
    countNumberSector S (m+1) (A.adjoint v) = A.adjoint v := by
  intro A
  have h : A.comp (countNumberSector S (1+m)) = A := by
    ext w
    exact relativeEntry_countAnnihilation_input S m (relativeEntry_countProbe_memLp (he i) 0) w
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, countNumberSector_adjoint, Nat.add_comm 1 m] at h'
  exact DFunLike.congr_fun h' v

private theorem create_column_fixed_total
    (m : ℕ) (i : Fin d) (a : Occupation d) (u : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : level a ≤ m)
    (hu : countNumberSector S m ((relativeEntry_wickOccupationColumns S e he ho).V a u) =
      (relativeEntry_wickOccupationColumns S e he ho).V a u) :
    countNumberSector S (m+1) ((relativeEntry_wickOccupationColumns S e he ho).V (a + step i) u) =
      (relativeEntry_wickOccupationColumns S e he ho).V (a + step i) u := by
  have h := responseCalibration_physical_divided_create S e he ho m i 1 a u hu ha
  dsimp only at h
  simp only [inv_one, one_smul, div_one] at h
  have htotal := create_fixed_total S e he m i ((relativeEntry_wickOccupationColumns S e he ho).V a u)
  dsimp only at htotal
  rw [h, map_smul] at htotal
  exact (smul_right_inj (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')).mp htotal

/-- The creation word preserves the spectator and raises each selected
coordinate by its word multiplicity. Its coefficient is the product
of the actual divided ladder factors at the original total sectors. -/
theorem responseCalibration_create_word_column
    (m : ℕ) (r : ℝ) (L : List (Σ j, Fin (dim j))) (a : ∀ j, Occupation (dim j))
    (u : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : level (responseCalibrationFlatten dim ρ a) ≤ m)
    (hu : countNumberSector S m ((relativeEntry_wickOccupationColumns S e he ho).V
      (responseCalibrationFlatten dim ρ a) u) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let a' := responseCalibrationFlatten dim ρ (a + responseCalibrationWordCount dim L)
    responseCalibrationCreateWord dim S e he ρ m r L (V (responseCalibrationFlatten dim ρ a) u) =
      (wordWeight dim a r L : ℂ) • V a' u ∧
    countNumberSector S (m + L.length) (V a' u) = V a' u ∧ level a' ≤ m + L.length := by
  intro V a'
  induction L with
  | nil =>
    have hz : responseCalibrationWordCount dim [] = 0 := by funext j i; rfl
    dsimp only [a']
    rw [hz, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · simp [responseCalibrationCreateWord, wordWeight, V, hu]
    · simpa only [List.length_nil, Nat.add_zero] using hu
    · simpa only [List.length_nil, Nat.add_zero] using ha
  | cons k L ih =>
    obtain ⟨j, i⟩ := k
    let b := responseCalibrationFlatten dim ρ (a + responseCalibrationWordCount dim L)
    change responseCalibrationCreateWord dim S e he ρ m r L (V (responseCalibrationFlatten dim ρ a) u) =
      (wordWeight dim a r L : ℂ) • V b u ∧
        countNumberSector S (m + L.length) (V b u) = V b u ∧ level b ≤ m + L.length at ih
    obtain ⟨hword, hsec, hlevel⟩ := ih
    have hNext : a' = b + step (ρ ⟨j,i⟩) := by
      dsimp only [a', b]
      rw [word_count_cons, flatten_step]
    have hb : b (ρ ⟨j,i⟩) = a j i + L.count ⟨j,i⟩ := by
      simp only [b, flatten_at, Pi.add_apply, responseCalibrationWordCount]
    rw [hNext, List.length_cons, ← Nat.add_assoc]
    refine ⟨?_, create_column_fixed_total S e he ho (m + L.length) (ρ ⟨j,i⟩) b u hlevel hsec, ?_⟩
    · change (((r⁻¹ : ℝ) : ℂ) • (relativeEntry_countAnnihilation S (m + L.length)
        (relativeEntry_countProbe_memLp (he (ρ ⟨j,i⟩)) 0)).adjoint)
          (responseCalibrationCreateWord dim S e he ρ m r L (V (responseCalibrationFlatten dim ρ a) u)) = _
      rw [hword, smul_apply, map_smul, smul_comm]
      have h := responseCalibration_physical_divided_create S e he ho (m + L.length) (ρ ⟨j,i⟩) r b u hsec hlevel
      change ((r⁻¹ : ℝ) : ℂ) • (relativeEntry_countAnnihilation S (m + L.length)
        (relativeEntry_countProbe_memLp (he (ρ ⟨j,i⟩)) 0)).adjoint (V b u) = _ at h
      rw [h, word_weight_cons, smul_smul, ← Complex.ofReal_mul, hb]
      push_cast
      rw [mul_comm]
    · rw [level_add_step]
      exact Nat.add_le_add_right hlevel 1


private theorem antiWord_coefficient (r : ℝ) (P Q : List (Σ j, Fin (dim j)))
    (a b : ∀ j, Occupation (dim j))
    (hab : a + responseCalibrationWordCount dim Q = b + responseCalibrationWordCount dim P) :
    responseCalibrationDividedEntry (fun j => Fin (dim j)) a b
      (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) r =
      (wordWeight dim b r P * wordWeight dim a r Q : ℝ) := by
  rw [responseCalibration_divided_entry_weights, ite_eq_left hab]
  apply congrArg Complex.ofReal
  unfold wordWeight
  rw [← Fintype.prod_sigma' (fun j i => r⁻¹ ^
    (responseCalibrationWordCount dim P j i + responseCalibrationWordCount dim Q j i) *
      antiWeight (a j i) (b j i) (responseCalibrationWordCount dim P j i) (responseCalibrationWordCount dim Q j i)),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  simp only [responseCalibrationWordCount, antiWeight, pow_add, Nat.add_descFactorial_eq_ascFactorial]
  ring

/-- The normalized joint Gaussian entry equals the matrix of the
actual annihilator-left word on the two physical occupation columns.
Every intermediate physical creation uses its exact total sector. -/
theorem responseCalibration_antiWord_entry
    (m n : ℕ) (r : ℝ) (P Q : List (Σ j, Fin (dim j)))
    (a b : ∀ j, Occupation (dim j)) (u v : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : level (responseCalibrationFlatten dim ρ a) ≤ m)
    (hb : level (responseCalibrationFlatten dim ρ b) ≤ n)
    (hu : countNumberSector S m
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u)
    (hv : countNumberSector S n
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) v) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) v) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let W := (responseCalibrationCreateWord dim S e he ρ n r P).adjoint.comp
      (responseCalibrationCreateWord dim S e he ρ m r Q)
    responseCalibrationDividedEntry (fun j => Fin (dim j)) a b
      (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) r * ⟪v,u⟫_ℂ =
      ⟪V (responseCalibrationFlatten dim ρ b) v, W (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ := by
  intro V W
  let p := responseCalibrationWordCount dim P
  let q := responseCalibrationWordCount dim Q
  change _ = ⟪V (responseCalibrationFlatten dim ρ b) v,
    (responseCalibrationCreateWord dim S e he ρ n r P).adjoint
      (responseCalibrationCreateWord dim S e he ρ m r Q (V (responseCalibrationFlatten dim ρ a) u))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,
    (responseCalibration_create_word_column dim S e he ho ρ m r Q a u ha hu).1,
    (responseCalibration_create_word_column dim S e he ho ρ n r P b v hb hv).1,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  change responseCalibrationDividedEntry (fun j => Fin (dim j)) a b p q r * ⟪v,u⟫_ℂ =
    _ * (_ * ⟪V (responseCalibrationFlatten dim ρ (b+p)) v, V (responseCalibrationFlatten dim ρ (a+q)) u⟫_ℂ)
  by_cases hab : a + q = b + p
  · rw [antiWord_coefficient dim r P Q a b hab, hab, (V _).inner_map_map, Complex.ofReal_mul, mul_assoc, mul_left_comm]
  · have hne : responseCalibrationFlatten dim ρ (b+p) ≠ responseCalibrationFlatten dim ρ (a+q) :=
      fun h => hab ((flatten_inj dim ρ h).symm)
    rw [show ⟪V (responseCalibrationFlatten dim ρ (b+p)) v, V (responseCalibrationFlatten dim ρ (a+q)) u⟫_ℂ = 0
      from (relativeEntry_wickOccupationColumns S e he ho).orthogonal _ _ hne v u]
    simp [responseCalibrationDividedEntry, hab]

/-- The divided coherent monomial is exactly the annihilator-left
product between the original joint finite occupation spans. -/
theorem responseCalibration_antiWord_span
    (m n : ℕ) (r : ℝ) (P Q : List (Σ j, Fin (dim j)))
    (R T : Finset (∀ k, Occupation (dim k)))
    (u v : (∀ k, Occupation (dim k)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : ∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m)
    (hb : ∀ b ∈ T, level (responseCalibrationFlatten dim ρ b) ≤ n)
    (hu : ∀ a ∈ R, countNumberSector S m
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a))
    (hv : ∀ b ∈ T, countNumberSector S n
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ b) (v b)) :
    let F (z : ∀ k, Fin (dim k) → ℂ) := responseCalibrationDividedMonomial (fun k => Fin (dim k))
      (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) r z *
      ⟪responseCalibrationJointAnalysis (fun k => Fin (dim k)) T v z,
        responseCalibrationJointAnalysis (fun k => Fin (dim k)) R u z⟫_ℂ
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let W := (responseCalibrationCreateWord dim S e he ρ n r P).adjoint.comp
      (responseCalibrationCreateWord dim S e he ρ m r Q)
    Integrable F ∧ (∫ z, F z) =
      (∏ k, (Real.pi : ℂ) ^ dim k) *
        ⟪∑ b ∈ T, V (responseCalibrationFlatten dim ρ b) (v b),
          W (∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a))⟫_ℂ := by
  intro F V W
  let p := responseCalibrationWordCount dim P
  let q := responseCalibrationWordCount dim Q
  apply coherent_span_of_entries dim S e he ho ρ R T u v
    (responseCalibrationDividedMonomial (fun k => Fin (dim k)) p q r) W
  · intro a _ b _
    exact (responseCalibration_joint_divided_entry (fun k => Fin (dim k)) a b p q r).1.mul_const _
  · intro a ha' b hb'
    rw [integral_mul_const,
      show (∫ z, responseCalibrationDividedMonomial (fun k => Fin (dim k)) p q r z * coherentBasis dim a b z) = _
        from (responseCalibration_joint_divided_entry (fun k => Fin (dim k)) a b p q r).2,
      mul_assoc]
    simp only [Fintype.card_fin]
    exact congrArg ((∏ k, (Real.pi : ℂ) ^ dim k) * ·)
      (responseCalibration_antiWord_entry dim S e he ho ρ m n r P Q a b (u a) (v b)
        (ha a ha') (hb b hb') (hu a ha') (hv b hb'))

end Physical
end QG.Scalar.Fields

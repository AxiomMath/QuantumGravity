import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationWickWord

/-! Sum of squared norms of the literal divided removal words on occupation columns. -/

noncomputable section
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private flatten_inj from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOneSlot
open private wordWeight from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAntiWord

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)

/-- The ordered mode choices for each slot, keeping its assigned annulus. -/
abbrev ResponseCalibrationModeChoices {k : ℕ} (ann : Fin k → J) :=
  ∀ i, Fin (dim (ann i))

def responseCalibrationAssignedWord {k : ℕ} (ann : Fin k → J)
    (a : ResponseCalibrationModeChoices dim ann) : List (Σ j, Fin (dim j)) :=
  List.ofFn fun i => ⟨ann i, a i⟩

private theorem wordWeight_sq_le (a : ∀ j, Occupation (dim j)) (r : ℝ)
    (L : List (Σ j, Fin (dim j))) (h : responseCalibrationWordCount dim L ≤ a) :
    wordWeight dim (a - responseCalibrationWordCount dim L) r L ^ 2 ≤
      (L.map fun w => (a w.1 w.2 : ℝ) / r^2).prod := by
  let q := responseCalibrationWordCount dim L
  let f (w : Σ j, Fin (dim j)) := (a w.1 w.2 : ℝ) / r^2
  have hProd : (L.map f).prod = ∏ w, f w ^ L.count w := by
    rw [Finset.prod_list_map_count]
    exact Finset.prod_subset (Finset.subset_univ _) fun w _ hw => by
      rw [List.count_eq_zero_of_not_mem (by simpa using hw), pow_zero]
  change wordWeight dim (a - q) r L ^ 2 ≤ (L.map f).prod
  rw [wordWeight, ← Finset.prod_pow, hProd]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => sq_nonneg _
  intro w _
  have ha : ((a - q) w.1 w.2 + L.count w : ℕ) = a w.1 w.2 :=
    congrFun (congrFun (tsub_add_cancel_of_le h) w.1) w.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.add_descFactorial_eq_ascFactorial, ha]
  dsimp only [f]
  calc
    _ ≤ (r⁻¹ ^ L.count w)^2 * (a w.1 w.2 : ℝ)^L.count w := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact_mod_cast Nat.descFactorial_le_pow (a w.1 w.2) (L.count w)
    _ = _ := by rw [div_pow, div_eq_mul_inv, mul_comm, ← pow_mul, inv_pow, ← pow_mul, mul_comm (L.count w)]

section Physical
variable {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

private theorem removal_word_energy (m : ℕ) (r : ℝ)
    (L : List (Σ j, Fin (dim j))) (R : Finset (∀ j, Occupation (dim j)))
    (u : (∀ j, Occupation (dim j)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : ∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m + L.length)
    (hu : ∀ a ∈ R, countNumberSector S (m + L.length)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let x := ∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a)
    ‖(responseCalibrationCreateWord dim S e he ρ m r L).adjoint x‖^2 ≤
      ∑ a ∈ R, (L.map fun w => (a w.1 w.2 : ℝ) / r^2).prod * ‖u a‖^2 := by
  classical
  intro V x
  let q := responseCalibrationWordCount dim L
  let B := R.filter fun a => q ≤ a
  let f (a : ∀ j, Occupation (dim j)) :=
    (wordWeight dim (a - q) r L : ℂ) • u a
  let G (a : ∀ j, Occupation (dim j)) := V (responseCalibrationFlatten dim ρ (a - q))
  have hX : (responseCalibrationCreateWord dim S e he ρ m r L).adjoint x =
      ∑ a ∈ B, G a (f a) := by
    unfold x
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha'
    rw [responseCalibration_annihilate_word_column dim S e he ho ρ m r L a (u a) (ha a ha') (hu a ha')]
    simp only [← map_smul]
    rfl
  have hOrtho : OrthogonalFamily ℂ (fun _ : ↥B => (relativeEntry_wickOccupationColumns S e he ho).rem.E)
      (fun a : ↥B => G a) := by
    intro a b hab v w
    apply (relativeEntry_wickOccupationColumns S e he ho).orthogonal
    intro h
    apply hab
    apply Subtype.ext
    have hs := flatten_inj dim ρ h
    have ha' : q ≤ a.val := (Finset.mem_filter.mp a.property).2
    have hb' : q ≤ b.val := (Finset.mem_filter.mp b.property).2
    simpa only [tsub_add_cancel_of_le ha', tsub_add_cancel_of_le hb'] using congrArg (· + q) hs
  have hNorm : ‖∑ a ∈ B, G a (f a)‖^2 = ∑ a ∈ B, ‖f a‖^2 := by
    rw [← Finset.sum_attach B (fun a => G a (f a)), ← Finset.sum_attach B (fun a => ‖f a‖^2)]
    exact hOrtho.norm_sum (fun a => f a) Finset.univ
  rw [hX, hNorm]
  calc
    _ ≤ ∑ a ∈ B, (L.map fun w => (a w.1 w.2 : ℝ) / r^2).prod * ‖u a‖^2 := by
      apply Finset.sum_le_sum
      intro a ha'
      dsimp only [f]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (wordWeight_sq_le dim a r L (Finset.mem_filter.mp ha').2) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
      mul_nonneg (List.prod_nonneg fun _ hz => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
        positivity) (sq_nonneg _)

/-- The squared norm of the whole removal array costs the product of the
original annular counts divided by `r²`, once per assigned slot. The fixed
total sector and the whole complementary spectator are retained. -/
theorem responseCalibration_divided_removal_array_le {k : ℕ} (ann : Fin k → J)
    (m : ℕ) (r : ℝ) (R : Finset (∀ j, Occupation (dim j)))
    (u : (∀ j, Occupation (dim j)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (n : J → ℕ) (hn : ∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j)
    (ha : ∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m + k)
    (hu : ∀ a ∈ R, countNumberSector S (m + k)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let x := ∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a)
    (∑ i : ResponseCalibrationModeChoices dim ann,
      ‖(responseCalibrationCreateWord dim S e he ρ m r (responseCalibrationAssignedWord dim ann i)).adjoint x‖^2) ≤
      (∏ j, (n (ann j) : ℝ) / r^2) * ‖x‖^2 := by
  classical
  intro V x
  have hOrtho : OrthogonalFamily ℂ (fun _ : ∀ j, Occupation (dim j) =>
      (relativeEntry_wickOccupationColumns S e he ho).rem.E)
      (fun a => V (responseCalibrationFlatten dim ρ a)) :=
    fun _ _ h => (relativeEntry_wickOccupationColumns S e he ho).orthogonal _ _ (fun e => h (flatten_inj dim ρ e))
  have hNorm : ‖x‖^2 = ∑ a ∈ R, ‖u a‖^2 := hOrtho.norm_sum u R
  rw [hNorm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => removal_word_energy dim S e he ho ρ m r
    (responseCalibrationAssignedWord dim ann i) R u
    (fun a h => by simpa [responseCalibrationAssignedWord] using ha a h)
    (fun a h => by simpa [responseCalibrationAssignedWord] using hu a h)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a har
  simp only [responseCalibrationAssignedWord, List.map_ofFn, List.prod_ofFn, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (∑ i : ResponseCalibrationModeChoices dim ann, ∏ j, (a (ann j) (i j) : ℝ) / r^2) ≤ _
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun j i => (a (ann j) i : ℝ) / r^2)]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  intro j _
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn a har (ann j)) (sq_nonneg r)

end Physical
end QG.Scalar.Fields

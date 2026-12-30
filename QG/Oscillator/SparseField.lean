import QG.Oscillator.EntryBounds
import QG.Oscillator.FieldCore
import QG.Spectral.SparseDisplacement

/-! Occupation matrix and weighted displacement estimates for Stone fields. -/

noncomputable section

open Filter
open scoped InnerProductSpace

namespace QG.Oscillator

open ScalarModel Recognition QG.Spectral

variable {n g s : ℕ} {hbar : ℝ} {H : Hilbert}

private theorem coreEntry_letter (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (v : Variable n) (i j : Occupation n) :
    coreEntry hh U (polyOp hbar v) i j =
      (if i = j - step (direction v) then lowerCoeff hbar v j else 0) +
        (if i = j + step (direction v) then upperCoeff hbar v j else 0) := by
  unfold coreEntry
  rw [letter_on_unitPoly hh U]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right]
  change lowerCoeff hbar v j * coreEntry hh U 1 i (j - step (direction v)) +
    upperCoeff hbar v j * coreEntry hh U 1 i (j + step (direction v)) = _
  rw [coreEntry_one, coreEntry_one]
  split <;> split <;> simp_all

private theorem norm_lowerCoeff (hh : 0 < hbar) (v : Variable n) (j : Occupation n) :
    ‖lowerCoeff hbar v j‖ = scale hbar * Real.sqrt (j (direction v)) := by
  cases v <;> simp [lowerCoeff, Complex.norm_real,
    Real.norm_of_nonneg (scale_pos hh).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem norm_upperCoeff (hh : 0 < hbar) (v : Variable n) (j : Occupation n) :
    ‖upperCoeff hbar v j‖ = scale hbar * Real.sqrt ((j (direction v) : ℝ) + 1) := by
  cases v <;> simp [upperCoeff, Complex.norm_real,
    Real.norm_of_nonneg (scale_pos hh).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem weighted_letter_entry_le (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (v : Variable n) (i j : Occupation n) {w K : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hlo : i = j - step (direction v) → w * ‖lowerCoeff hbar v j‖ ≤ K)
    (hup : i = j + step (direction v) → w * ‖upperCoeff hbar v j‖ ≤ K) :
    w * ‖coreEntry hh U (polyOp hbar v) i j‖ ≤ 2 * K := by
  rw [coreEntry_letter hh U]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add, two_mul]
  apply add_le_add
  · split
    · exact hlo ‹_›
    · simpa only [norm_zero, mul_zero] using hK
  · split
    · exact hup ‹_›
    · simpa only [norm_zero, mul_zero] using hK

private theorem norm_letter_entry_le (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (v : Variable n) (i j : Occupation n) :
    ‖coreEntry hh U (polyOp hbar v) i j‖ ≤ (2 * scale hbar) * shiftLevel j := by
  have hm : (j (direction v) : ℝ) ≤ (level j : ℝ) :=
    Nat.cast_le.mpr (occupation_le_level j (direction v))
  have hu : (j (direction v) : ℝ) + 1 ≤ shiftLevel j := by
    unfold shiftLevel
    linarith
  have hs : Real.sqrt (shiftLevel j) ≤ shiftLevel j :=
    Real.sqrt_le_self_iff.mpr (Or.inr (shiftLevel_one j))
  have hlo : Real.sqrt (j (direction v)) ≤ shiftLevel j :=
    (Real.sqrt_le_sqrt ((le_add_of_nonneg_right zero_le_one).trans hu)).trans hs
  have hup : Real.sqrt ((j (direction v) : ℝ) + 1) ≤ shiftLevel j :=
    (Real.sqrt_le_sqrt hu).trans hs
  have hb := weighted_letter_entry_le hh U v i j (w := 1) (K := scale hbar * shiftLevel j)
    zero_le_one (mul_nonneg (scale_pos hh).le (shiftLevel_pos j).le)
    (fun _ => by simpa only [norm_lowerCoeff hh, one_mul] using
      mul_le_mul_of_nonneg_left hlo (scale_pos hh).le)
    (fun _ => by simpa only [norm_upperCoeff hh, one_mul] using
      mul_le_mul_of_nonneg_left hup (scale_pos hh).le)
  simpa only [one_mul, mul_assoc] using hb

private theorem log_letter_entry_le (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    {d : Occupation n → ℝ} {L : ℝ} (hL : 0 ≤ L) (hl : LogSteps d L)
    (v : Variable n) (i j : Occupation n) :
    |Real.log (d i) - Real.log (d j)| * ‖coreEntry hh U (polyOp hbar v) i j‖ ≤
      (2 * scale hbar) * L := by
  refine (weighted_letter_entry_le hh U v i j (abs_nonneg _) (K := scale hbar * L)
    (mul_nonneg (scale_pos hh).le hL) ?_ ?_).trans_eq (mul_assoc _ _ _).symm
  · intro hi
    rw [hi, norm_lowerCoeff hh, mul_left_comm]
    by_cases hj : j (direction v) = 0
    · simp [hj, mul_nonneg (scale_pos hh).le hL]
    let m := j - step (direction v)
    have hm : m + step (direction v) = j :=
      tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hj))
    have hc : (m (direction v) : ℝ) + 1 = j (direction v) := by
      have he := congrFun hm (direction v)
      simp only [Pi.add_apply, step_self] at he
      exact_mod_cast he
    have h := hl m (direction v)
    rw [hm, abs_sub_comm, add_comm (1 : ℝ), hc] at h
    exact mul_le_mul_of_nonneg_left h (scale_pos hh).le
  · intro hi
    rw [hi, norm_upperCoeff hh, mul_left_comm, add_comm ((j (direction v) : ℝ))]
    exact mul_le_mul_of_nonneg_left (hl j (direction v)) (scale_pos hh).le

variable (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))

/-- Matrix entries of the Stone field in the normalized occupation basis. -/
def fieldEntry (z : Label) (i j : Occupation (g + s)) : ℂ :=
  coreEntry hh U (fieldPoly hbar (B.project z.1) (B.project z.2)) i j

theorem fieldEntry_columns (z : Label) :
    MatrixColumns (fields hh B U z).operator (occupationBasis hh U) (fieldEntry hh B U z) :=
  coreEntry_columns hh U (field_core hh B U z)

private theorem fieldEntry_sum (z : Label) (i j : Occupation (g + s)) :
    fieldEntry hh B U z i j = ∑ t : Fin (g + s),
      (((B.project z.2 t / hbar : ℝ) : ℂ) * coreEntry hh U (polyOp hbar (.inl t)) i j -
        ((B.project z.1 t / hbar : ℝ) : ℂ) * coreEntry hh U (polyOp hbar (.inr t)) i j) := by
  simp only [fieldEntry, fieldPoly, coreEntry, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sum, map_sub, map_smul, inner_sum, inner_sub_right, inner_smul_right]

theorem fieldEntry_neighbor (z : Label) {i j : Occupation (g + s)}
    (h : fieldEntry hh B U z i j ≠ 0) :
    ∃ t, i = j + step t ∨ (0 < j t ∧ i = j - step t) := by
  classical
  contrapose! h
  rw [fieldEntry_sum]
  apply Finset.sum_eq_zero
  intro t _
  have hup : i ≠ j + step t := (h t).1
  have hlo (v : Variable (g + s)) (hv : direction v = t) :
      (if i = j - step (direction v) then lowerCoeff hbar v j else 0) = 0 := by
    split
    · rename_i hi
      have hj : j t = 0 := Nat.eq_zero_of_not_pos fun hj => (h t).2 hj (by simpa only [hv] using hi)
      exact lowerCoeff_eq_zero (by simpa only [hv] using hj)
    · rfl
  rw [coreEntry_letter hh U, coreEntry_letter hh U, hlo (.inl t) rfl, hlo (.inr t) rfl]
  simp [direction, hup]

theorem fieldEntry_shift (z : Label) {i j : Occupation (g + s)}
    (h : fieldEntry hh B U z i j ≠ 0) : Shift 1 i j := by
  obtain ⟨t, rfl | ⟨_, rfl⟩⟩ := fieldEntry_neighbor hh B U z h
  · exact Shift.up _ _
  · exact Shift.down _ _

theorem fieldEntry_sparse (z : Label) : SparseMatrix (fieldEntry hh B U z) (2 * (g + s)) := by
  classical
  apply SparseMatrix.ofHermitian ((fieldEntry_columns hh B U z).hermitian
    (realSymmetric (fields hh B U z) (f := id) measurable_id))
  intro j
  let up : Fin (g + s) → Occupation (g + s) := fun t => j + step t
  let down : Fin (g + s) → Occupation (g + s) := fun t => j - step t
  refine ⟨Finset.univ.image up ∪ Finset.univ.image down, ?_, ?_⟩
  · have hu : (Finset.univ.image up).card ≤ g + s := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := up)
    have hd : (Finset.univ.image down).card ≤ g + s := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := down)
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro i hi
    obtain ⟨t, e | ⟨_, e⟩⟩ := fieldEntry_neighbor hh B U z hi
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, e.symm⟩)

private theorem weighted_fieldEntry_le {R w K : ℝ} (z : Label)
    (hz : ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R) (i j : Occupation (g + s))
    (hw : 0 ≤ w) (hK : 0 ≤ K)
    (h : ∀ v : Variable (g + s), w * ‖coreEntry hh U (polyOp hbar v) i j‖ ≤ K) :
    w * ‖fieldEntry hh B U z i j‖ ≤ (↑(g + s) : ℝ) * (R / hbar) * K := by
  let q := B.project z.1
  let p := B.project z.2
  have ha (t : Fin (g + s)) : ‖((p t / hbar : ℝ) : ℂ)‖ + ‖((q t / hbar : ℝ) : ℂ)‖ ≤ R / hbar := by
    rw [Complex.norm_real, Complex.norm_real, norm_div, norm_div, Real.norm_of_nonneg hh.le,
      ← add_div]
    apply div_le_div_of_nonneg_right _ hh.le
    have hq := PiLp.norm_apply_le q t
    have hp := PiLp.norm_apply_le p t
    exact (add_le_add hp hq).trans (by simpa only [p, q, add_comm] using hz)
  have ht (t : Fin (g + s)) :
      w * ‖((p t / hbar : ℝ) : ℂ) * coreEntry hh U (polyOp hbar (.inl t)) i j -
        ((q t / hbar : ℝ) : ℂ) * coreEntry hh U (polyOp hbar (.inr t)) i j‖ ≤ (R / hbar) * K := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
    simp only [norm_mul, mul_add, mul_left_comm w]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h (.inl t)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (h (.inr t)) (norm_nonneg _))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (ha t) hK
  rw [fieldEntry_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun t _ => ht t).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

theorem fieldEntry_bound (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Resolution g s) (z : Label), ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R →
      ∀ i j, ‖fieldEntry hh B U z i j‖ ≤ C * shiftLevel j := by
  let D := (↑(g + s) : ℝ) * (R / hbar) * (2 * scale hbar)
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro B z hz i j
  have hscale := (scale_pos hh).le
  have hlevel := (shiftLevel_pos j).le
  have h := weighted_fieldEntry_le hh B U z hz i j (w := 1) (K := (2 * scale hbar) * shiftLevel j)
    zero_le_one (by positivity) (fun v => by simpa only [one_mul] using norm_letter_entry_le hh U v i j)
  exact (show ‖fieldEntry hh B U z i j‖ ≤ D * shiftLevel j by
    simpa only [one_mul, D, mul_assoc] using h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (shiftLevel_pos j).le)

theorem fieldEntry_logStep {d : Occupation (g + s) → ℝ} {L : ℝ}
    (hl : LogSteps d L) (z : Label) {i j : Occupation (g + s)}
    (h : fieldEntry hh B U z i j ≠ 0) : |Real.log (d i) - Real.log (d j)| ≤ L := by
  obtain ⟨t, rfl | ⟨hj, rfl⟩⟩ := fieldEntry_neighbor hh B U z h
  · exact hl.unit j t
  · rw [abs_sub_comm]
    have he := hl.unit (j - step t) t
    rwa [tsub_add_cancel_of_le (step_le hj)] at he

theorem fieldEntry_log_bound {d : Occupation (g + s) → ℝ} {L R : ℝ}
    (hL : 0 ≤ L) (hl : LogSteps d L) (z : Label)
    (hz : ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R) (i j : Occupation (g + s)) :
    |Real.log (d i) - Real.log (d j)| * ‖fieldEntry hh B U z i j‖ ≤
      (↑(g + s) : ℝ) * (R / hbar) * (2 * scale hbar) * L := by
  have hscale := (scale_pos hh).le
  simpa only [mul_assoc] using weighted_fieldEntry_le hh B U z hz i j
    (abs_nonneg _) (K := (2 * scale hbar) * L) (by positivity) (fun v => log_letter_entry_le hh U hL hl v i j)

theorem field_displacement_bound (R L p : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Resolution g s) (d : Occupation (g + s) → ℝ), (∀ i, 1 ≤ d i) →
      LogSteps d L → Tendsto d cofinite atTop →
      ∀ (z : Label), ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R →
      ∀ x y : H.E, Graph ((weightSpectrum (occupationBasis hh U) d).power p) x y →
        (weightSpectrum (occupationBasis hh U) d).graphBound p (disp hh B U z x) (C * ‖y‖) := by
  let K := (↑(g + s) : ℝ) * (R / hbar) * (2 * scale hbar) * L
  refine ⟨Real.exp ((↑(2 * (g + s)) : ℝ) * (Real.exp (p * L) * p * K)), Real.exp_pos _, ?_⟩
  intro B d hd hl ht z hz x y hy
  have hscale := (scale_pos hh).le
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  simpa only [one_smul] using (fieldEntry_sparse hh B U z).displacementLog (fields_stone hh B U z)
    (fieldEntry_columns hh B U z) hd ht hp hK (fun _ _ hi => fieldEntry_logStep hh B U hl z hi)
    (fun i j _ => fieldEntry_log_bound hh B U hL hl z hz i j) hy

end QG.Oscillator

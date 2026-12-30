import QG.ScalarModel.BlackHoles.Barriers

/-! Volumes IV and V · The incident and outgoing ports are ordered horizon first, spatial
infinity second. Both phases enter `sp:IV:eq:fullbarrier` and `sp:V:fullbarrier`. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

variable (F : Barrier) {s : Species} {l : ℕ} {z : ℝ}

theorem barrier_flux (hs : validMode s l) (hz : 0 < z) :
    ‖F.A s l z‖^2 - ‖F.B s l z‖^2 = 1 := by
  obtain ⟨f, ha, hb⟩ := F.solutions s l hs z hz
  rw [ha, hb]
  exact f.flux

theorem one_le_A (hs : validMode s l) (hz : 0 < z) :
    1 ≤ ‖F.A s l z‖ := by
  nlinarith [barrier_flux F hs hz, norm_nonneg (F.A s l z), sq_nonneg ‖F.B s l z‖]

theorem A_ne_zero (hs : validMode s l) (hz : 0 < z) : F.A s l z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (one_le_A F hs hz))

theorem transmission_bounds (hs : validMode s l) (hz : 0 < z) :
    0 < Γ F s l z ∧ Γ F s l z ≤ 1 := by
  rw [Γ, norm_inv]
  have h := one_le_A F hs hz
  exact ⟨pow_pos (inv_pos.mpr (zero_lt_one.trans_le h)) _,
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)⟩

variable (i : ModeIndex)

theorem reflect_balance (hz : 0 < z) :
    ‖reflectOut F i z‖^2 + Γ F i.type i.degree z = 1 := by
  have ha := norm_ne_zero_iff.mpr (A_ne_zero F i.high hz)
  rw [reflectOut, BH.trans, Γ, norm_mul, norm_inv, mul_pow, inv_pow]
  rw [← add_one_mul, ← eq_add_of_sub_eq' (barrier_flux F i.high hz)]
  exact mul_inv_cancel₀ (pow_ne_zero _ ha)

theorem reflect_norm : ‖reflectIn F i z‖ = ‖reflectOut F i z‖ := by
  simp [reflectIn, reflectOut]

private theorem complex_flux (hz : 0 < z) :
    F.A i.type i.degree z * conj (F.A i.type i.degree z) -
      F.B i.type i.degree z * conj (F.B i.type i.degree z) = 1 := by
  rw [mul_comm, mul_comm (F.B _ _ _), Complex.conj_mul', Complex.conj_mul']
  exact_mod_cast barrier_flux F i.high hz

/-- The outgoing amplitudes obtained from a solution and its complex conjugate
solve the incident boundary-value problem with the canonical scattering matrix. -/
theorem scattering_transfer (hz : 0 < z) (c d : ℂ) :
    (scattering F i z).mulVec ![c, F.B i.type i.degree z * c + conj (F.A i.type i.degree z) * d] =
      ![d, F.A i.type i.degree z * c + conj (F.B i.type i.degree z) * d] := by
  have ha := (map_ne_zero (starRingEnd ℂ)).mpr (A_ne_zero F i.high hz)
  funext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, scattering, reflectIn, reflectOut, BH.trans]
  · field_simp
    ring
  · field_simp
    linear_combination -c * complex_flux F i hz

theorem scattering_unitary (hz : 0 < z) :
    scattering F i z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hd (r : ℂ) (hr : ‖r‖ = ‖reflectOut F i z‖) :
      conj r * r + conj (BH.trans F i z) * BH.trans F i z = 1 := by
    rw [Complex.conj_mul', Complex.conj_mul', hr]
    change _ + (↑‖(F.A i.type i.degree z)⁻¹‖ : ℂ)^2 = _
    have h := reflect_balance F i hz
    unfold Γ at h
    exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, scattering]
  · exact hd _ (reflect_norm F i)
  · simp [reflectIn, reflectOut]
    ring
  · simp [reflectIn, reflectOut]
    ring
  · rw [add_comm]
    exact hd _ rfl

theorem transmission_smooth (j : ℕ) :
    ContDiffOn ℝ j (BH.trans F i) (Set.Ioi 0) :=
  (F.smooth _ _ i.high j).1.inv (fun _ hz => A_ne_zero F i.high hz)

theorem reflection_smooth (j : ℕ) :
    ContDiffOn ℝ j (reflectOut F i) (Set.Ioi 0) ∧
    ContDiffOn ℝ j (reflectIn F i) (Set.Ioi 0) := by
  have hb := (F.smooth _ _ i.high j).2
  have ht := transmission_smooth F i j
  exact ⟨hb.mul ht, (Complex.conjCLE.contDiff.comp_contDiffOn hb).neg.mul ht⟩

theorem gamma_smooth (hs : validMode s l) (j : ℕ) :
    ContDiffOn ℝ j (Γ F s l) (Set.Ioi 0) := by
  let i : ModeIndex := ⟨s, l, 0, hs⟩
  exact (transmission_smooth F i j).norm_sq (𝕜 := ℂ)

end QG.Scalar.Barriers

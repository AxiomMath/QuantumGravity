import QG.Scalar.Scattering.Reserves.ReserveAxialColumns

/-! Positive-measure axial bands inside the all-shapes four-leg reserve. -/

noncomputable section
open Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve
open private reserveIsLargest isOpen_reserveIsLargest reserveIsLargest_unique
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns
open private reserveAxialEdge reserveAxialEdge_strictAnti from QG.Scalar.Scattering.Reserves.ReserveAxialBands
open private reserve_transverse_unit from QG.Scalar.Scattering.Reserves.ReserveLargeSeed

/-- Only the four legs enter this band. All unit shapes remain available
to the original reserve projection. -/
def fourReserveAxialBand (P : Space3) (D : Set ℝ) : Set (Shell 4) :=
  {q | (∀ k, |⟪P,q k⟫_ℝ| < ‖P‖ * ‖q k‖) ∧
    ∃ i, ‖q i‖ ∈ D ∧ reserveIsLargest q i}

theorem isOpen_fourReserveAxialBand_joint {D : Set ℝ} (hD : IsOpen D) :
    IsOpen {z : Space3 × Shell 4 | z.2 ∈ fourReserveAxialBand z.1 D} := by
  let U (k : Fin 4) : Set (Space3 × Shell 4) :=
    {z | |⟪z.1,z.2 k⟫_ℝ| < ‖z.1‖ * ‖z.2 k‖}
  let V (i : Fin 4) : Set (Space3 × Shell 4) :=
    {z | ‖z.2 i‖ ∈ D ∧ reserveIsLargest z.2 i}
  have hU (k : Fin 4) : IsOpen (U k) := by
    have hq : Continuous (fun z : Space3 × Shell 4 => z.2 k) :=
      (continuous_apply k).comp continuous_snd
    exact isOpen_lt (continuous_fst.inner hq).abs (continuous_fst.norm.mul hq.norm)
  have hV (i : Fin 4) : IsOpen (V i) :=
    (hD.preimage ((continuous_apply i).comp continuous_snd).norm).inter
      ((isOpen_reserveIsLargest i).preimage continuous_snd)
  have h := (isOpen_iInter_of_finite hU).inter (isOpen_iUnion hV)
  convert h using 1
  ext z
  simp only [fourReserveAxialBand, U, V, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]

theorem isOpen_fourReserveAxialBand (P : Space3) {D : Set ℝ} (hD : IsOpen D) :
    IsOpen (fourReserveAxialBand P D) :=
  (isOpen_fourReserveAxialBand_joint hD).preimage (continuous_const.prodMk continuous_id)

theorem fourReserveAxialBand_joint_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (P : Space3) (q : Shell 4) (D : Set ℝ) :
    R ∘ q ∈ fourReserveAxialBand (R P) D ↔ q ∈ fourReserveAxialBand P D := by
  simp only [fourReserveAxialBand, mem_ofPred_eq, reserveIsLargest, Function.comp_apply,
    R.norm_map, R.inner_map_map]

theorem fourReserveAxialBand_perm (P : Space3) (q : Shell 4) (D : Set ℝ)
    (σ : Equiv.Perm (Fin 4)) :
    q ∘ σ ∈ fourReserveAxialBand P D ↔ q ∈ fourReserveAxialBand P D := by
  refine and_congr (σ.forall_congr fun _ => Iff.rfl) ?_
  refine σ.exists_congr fun i => and_congr_right fun _ => σ.forall_congr fun k => ?_
  simp only [Function.comp_apply, ne_eq, σ.injective.eq_iff]

private theorem fourReserveAxialBand_seed {P : Space3} (hP : P ≠ 0) {D : Set ℝ} {t : ℝ}
    (ht : t ∈ Ioo (29/100 : ℝ) (31/100)) (htD : t ∈ D) :
    (unitShapes 4 ∩ fourReserveAxialBand P D).Nonempty := by
  obtain ⟨e, he, heP⟩ := reserve_transverse_unit hP
  let a : Fin 4 → ℝ := ![1/4, -t, 1/4, -(1/2-t)]
  let q : Shell 4 := fun i => a i • e
  have hnorm (i : Fin 4) : ‖q i‖ = |a i| := by simp [q, norm_smul, he, Real.norm_eq_abs]
  have ht₀ : 0 < t := by linarith [ht.1]
  have hu : 0 < 1/2 - t := by linarith [ht.2]
  have h₀ : ‖q 0‖ = 1/4 := by rw [hnorm]; norm_num [a]
  have h₁ : ‖q 1‖ = t := by rw [hnorm]; simp [a, abs_of_pos ht₀]
  have h₂ : ‖q 2‖ = 1/4 := by rw [hnorm]; norm_num [a]
  have h₃ : ‖q 3‖ = 1/2 - t := by
    rw [hnorm]
    change |-(1/2 - t)| = _
    rw [abs_neg, abs_of_pos hu]
  have hnz (i : Fin 4) : q i ≠ 0 := by
    apply norm_pos_iff.mp
    fin_cases i
    · rw [show ‖q ⟨0, by decide⟩‖ = 1/4 from h₀]; norm_num
    · exact h₁.symm ▸ ht₀
    · rw [show ‖q ⟨2, by decide⟩‖ = 1/4 from h₂]; norm_num
    · exact h₃.symm ▸ hu
  refine ⟨q, ⟨hnz, ?_⟩, ⟨?_, 1, h₁.symm ▸ htD, ?_⟩⟩
  · apply Prod.ext
    · simp only [total, Prod.fst_sum, nullVec]
      rw [Fin.sum_univ_four, h₀, h₁, h₂, h₃]
      ring
    · simp only [total, Prod.snd_sum, nullVec]
      change (∑ i, a i • e) = 0
      rw [← Finset.sum_smul, Fin.sum_univ_four]
      have hsum : a 0 + a 1 + a 2 + a 3 = 0 := by simp [a]; ring
      rw [hsum, zero_smul]
  · intro k
    have hz : ⟪P,q k⟫_ℝ = 0 := by simp [q, real_inner_smul_right, heP]
    rw [hz, abs_zero]
    exact mul_pos (norm_pos_iff.mpr hP) (norm_pos_iff.mpr (hnz k))
  · intro k hk
    fin_cases k
    · change ‖q 0‖ < ‖q 1‖
      rw [h₀, h₁]; linarith [ht.1]
    · exact (hk rfl).elim
    · change ‖q 2‖ < ‖q 1‖
      rw [h₂, h₁]; linarith [ht.1]
    · change ‖q 3‖ < ‖q 1‖
      rw [h₃, h₁]; linarith [ht.1]

theorem fourReserveAxialBand_measure_pos (c : Constants) (ϑ : Cutoff) {P : Space3}
    (hP : P ≠ 0) (l : ℕ) :
    0 < occupationRestMeasure 2 (fourReserveAxialBand P (reserveAxialInterval l)) := by
  obtain ⟨t,ht₁,ht₂⟩ := exists_between (reserveAxialEdge_strictAnti (Nat.lt_succ_self l))
  have hlow : (29/100 : ℝ) ≤ reserveAxialEdge (l+1) := le_add_of_nonneg_right (by positivity)
  have hu : reserveAxialEdge l ≤ 31/100 :=
    (reserveAxialEdge_strictAnti.antitone (Nat.zero_le l)).trans (by norm_num [reserveAxialEdge])
  exact reserve_restMeasure_open_pos c ϑ (isOpen_fourReserveAxialBand P isOpen_Ioo)
    (fourReserveAxialBand_seed hP ⟨hlow.trans_lt ht₁, ht₂.trans_le hu⟩ ⟨ht₁,ht₂⟩)

theorem fourReserveAxialBand_disjoint (P : Space3) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (fourReserveAxialBand P (reserveAxialInterval k))
      (fourReserveAxialBand P (reserveAxialInterval l)) := by
  have h {a b : ℕ} (hab : a < b) :
      Disjoint (fourReserveAxialBand P (reserveAxialInterval a))
        (fourReserveAxialBand P (reserveAxialInterval b)) := by
    refine Set.disjoint_left.mpr fun q hq hr => ?_
    obtain ⟨i,hi,hiMax⟩ := hq.2
    obtain ⟨j,hj,hjMax⟩ := hr.2
    have he := reserveIsLargest_unique hiMax hjMax
    subst j
    exact hi.1.not_ge (hj.2.le.trans (reserveAxialEdge_strictAnti.antitone hab))
  rcases lt_or_gt_of_ne hkl with hk | hl
  · exact h hk
  · exact (h hl).symm

end QG.Scalar.Scattering

import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter
import QG.Scalar.Measurements.Stations.Writing.StationWriterPair

/-! Assemble strong-star approximants for finitely supported writers. -/

noncomputable section

open scoped ENNReal
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {H : Hilbert}

private theorem stationWriterEntry_sum (s : Finset ℕ) (B : ℕ → Op H) (j : ℕ) :
    faceWriterEntry (∑ i ∈ s, (idleAxis H i).comp (B i)) j =
      if j ∈ s then B j else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change ((∑ i ∈ s, (idleAxis H i).comp (B i)) x) j = _
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, idleAxis, lp.singleContinuousLinearMap_apply,
    lp.single_apply, Pi.single_apply]
  let _ : DecidableEq ℕ := fun i j => Classical.propDecidable (i = j)
  calc
    _ = if j ∈ s then B j x else 0 := Finset.sum_ite_eq s j (fun i => B i x)
    _ = _ := by split_ifs <;> rfl

/-- A writer with zero rows outside `s` is the sum of its rows inserted
in their original idle coordinates. -/
theorem stationWriterRows_eq_sum (T : Between H (joint H ℕ)) (s : Finset ℕ)
    (hz : ∀ i ∉ s, faceWriterEntry T i = 0) :
    T = ∑ i ∈ s, (idleAxis H i).comp (faceWriterEntry T i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change faceWriterEntry T j x =
    faceWriterEntry (∑ i ∈ s, (idleAxis H i).comp (faceWriterEntry T i)) j x
  rw [stationWriterEntry_sum]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, hz j hj]

private theorem stationWriterRows_adjoint_apply (s : Finset ℕ) (B : ℕ → Op H)
    (y : (joint H ℕ).E) :
    (∑ i ∈ s, (idleAxis H i).comp (B i)).adjoint y = ∑ i ∈ s, (B i).adjoint (y i) := by
  simp only [map_sum, ContinuousLinearMap.adjoint_comp, sum_apply,
    ContinuousLinearMap.comp_apply, idleAxisAdjoint]

/-- A supported writer whose entries belong to the generated algebra can
be approximated on one vector and one adjoint vector by a writer with
entries in the original star subalgebra and the same allowed support. -/
theorem stationWriterRows_exists (S : StarSubalgebra ℂ (Op H))
    (T : Between H (joint H ℕ)) (s : Finset ℕ)
    (hT : ∀ i, faceWriterEntry T i ∈ generated (S : Set (Op H)))
    (hz : ∀ i ∉ s, faceWriterEntry T i = 0)
    (x : H.E) (y : (joint H ℕ).E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Between H (joint H ℕ), (∀ i, faceWriterEntry A i ∈ S) ∧
      (∀ i ∉ s, faceWriterEntry A i = 0) ∧
      ‖A x - T x‖ < δ ∧ ‖A.adjoint y - T.adjoint y‖ < δ := by
  let ε := δ / ((s.card : ℝ) + 1)
  have hDenom : 0 < (s.card : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hDenom
  have hTotal : (∑ _ ∈ s, ε) < δ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (s.card : ℝ) * ε < ((s.card : ℝ) + 1) * ε :=
        mul_lt_mul_of_pos_right (lt_add_one _) hε
      _ = δ := by
        dsimp only [ε]
        field_simp
  have hRows (i : ℕ) : ∃ B : Op H, B ∈ S ∧ ‖B x - faceWriterEntry T i x‖ < ε ∧
      ‖B.adjoint (y i) - (faceWriterEntry T i).adjoint (y i)‖ < ε := by
    obtain ⟨_, ⟨B, hB, rfl⟩, hDist⟩ :=
      Metric.mem_closure_iff.mp (stationWriterPair_mem S _ (hT i) x (y i)) ε hε
    rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hDist
    exact ⟨B, hB, hDist⟩
  choose B hBS hBx hBy using hRows
  let A : Between H (joint H ℕ) := ∑ i ∈ s, (idleAxis H i).comp (B i)
  have hA (j : ℕ) : faceWriterEntry A j = if j ∈ s then B j else 0 :=
    stationWriterEntry_sum s B j
  have hRecon := stationWriterRows_eq_sum T s hz
  refine ⟨A, fun j => ?_, fun j hj => by rw [hA, ite_eq_right hj], ?_, ?_⟩
  · rw [hA]
    split_ifs
    · exact hBS j
    · exact S.zero_mem
  · have hTx : T x = ∑ i ∈ s, idleAxis H i (faceWriterEntry T i x) := by
      conv_lhs => rw [hRecon]
      simp only [sum_apply, ContinuousLinearMap.comp_apply]
    calc
      ‖A x - T x‖ = ‖∑ i ∈ s, idleAxis H i (B i x - faceWriterEntry T i x)‖ := by
        rw [hTx]
        simp only [A, sum_apply, ContinuousLinearMap.comp_apply,
          ← Finset.sum_sub_distrib, map_sub]
      _ ≤ ∑ i ∈ s, ‖idleAxis H i (B i x - faceWriterEntry T i x)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ s, ε := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [idleAxis, lp.singleContinuousLinearMap_apply,
          lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using (hBx i).le
      _ < δ := hTotal
  · have hTy : T.adjoint y = ∑ i ∈ s, (faceWriterEntry T i).adjoint (y i) := by
      conv_lhs => rw [hRecon]
      exact stationWriterRows_adjoint_apply s (faceWriterEntry T) y
    calc
      ‖A.adjoint y - T.adjoint y‖ =
          ‖∑ i ∈ s, ((B i).adjoint (y i) - (faceWriterEntry T i).adjoint (y i))‖ := by
        rw [hTy, stationWriterRows_adjoint_apply s B y, ← Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, ‖(B i).adjoint (y i) - (faceWriterEntry T i).adjoint (y i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ s, ε := Finset.sum_le_sum fun i _ => (hBy i).le
      _ < δ := hTotal

end QG.Scalar.Measurements.Stations

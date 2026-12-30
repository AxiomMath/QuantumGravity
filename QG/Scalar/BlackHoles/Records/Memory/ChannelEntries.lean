import QG.Scalar.BlackHoles.Records.Memory.ChoiEntries

/-! Uniform control of finite input matrix entries extends to complete error
on arbitrary reference systems without a factor from the output dimension. -/

noncomputable section
open scoped Classical InnerProductSpace ENNReal
namespace QG.Scalar.Records
open ScalarModel Recognition Witness

variable {ι : Type} [Fintype ι] {K : Hilbert}

private def idleEntry (T : Op (joint K ι)) (i j : ι) : Op K :=
  (idleAxis K i).adjoint.comp (T.comp (idleAxis K j))

omit [Fintype ι] in
private theorem idleAxis_norm_le (i : ι) : ‖idleAxis K i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [idleAxis, lp.singleContinuousLinearMap_apply, one_mul]
  exact (lp.norm_single (E := fun _ : ι => K.E) (by norm_num : 0 < (2 : ℝ≥0∞)) i x).le

private theorem idleEntry_norm_le (T : Op (joint K ι)) (i j : ι) :
    ‖idleEntry T i j‖ ≤ ‖T‖ := by
  unfold idleEntry
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  calc
    _ ≤ 1 * (‖T‖ * 1) :=
      mul_le_mul (idleAxis_norm_le i)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (idleAxis_norm_le j) (norm_nonneg T)))
        (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, mul_one]

private theorem idle_sum_axes (v : Idle K ι) : (∑ i, idleAxis K i (v i)) = v := by
  simpa only [tsum_fintype, idleAxis, lp.singleContinuousLinearMap_apply] using
    (lp.hasSum_single ENNReal.ofNat_ne_top v).tsum_eq

private theorem idleEntry_sum (T : Op (joint K ι)) :
    (∑ i, ∑ j, unitBlock i j (idleEntry T i j)) = T := by
  apply operatorDiag (H := joint K ι)
  intro v
  calc
    _ = ∑ i, ∑ j, ⟪idleAxis K i (v i), T (idleAxis K j (v j))⟫_ℂ := by
      simp only [sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [unitBlockEntry (K := K), idleEntry, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪∑ i, idleAxis K i (v i), T (∑ j, idleAxis K j (v j))⟫_ℂ := by
      rw [sum_inner]
      simp only [map_sum, inner_sum]
    _ = _ := by simp only [idle_sum_axes]

private theorem read_finset {H : Hilbert} (ρ : State H) {α : Type} (s : Finset α)
    (f : α → Op H) : ρ.read (∑ i ∈ s, f i) = ∑ i ∈ s, ρ.read (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Density.read]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, readAdd, ih]

/-- A bound uniform over input basis entries and output contractions
controls the full complete error. The constant depends only on the input
dimension. -/
theorem completeError_le_entries [Nonempty ι] (A B : Channel (Register ι) K) {e : ℝ}
    (h : ∀ (i j : ι) (T : Op K), ‖T‖ ≤ 1 →
      ‖⟪ket i,(A.pull T - B.pull T) (ket j)⟫_ℂ‖ ≤ e) :
    completeError A B Set.univ ≤ (Fintype.card ι : ℝ) ^ 2 * e := by
  obtain ⟨σ,hA,_⟩ := extendedState A (bellDensity ι)
  obtain ⟨τ,hB,_⟩ := extendedState B (bellDensity ι)
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : predual σ τ ≤ (Fintype.card ι : ℝ) * e := by
    apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
    rintro _ ⟨T, _, hT, rfl⟩
    rw [← idleEntry_sum T, read_finset (H := joint K ι), read_finset (H := joint K ι)]
    simp only [read_finset (H := joint K ι), ← Finset.sum_sub_distrib]
    have hb (i j : ι) :
        ‖σ.read (unitBlock i j (idleEntry T i j)) -
          τ.read (unitBlock i j (idleEntry T i j))‖ ≤ e / (Fintype.card ι : ℝ) := by
      rw [le_div_iff₀ hd, mul_comm]
      have h' := h i j (idleEntry T i j) ((idleEntry_norm_le T i j).trans hT)
      rw [sub_apply, inner_sub_right, bell_block, bell_block, ← mul_sub, norm_mul,
        Complex.norm_natCast, ← hA, ← hB, ← readBlock, ← readBlock] at h'
      exact h'
    calc
      _ ≤ ∑ i : ι, ‖∑ j : ι, (σ.read (unitBlock i j (idleEntry T i j)) -
            τ.read (unitBlock i j (idleEntry T i j)))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ∑ _j : ι, e / (Fintype.card ι : ℝ) := by
        exact Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hb i j)
      _ = (Fintype.card ι : ℝ) * e := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  exact (choi_completeError A B Set.univ hA hB).trans (by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hd.le)

end QG.Scalar.Records

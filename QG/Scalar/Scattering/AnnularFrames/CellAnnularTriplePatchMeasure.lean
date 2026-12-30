import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMeasure

/-! The balanced sorted patch and its complementary region have positive
measure in the actual rest carrier. -/

noncomputable section
open Filter MeasureTheory Set Function
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

set_option maxHeartbeats 400000

theorem balancedTripleRestSupport_iff {q : Shell 3} :
    q ∈ balancedTripleRestSupport ↔
      Injective (fun i => ‖q i‖) ∧ ∀ i, (1/5 : ℝ) < ‖q i‖ := by
  refine ⟨fun h => ⟨?_, balancedTripleRestSupport_legs h⟩,
    fun h => balancedTripleRestSupport_of_distinct h.1 h.2⟩
  have hs : StrictMono (fun i => ‖q (tripleSort q i)‖) := h.1
  intro i j hij
  apply (tripleSort q).symm.injective
  apply hs.injective
  simpa only [Equiv.apply_symm_apply] using hij

theorem isOpen_balancedTripleRestSupport : IsOpen balancedTripleRestSupport := by
  have h : balancedTripleRestSupport =
      (⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i ≠ j, {q : Shell 3 | ‖q i‖ ≠ ‖q j‖}) ∩
      ⋂ i : Fin 3, {q : Shell 3 | (1/5 : ℝ) < ‖q i‖} := by
    ext q
    rw [balancedTripleRestSupport_iff]
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact and_congr_left fun _ => ⟨fun h i j hij he => hij (h he),
      fun h i j hij => by by_contra hne; exact h i j hne hij⟩
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => (isClosed_eq (continuous_apply i).norm
      (continuous_apply j).norm).isOpen_compl).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i).norm)

private def sampleAxis : Space3 := WithLp.toLp 2 ![1, 0, 0]
private def sampleDirection : Space3 := WithLp.toLp 2 ![3/5, 4/5, 0]

private theorem norm_sampleAxis : ‖sampleAxis‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sampleAxis, PiLp.norm_sq_eq_of_L2]
  norm_num [Fin.sum_univ_three]

private theorem norm_sampleDirection : ‖sampleDirection‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sampleDirection, PiLp.norm_sq_eq_of_L2]
  norm_num [Fin.sum_univ_three, sq_abs]

private theorem inner_sampleAxis_direction : ⟪sampleAxis, sampleDirection⟫_ℝ = 3/5 := by
  simp [sampleAxis, sampleDirection, PiLp.inner_apply, Fin.sum_univ_three]

private def sampleAngle : Angle := ⟨sampleDirection, by
  rw [Metric.mem_sphere, dist_zero_right, norm_sampleDirection]⟩

private theorem sampleLastLeg_mem (r : ℝ) (hr : 0 < r) (hupper : r < 1/2) :
    r • sampleAxis ∈ tripleLastLegDomain := by
  change ‖r • sampleAxis‖ < 1/2
  rwa [norm_smul, Real.norm_of_nonneg hr.le, norm_sampleAxis, mul_one]

private theorem sampleEnergies (r : ℝ) (hr : 0 < r) (hupper : r < 1/2) :
    let q := triplePairCoordinates (r • sampleAxis, sampleAngle)
    ‖q 0‖ = (1 - r - (3/5)*r)/2 ∧ ‖q 1‖ = (1 - r + (3/5)*r)/2 ∧ ‖q 2‖ = r := by
  let k := r • sampleAxis
  let P : Four := (1, 0) - nullVec k
  let q := triplePairCoordinates (k, sampleAngle)
  change ‖q 0‖ = _ ∧ ‖q 1‖ = _ ∧ ‖q 2‖ = _
  have hk : ‖k‖ = r := by
    change ‖r • sampleAxis‖ = r
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_sampleAxis, mul_one]
  have hp : P ∈ futureCone := by
    change ‖(0 : Space3) - k‖ < 1 - ‖k‖
    rw [zero_sub, norm_neg, hk]
    linarith
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future _ hp
  have hpair : ‖q 0‖ = (1 - r - (3/5)*r)/2 := by
    change ‖(boostTo P (nullVec ((m/2) • sampleDirection))).2‖ = _
    rw [← boostTo_null_energy P hp]
    change ((1 - ‖k‖) * ‖(m/2) • sampleDirection‖ +
      ⟪(0 : Space3) - k, (m/2) • sampleDirection⟫_ℝ) / m = _
    rw [hk, norm_smul, Real.norm_of_nonneg (half_pos hm).le, norm_sampleDirection, mul_one,
      zero_sub, inner_neg_left, real_inner_smul_right, show k = r • sampleAxis from rfl, real_inner_smul_left,
      inner_sampleAxis_direction]
    field_simp [hm.ne']
    ring
  have hlast : ‖q 2‖ = r := hk
  have htotal := congrArg Prod.fst (triplePairCoordinates_total (k, sampleAngle)
    (sampleLastLeg_mem r hr hupper))
  change ‖q 0‖ + (‖q 1‖ + (‖q 2‖ + 0)) = 1 at htotal
  exact ⟨hpair, by linarith, hlast⟩

theorem occupationRestMeasure_balancedTripleRestSupport_pos :
    0 < occupationRestMeasure 1 balancedTripleRestSupport := by
  let z : Space3 × Angle := ((1/3 : ℝ) • sampleAxis, sampleAngle)
  refine occupationRestMeasure_one_pos_of_open isOpen_balancedTripleRestSupport
    (z := z) (sampleLastLeg_mem _ (by norm_num) (by norm_num)) ?_
  obtain ⟨ha, hb, hd⟩ := sampleEnergies (1/3) (by norm_num) (by norm_num)
  apply balancedTripleRestSupport_of_distinct
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [z, ha, hb, hd] at hij
  · intro i
    fin_cases i <;> norm_num [z, ha, hb, hd]

theorem occupationRestMeasure_balancedTripleRestSupport_compl_pos :
    0 < occupationRestMeasure 1 balancedTripleRestSupportᶜ := by
  let z : Space3 × Angle := ((2/5 : ℝ) • sampleAxis, sampleAngle)
  let U : Set (Shell 3) := {q | ‖q 0‖ < (1/5 : ℝ)}
  have hU : IsOpen U := isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const
  have hsmall : triplePairCoordinates z ∈ U := by
    change ‖triplePairCoordinates z 0‖ < 1/5
    rw [(sampleEnergies (2/5) (by norm_num) (by norm_num)).1]
    norm_num
  exact (occupationRestMeasure_one_pos_of_open hU
    (z := z) (sampleLastLeg_mem _ (by norm_num) (by norm_num)) hsmall).trans_le
      (measure_mono fun q hq hbal => (not_lt_of_ge (balancedTripleRestSupport_legs hbal 0).le) hq)

end QG.Scalar.Scattering.AnnularFrame

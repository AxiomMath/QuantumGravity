import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
import QG.Scalar.Scattering.Radial.OccupationRestMeasure

/-! The oriented Gram–Schmidt frame of a triple with distinct rest energies. -/

noncomputable section
open Filter Function Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

open private vacancyAxes vacancyAxes_proper vacancyAxes_continuousAt
  vacancyFrameResidual vacancyFrameResidual_act vacancyFrameResidual_neg_neg
  vacancyFrame_normalize_act vacancyFrameCross_act vacancyFrameCross_neg_neg
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

def tripleSort (q : Shell 3) : Equiv.Perm (Fin 3) :=
  Tuple.sort fun i => ‖q i‖

theorem tripleSort_strict {q : Shell 3} (hq : Injective (fun i => ‖q i‖)) :
    StrictMono (fun i => ‖q (tripleSort q i)‖) :=
  (Tuple.monotone_sort fun i => ‖q i‖).strictMono_of_injective (hq.comp (tripleSort q).injective)

private theorem tripleSort_unique {q : Shell 3} {σ : Equiv.Perm (Fin 3)}
    (hs : StrictMono (fun i => ‖q (σ i)‖)) : σ = tripleSort q := by
  apply Tuple.eq_sort_iff.mpr
  exact ⟨hs.monotone, fun i j hij h => (ne_of_lt (hs hij) h).elim⟩

private theorem tripleSort_eventually_eq {q : Shell 3} (hq : Injective (fun i => ‖q i‖)) :
    ∀ᶠ p in 𝓝 q, tripleSort p = tripleSort q := by
  let σ := tripleSort q
  let U := ⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i < j, {p : Shell 3 | ‖p (σ i)‖ < ‖p (σ j)‖}
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_apply (σ i)).norm (continuous_apply (σ j)).norm
  have hiff (p : Shell 3) : p ∈ U ↔ StrictMono (fun i => ‖p (σ i)‖) := by
    simp [U, StrictMono]
  filter_upwards [hU.mem_nhds ((hiff q).mpr (tripleSort_strict hq))] with p hp
  exact (tripleSort_unique ((hiff p).mp hp)).symm

theorem tripleSort_rotate_perm {q : Shell 3} (hq : Injective (fun i => ‖q i‖))
    (R : VacancyRotation) (σ : Equiv.Perm (Fin 3)) :
    tripleSort (R.val ∘ q ∘ σ) = (tripleSort q).trans σ.symm := by
  symm
  apply tripleSort_unique
  intro i j hij
  simpa only [comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, R.val.norm_map] using
    tripleSort_strict hq hij

theorem tripleSort_neg (q : Shell 3) : tripleSort (-q) = tripleSort q := by
  unfold tripleSort
  simp only [Pi.neg_apply, norm_neg]

private def tripleFrameLegs (q : Shell 3) : Space3 × Space3 :=
  (q (tripleSort q 0), q (tripleSort q 1))

def tripleFrameDomain : Set (Shell 3) :=
  {q | Injective (fun i => ‖q i‖) ∧ (tripleFrameLegs q).1 ≠ 0 ∧
    vacancyFrameResidual (tripleFrameLegs q).1 (tripleFrameLegs q).2 ≠ 0}

private theorem tripleFrameLegs_continuousAt {q : Shell 3} (hq : Injective (fun i => ‖q i‖)) :
    ContinuousAt tripleFrameLegs q := by
  apply ContinuousAt.congr (f := fun p => (p (tripleSort q 0), p (tripleSort q 1)))
  · exact ((continuous_apply _).prodMk (continuous_apply _)).continuousAt
  · filter_upwards [tripleSort_eventually_eq hq] with p hp
    simp [tripleFrameLegs, hp]

/-- The sorted triad uses the two shortest legs on the unit-rest triple.
The domain requires distinct lengths and noncollinearity of the first two. -/
def tripleFrame (q : tripleFrameDomain) : VacancyProperFrame :=
  ⟨vacancyAxes (tripleFrameLegs q.val).1 (tripleFrameLegs q.val).2,
    vacancyAxes_proper q.prop.2.1 q.prop.2.2⟩

theorem tripleFrame_continuous : Continuous tripleFrame := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro q
  exact ((vacancyAxes_continuousAt q.prop.2.1 q.prop.2.2).comp
    (tripleFrameLegs_continuousAt q.prop.1)).comp continuous_subtype_val.continuousAt

theorem tripleFrame_measurable : Measurable tripleFrame :=
  tripleFrame_continuous.measurable

private theorem tripleFrameLegs_rotate_perm {q : Shell 3} (hq : Injective (fun i => ‖q i‖))
    (R : VacancyRotation) (σ : Equiv.Perm (Fin 3)) :
    tripleFrameLegs (R.val ∘ q ∘ σ) = (R.val (tripleFrameLegs q).1, R.val (tripleFrameLegs q).2) := by
  simp [tripleFrameLegs, tripleSort_rotate_perm hq R σ]

theorem tripleFrameDomain_rotate_perm {q : Shell 3} (hq : q ∈ tripleFrameDomain)
    (R : VacancyRotation) (σ : Equiv.Perm (Fin 3)) : R.val ∘ q ∘ σ ∈ tripleFrameDomain := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply σ.injective
    exact hq.1 (by simpa only [comp_apply, R.val.norm_map] using hij)
  · rw [tripleFrameLegs_rotate_perm hq.1, vacancyFrameResidual_act]
    exact ⟨R.val.map_ne_zero_iff.mpr hq.2.1, R.val.map_ne_zero_iff.mpr hq.2.2⟩

theorem tripleFrame_rotate_perm {q : Shell 3} (hq : q ∈ tripleFrameDomain)
    (R : VacancyRotation) (σ : Equiv.Perm (Fin 3)) :
    (tripleFrame ⟨R.val ∘ q ∘ σ, tripleFrameDomain_rotate_perm hq R σ⟩).val =
      R.val ∘ (tripleFrame ⟨q, hq⟩).val := by
  change vacancyAxes (tripleFrameLegs (R.val ∘ q ∘ σ)).1 (tripleFrameLegs (R.val ∘ q ∘ σ)).2 = _
  rw [tripleFrameLegs_rotate_perm hq.1 R σ]
  funext i
  fin_cases i <;>
    simp [tripleFrame, vacancyAxes, vacancyFrameResidual_act, vacancyFrame_normalize_act, vacancyFrameCross_act]

theorem tripleFrameDomain_neg {q : Shell 3} (hq : q ∈ tripleFrameDomain) :
    -q ∈ tripleFrameDomain := by
  have hl : tripleFrameLegs (-q) = (-(tripleFrameLegs q).1, -(tripleFrameLegs q).2) := by
    simp [tripleFrameLegs, tripleSort_neg]
  refine ⟨?_, ?_⟩
  · simpa only [Pi.neg_apply, norm_neg] using hq.1
  · rw [hl, vacancyFrameResidual_neg_neg]
    exact ⟨neg_ne_zero.mpr hq.2.1, neg_ne_zero.mpr hq.2.2⟩

theorem tripleFrame_neg {q : Shell 3} (hq : q ∈ tripleFrameDomain) :
    (tripleFrame ⟨-q, tripleFrameDomain_neg hq⟩).val =
      ![-(tripleFrame ⟨q, hq⟩).val 0, -(tripleFrame ⟨q, hq⟩).val 1,
         (tripleFrame ⟨q, hq⟩).val 2] := by
  have hl : tripleFrameLegs (-q) = (-(tripleFrameLegs q).1, -(tripleFrameLegs q).2) := by
    simp [tripleFrameLegs, tripleSort_neg]
  change vacancyAxes (tripleFrameLegs (-q)).1 (tripleFrameLegs (-q)).2 = _
  rw [hl]
  funext i
  fin_cases i <;> simp [tripleFrame, vacancyAxes]

/-- The required sorted patch in the physical unit-rest triple chamber. -/
def balancedSortedTriplePatch : Set (Shell 3) :=
  {q | StrictMono (fun i => ‖q i‖) ∧ ∀ i, (1/5 : ℝ) < ‖q i‖}

theorem isOpen_balancedSortedTriplePatch : IsOpen balancedSortedTriplePatch := by
  have h :
      balancedSortedTriplePatch = (⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i < j,
        {q : Shell 3 | ‖q i‖ < ‖q j‖}) ∩ ⋂ i : Fin 3, {q : Shell 3 | (1/5 : ℝ) < ‖q i‖} := by
    ext q
    simp [balancedSortedTriplePatch, StrictMono]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i).norm (continuous_apply j).norm).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i).norm)

theorem balancedSortedTriplePatch_rotate (q : Shell 3) (R : VacancyRotation) :
    R.val ∘ q ∈ balancedSortedTriplePatch ↔ q ∈ balancedSortedTriplePatch := by
  simp only [balancedSortedTriplePatch, mem_ofPred_eq, Function.comp_apply, R.val.norm_map]

theorem balancedSortedTriplePatch_neg (q : Shell 3) :
    -q ∈ balancedSortedTriplePatch ↔ q ∈ balancedSortedTriplePatch := by
  simp only [balancedSortedTriplePatch, mem_ofPred_eq, Pi.neg_apply, norm_neg]

private def planarTriple (a b : ℝ) : Shell 3 :=
  ![WithLp.toLp 2 ![a, 0, 0], WithLp.toLp 2 ![0, b, 0], WithLp.toLp 2 ![-a, -b, 0]]

private theorem planarTriple_lengths (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : a^2 + b^2 = d^2) :
    ‖planarTriple a b 0‖ = a ∧ ‖planarTriple a b 1‖ = b ∧ ‖planarTriple a b 2‖ = d := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) ha).mp
    rw [planarTriple, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three, sq_abs]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hb).mp
    rw [planarTriple, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three, sq_abs]
  · apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
    rw [planarTriple, PiLp.norm_sq_eq_of_L2]
    simpa [Fin.sum_univ_three, sq_abs] using h

private theorem planarTriple_total (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : a^2 + b^2 = d^2) :
    total (planarTriple a b) = (a+b+d, 0) := by
  obtain ⟨ha', hb', hd'⟩ := planarTriple_lengths a b d ha hb hd h
  apply Prod.ext
  · simp only [total, nullVec, Fin.sum_univ_three, Prod.fst_add, ha', hb', hd']
  · simp only [total, nullVec, Fin.sum_univ_three, Prod.snd_add, planarTriple]
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp

private theorem strict_triple_lengths {q : Shell 3} {a b d : ℝ}
    (ha : ‖q 0‖ = a) (hb : ‖q 1‖ = b) (hd : ‖q 2‖ = d)
    (hab : a < b) (hbd : b < d) : StrictMono (fun i => ‖q i‖) := by
  intro i j hij
  have had := hab.trans hbd
  fin_cases i <;> fin_cases j <;> simp_all

theorem balancedSortedTriplePatch_nonempty_rest :
    ∃ q : Shell 3, total q = (1,0) ∧ q ∈ balancedSortedTriplePatch := by
  let q := planarTriple (3/12) (4/12)
  have hsq : (3/12 : ℝ)^2 + (4/12)^2 = (5/12)^2 := by norm_num
  obtain ⟨ha,hb,hd⟩ := planarTriple_lengths (3/12) (4/12) (5/12)
    (by norm_num) (by norm_num) (by norm_num) hsq
  refine ⟨q, ?_, strict_triple_lengths ha hb hd (by norm_num) (by norm_num), ?_⟩
  · change total (planarTriple (3/12) (4/12)) = _
    rw [planarTriple_total _ _ (5/12) (by norm_num) (by norm_num) (by norm_num) hsq]
    norm_num
  · intro i
    change (1/5 : ℝ) < ‖planarTriple (3/12) (4/12) i‖
    fin_cases i <;> simp [ha, hb, hd] <;> norm_num

/-- A point in the interior of the complementary sorted region. -/
theorem balancedSortedTriplePatch_complement_strict_rest :
    ∃ q : Shell 3, total q = (1,0) ∧ StrictMono (fun i => ‖q i‖) ∧ ‖q 0‖ < (1/5 : ℝ) := by
  let q := planarTriple (5/30) (12/30)
  have hsq : (5/30 : ℝ)^2 + (12/30)^2 = (13/30)^2 := by norm_num
  obtain ⟨ha,hb,hd⟩ := planarTriple_lengths (5/30) (12/30) (13/30)
    (by norm_num) (by norm_num) (by norm_num) hsq
  refine ⟨q, ?_, strict_triple_lengths ha hb hd (by norm_num) (by norm_num), ?_⟩
  · change total (planarTriple (5/30) (12/30)) = _
    rw [planarTriple_total _ _ (13/30) (by norm_num) (by norm_num) (by norm_num) hsq]
    norm_num
  · show ‖planarTriple (5/30) (12/30) 0‖ < (1/5 : ℝ)
    rw [ha]
    norm_num

end QG.Scalar.Scattering.AnnularFrame

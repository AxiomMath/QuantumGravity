import QG.Scalar.Scattering.LateTime.Groups.LateAddedJet
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A smooth version of the four hard chord distances in common rest coordinates. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private TreePoint lateTreeLeg lateTree_enlarge from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private LateOrdinaryRealBound lateOrdinary_real_const lateOrdinary_real_add
  lateOrdinary_real_mul lateOrdinary_comp_norm from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
open private LateAddedRegular lateAddedMass lateAdded_direction_inner_bound lateAdded_sum_bound
  from QG.Scalar.Scattering.LateTime.Groups.LateAddedJet
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

private def lateHardChord (i : Fin 2) (j : Fin 3) (z : TreePoint 2 3) : ℝ :=
  2 * (1 - ⟪unitDirection (z.1 i), unitDirection (z.2 j)⟫_ℝ)

private def lateHardRoot (η u : ℝ) : ℝ := Real.sqrt (u^2 + η^2)

private def lateHardSmoothMin (η x y : ℝ) : ℝ := (x + y - lateHardRoot η (x-y)) / 2

/-- A two-level smooth minimum of the four chords excluding the marked slot. -/
def lateHardMinimum (η : ℝ) (a : Fin 3) (z : Shell 2 × Shell 3) : ℝ :=
  lateHardSmoothMin η
    (lateHardSmoothMin η (lateHardChord 0 (a+1) z) (lateHardChord 1 (a+1) z))
    (lateHardSmoothMin η (lateHardChord 0 (a+2) z) (lateHardChord 1 (a+2) z))

private theorem measurable_lateHardChord (i : Fin 2) (j : Fin 3) :
    Measurable (lateHardChord i j) := by
  have hu : Measurable unitDirection := measurable_id.norm.inv.smul measurable_id
  unfold lateHardChord
  exact measurable_const.mul (measurable_const.sub
    ((hu.comp ((measurable_pi_apply i).comp measurable_fst)).inner
      (hu.comp ((measurable_pi_apply j).comp measurable_snd))))

private theorem measurable_lateHardSmoothMin {X : Type*} [MeasurableSpace X]
    (η : ℝ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => lateHardSmoothMin η (f z) (g z)) := by
  unfold lateHardSmoothMin lateHardRoot
  exact ((hf.add hg).sub (((hf.sub hg).pow_const 2).add measurable_const).sqrt).div_const 2

theorem measurable_lateHardMinimum (η : ℝ) (a : Fin 3) : Measurable (lateHardMinimum η a) :=
  measurable_lateHardSmoothMin η
    (measurable_lateHardSmoothMin η (measurable_lateHardChord 0 (a+1))
      (measurable_lateHardChord 1 (a+1)))
    (measurable_lateHardSmoothMin η (measurable_lateHardChord 0 (a+2))
      (measurable_lateHardChord 1 (a+2)))

private theorem lateHard_root_lower (η u : ℝ) : |u| ≤ lateHardRoot η u :=
  (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg η))

private theorem lateHard_root_upper {η : ℝ} (hη : 0 ≤ η) (u : ℝ) :
    lateHardRoot η u ≤ |u| + η := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (abs_nonneg _) hη, ?_⟩
  nlinarith only [sq_abs u, mul_nonneg (abs_nonneg u) hη]

private theorem lateHard_smoothMin_bounds {η : ℝ} (hη : 0 ≤ η) (x y : ℝ) :
    min x y - η/2 ≤ lateHardSmoothMin η x y ∧ lateHardSmoothMin η x y ≤ min x y := by
  have hm : min x y = (x+y-|x-y|)/2 := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [hm, lateHardSmoothMin]
  exact ⟨by linarith only [lateHard_root_upper hη (x-y)],
    by linarith only [lateHard_root_lower η (x-y)]⟩

private theorem lateHard_minimum_bounds {η : ℝ} (hη : 0 ≤ η) (x₀ x₁ y₀ y₁ : ℝ) :
    let D := min (min x₀ x₁) (min y₀ y₁)
    let F := lateHardSmoothMin η (lateHardSmoothMin η x₀ x₁) (lateHardSmoothMin η y₀ y₁)
    D-η ≤ F ∧ F ≤ D := by
  let X := lateHardSmoothMin η x₀ x₁
  let Y := lateHardSmoothMin η y₀ y₁
  let D := min (min x₀ x₁) (min y₀ y₁)
  obtain ⟨hx₀, hx₁⟩ := lateHard_smoothMin_bounds hη x₀ x₁
  obtain ⟨hy₀, hy₁⟩ := lateHard_smoothMin_bounds hη y₀ y₁
  obtain ⟨hlo, hhi⟩ := lateHard_smoothMin_bounds hη X Y
  have hm : D - η/2 ≤ min X Y := le_min
    ((sub_le_sub_right (min_le_left _ _) _).trans hx₀)
    ((sub_le_sub_right (min_le_right _ _) _).trans hy₀)
  exact ⟨by linarith only [hlo, hm], hhi.trans (min_le_min hx₁ hy₁)⟩

private theorem lateHard_distance_eq {p : Shell 2} {q : Shell 3} {m : ℝ} (hm : 0 < m)
    (hp : total p = (m,0)) (a : Fin 3) :
    hardDistance p q a =
      min (min (lateHardChord 0 (a+1) (p,q)) (lateHardChord 1 (a+1) (p,q)))
        (min (lateHardChord 0 (a+2) (p,q)) (lateHardChord 1 (a+2) (p,q))) := by
  have hEq (i : Fin 2) (j : Fin 3) : 2 * hardGap p q i j = lateHardChord i j (p,q) := by
    simp only [hardGap, commonDirection, hp, rest_at_rest m hm, nullVec, lateHardChord]
  have hPairs (ij : Fin 2 × Fin 3) : ij ∈ hardPairs a ↔
      ij = (0,a+1) ∨ ij = (1,a+1) ∨ ij = (0,a+2) ∨ ij = (1,a+2) := by
    rcases ij with ⟨i,j⟩
    fin_cases a <;> fin_cases i <;> fin_cases j <;> decide
  have hOne (ij : Fin 2 × Fin 3) (h : ij ∈ hardPairs a) :
      hardDistance p q a ≤ lateHardChord ij.1 ij.2 (p,q) := by
    rw [← hEq]
    exact Finset.inf'_le _ h
  apply le_antisymm
  · simp only [le_min_iff]
    exact ⟨⟨hOne (0,a+1) ((hPairs (0,a+1)).mpr (Or.inl rfl)),
      hOne (1,a+1) ((hPairs (1,a+1)).mpr (Or.inr (Or.inl rfl)))⟩,
      ⟨hOne (0,a+2) ((hPairs (0,a+2)).mpr (Or.inr (Or.inr (Or.inl rfl)))),
      hOne (1,a+2) ((hPairs (1,a+2)).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
  · unfold hardDistance
    apply Finset.le_inf'
    intro ij hij
    rw [hEq]
    rcases (hPairs ij).mp hij with rfl | rfl | rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem lateHard_root_smooth {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 1 (lateHardRoot η) := by
  unfold lateHardRoot
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun u => by positivity)

private theorem lateHard_root_fderiv_bound {η : ℝ} (hη : 0 < η) (u : ℝ) :
    ‖fderiv ℝ (lateHardRoot η) u‖ ≤ 1 := by
  have hpos : 0 < u^2 + η^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη _)
  have hroot : 0 < lateHardRoot η u := Real.sqrt_pos.mpr hpos
  have hu := ((hasDerivAt_id u).pow 2).add_const (η^2)
  have hh : HasDerivAt (lateHardRoot η) (u / lateHardRoot η u) u := by
    convert (Real.hasDerivAt_sqrt hpos.ne').comp u hu using 1
    · ext x
      rfl
    · simp only [lateHardRoot, id_eq, Nat.reduceSub, pow_one, mul_one]
      field_simp
      ring
  rw [← norm_deriv_eq_norm_fderiv, hh.deriv, Real.norm_eq_abs, abs_div, abs_of_pos hroot]
  exact (div_le_one hroot).mpr (lateHard_root_lower η u)

private theorem lateHard_smoothMin_jet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ} (hη : 0 < η) {f g : X → ℝ} {z : X} {B : ℝ}
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z)
    (hf' : ‖fderiv ℝ f z‖ ≤ B) (hg' : ‖fderiv ℝ g z‖ ≤ B) :
    ContDiffAt ℝ 1 (fun y => lateHardSmoothMin η (f y) (g y)) z ∧
      ‖fderiv ℝ (fun y => lateHardSmoothMin η (f y) (g y)) z‖ ≤ 2 * B := by
  let v := fun y => f y + g y
  let u := fun y => f y - g y
  let R := fun y => lateHardRoot η (u y)
  have hfd := hf.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have hv : ContDiffAt ℝ 1 v z := hf.add hg
  have hu : ContDiffAt ℝ 1 u z := hf.sub hg
  have hv' : ‖fderiv ℝ v z‖ ≤ B+B := by
    rw [show v = fun y => f y + g y from rfl, fderiv_fun_add hfd hgd]
    exact (norm_add_le _ _).trans (add_le_add hf' hg')
  have hu' : ‖fderiv ℝ u z‖ ≤ B+B := by
    rw [show u = fun y => f y - g y from rfl, fderiv_fun_sub hfd hgd]
    exact (norm_sub_le _ _).trans (add_le_add hf' hg')
  have hΦ : ContDiffAt ℝ 1 (lateHardRoot η) (u z) := (lateHard_root_smooth hη).contDiffAt
  have hR : ContDiffAt ℝ 1 R z := hΦ.fun_comp z hu
  have hR' : ‖fderiv ℝ R z‖ ≤ B+B := by
    simpa only [one_mul] using lateOrdinary_comp_norm (hΦ.differentiableAt (by norm_num))
      (hu.differentiableAt (by norm_num)) (lateHard_root_fderiv_bound hη (u z)) hu'
  have he : (fun y => lateHardSmoothMin η (f y) (g y)) =
      (fun y => (1/2 : ℝ) • (v y - R y)) := by
    funext y
    simp only [lateHardSmoothMin, v, R, u, smul_eq_mul]
    ring
  rw [he]
  refine ⟨(hv.sub hR).const_smul _, ?_⟩
  rw [fderiv_fun_const_smul ((hv.sub hR).differentiableAt (by norm_num)),
    norm_smul, fderiv_fun_sub (hv.differentiableAt (by norm_num)) (hR.differentiableAt (by norm_num))]
  calc
    _ ≤ ‖(1/2 : ℝ)‖ * ((B+B)+(B+B)) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hv' hR')) (norm_nonneg _)
    _ = _ := by rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]; ring

private theorem lateHard_chord_bound (i : Fin 2) (j : Fin 3) :
    LateOrdinaryRealBound LateAddedRegular (lateHardChord i j) := by
  unfold lateHardChord
  simpa only [sub_eq_add_neg, neg_one_mul, lateTreeLeg, Sum.elim_inl, Sum.elim_inr] using
    lateOrdinary_real_mul (lateOrdinary_real_const 2)
      (lateOrdinary_real_add (lateOrdinary_real_const 1)
        (lateOrdinary_real_mul (lateOrdinary_real_const (-1))
          (lateAdded_direction_inner_bound (.inl i) (.inr j))))

/-- The smoothing error is at most the smoothing parameter. The Cartesian jet price
is polynomial in the common leg and mass floor and uniform in that parameter. -/
theorem late_hard_minimum :
    ∃ b : ℕ, ∃ C ≥ (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) 1, ∀ (p : Shell 2) (q : Shell 3) (m : ℝ),
      total p = (m,0) → total q = (m,0) → m ∈ Icc δ 1 →
      (∀ i, δ ≤ ‖p i‖) → (∀ j, δ ≤ ‖q j‖) → ∀ (η : ℝ), 0 < η → ∀ a,
      let f := lateHardMinimum η a
      |f (p,q) - Canonical.ActiveBands.hardDistance p q a| ≤ C*η ∧
      ContDiffAt ℝ 1 f (p,q) ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/δ^b := by
  have h (ij : Fin 2 × Fin 3) := lateHard_chord_bound ij.1 ij.2
  simp only [LateOrdinaryRealBound] at h
  choose b C hC h using h
  let N := ∑ ij, b ij
  let K := ∑ ij, C ij
  have hK : 0 ≤ K := Finset.sum_nonneg (fun ij _ => hC ij)
  let A := max 1 (4*K)
  refine ⟨N, A, zero_le_one.trans (le_max_left _ _), fun δ hδ p q m hp hq hm hpf hqf η hη a => ?_⟩
  let z : TreePoint 2 3 := (p,q)
  have hp₁ : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (shell_leg_norm_le_total p i).trans (by rw [hp]; exact hm.2)
  have hq₁ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
    (shell_leg_norm_le_total q j).trans (by rw [hq]; exact hm.2)
  have hz : LateAddedRegular δ z := by
    have hmass : lateAddedMass z = m := congrArg Prod.fst hp
    refine ⟨max_le hp₁ hq₁, hmass.symm ▸ hm, ?_⟩
    rintro (i | j)
    · exact hpf i
    · exact hqf j
  have hChord (i : Fin 2) (j : Fin 3) :
      ContDiffAt ℝ 1 (lateHardChord i j) z ∧ ‖fderiv ℝ (lateHardChord i j) z‖ ≤ K/δ^N := by
    obtain ⟨hs, _, hd⟩ := h (i,j) δ hδ z hz
    exact ⟨hs, (hd.trans (lateTree_enlarge hδ (hC (i,j))
      (lateAdded_sum_bound b (fun ij => Nat.zero_le (b ij)) (i,j)))).trans
      (div_le_div_of_nonneg_right (lateAdded_sum_bound C hC (i,j)) (pow_nonneg hδ.1.le _))⟩
  have hInner (j : Fin 3) := lateHard_smoothMin_jet hη (hChord 0 j).1 (hChord 1 j).1
    (hChord 0 j).2 (hChord 1 j).2
  obtain ⟨hs, hd⟩ := lateHard_smoothMin_jet hη (hInner (a+1)).1 (hInner (a+2)).1
    (hInner (a+1)).2 (hInner (a+2)).2
  change |lateHardMinimum η a z - hardDistance p q a| ≤ A*η ∧
    ContDiffAt ℝ 1 (lateHardMinimum η a) z ∧ ‖fderiv ℝ (lateHardMinimum η a) z‖ ≤ A/δ^N
  refine ⟨?_, hs, ?_⟩
  · rw [lateHard_distance_eq (hδ.1.trans_le hm.1) hp a]
    obtain ⟨hlo, hhi⟩ := lateHard_minimum_bounds hη.le
      (lateHardChord 0 (a+1) z) (lateHardChord 1 (a+1) z)
      (lateHardChord 0 (a+2) z) (lateHardChord 1 (a+2) z)
    rw [lateHardMinimum, abs_of_nonpos (sub_nonpos.mpr hhi)]
    exact (by linarith only [hlo] : _ ≤ η).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (4*K)) hη.le)
  · calc
      _ ≤ 2 * (2 * (K/δ^N)) := hd
      _ = 4*K/δ^N := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le _)

end QG.Scalar.Scattering

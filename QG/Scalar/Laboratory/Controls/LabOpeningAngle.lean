import QG.ScalarModel.LabHistory
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A smooth opening angle with the original ten pass coordinates and
uniform dependence on the physical date. -/

noncomputable section

open Filter Set
open scoped Classical NNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab

private def openingCoordinate (u : ℝ) : ℝ :=
  Real.smoothTransition ((4 - u ^ 2) / 3)

private theorem openingCoordinate_smooth {k : ℕ∞} : ContDiff ℝ k openingCoordinate :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private theorem openingCoordinate_nonneg (u : ℝ) : 0 ≤ openingCoordinate u :=
  Real.smoothTransition.nonneg _

private theorem openingCoordinate_le_one (u : ℝ) : openingCoordinate u ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem openingCoordinate_inner {u : ℝ} (h : |u| ≤ 1) : openingCoordinate u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq := (sq_le_sq₀ (abs_nonneg u) zero_le_one).mpr h
  rw [sq_abs] at hsq
  linarith

private theorem openingCoordinate_outer {u : ℝ} (h : 2 ≤ |u|) : openingCoordinate u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg u)).mpr h
  rw [sq_abs] at hsq
  linarith

private theorem openingCoordinate_lipschitz : ∃ L : ℝ≥0, LipschitzWith L openingCoordinate := by
  have hc := (openingCoordinate_smooth (k := 1)).continuous_deriv (by norm_num)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := (2 : ℝ))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨⟨max K 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_deriv_le
    (openingCoordinate_smooth (k := 1)).differentiable_one ?_⟩
  intro u
  change ‖deriv openingCoordinate u‖ ≤ max K 0
  by_cases hu : u ∈ Icc (-2 : ℝ) 2
  · exact (hK u hu).trans (le_max_left _ _)
  · have hout : 2 < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
    have hn : ∀ᶠ v in 𝓝 u, 2 < |v| :=
      continuousAt_const.eventually_lt continuous_abs.continuousAt hout
    have he : openingCoordinate =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      hn.mono fun _ hv => openingCoordinate_outer hv.le
    rw [he.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _

private theorem openingResolution_pos {n : ℕ} (hn : 0 < n) (i : Fin 10) : 0 < resolution n i := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  unfold resolution
  split <;> positivity

private def openingError (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) (i : Fin 10) : ℝ :=
  (y i / gain n - targetRow S tag (fun _ => 1) t i) / resolution n i

/-- The original opening angle is the product of the ten smooth
coordinate cutoffs, scaled by π/2. -/
def labOpeningAngle (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) : ℝ :=
  (Real.pi / 2) * ∏ i : Fin 10, openingCoordinate (openingError n S tag t y i)

theorem labOpeningAngle_smooth (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (k : ℕ) :
    ContDiff ℝ k (labOpeningAngle n S tag t) := by
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact openingCoordinate_smooth.comp
    ((((contDiff_apply ℝ ℝ i).div_const _).sub contDiff_const).div_const _)

theorem labOpeningAngle_range (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) :
    labOpeningAngle n S tag t y ∈ Icc 0 (Real.pi / 2) := by
  have hprod0 : 0 ≤ ∏ i : Fin 10, openingCoordinate (openingError n S tag t y i) :=
    Finset.prod_nonneg fun _ _ => openingCoordinate_nonneg _
  have hprod1 : (∏ i : Fin 10, openingCoordinate (openingError n S tag t y i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => openingCoordinate_nonneg _) (fun _ _ => openingCoordinate_le_one _)
  exact ⟨mul_nonneg (by positivity) hprod0, mul_le_of_le_one_right (by positivity) hprod1⟩

theorem labOpeningAngle_inner {n : ℕ} (hn : 0 < n) {S : ℝ} {tag : ℤ} {t : ℝ} {y : Values}
    (h : passes n y (targetRow S tag (fun _ => 1) t) 1) :
    labOpeningAngle n S tag t y = Real.pi / 2 := by
  have hi (i : Fin 10) : openingCoordinate (openingError n S tag t y i) = 1 := by
    apply openingCoordinate_inner
    rw [openingError, abs_div, abs_of_pos (openingResolution_pos hn i)]
    exact (div_le_iff₀ (openingResolution_pos hn i)).mpr (h i)
  simp only [labOpeningAngle, hi, Finset.prod_const_one, mul_one]

theorem labOpeningAngle_outer {n : ℕ} (hn : 0 < n) {S : ℝ} {tag : ℤ} {t : ℝ} {y : Values}
    (h : ¬passes n y (targetRow S tag (fun _ => 1) t) 2) :
    labOpeningAngle n S tag t y = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hz : openingCoordinate (openingError n S tag t y i) = 0 := by
    apply openingCoordinate_outer
    rw [openingError, abs_div, abs_of_pos (openingResolution_pos hn i)]
    exact (le_div_iff₀ (openingResolution_pos hn i)).mpr (lt_of_not_ge hi).le
  rw [labOpeningAngle, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hz, mul_zero, mul_zero]

/-- These two symbol equalities are exactly the required implementation
conditions on a physical opening. -/
theorem labOpeningAngle_decides {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {A : OscFrame w ι} {L : Pilot ι} (W : Dials A L) {n : ℕ} (hn : 0 < n)
    (S : ℝ) (tag : ℤ) (t : ℝ) (o : Opening A)
    (hAccept : o.accept = W.joint.bounded (fun y => (Real.sin (labOpeningAngle n S tag t y) : ℂ)))
    (hReject : o.reject = W.joint.bounded (fun y => (Real.cos (labOpeningAngle n S tag t y) : ℂ))) :
    angleDecision W n S tag t o (labOpeningAngle n S tag t) :=
  ⟨labOpeningAngle_smooth n S tag t, fun y =>
    ⟨labOpeningAngle_range n S tag t y, labOpeningAngle_inner hn, labOpeningAngle_outer hn⟩,
    hAccept, hReject⟩

private theorem openingError_nondate (n : ℕ) (S : ℝ) (tag : ℤ) (t u : ℝ) (y : Values)
    {i : Fin 10} (h : i ≠ 7) : openingError n S tag t y i = openingError n S tag u y i := by
  have hRow : targetRow S tag (fun _ => 1) t i = targetRow S tag (fun _ => 1) u i := by
    fin_cases i <;> norm_num at h
    all_goals norm_num [targetRow]
  simp only [openingError, hRow]

private theorem openingError_date_sub (n : ℕ) (S : ℝ) (tag : ℤ) (t u : ℝ) (y : Values) :
    openingError n S tag t y 7 - openingError n S tag u y 7 =
      (u - t) / (S * resolution n 7) := by
  change (y 7 / gain n - (t / S + 1 / 2)) / resolution n 7 -
    (y 7 / gain n - (u / S + 1 / 2)) / resolution n 7 = _
  rw [← sub_div, ← div_div]
  congr 1
  rw [sub_div]
  ring

/-- At fixed resolution and scale, the angle is Lipschitz in the date
with one constant for every tag and every meter reading. -/
theorem labOpeningAngle_date_lipschitz (n : ℕ) (S : ℝ) (hn : 0 < n) :
    ∃ K ≥ (0 : ℝ), ∀ tag t u y,
      |labOpeningAngle n S tag t y - labOpeningAngle n S tag u y| ≤ K * |t - u| := by
  obtain ⟨L, hL⟩ := openingCoordinate_lipschitz
  let R := |S| * resolution n 7
  have hR : 0 ≤ R := mul_nonneg (abs_nonneg _) (openingResolution_pos hn _).le
  refine ⟨Real.pi / 2 * L / R, div_nonneg (by positivity) hR, ?_⟩
  intro tag t u y
  let P := ∏ i ∈ Finset.univ.erase (7 : Fin 10), openingCoordinate (openingError n S tag u y i)
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => openingCoordinate_nonneg _
  have hP1 : P ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => openingCoordinate_nonneg _) (fun _ _ => openingCoordinate_le_one _)
  have hAngle v : labOpeningAngle n S tag v y =
      (Real.pi / 2 * P) * openingCoordinate (openingError n S tag v y 7) := by
    have hp :
        (∏ i ∈ Finset.univ.erase (7 : Fin 10), openingCoordinate (openingError n S tag v y i)) = P :=
      Finset.prod_congr rfl fun i hi =>
        congrArg openingCoordinate (openingError_nondate n S tag v u y (Finset.ne_of_mem_erase hi))
    rw [labOpeningAngle, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (7 : Fin 10)), hp, mul_assoc]
  have hStep : |openingCoordinate (openingError n S tag t y 7) -
      openingCoordinate (openingError n S tag u y 7)| ≤ (L : ℝ) * (|t - u| / R) := by
    have h := hL.dist_le_mul (openingError n S tag t y 7) (openingError n S tag u y 7)
    rw [Real.dist_eq, Real.dist_eq, openingError_date_sub, abs_div, abs_mul, abs_sub_comm u t,
      abs_of_pos (openingResolution_pos hn 7)] at h
    exact h
  rw [hAngle t, hAngle u, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2 * P)]
  calc
    _ ≤ (Real.pi / 2 * P) * ((L : ℝ) * (|t - u| / R)) :=
      mul_le_mul_of_nonneg_left hStep (by positivity)
    _ ≤ (Real.pi / 2) * ((L : ℝ) * (|t - u| / R)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hP1)
        (mul_nonneg L.coe_nonneg (div_nonneg (abs_nonneg _) hR))
    _ = _ := by ring

/-- The actual sine and cosine opening symbols share a uniform Lipschitz
constant in the opening date over the entire space of meter readings. -/
theorem labOpeningAngle_symbols_date_lipschitz (n : ℕ) (S : ℝ) (hn : 0 < n) :
    ∃ K ≥ (0 : ℝ), ∀ tag t u y,
      |Real.sin (labOpeningAngle n S tag t y) - Real.sin (labOpeningAngle n S tag u y)| ≤ K * |t - u| ∧
      |Real.cos (labOpeningAngle n S tag t y) - Real.cos (labOpeningAngle n S tag u y)| ≤ K * |t - u| := by
  obtain ⟨K, hK, h⟩ := labOpeningAngle_date_lipschitz n S hn
  refine ⟨K, hK, fun tag t u y => ⟨?_, ?_⟩⟩
  · exact le_trans (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (labOpeningAngle n S tag t y) (labOpeningAngle n S tag u y))
      (h tag t u y)
  · exact le_trans (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_cos.dist_le_mul (labOpeningAngle n S tag t y) (labOpeningAngle n S tag u y))
      (h tag t u y)

end QG.Scalar.Laboratory

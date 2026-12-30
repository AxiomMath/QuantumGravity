import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
import QG.Canonical.LogMass

/-! Inverse spin transport under the simultaneous rotation of two rest legs. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Scattering

open ScalarModel QG.Scalar.Binding Canonical.LogMass

/-- The coefficient transporting the two rotated rest screens back by the inverse rotation. -/
def lateAxisSpin (R : VacancyRotation) (p : Shell 2) (i j : Spins 2) : ℂ :=
  ∏ l, componentTransport (fun u : Four => (u.1, R.val.symm u.2))
    (R.val (p l)) (i l) (j l)

private theorem lateAxisSpin_map_jet
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (hA : ‖A‖ ≤ 1) {f : Space3 → E} {v : Space3}
    {B D : ℝ} (hf : ContDiffAt ℝ 1 f v ∧ ‖f v‖ ≤ B ∧ ‖fderiv ℝ f v‖ ≤ D) :
    ContDiffAt ℝ 1 (A ∘ f) v ∧ ‖(A ∘ f) v‖ ≤ B ∧ ‖fderiv ℝ (A ∘ f) v‖ ≤ D := by
  refine ⟨A.contDiff.contDiffAt.comp v hf.1, ?_, ?_⟩
  · exact ((A.le_opNorm (f v)).trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans hf.2.1
  · rw [(A.hasFDerivAt.comp v (hf.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hA)).trans hf.2.2

private theorem lateAxisSpin_mul_jet
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : Space3 → 𝕜} {v : Space3} {B D : ℝ} (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ 1 f v ∧ ‖f v‖ ≤ B ∧ ‖fderiv ℝ f v‖ ≤ D)
    (hg : ContDiffAt ℝ 1 g v ∧ ‖g v‖ ≤ B ∧ ‖fderiv ℝ g v‖ ≤ D) :
    ContDiffAt ℝ 1 (fun y => f y * g y) v ∧ ‖f v * g v‖ ≤ B * B ∧
      ‖fderiv ℝ (fun y => f y * g y) v‖ ≤ B * D + B * D := by
  refine ⟨hf.1.mul hg.1, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul hf.2.1 hg.2.1 (norm_nonneg _) hB
  · rw [fderiv_fun_mul (hf.1.differentiableAt one_ne_zero) (hg.1.differentiableAt one_ne_zero)]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul hf.2.1 hg.2.2 (norm_nonneg _) hB)
      (mul_le_mul hg.2.1 hf.2.2 (norm_nonneg _) hB)

private theorem lateAxisSpin_screen_eq (T : VacancyRotation) {p : Space3}
    (hp : ‖p‖ = 1 / 2) (a b : Axis) :
    screenTransport (fun u : Four => (u.1, T.val.symm u.2)) (T.val p) a b =
      (T.val.symm (axis a)) b - (4 * p b) • (T.val p) a := by
  simp only [screenTransport, zero_div, zero_smul, sub_zero, LinearIsometryEquiv.norm_map, hp,
    map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private theorem lateAxisSpin_screen_jet {C : ℝ}
    {R : Space3 → VacancyRotation} {v p : Space3} (hp : ‖p‖ = 1 / 2) (a b : Axis)
    (hFor : ContDiffAt ℝ 1 (fun y => (R y).val p) v ∧
      ‖fderiv ℝ (fun y => (R y).val p) v‖ ≤ C)
    (hInv : ContDiffAt ℝ 1 (fun y => (R y).val.symm (axis a)) v ∧
      ‖fderiv ℝ (fun y => (R y).val.symm (axis a)) v‖ ≤ C) :
    let s := fun y => screenTransport (fun u : Four => (u.1, (R y).val.symm u.2)) ((R y).val p) a b
    ContDiffAt ℝ 1 s v ∧ ‖s v‖ ≤ 2 ∧ ‖fderiv ℝ s v‖ ≤ 3 * C := by
  let P (d : Axis) : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Axis => ℝ) d
  have hP (d : Axis) : ‖P d‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      rw [one_mul]
      exact PiLp.norm_apply_le q d
  let f := P b ∘ fun y : Space3 => (R y).val.symm (axis a)
  let g := P a ∘ fun y : Space3 => (R y).val p
  let w : ℝ := 4 * p b
  have h₀ : ‖(R v).val.symm (axis a)‖ ≤ 1 := by simp [axis]
  have h₁ : ‖(R v).val p‖ ≤ 1 / 2 := by simp [hp]
  have hf : ContDiffAt ℝ 1 f v ∧ ‖f v‖ ≤ 1 ∧ ‖fderiv ℝ f v‖ ≤ C :=
    lateAxisSpin_map_jet (P b) (hP b) ⟨hInv.1, h₀, hInv.2⟩
  have hg : ContDiffAt ℝ 1 g v ∧ ‖g v‖ ≤ 1 / 2 ∧ ‖fderiv ℝ g v‖ ≤ C :=
    lateAxisSpin_map_jet (P a) (hP a) ⟨hFor.1, h₁, hFor.2⟩
  have hw : ‖w‖ ≤ 2 := by
    have hp' := PiLp.norm_apply_le p b
    rw [hp] at hp'
    simp only [w, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [hp']
  let s := fun y => screenTransport (fun u : Four => (u.1, (R y).val.symm u.2)) ((R y).val p) a b
  change ContDiffAt ℝ 1 s v ∧ ‖s v‖ ≤ 2 ∧ ‖fderiv ℝ s v‖ ≤ 3 * C
  rw [show s = (fun y => f y - w • g y) from
    funext fun y => lateAxisSpin_screen_eq (R y) hp a b]
  refine ⟨hf.1.sub (hg.1.const_smul w), ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    rw [norm_smul]
    calc
      _ ≤ 1 + 2 * (1 / 2) := add_le_add hf.2.1 (mul_le_mul hw hg.2.1 (norm_nonneg _) (by norm_num))
      _ = 2 := by norm_num
  · have hgw := (hg.1.const_smul w).differentiableAt one_ne_zero
    rw [fderiv_fun_sub (hf.1.differentiableAt one_ne_zero) hgw,
      fderiv_fun_const_smul (hg.1.differentiableAt one_ne_zero) w]
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    calc
      _ ≤ C + 2 * C := add_le_add hf.2.2 (mul_le_mul hw hg.2.2 (norm_nonneg _) (by norm_num))
      _ = 3 * C := by ring

private theorem lateAxisSpin_component_jet {C : ℝ} (hC : 0 ≤ C)
    {R : Space3 → VacancyRotation} {v p : Space3}
    (hScreen : ∀ a b : Axis,
      let s := fun y => screenTransport (fun u : Four => (u.1, (R y).val.symm u.2)) ((R y).val p) a b
      ContDiffAt ℝ 1 s v ∧ ‖s v‖ ≤ 2 ∧ ‖fderiv ℝ s v‖ ≤ 3 * C)
    (i j : Component) :
    let t := fun y => componentTransport (fun u : Four => (u.1, (R y).val.symm u.2))
      ((R y).val p) i j
    ContDiffAt ℝ 1 t v ∧ ‖t v‖ ≤ 4 ∧ ‖fderiv ℝ t v‖ ≤ 12 * C := by
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨d,e⟩ | j
  · have h := lateAxisSpin_mul_jet (by norm_num : (0 : ℝ) ≤ 2)
      (hScreen a d) (hScreen b e)
    have hReal : ‖Complex.ofRealCLM‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      simp
    have hMap := lateAxisSpin_map_jet Complex.ofRealCLM hReal h
    simpa only [componentTransport, Function.comp_def, Complex.ofRealCLM_apply,
      show (2 : ℝ) * 2 = 4 by norm_num, show 2 * (3 * C) + 2 * (3 * C) = 12 * C by ring] using hMap
  all_goals
    refine ⟨contDiffAt_const, ?_, ?_⟩
    · norm_num [componentTransport]
    · simpa [componentTransport] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hC

/-- Uniform value and first Fréchet derivative bounds for the rotated two-leg spin coefficient. -/
theorem late_axis_spin (C : ℝ) (hC : 0 ≤ C) :
    ∃ J ≥ (0 : ℝ), ∀ (R : Space3 → VacancyRotation) (v : Space3),
      (∀ k : Space3, ‖k‖ ≤ 1 →
        ContDiffAt ℝ 1 (fun y => (R y).val k) v ∧
        ContDiffAt ℝ 1 (fun y => (R y).val.symm k) v ∧
        ‖fderiv ℝ (fun y => (R y).val k) v‖ ≤ C ∧
        ‖fderiv ℝ (fun y => (R y).val.symm k) v‖ ≤ C) →
      ∀ p : Shell 2, (∀ a, ‖p a‖ = 1 / 2) → ∀ i j,
        let f := fun y => lateAxisSpin (R y) p i j
        ContDiffAt ℝ 1 f v ∧ ‖f v‖ ≤ J ∧ ‖fderiv ℝ f v‖ ≤ J := by
  refine ⟨max 16 (96 * C), (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _), ?_⟩
  intro R v hR p hp i j
  let t (l : Fin 2) := fun y : Space3 =>
    componentTransport (fun u : Four => (u.1, (R y).val.symm u.2)) ((R y).val (p l)) (i l) (j l)
  have ht (l : Fin 2) :
      ContDiffAt ℝ 1 (t l) v ∧ ‖t l v‖ ≤ 4 ∧ ‖fderiv ℝ (t l) v‖ ≤ 12 * C := by
    apply lateAxisSpin_component_jet hC _ (i l) (j l)
    intro a b
    obtain ⟨hF, _, hF', _⟩ := hR (p l) (by rw [hp]; norm_num)
    obtain ⟨_, hI, _, hI'⟩ := hR (axis a) (by simp [axis])
    exact lateAxisSpin_screen_jet (hp l) a b ⟨hF, hF'⟩ ⟨hI, hI'⟩
  let f := fun y => lateAxisSpin (R y) p i j
  have hEq : f = (fun y => t 0 y * t 1 y) := by
    funext y
    exact Fin.prod_univ_two _
  change ContDiffAt ℝ 1 f v ∧ ‖f v‖ ≤ max 16 (96 * C) ∧ ‖fderiv ℝ f v‖ ≤ max 16 (96 * C)
  rw [hEq]
  obtain ⟨hs, hval, hderiv⟩ := lateAxisSpin_mul_jet (by norm_num : (0 : ℝ) ≤ 4)
    (ht 0) (ht 1)
  have hval' : ‖t 0 v * t 1 v‖ ≤ 16 := by
    simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using hval
  refine ⟨hs, hval'.trans (le_max_left _ _), hderiv.trans ?_⟩
  rw [show 4 * (12 * C) + 4 * (12 * C) = 96 * C by ring]
  exact le_max_right _ _

end QG.Scalar.Scattering

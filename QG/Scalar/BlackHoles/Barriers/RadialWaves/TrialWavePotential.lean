import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingBounds
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocalQuadratic
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiRegular

/-! Regularity of the actual moving potential on compact subcollars. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

variable {d : Taper} (S : Static d)

private theorem trialWave_background_det {m : ℝ → ℝ} {p : Plane}
    (hF : 3 ≤ pos m p → fieldF S m p ≠ 0) :
    (background S m p).det = -(fieldN S m p)^2 := by
  by_cases h : pos m p ≤ 3
  · simp [background, baseMetric, Matrix.det_fin_two_of, static_shift_left S h, pow_two]
  · have hn := hF (le_of_lt (lt_of_not_ge h))
    simp only [background, baseMetric, Matrix.det_fin_two_of, Function.comp_apply]
    field_simp
    ring

private theorem trialWave_gradient {m : ℝ → ℝ} {p : Plane}
    (hF : 3 ≤ pos m p → fieldF S m p ≠ 0) :
    F₂ (background S m) Prod.snd p = fieldF S m p := by
  simp [F₂, raised, part_radius_value, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.inv_def, trialWave_background_det S hF, Matrix.adjugate_fin_two]
  have hN : fieldN S m p ≠ 0 := (Real.exp_pos _).ne'
  simp [background, baseMetric, hN]

private theorem trialWave_laplace_smoothAt {g : Base} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) :
    ContDiffAt ℝ ∞ (laplace g Prod.snd) p := by
  have hG := contDiffAt_block2_iff.mp hg
  have hI := contDiffAt_block2_iff.mp hInv
  have hΓ (a b c : Idx) : ContDiffAt ℝ ∞ (fun q => Γ₂ g q a b c) p := by
    unfold Γ₂ BH.part
    apply ContDiffAt.div_const
    exact ContDiffAt.sum fun k _ => (hI a k).mul
      (((relative_fderiv_smoothAt (hG k c) (planeUnit b)).add
        (relative_fderiv_smoothAt (hG k b) (planeUnit c))).sub
        (relative_fderiv_smoothAt (hG b c) (planeUnit k)))
  apply contraction_smoothAt hInv
  apply contDiffAt_block2_iff.mpr
  intro a b
  simp only [Hess, Matrix.of_apply]
  have hs (j : Idx) : ContDiffAt ℝ ∞ (BH.part j Prod.snd) p := by
    simp only [show BH.part j Prod.snd = fun _ => if j = 0 then 0 else 1 by
      funext q; exact part_radius_value j q]
    exact contDiffAt_const
  exact (relative_fderiv_smoothAt (hs b) (planeUnit a)).sub
    (ContDiffAt.sum fun k _ => (hΓ k a b).mul (hs k))

/-- The coefficient used by the trial wave is smooth wherever the radius
is above the collar, the radial metric entry is regular, and the polar
denominator is away from its singularity. -/
theorem trialWave_potential_smoothAt
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {m : ℝ → ℝ}
    (hm : ContDiff ℝ ∞ m) {p : Plane} (hmpos : 0 < m p.1)
    (hcp : d.collar < pos m p) (hF : 3 ≤ pos m p → fieldF S m p ≠ 0)
    (hF₁ : fieldF S m p < 1) {i : Multiplet} (hi : i ∈ d.list) :
    ContDiffAt ℝ ∞ (potential d.ζ i.1 i.2 (background S m) Prod.snd) p := by
  let X := pos m
  let N := fieldN S m
  let F := fieldF S m
  let b := S.b ∘ X
  let M : Plane → ℝ := m ∘ Prod.fst
  have hM : ContDiffAt ℝ ∞ M p := (hm.comp contDiff_fst).contDiffAt
  have hx₀ : 0 < X p := (by linarith only [d.limits.2.1] : 0 < d.collar).trans hcp
  have hr : 0 < p.2 := (div_pos_iff_of_pos_right hmpos).mp hx₀
  have hX : ContDiffAt ℝ ∞ X p := contDiffAt_snd.div hM hmpos.ne'
  have hI := ((static_Iprofile_regular S).1.contDiffAt (Ioi_mem_nhds hcp)).fun_comp p hX
  have hJ := ((static_Jprofile_regular S hdiag).contDiffAt (Ioi_mem_nhds hcp)).fun_comp p hX
  have hN : ContDiffAt ℝ ∞ N p := (hJ.div (hM.pow 2) (pow_ne_zero _ hmpos.ne')).exp
  have hFs : ContDiffAt ℝ ∞ F p :=
    (contDiffAt_const.sub (contDiffAt_const.div hX hx₀.ne')).add
      ((contDiffAt_const.mul hI).div ((hM.pow 2).mul hX)
        (mul_ne_zero (pow_ne_zero _ hmpos.ne') hx₀.ne'))
  have hB : ContDiffAt ℝ ∞ b p := (static_shift_smooth S).contDiffAt.fun_comp p hX
  have hRR : ContDiffAt ℝ ∞ (fun q => (1 - b q ^ 2) / F q) p := by
    rcases lt_or_ge (X p) 3 with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hX.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with q hq
      simp [b, static_shift_left S (show X q < 3 from hq).le]
    · exact (contDiffAt_const.sub (hB.pow 2)).div hFs (hF h)
  have hg : ContDiffAt ℝ ∞ (background S m) p := by
    apply contDiffAt_block2_iff.mpr
    intro a c
    fin_cases a <;> fin_cases c
    · exact (hN.pow 2).neg.mul hFs
    · exact hN.mul hB
    · exact hN.mul hB
    · exact hRR
  have hunit : IsUnit (background S m p) := by
    rw [Matrix.isUnit_iff_isUnit_det, trialWave_background_det S hF, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (pow_ne_zero _ (Real.exp_pos _).ne')
  have hInv := block2_inverse_smoothAt hg hunit
  have hgrad_eq : F₂ (background S m) Prod.snd = fun q => (background S m q)⁻¹ 1 1 := by
    funext q
    simp [F₂, raised, part_radius_value, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hgrad : ContDiffAt ℝ ∞ (F₂ (background S m) Prod.snd) p := by
    rw [hgrad_eq]
    exact (contDiffAt_block2_iff.mp hInv) 1 1
  let j : ModeIndex := ⟨i.1, i.2, ⟨0, by omega⟩, d.valid i hi⟩
  have he := ((relative_eTerm_analyticAt j
    (show F₂ (background S m) Prod.snd p < 1 from (trialWave_gradient S hF).symm ▸ hF₁)
    ).contDiffAt (n := ∞)).fun_comp p hgrad
  have hlap : ContDiffAt ℝ ∞ (fun q =>
      if i.1 = .scalar then laplace (background S m) Prod.snd q / q.2 else 0) p := by
    by_cases hs : i.1 = .scalar
    · simpa only [hs, ite_true] using
        (trialWave_laplace_smoothAt hg hInv).fun_div contDiffAt_snd hr.ne'
    · simp only [hs, ite_false]
      exact contDiffAt_const
  exact ((contDiff_infty.mpr d.fade.1).contDiffAt.fun_comp p hgrad).mul
    ((he.div (contDiffAt_snd.pow 2) (pow_ne_zero _ hr.ne')).add hlap)

/-- A single mass floor keeps the polar denominator regular on all radii
of a fixed subcollar, independently of the history and mode. -/
theorem trialWave_fieldF_bounds (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0)
    {lo : ℝ} (hlo : d.collar < lo) :
    ∃ A > (0 : ℝ), ∀ (m : ℝ → ℝ) (p : Plane),
      A ≤ m p.1 → lo ≤ pos m p →
        fieldF S m p < 1 ∧ (3 ≤ pos m p → 0 < fieldF S m p) := by
  obtain ⟨K,hK,hbound⟩ := static_profiles_bounded S hdiag hlo
  let A := Real.sqrt (2*K+1)
  have hA : 0 < A := Real.sqrt_pos.mpr (by linarith)
  refine ⟨A,hA,fun m p hm hx => ?_⟩
  have hmpos := hA.trans_le hm
  have hxpos : 0 < pos m p :=
    ((by linarith only [d.limits.2.1] : 0 < d.collar).trans hlo).trans_le hx
  have hmass : 2*K+1 ≤ (m p.1)^2 := (Real.sqrt_le_left hmpos.le).mp hm
  have hI := abs_le.mp (hbound _ hx).1
  unfold fieldF
  have hden : 0 < (m p.1)^2 * pos m p := mul_pos (sq_pos_of_pos hmpos) hxpos
  have hlt : 2 * Iprofile S (pos m p) / ((m p.1)^2 * pos m p) < 2 / pos m p := by
    rw [div_lt_div_iff₀ hden hxpos]
    have hprod := mul_lt_mul_of_pos_right (show 2 * Iprofile S (pos m p) < 2 * (m p.1)^2 by
      linarith only [hI.2,hmass,hK]) hxpos
    linarith only [hprod, show 2 * ((m p.1)^2 * pos m p) = 2*(m p.1)^2*pos m p by ring]
  refine ⟨by linarith only [hlt], fun hx₃ => ?_⟩
  have hleft : (-(m p.1)^2) * pos m p < (2 * Iprofile S (pos m p)) * pos m p :=
    mul_lt_mul_of_pos_right (by linarith only [hmass,hI.1]) hxpos
  have herr : -1 / pos m p < 2 * Iprofile S (pos m p) / ((m p.1)^2 * pos m p) := by
    rw [div_lt_div_iff₀ hxpos hden]
    nlinarith only [hleft]
  rw [neg_div] at herr
  have hbase : 3 / pos m p ≤ 1 := (div_le_iff₀ hxpos).mpr (by simpa using hx₃)
  rw [show (3 : ℝ) / pos m p = 2 / pos m p + 1 / pos m p by ring] at hbase
  linarith only [hbase,herr]

end QG.Scalar.Barriers

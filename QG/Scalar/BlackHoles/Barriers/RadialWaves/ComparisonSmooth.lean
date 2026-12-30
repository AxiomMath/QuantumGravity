import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorCurrent
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Uniqueness
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential

/-! Smoothness of the exact stationary solutions and cancellation of
the tortoise phase in the unit-shift collar. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Barriers

/-- Bootstrap the radial ODE simultaneously for the field and its derivative. -/
theorem jost_smooth {s : Species} {l : ℕ} {k : ℝ} (hs : validMode s l) (u : Jost s l k) :
    ContDiff ℝ ∞ u.χ ∧ ContDiff ℝ ∞ (deriv u.χ) := by
  let V : ℝ → ℂ := fun x => radialV s l (radius x)
  have hV : ContDiff ℝ ∞ V := Complex.ofRealCLM.contDiff.comp (contDiff_radialV s l hs)
  have hd : deriv (deriv u.χ) = fun x => (V x - (k:ℂ)^2) * u.χ x :=
    funext fun x => (jost_germ u x).2.deriv
  have step (n : ℕ) : ContDiff ℝ n u.χ ∧ ContDiff ℝ n (deriv u.χ) := by
    induction n with
    | zero =>
      exact ⟨u.equation.1.of_le (by simp), (u.equation.1.deriv' (n := 1)).of_le (by simp)⟩
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv]
      refine ⟨⟨fun x => (jost_germ u x).1, by simp, ih.2⟩,
        fun x => (jost_germ u x).2.differentiableAt, by simp, ?_⟩
      rw [hd]
      exact ((hV.of_le (by simp)).sub contDiff_const).mul ih.1
  exact ⟨contDiff_infty.mpr fun n => (step n).1, contDiff_infty.mpr fun n => (step n).2⟩

variable {b : ℝ → ℝ} (hb : step (fun r => (1 - b r) / 2) 3 5)

include hb in
theorem comparisonShift_smooth :
    ContDiffOn ℝ ∞ (comparisonShift b) (Ioi 2) := by
  have he : (fun r => 1 - 2 * ((1 - b r) / 2)) = b := by funext r; ring
  have hs : ContDiff ℝ ∞ b := by
    rw [← he]
    exact contDiff_const.sub (contDiff_const.mul (contDiff_infty.mpr hb.2.1))
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (comparisonShift_hasDerivAt hs.continuous hx).differentiableAt.differentiableWithinAt, ?_⟩
  have hF : ContDiffOn ℝ ∞ schwarzschildFactor (Ioi 2) :=
    contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun x hx => by
      exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 2) hx))
  exact (hs.contDiffOn.div hF fun _ hx => (schwarzschildFactor_pos hx).ne').neg.congr
    fun _ hx => (comparisonShift_hasDerivAt hs.continuous hx).deriv

include hb in
theorem comparisonShift_collar : ∃ C : ℝ, ∀ r ∈ Ioo (2:ℝ) 3,
    comparisonShift b r = C - tortoise r := by
  have he : (fun r => 1 - 2 * ((1 - b r) / 2)) = b := by funext r; ring
  have hs : Continuous b := by
    rw [← he]
    exact continuous_const.sub (continuous_const.mul (hb.2.1 0).continuous)
  have hd (x : ℝ) (hx : x ∈ Ioo (2:ℝ) 3) :
      HasDerivAt (fun r => comparisonShift b r + tortoise r) 0 x := by
    have hb₁ : b x = 1 := by linarith only [hb.2.2.2.1 x hx.2.le]
    convert (comparisonShift_hasDerivAt hs hx.1).add (hasDerivAt_tortoise hx.1) using 1
    rw [hb₁, schwarzschildFactor]
    field_simp [show x ≠ 0 by linarith [hx.1], show x - 2 ≠ 0 by linarith [hx.1]]
    ring
  obtain ⟨C,hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  exact ⟨C, fun r hr => eq_sub_of_add_eq (hC r hr)⟩

theorem tortoise_smooth : ContDiffOn ℝ ∞ tortoise (Ioi 2) := by
  have h : ContDiffOn ℝ ∞ (fun x : ℝ => x/2 - 1) (Ioi 2) := by fun_prop
  have hlog := h.log (fun x hx => ne_of_gt (show 0 < x/2 - 1 by linarith [mem_Ioi.mp hx]))
  exact contDiffOn_id.add (contDiffOn_const.mul hlog)

include hb in
theorem oneWave_smooth {i : ModeIndex} {k : ℝ} (u : Jost i.type i.degree k) (h : Bool) :
    ContDiffOn ℝ ∞ (Late.oneWave (i := i) u b 1 h) {p | 2 < p.2} := by
  let S := {p : Plane | 2 < p.2}
  have hm : MapsTo Prod.snd S (Ioi 2) := fun _ hx => hx
  have hw : ContDiffOn ℝ ∞ (fun p : Plane => u.χ (tortoise p.2)) S :=
    (jost_smooth i.high u).1.comp_contDiffOn (tortoise_smooth.comp contDiffOn_snd hm)
  have hc : ContDiffOn ℝ ∞ (fun p : Plane => conj (u.χ (tortoise p.2))) S :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hw
  have hp : ContDiffOn ℝ ∞ (fun p : Plane => cis (-k*(p.1 + comparisonShift b p.2))) S :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_fst.add ((comparisonShift_smooth hb).comp
        contDiffOn_snd hm))))).cexp
  unfold Late.oneWave
  simp only [div_one]
  cases h
  · exact hp.mul (hc.div_const _)
  · exact hp.mul (hw.sub (contDiffOn_const.mul hc))

end QG.Scalar.Barriers

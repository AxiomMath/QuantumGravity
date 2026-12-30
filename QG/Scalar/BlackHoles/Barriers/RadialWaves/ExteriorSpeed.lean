import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingRay

/-! Free-end bounds for the exterior characteristic and the moving cut. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.TrialFamily
open QG.Canonical.Incoming (cut speed staticIntegrand)
open scoped ContDiff

namespace QG.Scalar.Barriers

variable {d : Taper} (S : Static d)

theorem static_shift_right {x : ℝ} (hx : 5 ≤ x) : S.b x = -1 := by
  have h := S.shift.2.2.2.2 x hx
  linarith

theorem exteriorSpeed_smooth {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {p : Plane}
    (hp : 0 < m p.1) (hx : d.collar < pos m p)
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) :
    ContDiffAt ℝ ∞ (speed S m) p := by
  have ha : ContDiffAt ℝ ∞ (m ∘ Prod.fst) p := hm.contDiffAt.comp p contDiff_fst.contDiffAt
  have hpos : ContDiffAt ℝ ∞ (pos m) p := contDiff_snd.contDiffAt.div ha hp.ne'
  have hI := ((static_Iprofile_regular S).1.contDiffAt (Ioi_mem_nhds hx)).comp p hpos
  have hJ := ((static_Jprofile_regular S hdiag).contDiffAt (Ioi_mem_nhds hx)).comp p hpos
  have hx₀ : 0 < pos m p := (by linarith only [d.limits.2.1] : 0 < d.collar).trans hx
  have hF : ContDiffAt ℝ ∞ (fieldF S m) p :=
    (contDiffAt_const.sub (contDiffAt_const.div hpos hx₀.ne')).add
      ((contDiffAt_const.mul hI).div ((ha.pow 2).mul hpos) (by dsimp; positivity))
  have hN : ContDiffAt ℝ ∞ (fieldN S m) p := (hJ.div (ha.pow 2) (by dsimp; positivity)).exp
  exact (hN.mul hF).div_const _

/-- The free end has global speed bounds, uniform in the history and the
radius. The cutoff outruns an incoming ray traced backward. -/
theorem exteriorSpeed_bounds
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M₀ > (0 : ℝ), ∀ (m : ℝ → ℝ) (p : Plane), M₀ ≤ m p.1 → 3 ≤ pos m p →
      speed S m p ∈ Icc (Real.exp (-1)/8) (Real.exp 1) ∧
      (|deriv m p.1| ≤ B/(m p.1)^2 →
        Real.exp (-1)/16 ≤ speed S m p + d.D*deriv m p.1) := by
  obtain ⟨K,hK,hprofile⟩ := static_profiles_bounded S hdiag (by linarith only [d.limits.2.2] : d.collar < 3)
  have hD : 0 < d.D := by linarith only [d.limits.1]
  let A := 1 + 8*K + 16 * Real.exp 1 * d.D * B
  have hA₀ : 0 < A := by dsimp [A]; positivity
  have hA₁ : 8*K ≤ A := by dsimp [A]; linarith only [show 0 ≤ 16 * Real.exp 1 * d.D * B by positivity]
  have hA₂ : 16 * Real.exp 1 * d.D * B ≤ A := by dsimp [A]; linarith only [hK]
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA₀, fun m p hm hx => ?_⟩
  let x := pos m p
  let u := (m p.1)^2
  have hm₀ := (Real.sqrt_pos.mpr hA₀).trans_le hm
  have hu : 0 < u := sq_pos_of_pos hm₀
  have hAu : A ≤ u := (Real.sqrt_le_left hm₀.le).mp hm
  have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 3).trans_le hx
  have hJ : Jprofile S x / u ∈ Icc (-1 : ℝ) 1 := by
    have hh := abs_le.mp (hprofile x hx).2
    exact ⟨(le_div_iff₀ hu).2 (by linarith only [hh.1,hA₁,hAu,hK]),
      (div_le_iff₀ hu).2 (by linarith only [hh.2,hA₁,hAu,hK])⟩
  have hN : fieldN S m p ∈ Icc (Real.exp (-1)) (Real.exp 1) :=
    ⟨Real.exp_le_exp.mpr hJ.1, Real.exp_le_exp.mpr hJ.2⟩
  have hI : 2*Iprofile S x/(u*x) ∈ Icc (-(1/12):ℝ) (1/12) := by
    have hh := abs_le.mp (hprofile x hx).1
    have hux := mul_le_mul_of_nonneg_left hx hu.le
    exact ⟨(le_div_iff₀ (mul_pos hu hx₀)).2 (by linarith only [hh.1,hux,hA₁,hAu]),
      (div_le_iff₀ (mul_pos hu hx₀)).2 (by linarith only [hh.2,hux,hA₁,hAu])⟩
  have hf : (1/3 : ℝ) ≤ 1-2/x := by
    have h := (div_le_iff₀ hx₀).2 (show 2 ≤ (2/3)*x by linarith only [hx])
    linarith only [h]
  have hF : fieldF S m p ∈ Icc (1/4:ℝ) 2 := by
    change 1/4 ≤ 1-2/x+2*Iprofile S x/(u*x) ∧ _
    exact ⟨by linarith only [hf,hI.1], by
      change 1-2/x+2*Iprofile S x/(u*x) ≤ 2
      linarith only [hI.2, div_nonneg (by norm_num : (0:ℝ) ≤ 2) hx₀.le]⟩
  have h₀ : Real.exp (-1)/8 ≤ speed S m p := by
    have hh := mul_le_mul hN.1 hF.1 (by norm_num) (Real.exp_pos _).le
    unfold QG.Canonical.Incoming.speed
    linarith only [hh]
  have h₁ : speed S m p ≤ Real.exp 1 := by
    have hh := mul_le_mul hN.2 hF.2 ((by norm_num : (0:ℝ) ≤ 1/4).trans hF.1) (Real.exp_pos _).le
    unfold QG.Canonical.Incoming.speed
    linarith only [hh]
  refine ⟨⟨h₀,h₁⟩, fun hd => ?_⟩
  have hE : 0 < Real.exp 1 := Real.exp_pos _
  have hh : d.D * (B/u) ≤ Real.exp (-1)/16 := by
    rw [← mul_div_assoc, Real.exp_neg, ← one_div,
      div_div, div_le_div_iff₀ hu (by positivity)]
    linarith only [hA₂,hAu, show d.D * B * (Real.exp 1 * 16) = 16 * Real.exp 1 * d.D * B by ring]
  have hl := mul_le_mul_of_nonneg_left ((abs_le.mp hd).1) hD.le
  rw [mul_neg] at hl
  linarith only [h₀,hh,hl]

end QG.Scalar.Barriers

import QG.Canonical.BlackHoles.Aperture
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A compactly supported sine opening with the canonical smooth cosine port. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.Aperture (enlargedPlateau supportWindow)
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

/-- Both aperture edges use the same smooth transition, flat at the
specified endpoints. -/
def apertureEdge (_ : Bool) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - 1/2) / (3/10))

theorem aperture_flatEdge (b : Bool) : step (apertureEdge b) (1/2) (4/5) := by
  refine ⟨by norm_num, fun n => Real.smoothTransition.contDiff.comp (by fun_prop), ?_, ?_, ?_⟩
  · intro x y hxy
    apply Real.smoothTransition.monotone
    gcongr
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by norm_num))
  · intro t ht
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by norm_num)).mpr (by linarith))

def apertureAngle (c k : ℝ) : ℝ :=
  let w := (growth c)^6
  Real.pi/2 * apertureEdge false (w*|k|) * apertureEdge true (w/|k|)

def apertureSin (c k : ℝ) : ℝ := Real.sin (apertureAngle c k)

def apertureCos (c k : ℝ) : ℝ := Real.cos (apertureAngle c k)

theorem aperture_frequency (c k : ℝ) :
    let w := (growth c)^6
    let a := Real.pi/2 * apertureEdge false (w*|k|) * apertureEdge true (w/|k|)
    apertureSin c k = Real.sin a ∧ apertureCos c k = Real.cos a :=
  ⟨rfl,rfl⟩

private theorem apertureAngle_zero {c k : ℝ}
    (h : (growth c)^6 * |k| ≤ 1/2) : apertureAngle c k = 0 := by
  simp only [apertureAngle, (aperture_flatEdge false).2.2.2.1 _ h, mul_zero, zero_mul]

private theorem aperture_width_pos {c : ℝ} (hc : 0 < c) : 0 < (growth c)^6 :=
  pow_pos (QG.Canonical.Aperture.growth_pos hc.le) _

private theorem aperture_growth_smoothAt {c : ℝ} (hc : 0 ≤ c) :
    ContDiffAt ℝ ∞ growth c := by
  have hC : 0 < Real.exp (Real.exp 1) + c := add_pos_of_pos_of_nonneg (Real.exp_pos _) hc
  have hL : 0 < Real.log (Real.exp (Real.exp 1) + c) := by
    apply Real.log_pos
    have h₁ : 1 < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    linarith
  exact contDiffAt_const.add (((contDiffAt_const.add contDiffAt_id).log hC.ne').log hL.ne')

private theorem apertureAngle_smoothAt {p : Plane} (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun q : Plane => apertureAngle q.1 q.2) p := by
  have hw : ContDiffAt ℝ ∞ (fun q : Plane => (growth q.1)^6) p :=
    ((aperture_growth_smoothAt hp).comp p contDiffAt_fst).pow 6
  by_cases hzero : p.2 = 0
  · have hU : ∀ᶠ q : Plane in 𝓝 p, (growth q.1)^6 * |q.2| < 1/2 := by
      have hCont := hw.continuousAt.mul continuous_snd.abs.continuousAt
      exact hCont.preimage_mem_nhds (Iio_mem_nhds (by simp [hzero]))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact hU.mono fun _ h => apertureAngle_zero h.le
  have habs := (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : Plane → ℝ) p).abs hzero
  have hEdge (b : Bool) : ContDiff ℝ ∞ (apertureEdge b) :=
    contDiff_infty.mpr (aperture_flatEdge b).2.1
  exact (contDiffAt_const.mul ((hEdge false).comp_contDiffAt p (hw.mul habs))).mul
    ((hEdge true).comp_contDiffAt p (hw.div habs (abs_ne_zero.mpr hzero)))

/-- The frequency angle is jointly smooth in log mass and frequency. -/
theorem apertureAngle_log_smooth :
    ContDiff ℝ ∞ (fun p : Plane => apertureAngle (Real.exp p.1) p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (apertureAngle_smoothAt (p := (Real.exp p.1,p.2)) (Real.exp_pos _).le).comp p
    (contDiffAt_fst.exp.prodMk contDiffAt_snd)

theorem apertureSin_log_smooth :
    ContDiff ℝ ∞ (fun p : Plane => apertureSin (Real.exp p.1) p.2) :=
  apertureAngle_log_smooth.sin

theorem apertureCos_log_smooth :
    ContDiff ℝ ∞ (fun p : Plane => apertureCos (Real.exp p.1) p.2) :=
  apertureAngle_log_smooth.cos

private theorem apertureAngle_mem (c k : ℝ) :
    apertureAngle c k ∈ Icc (0 : ℝ) (Real.pi/2) := by
  have h₁ : 0 ≤ apertureEdge false ((growth c)^6 * |k|) := Real.smoothTransition.nonneg _
  have h₂ : 0 ≤ apertureEdge true ((growth c)^6 / |k|) := Real.smoothTransition.nonneg _
  have h₃ : apertureEdge false ((growth c)^6 * |k|) ≤ 1 := Real.smoothTransition.le_one _
  have h₄ : apertureEdge true ((growth c)^6 / |k|) ≤ 1 := Real.smoothTransition.le_one _
  have hp : 0 ≤ Real.pi/2 := by positivity
  refine ⟨mul_nonneg (mul_nonneg hp h₁) h₂, ?_⟩
  exact (mul_le_of_le_one_right (mul_nonneg hp h₁) h₄).trans (mul_le_of_le_one_right hp h₃)

theorem aperture_nonneg (c k : ℝ) : 0 ≤ apertureSin c k ∧ 0 ≤ apertureCos c k := by
  have h := apertureAngle_mem c k
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h.1 (h.2.trans (by linarith [Real.pi_pos])),
    Real.cos_nonneg_of_mem_Icc ⟨(by linarith [Real.pi_pos] : -(Real.pi/2) ≤ 0).trans h.1,h.2⟩⟩

/-- On the enlarged aperture plateau the sine port transmits the full mode. -/
theorem aperture_plateau {c k : ℝ} (hc : 0<c) (hk : k ∈ enlargedPlateau c) :
    apertureSin c k = 1 := by
  let w := (growth c)^6
  have hw : 0 < w := aperture_width_pos hc
  change ((5/4 : ℝ)*w)⁻¹ ≤ k ∧ k ≤ (5/4 : ℝ)*w at hk
  have hk₀ : 0 < k := (inv_pos.mpr (by positivity)).trans_le hk.1
  have he : w * (((5/4 : ℝ)*w)⁻¹) = 4/5 := by field_simp
  have hlo : (4/5 : ℝ) ≤ w*|k| := by
    rw [abs_of_pos hk₀, ← he]
    exact mul_le_mul_of_nonneg_left hk.1 hw.le
  have hhi : (4/5 : ℝ) ≤ w/|k| := by
    rw [abs_of_pos hk₀, le_div_iff₀ hk₀]
    linarith only [mul_le_mul_of_nonneg_left hk.2 (by norm_num : (0 : ℝ) ≤ 4/5)]
  change Real.sin (Real.pi/2 * apertureEdge false (w*|k|) * apertureEdge true (w/|k|)) = 1
  rw [(aperture_flatEdge false).2.2.2.2 _ hlo, (aperture_flatEdge true).2.2.2.2 _ hhi,
    mul_one, mul_one, Real.sin_pi_div_two]

private theorem aperture_abs_tsupport {c : ℝ} (hc : 0 < c) :
    tsupport (apertureSin c) ⊆ {k | |k| ∈ supportWindow c} := by
  apply closure_minimal _ (isClosed_Icc.preimage continuous_abs)
  intro k hk
  change apertureSin c k ≠ 0 at hk
  let w := (growth c)^6
  have hw : 0 < w := aperture_width_pos hc
  change (2*w)⁻¹ ≤ |k| ∧ |k| ≤ 2*w
  constructor
  · by_contra! hlo
    apply hk
    have he : w * (2*w)⁻¹ = 1/2 := by field_simp
    have hle : w * |k| ≤ 1/2 := by
      rw [← he]
      exact mul_le_mul_of_nonneg_left hlo.le hw.le
    simp [apertureSin, apertureAngle_zero hle]
  · by_contra! hhi
    apply hk
    have habs : 0 < |k| := (by positivity : 0 < 2*w).trans hhi
    have hle : w / |k| ≤ 1/2 := by
      rw [div_le_iff₀ habs]
      linarith only [hhi]
    change Real.sin (Real.pi/2 * apertureEdge false (w*|k|) * apertureEdge true (w/|k|)) = 0
    rw [(aperture_flatEdge true).2.2.2.1 _ hle, mul_zero, Real.sin_zero]

/-- Positive frequencies in the closed support obey the canonical support window. -/
theorem aperture_supportWindow {c : ℝ} (hc : 0<c) :
    tsupport (apertureSin c) ∩ Ioi (0 : ℝ) ⊆ supportWindow c := by
  intro k hk
  have h := aperture_abs_tsupport hc hk.1
  change |k| ∈ supportWindow c at h
  rwa [abs_of_pos (mem_Ioi.mp hk.2)] at h

/-- The frequency clauses of the canonical taper opening, including exact
vanishing in a neighborhood of frequency zero. -/
theorem aperture_opening {c : ℝ} (hc : 0<c) :
    (∀ n : ℕ, ContDiff ℝ n (apertureSin c) ∧ ContDiff ℝ n (apertureCos c)) ∧
    HasCompactSupport (apertureSin c) ∧ Function.Even (apertureSin c) ∧
    (∀ k, apertureSin c k^2 + apertureCos c k^2 = 1) ∧
    ∀ᶠ k in 𝓝 (0 : ℝ), apertureSin c k = 0 := by
  let γ : ℝ → Plane := fun k => (Real.log c,k)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ ∞ (apertureSin c) := by
    convert apertureSin_log_smooth.comp hγ using 1
    funext k
    change apertureSin c k = apertureSin (Real.exp (Real.log c)) k
    rw [Real.exp_log hc]
  have hx : ContDiff ℝ ∞ (apertureCos c) := by
    convert apertureCos_log_smooth.comp hγ using 1
    funext k
    change apertureCos c k = apertureCos (Real.exp (Real.log c)) k
    rw [Real.exp_log hc]
  refine ⟨fun n => ⟨hs.of_le (by simp), hx.of_le (by simp)⟩, ?_, ?_, ?_, ?_⟩
  · apply isCompact_Icc.of_isClosed_subset isClosed_closure
    intro k hk
    exact abs_le.mp (aperture_abs_tsupport hc hk).2
  · intro k
    simp only [apertureSin, apertureAngle, abs_neg]
  · intro k
    exact Real.sin_sq_add_cos_sq _
  · have hC : Continuous (fun k : ℝ => (growth c)^6 * |k|) :=
      continuous_const.mul continuous_abs
    have he : ∀ᶠ k : ℝ in 𝓝 0, (growth c)^6 * |k| < 1/2 :=
      hC.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
    exact he.mono fun k hk => by simp [apertureSin, apertureAngle_zero hk.le]

end QG.Scalar.Barriers

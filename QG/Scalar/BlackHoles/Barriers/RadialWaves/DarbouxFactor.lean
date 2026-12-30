import QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! The Schwarzschild axial and polar potentials are a Darboux pair. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology ContDiff ComplexConjugate

namespace QG.Scalar.Barriers

def darbouxMu (l : ℕ) : ℝ := ((l : ℝ) * (l + 1) - 2) / 2

def darbouxConstant (l : ℕ) : ℝ := darbouxMu l * (darbouxMu l + 1) / 3

theorem darbouxMu_pos {l : ℕ} (hl : 2 ≤ l) : 0 < darbouxMu l := by
  have h : 2 ≤ (l : ℝ) := by exact_mod_cast hl
  unfold darbouxMu
  nlinarith [sq_nonneg ((l : ℝ) - 2)]

private def correction (μ q : ℝ) : ℝ := 3 * (1 - 2 * q) * q ^ 2 / (μ + 3 * q)

private def correctionDeriv (μ q : ℝ) : ℝ :=
  ((6 * q - 18 * q ^ 2) * (μ + 3 * q) - 3 * (1 - 2 * q) * q ^ 2 * 3) /
    (μ + 3 * q) ^ 2

private theorem hasDerivAt_correction {μ q : ℝ} (hq : μ + 3 * q ≠ 0) :
    HasDerivAt (correction μ) (correctionDeriv μ q) q := by
  have hlin := hasDerivAt_const_mul (x := q) 2
  have hb := (hasDerivAt_const q (c := (1 : ℝ))).sub hlin
  have hn := (hb.mul ((hasDerivAt_id q).pow 2)).const_mul 3
  have hd := (hasDerivAt_const_mul (x := q) 3).const_add μ
  have h := hn.div hd hq
  convert h using 1
  · ext x
    simp only [correction, Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq, mul_assoc]
  · unfold correctionDeriv
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    ring

/-- The superpotential as a function of the tortoise coordinate. -/
def darbouxW (l : ℕ) (u : ℝ) : ℝ :=
  darbouxConstant l + correction (darbouxMu l) (radius u)⁻¹

def darbouxWDeriv (l : ℕ) (u : ℝ) : ℝ :=
  let q := (radius u)⁻¹
  correctionDeriv (darbouxMu l) q * (-(1 - 2 * q) * q ^ 2)

theorem hasDerivAt_darbouxW {l : ℕ} (hl : 2 ≤ l) (u : ℝ) :
    HasDerivAt (darbouxW l) (darbouxWDeriv l u) u := by
  have hr : 0 < radius u := lt_trans (by norm_num) (radius_gt u)
  have hμ := darbouxMu_pos hl
  have hq : 0 < darbouxMu l + 3 * (radius u)⁻¹ := by positivity
  have hi := (hasDerivAt_radius u).inv hr.ne'
  have hd : HasDerivAt (fun x => (radius x)⁻¹)
      (-(1 - 2 * (radius u)⁻¹) * (radius u)⁻¹ ^ 2) u := by
    convert hi using 1
    field_simp
  exact ((hasDerivAt_correction hq.ne').comp u hd).const_add (darbouxConstant l)

theorem contDiff_darbouxW {l : ℕ} (hl : 2 ≤ l) : ContDiff ℝ ∞ (darbouxW l) := by
  have hi : ContDiff ℝ ∞ (fun u => (radius u)⁻¹) :=
    contDiff_radius.inv (fun u => by linarith [radius_gt u])
  have hd : ∀ u : ℝ, darbouxMu l + 3 * (radius u)⁻¹ ≠ 0 := by
    intro u
    have hr : 0 < radius u := lt_trans (by norm_num) (radius_gt u)
    have hμ := darbouxMu_pos hl
    positivity
  unfold darbouxW correction
  exact contDiff_const.add (ContDiff.div (by fun_prop) (by fun_prop) hd)

theorem darbouxW_limit {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (darbouxW l) atBot (𝓝 (darbouxConstant l)) ∧
    Tendsto (darbouxW l) atTop (𝓝 (darbouxConstant l)) := by
  have hμ := darbouxMu_pos hl
  have hc {q : ℝ} (hq : 0 ≤ q) : ContinuousAt (correction (darbouxMu l)) q := by
    unfold correction
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  constructor
  · have hi := tendsto_radius_atBot.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
    have ht := (hc (q := (2 : ℝ)⁻¹) (by norm_num)).tendsto.comp hi
    have hzero : correction (darbouxMu l) ((2 : ℝ)⁻¹) = 0 := by norm_num [correction]
    rw [hzero] at ht
    unfold darbouxW
    simpa only [Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := darbouxConstant l)).add ht
  · have hi : Tendsto (fun u => (radius u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_radius_atTop
    have ht := (hc (q := 0) le_rfl).tendsto.comp hi
    have hzero : correction (darbouxMu l) 0 = 0 := by simp [correction]
    rw [hzero] at ht
    unfold darbouxW
    simpa only [Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := darbouxConstant l)).add ht

theorem radialV_odd_darboux {l : ℕ} (hl : 2 ≤ l) (u : ℝ) :
    radialV .odd l (radius u) =
      darbouxW l u ^ 2 - darbouxWDeriv l u - darbouxConstant l ^ 2 := by
  let r := radius u
  let μ := darbouxMu l
  have hr : 0 < r := lt_trans (by norm_num) (radius_gt u)
  have hμ : 0 < μ := darbouxMu_pos hl
  have ha : (l : ℝ) * (l + 1) = 2 * μ + 2 := by dsimp [μ, darbouxMu]; ring
  have hd : 0 < μ + 3 * r⁻¹ := by positivity
  have hd' : 0 < μ * r + 3 := by positivity
  change (1 - 2 / r) * ((l : ℝ) * (l + 1) / r ^ 2 - 6 / r ^ 3) =
    (μ * (μ + 1) / 3 + correction μ r⁻¹) ^ 2 -
      correctionDeriv μ r⁻¹ * (-(1 - 2 * r⁻¹) * r⁻¹ ^ 2) - (μ * (μ + 1) / 3) ^ 2
  rw [ha]
  unfold correction correctionDeriv
  field_simp [hr.ne', hd.ne', hd'.ne']
  ring

theorem radialV_polar_darboux {l : ℕ} (hl : 2 ≤ l) (u : ℝ) :
    radialV .polar l (radius u) =
      darbouxW l u ^ 2 + darbouxWDeriv l u - darbouxConstant l ^ 2 := by
  let r := radius u
  let μ := darbouxMu l
  have hr : 0 < r := lt_trans (by norm_num) (radius_gt u)
  have hμ : 0 < μ := darbouxMu_pos hl
  have hd : 0 < μ + 3 * r⁻¹ := by positivity
  have hd' : 0 < μ * r + 3 := by positivity
  change 2 * (1 - 2 / r) * (μ ^ 2 * (μ + 1) * r ^ 3 + 3 * μ ^ 2 * r ^ 2 +
      9 * μ * r + 9) / (r ^ 3 * (μ * r + 3) ^ 2) =
    (μ * (μ + 1) / 3 + correction μ r⁻¹) ^ 2 +
      correctionDeriv μ r⁻¹ * (-(1 - 2 * r⁻¹) * r⁻¹ ^ 2) - (μ * (μ + 1) / 3) ^ 2
  unfold correction correctionDeriv
  field_simp [hr.ne', hd.ne', hd'.ne']
  ring

theorem darbouxDenominator_ne (l : ℕ) {z : ℝ} (hz : 0 < z) :
    (darbouxConstant l : ℂ) + Complex.I * z ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp at hi
  exact hz.ne' hi

theorem twist_eq_darboux (l : ℕ) (z : ℝ) :
    twist l z = ((darbouxConstant l : ℂ) - Complex.I * z) /
      ((darbouxConstant l : ℂ) + Complex.I * z) :=
  rfl

theorem norm_twist (l : ℕ) {z : ℝ} (hz : 0 < z) : ‖twist l z‖ = 1 := by
  rw [twist_eq_darboux, norm_div]
  have hc : conj ((darbouxConstant l : ℂ) + Complex.I * z) =
      (darbouxConstant l : ℂ) - Complex.I * z := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]
  rw [← hc, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (darbouxDenominator_ne l hz))]

theorem smooth_twist (l j : ℕ) : ContDiffOn ℝ j (twist l) (Ioi 0) := by
  change ContDiffOn ℝ j (fun z : ℝ => ((darbouxConstant l : ℂ) - Complex.I * z) /
    ((darbouxConstant l : ℂ) + Complex.I * z)) (Ioi 0)
  have hi : ContDiff ℝ j (fun z : ℝ => Complex.I * (z : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hn : ContDiff ℝ j (fun z : ℝ => (darbouxConstant l : ℂ) - Complex.I * z) :=
    contDiff_const.sub hi
  have hd : ContDiff ℝ j (fun z : ℝ => (darbouxConstant l : ℂ) + Complex.I * z) :=
    contDiff_const.add hi
  intro z hz
  simp only [div_eq_mul_inv]
  exact hn.contDiffAt.contDiffWithinAt.mul
    (hd.contDiffAt.contDiffWithinAt.fun_inv (darbouxDenominator_ne l hz))

end QG.Scalar.Barriers

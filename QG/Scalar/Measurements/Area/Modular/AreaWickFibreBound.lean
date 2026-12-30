import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-! The comoving Wick kernel fibre on the original momentum plane. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private cutoff_scale from QG.Boson.DyadicBound
open private ballMajorant ballMajorant_mem ballMajorant_sq ratio_bound
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-- Logarithmic aperture at fixed incoming radius. -/
def areaWickFibreLog (p : ℝ) : ℝ := max 1 (Real.sqrt (Real.log (2 + 2/p)))

private theorem areaWickFibreLog_pos (p : ℝ) : 0 < areaWickFibreLog p :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- At fixed incoming radius, the same logarithmic factor confines every
outgoing momentum and bounds the denominator in the exact white symbol. -/
theorem areaWick_fibre_shell (cut : ShearCut) (k : Shell 3)
    (hk : cut.weight k ≠ 0) (i j : Fin 3) :
    0 < ‖k i‖ ∧ ‖k i‖ / (2 * areaWickFibreLog ‖k i‖) ≤ ‖k j‖ ∧
      ‖k j‖ ≤ 2 * ‖k i‖ * areaWickFibreLog ‖k i‖ := by
  obtain ⟨r, hr, hu, hl⟩ := cutoff_scale cut k hk
  have hr₀ : 0 < r := (by positivity : 0 < (2 : ℝ)^cut.first).trans_le hr
  have hp : 0 < ‖k i‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg (k i))
    have h : (1 : ℝ) < 0 := by simpa [hz] using hl i
    linarith
  let D := areaWickFibreLog ‖k i‖
  have hD : 0 < D := areaWickFibreLog_pos _
  have hrp : r ≤ 2 / ‖k i‖ := (le_div_iff₀ hp).2 (hu i)
  have hlog : Real.sqrt (Real.log (2 + r)) ≤ D :=
    (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))).trans (le_max_right _ _)
  refine ⟨hp, (div_le_iff₀ (by positivity : 0 < 2 * D)).2 ?_, ?_⟩
  · have h := (hl j).le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hrp hlog (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _))
    have hh := mul_le_mul_of_nonneg_left h hp.le
    calc
      ‖k i‖ = ‖k i‖ * 1 := by ring
      _ ≤ ‖k i‖ * (2 / ‖k i‖ * D * ‖k j‖) := hh
      _ = ‖k j‖ * (2 * D) := by field_simp
  · have h := (hl i).le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog hr₀.le) hp.le)
    apply le_of_mul_le_mul_left _ hr₀
    calc
      r * ‖k j‖ ≤ 2 := hu j
      _ ≤ 2 * (r * D * ‖k i‖) := by linarith only [h]
      _ = r * (2 * ‖k i‖ * D) := by ring

/-- A single momentum fibre with either outgoing half-energy weight.
The integration is on the original three-dimensional Lebesgue space. -/
theorem areaWick_halfEnergy_fibre_bound (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ} (hMeas : ∀ a, Measurable (fun k => K k a))
    (hK : ∀ k a, ‖K k a‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    (u : Space3) (a : Spins 3) (j : Fin 3) {L : ℝ} (hL : 0 ≤ L) :
    let p := ‖u‖
    let D := areaWickFibreLog p
    let R := 2 * p * D
    Integrable (fun v : Space3 => (1 + L * ‖planeTriple (u,v) j‖) *
      ‖K (planeTriple (u,v)) a‖^2) ∧
      (∫ v : Space3, (1 + L * ‖planeTriple (u,v) j‖) * ‖K (planeTriple (u,v)) a‖^2) ≤
        (1 + L * R) * (24576 * Real.pi * C^2 * p^2 * D^8) := by
  dsimp only
  let p := ‖u‖
  let D := areaWickFibreLog p
  let R := 2 * p * D
  let r := p / (2 * D)
  let F (v : Space3) := (1 + L * ‖planeTriple (u,v) j‖) * ‖K (planeTriple (u,v)) a‖^2
  change Integrable F ∧ (∫ v, F v) ≤ (1 + L * R) * (24576 * Real.pi * C^2 * p^2 * D^8)
  have hD : 0 < D := areaWickFibreLog_pos _
  have hR : 0 ≤ R := by dsimp [R, p]; positivity
  by_cases hp : 0 < p
  swap
  · have he (v : Space3) : F v = 0 := by
      have hCut : cut.weight (planeTriple (u,v)) = 0 := by
        by_contra hz
        exact hp (areaWick_fibre_shell cut _ hz 0 j).1
      simp [F, hZero _ _ hCut]
    rw [show F = 0 from funext he]
    have hp₀ : p = 0 := le_antisymm (not_lt.mp hp) (norm_nonneg u)
    simp [hp₀]
  have hr : 0 < r := by dsimp [r]; positivity
  let B := 3 * C * R / Real.sqrt (r^3)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := ballMajorant B (2 * R)
  have hM := ballMajorant_mem B (2 * R)
  have hF₀ (v : Space3) : 0 ≤ F v := by dsimp [F]; positivity
  have hMaj (v : Space3) : F v ≤ (1 + L * R) * M v^2 := by
    let k := planeTriple (u,v)
    by_cases hz : K k a = 0
    · simpa only [F, k, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        using (show 0 ≤ (1 + L * R) * M v^2 by positivity)
    have hcut : cut.weight k ≠ 0 := fun hc => hz (hZero k a hc)
    have hs : ∀ i, r ≤ ‖k i‖ ∧ ‖k i‖ ≤ R := fun i =>
      (areaWick_fibre_shell cut k hcut 0 i).2
    have hv : v ∈ Metric.ball 0 (2 * R) := by
      rw [Metric.mem_ball, dist_zero_right]
      have h := (hs 1).2
      change ‖v‖ ≤ R at h
      have hR' : 0 < R := by dsimp [R]; positivity
      linarith
    have hK' : ‖K k a‖ ≤ B := (hK k a).trans (ratio_bound hr hC k hs)
    rw [show M v = B from Set.indicator_of_mem hv _]
    exact mul_le_mul (by gcongr; exact (hs j).2) (pow_le_pow_left₀ (norm_nonneg _) hK' 2)
      (sq_nonneg _) (by positivity)
  have hPlane : Measurable (fun v : Space3 => planeTriple (u,v)) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> dsimp [planeTriple] <;> fun_prop
  have hFm : Measurable F :=
    (measurable_const.add (measurable_const.mul ((measurable_pi_apply j).comp hPlane).norm)).mul
      (((hMeas a).comp hPlane).norm.pow_const 2)
  have hMi : Integrable (fun v => (1 + L * R) * M v^2) :=
    ((hM.integrable_norm_pow (by decide)).const_mul (1 + L * R)).congr
      (ae_of_all _ fun v => by
        change (1 + L * R) * ‖M v‖^2 = (1 + L * R) * (M v)^2
        rw [Real.norm_eq_abs, sq_abs])
  have hFi : Integrable F := hMi.mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hF₀ v)]; exact hMaj v)
  refine ⟨hFi, (integral_mono hFi hMi hMaj).trans ?_⟩
  rw [integral_const_mul, ballMajorant_sq B (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [B]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  dsimp only [R, r]
  apply le_of_eq
  field_simp [hp.ne', hD.ne']
  ring

end QG.Scalar.Laboratory

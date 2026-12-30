import QG.Boson.Cylinder
import QG.ScalarModel.BlackHoles.Binding

/-! The narrow assignment gives the centred physical wait on the incident row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral Boson

/-- At finite time the wait differs from the central phase by the spectral
width times the vector norm and twice the norm outside the strip. -/
theorem spectralWait_center_error {H : Hilbert} (E : Spectrum H) (v : H.E)
    (t e : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {I : Set ℝ} (hI : MeasurableSet I)
    (hwidth : ∀ u ∈ I, |u-e| ≤ δ) :
    ‖E.bounded (wave t) v - wave t e • v‖ ≤
      2 * ‖v - E.P I v‖ + |t| * δ * ‖v‖ := by
  let w := E.P I v
  let ε := |t| * δ
  have hε : 0 ≤ ε := mul_nonneg (abs_nonneg _) hδ
  have hP : ‖w‖ ≤ ‖v‖ := by
    have h := boundedNorm E (indBB hI) zero_le_one fun u => by
      by_cases hu : u ∈ I <;> simp [ind, hu]
    rw [boundedInd E hI] at h
    have h' := mul_le_mul_of_nonneg_right h (norm_nonneg v)
    exact ((E.P I).le_opNorm v).trans (by simpa only [one_mul] using h')
  have hW : ‖E.bounded (wave t) w - wave t e • w‖ ≤ ε * ‖w‖ := by
    have he : E.bounded ((wave t e) • (1 : ℝ → ℂ)) w = wave t e • w := by
      rw [bounded_smul E bbOne, boundedOne]
    have hsq := bounded_sub_sq E (waveBB t) (bbSmul (wave t e) bbOne) w
    rw [he] at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
    rw [hsq, mul_pow, ← lawMass E w, mul_comm, ← smul_eq_mul, ← integral_const]
    let := E.finite w
    apply integral_mono_ae
    · exact sqInt ((bbLp (E.law w) (waveBB t)).sub
        (bbLp (E.law w) (bbSmul (wave t e) bbOne)))
    · exact integrable_const _
    · have hAE : ∀ᵐ u ∂E.law w, u ∈ I := by
        rw [show w = E.P I v from rfl, projLaw E hI]
        exact ae_restrict_mem hI
      filter_upwards [hAE] with u hu
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact (wave_sub_bound t u e).trans (mul_le_mul_of_nonneg_left (hwidth u hu) (abs_nonneg _))
  have hRem : ‖E.bounded (wave t) (v-w) - wave t e • (v-w)‖ ≤ 2 * ‖v-w‖ := by
    have hnorm : ‖E.bounded (wave t)‖ ≤ 1 :=
      boundedNorm E (waveBB t) zero_le_one fun u => (waveNorm t u).le
    have hterm := ((E.bounded (wave t)).le_opNorm (v-w)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, waveNorm]
    linarith
  rw [show E.bounded (wave t) v - wave t e • v =
    (E.bounded (wave t) (v-w) - wave t e • (v-w)) +
    (E.bounded (wave t) w - wave t e • w) by simp only [map_sub, smul_sub]; abel]
  exact (norm_add_le _ _).trans <| add_le_add hRem (hW.trans (mul_le_mul_of_nonneg_left hP hε))

/-- The actual narrow assignment is sufficient for the wait term on the
incident bin with radius `a⁻²`. The estimate is uniform over the bin. -/
theorem sharpRow_wait_error {c : Constants} {x : Realized c} {F : Factors x}
    {b : BH.Radius} {p : BH.Body.Calibration b} (M : BH.Body.Assignment F p) :
    ∀ᶠ a in atTop, ∀ v, M.fixed v = v →
      M.compressed.P (Icc (a - a ^ (-2 : ℝ)) (a + a ^ (-2 : ℝ))) v = v →
      ∀ t : ℝ,
      ‖x.wait t (x.J v) - wave (-t / c.hbar) (c.mass * a) • x.J v‖ ≤
        (2 + 2 * c.mass * |t / c.hbar|) * a ^ (-2 : ℝ) * ‖v‖ := by
  filter_upwards [M.narrow 2 (by norm_num), eventually_ge_atTop (2 : ℝ)] with a hN ha
  intro v hv hbin t
  have hδ : 0 ≤ a ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hle : a ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hstrip := hN _ (by constructor <;> linarith) _ (by constructor <;> linarith)
    (by linarith) v hv hbin
  dsimp only at hstrip
  rw [Realized.wait, x.D.wait, forwardWave]
  refine (spectralWait_center_error x.D.energy (x.J v) (-t / c.hbar) (c.mass * a)
    (δ := 2*c.mass*a^(-2 : ℝ)) (by positivity)
    (I := Icc (c.mass * (a - a^(-2 : ℝ) - a^(-2 : ℝ)))
      (c.mass * (a + a^(-2 : ℝ) + a^(-2 : ℝ)))) measurableSet_Icc ?_).trans ?_
  · intro u hu
    apply abs_le.mpr
    obtain ⟨hlo, hhi⟩ := hu
    constructor <;> nlinarith
  · rw [abs_div, abs_neg, ← abs_div, LinearIsometryEquiv.norm_map]
    have hh := mul_le_mul_of_nonneg_left hstrip two_pos.le
    linarith

end QG.Scalar.Fields

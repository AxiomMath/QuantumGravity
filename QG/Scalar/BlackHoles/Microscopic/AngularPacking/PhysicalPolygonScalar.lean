import QG.Canonical.BlackHoles.PolygonView
import QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile

/-! The odd polygon row uses a real radial scalar wave, normalized in the
Lebesgue factor of the physical momentum measure. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonScalar

open private bump bump_smooth bump_mem bump_compact bump_pos
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile

/-- The odd leg lies on a fixed inner fraction of the prescribed annulus. -/
def radius (s : QG.ScalarModel.BH.IdleLaw.Setting) : ℝ := r s.1 ^ (11 / 20 : ℝ)

def inner (s : QG.ScalarModel.BH.IdleLaw.Setting) : ℝ := (5 / 4 : ℝ) * radius s
def outer (s : QG.ScalarModel.BH.IdleLaw.Setting) : ℝ := (7 / 4 : ℝ) * radius s

def wave (s : QG.ScalarModel.BH.IdleLaw.Setting) (ξ : Space3) : ℝ :=
  (Real.sqrt (∫ q, bump (inner s) (outer s) q ^ 2))⁻¹ * bump (inner s) (outer s) ξ

theorem wave_smooth (s : QG.ScalarModel.BH.IdleLaw.Setting) (n : ℕ) : ContDiff ℝ n (wave s) :=
  contDiff_const.mul (bump_smooth _ _ _)

theorem wave_radial (s : QG.ScalarModel.BH.IdleLaw.Setting) {ξ η : Space3} (h : ‖ξ‖ = ‖η‖) :
    wave s ξ = wave s η := by
  simp only [wave, bump, h]

theorem wave_even (s : QG.ScalarModel.BH.IdleLaw.Setting) : Function.Even (wave s) :=
  fun ξ => wave_radial s (norm_neg ξ)

private theorem inner_pos {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) : 0 < inner s := by
  unfold inner radius
  positivity

private theorem inner_lt_outer {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) : inner s < outer s := by
  have h : 0 < radius s := Real.rpow_pos_of_pos hr _
  unfold inner outer
  linarith

private theorem mass_pos {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) :
    0 < ∫ ξ, bump (inner s) (outer s) ξ ^ 2 := by
  have ha := inner_pos hr
  have hab := inner_lt_outer hr
  have hg := (bump_smooth (inner s) (outer s) 0).continuous.pow 2
  have hc : HasCompactSupport (fun ξ => bump (inner s) (outer s) ξ ^ 2) := by
    simp only [pow_two]
    exact (bump_compact ha hab).mul_right
  obtain ⟨ξ, hξ⟩ := bump_pos ha hab
  exact integral_pos_of_integrable_nonneg_nonzero hg
    (hg.integrable_of_hasCompactSupport hc) (fun _ => sq_nonneg _) (pow_ne_zero _ hξ.ne')

theorem wave_unit {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) : (∫ ξ, wave s ξ ^ 2) = 1 := by
  let N := ∫ ξ, bump (inner s) (outer s) ξ ^ 2
  have hN : 0 < N := mass_pos hr
  change (∫ ξ, ((Real.sqrt N)⁻¹ * bump (inner s) (outer s) ξ) ^ 2) = 1
  simp only [mul_pow, integral_const_mul]
  change (Real.sqrt N)⁻¹ ^ 2 * N = 1
  rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

theorem wave_ne_zero_iff {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) {ξ : Space3} :
    wave s ξ ≠ 0 ↔ ‖ξ‖ ∈ Ioo (inner s) (outer s) := by
  constructor
  · intro h
    exact bump_mem (inner_pos hr) (inner_lt_outer hr) (mul_ne_zero_iff.mp h).2
  · intro h
    have hξ : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have ha := inner_pos hr
    exact (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mass_pos hr)))
      (mul_pos
        (Real.smoothTransition.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ h.1 ha.le (by decide))))
        (Real.smoothTransition.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ h.2 hξ (by decide)))))).ne'

theorem wave_support {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) :
    tsupport (wave s) ⊆ {ξ | ‖ξ‖ ∈ Ioo (radius s) (2 * radius s)} := by
  have hclosed : IsClosed {ξ : Space3 | ‖ξ‖ ∈ Icc (inner s) (outer s)} :=
    isClosed_Icc.preimage continuous_norm
  have h := closure_minimal (show Function.support (wave s) ⊆
      {ξ : Space3 | ‖ξ‖ ∈ Icc (inner s) (outer s)} from fun _ hξ =>
    Ioo_subset_Icc_self ((wave_ne_zero_iff hr).mp hξ)) hclosed
  intro ξ hξ
  obtain ⟨hlo, hhi⟩ := h hξ
  have hR : 0 < radius s := Real.rpow_pos_of_pos hr _
  change inner s ≤ ‖ξ‖ at hlo
  change ‖ξ‖ ≤ outer s at hhi
  unfold inner at hlo
  unfold outer at hhi
  exact ⟨by linarith, by linarith⟩

/-- The complete scalar profile field of the canonical polygon chart. -/
theorem profile {s : QG.ScalarModel.BH.IdleLaw.Setting} (hr : 0 < r s.1) :
    (∀ n : ℕ, ContDiff ℝ n (wave s)) ∧ Function.Even (wave s) ∧
      (∀ ξ η, ‖ξ‖ = ‖η‖ → wave s ξ = wave s η) ∧
      (∫ ξ, wave s ξ ^ 2) = 1 ∧
      tsupport (wave s) ⊆ {ξ | ‖ξ‖ ∈ Ioo (r s.1 ^ (11 / 20 : ℝ)) (2 * r s.1 ^ (11 / 20 : ℝ))} :=
  ⟨wave_smooth s, wave_even s, fun _ _ => wave_radial s, wave_unit hr, wave_support hr⟩

end QG.Scalar.Microscopic.PhysicalPolygonScalar

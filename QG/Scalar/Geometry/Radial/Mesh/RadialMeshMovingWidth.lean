import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSpectralError
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSchedule

/-! Transfer a quantitative bound on the exact native mesh to widths
that shrink along the common physical scale. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem power_mesh_le_half_width {b c C width : ℝ} {p q : ℕ}
    (hb : 1 ≤ b) (hc : 0 < c) (hpq : q < p)
    (hLarge : 2 * C / c ≤ b) (hWidth : c / b ^ q ≤ width) :
    C / b ^ p ≤ width / 2 := by
  have hb' := zero_lt_one.trans_le hb
  have hPow : b ^ q * b ≤ b ^ p := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hb (Nat.succ_le_of_lt hpq)
  have hCC := (div_le_iff₀ hc).mp hLarge
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    C / b ^ p * 2 = 2 * C / b ^ p := by ring
    _ ≤ c * b / b ^ p := div_le_div_of_nonneg_right (by simpa only [mul_comm b c] using hCC) (by positivity)
    _ ≤ c * b / (b ^ q * b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
    _ = c / b ^ q := by field_simp
    _ ≤ width := hWidth

/-- An eventual inverse-band mesh bound for the actual selected
reference at all active native ratios supplies the half-width bound
for any width with a weaker inverse-band lower bound. The physical
translation radius may depend on the stage and the outer scale. -/
theorem continuation_active_native_mesh_moving_halfWidth (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j) (radius width : ℕ → ℝ → ℝ)
    {c C : ℝ} (hc : 0 < c) {p q : ℕ} (hpq : q < p)
    (hWidth : ∀ᶠ j in atTop, ∀ R, active R j → c / s.band j ^ q ≤ width j R)
    (hMesh : ∀ᶠ j in atTop, ∀ R, active R j → ∀ a ∈ closedBall (0 : Space3) (radius j R),
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ C / s.band j ^ p) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ a ∈ closedBall (0 : Space3) (radius j R),
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ width j R / 2 := by
  apply eventually_active_stage_of_eventually
  have hBand := (s.slow s.band (by simp)).1
  filter_upwards [hBand.eventually_ge_atTop (max 1 (2 * C / c)), hWidth, hMesh] with j hB hw hm R hR a ha
  exact (hm R hR a ha).trans (power_mesh_le_half_width ((le_max_left _ _).trans hB) hc hpq
    ((le_max_right _ _).trans hB) (hw R hR))

end QG.Scalar.Geometry

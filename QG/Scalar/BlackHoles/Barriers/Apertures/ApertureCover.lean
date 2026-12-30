import QG.Canonical.BlackHoles.Aperture
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Full angular and smooth frequency coverage for the counting aperture. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.Aperture (growth_pos)
open QG.Scalar.Records (degreeLines mem_degreeLines)
open scoped Classical

namespace QG.Scalar.Barriers

theorem cover_plateau_eq_inverse (R : ℝ) (n : ℕ) :
    plateau R n = Icc ((growth R)^n)⁻¹ ((growth R)^n) := by
  simp only [plateau, zpow_neg, zpow_natCast]

/-- The two fixed flat transitions leave the required plateau unchanged. -/
def coverAperture (R k : ℝ) : ℝ :=
  let a := (growth R)^12
  Real.smoothTransition (2*a*k - 1) * Real.smoothTransition (2-k/a)

private theorem coverAperture_range (R k : ℝ) : coverAperture R k ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

private theorem coverAperture_one {R k : ℝ} (hR : 0 < R) (hk : k ∈ plateau R 12) :
    coverAperture R k = 1 := by
  rw [cover_plateau_eq_inverse] at hk
  let a := (growth R)^12
  have ha : 0 < a := pow_pos (growth_pos hR.le) _
  have hlo : 1 ≤ a*k := by
    have h := mul_le_mul_of_nonneg_left (show a⁻¹ ≤ k from hk.1) ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  have hhi : k/a ≤ 1 := (div_le_one ha).mpr hk.2
  change Real.smoothTransition (2*a*k - 1) * Real.smoothTransition (2-k/a) = 1
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hlo]),
    Real.smoothTransition.one_of_one_le (by linarith only [hhi]), one_mul]

private theorem coverAperture_support {R : ℝ} (hR : 0 < R) :
    tsupport (coverAperture R) ⊆ Icc (2*(growth R)^12)⁻¹ (2*(growth R)^12) := by
  apply closure_minimal _ isClosed_Icc
  intro k hk
  let a := (growth R)^12
  have ha : 0 < a := pow_pos (growth_pos hR.le) _
  have hk' := Function.mem_support.mp hk
  constructor
  · by_contra! h
    have hz : 2*a*k - 1 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 2*a by positivity)
      rw [mul_inv_cancel₀ (by positivity : 2*a ≠ 0)] at hmul
      linarith only [hmul]
    exact hk' (by
      change Real.smoothTransition (2*a*k - 1) * Real.smoothTransition (2-k/a) = 0
      rw [Real.smoothTransition.zero_of_nonpos hz, zero_mul])
  · by_contra! h
    have hz : 2-k/a ≤ 0 := by
      have hdiv : 2 ≤ k/a := (le_div_iff₀ ha).mpr h.le
      linarith only [hdiv]
    exact hk' (by
      change Real.smoothTransition (2*a*k - 1) * Real.smoothTransition (2-k/a) = 0
      rw [Real.smoothTransition.zero_of_nonpos hz, mul_zero])

/-- Every magnetic component through the canonical degree, with one smooth
counting aperture shared by all those modes. -/
def countingCover (R : ℝ) (hR : 0 < R) : Cover R where
  indices := degreeLines ⌊Real.log R⌋₊
  full := mem_degreeLines _
  ζ := fun _ => coverAperture R
  aperture := by
    intro _ _
    refine ⟨?_, coverAperture_range R, fun _ => coverAperture_one hR, coverAperture_support hR⟩
    intro n
    unfold coverAperture
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))

end QG.Scalar.Barriers

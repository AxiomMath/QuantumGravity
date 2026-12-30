import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

/-! The fixed annular shift has a stage-independent Lipschitz bound on
bounded sets of physical amplitudes. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 850000

private theorem scaled_dualRiesz_sub_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F G : H →L[ℝ] ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖(InnerProductSpace.toDual ℝ H).symm (a • F) -
      (InnerProductSpace.toDual ℝ H).symm (a • G)‖ = a * ‖F-G‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ha]

/-- The change in the literal annular shift is controlled by the
Lebesgue amplitude norm on all components. The operator constant uses
only the annular cubic and the physical Planck constant. -/
theorem regularEnergyPrepared_annularShift_lipschitz
    {c : Constants} {lo hi : ℝ} (A : RegularEnergyAnnularCubic c lo hi)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    normAmp (regularEnergyAnnularShift A z - regularEnergyAnnularShift A w) ≤
      (12 / c.hbar) * ‖A.form‖ * (normAmp z + normAmp w) * normAmp (z - w) := by
  have hbar : 0 < c.hbar := c.quantum
  let p := shift z
  let q := shift w
  let x := regularEnergyAnnularRiesz A p p
  let y := regularEnergyAnnularRiesz A q q
  have hAmp (v : Amp) :
      ampLp (regularEnergyAnnularShift A v) =
        ampLp (configuration (regularEnergyAnnularRiesz A (shift v) (shift v))) :=
    ampLp_congr (regularEnergyAnnularShift_valid A v) (config_valid _)
      (regularEnergyAnnularShift_rep A v)
  have hCoeff : 0 ≤ 3 / c.hbar := div_nonneg (by norm_num) hbar.le
  have hRiesz : ‖x - y‖ ≤ (3 / c.hbar) * ‖A.form p p - A.form q q‖ := by
    exact (scaled_dualRiesz_sub_norm (H := ↥realFrameSpace)
      (A.form p p) (A.form q q) hCoeff).le
  have hSubtract : A.form p p - A.form q q =
      A.form (p - q) p + A.form q (p - q) := by
    simp only [map_sub, sub_apply]
    abel
  have hBilinear (u v : realFrameSpace) : ‖A.form u v‖ ≤ ‖A.form‖ * ‖u‖ * ‖v‖ :=
    ((A.form u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (A.form.le_opNorm u) (norm_nonneg _))
  have hInput : ‖p - q‖ ≤ 2 * normAmp (z - w) := by
    change ‖shift z - shift w‖ ≤ _
    rw [← shift_sub hz hw]
    exact shift_bound (amplitude_sub hz hw)
  have hForm : ‖A.form p p - A.form q q‖ ≤
      ‖A.form‖ * (2 * (normAmp z + normAmp w)) * (2 * normAmp (z - w)) := by
    rw [hSubtract]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ ‖A.form‖ * ‖p - q‖ * ‖p‖ + ‖A.form‖ * ‖q‖ * ‖p - q‖ :=
        add_le_add (hBilinear _ _) (hBilinear _ _)
      _ = ‖A.form‖ * (‖p‖ + ‖q‖) * ‖p - q‖ := by ring
      _ ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hInput
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num)
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
        rw [mul_add]
        exact add_le_add (shift_bound hz) (shift_bound hw)
  rw [← ampLp_norm (amplitude_sub (regularEnergyAnnularShift_valid A z)
      (regularEnergyAnnularShift_valid A w)),
    ampLp_sub (regularEnergyAnnularShift_valid A z) (regularEnergyAnnularShift_valid A w),
    hAmp z, hAmp w]
  change ‖ampLp (configuration x) - ampLp (configuration y)‖ ≤ _
  rw [← dist_eq_norm, config_isometry.dist_eq, dist_eq_norm]
  exact hRiesz.trans ((mul_le_mul_of_nonneg_left hForm hCoeff).trans_eq (by ring))

end QG.Scalar.Fields

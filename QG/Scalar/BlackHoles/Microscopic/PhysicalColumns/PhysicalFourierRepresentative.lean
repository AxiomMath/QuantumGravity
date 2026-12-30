import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellTranslation

/-! The normalization from ordinary inverse Fourier coordinates to the
physical Cartesian shell in the interior graph. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped ContDiff FourierTransform InnerProductSpace ENNReal

namespace QG.Scalar.Microscopic.PhysicalFourierRepresentative

open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Records.SmoothOutgoingHard
open PhysicalHardShellTranslation (positionWave_of_integrable)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private toShellLinear shell_integral shell_inner splitCoordinates
  from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier

def radiusScale (c : Constants) : ℝ := c.length / (2 * Real.pi)

private theorem radiusScale_pos (c : Constants) : 0 < radiusScale c :=
  div_pos (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)) (by positivity)

def physicalPosition {n : ℕ} (c : Constants) (w : Position n → ℂ) (y : Shell n) : ℂ :=
  ((radiusScale c) ^ (3*n/2:ℝ) : ℝ) • w (radiusScale c • (toShellLinear n).symm y)

theorem physicalPosition_integral (c : Constants) {n : ℕ} (f : Shell n → ℂ) (y : Shell n) :
    physicalPosition c (𝓕⁻ (f ∘ toShell)) y =
      (((radiusScale c) ^ (3*n/2:ℝ) : ℝ) : ℂ) *
        ∫ k, cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ) * f k := by
  rw [physicalPosition, Complex.real_smul, Real.fourierInv_eq']
  congr 1
  rw [← shell_integral (n := n) (fun k =>
    cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ) * f k)]
  apply integral_congr_ae
  filter_upwards with k
  have hk : ⟪k,(toShellLinear n).symm y⟫_ℝ = ∑ j, ⟪toShell k j,y j⟫_ℝ := by
    rw [shell_inner]
    change (∑ j, ⟪toShell k j,(toShellLinear n) ((toShellLinear n).symm y) j⟫_ℝ) = _
    rw [(toShellLinear n).apply_symm_apply y]
  have hrs : 2 * Real.pi * radiusScale c = c.length := by
    unfold radiusScale
    field_simp [Real.pi_ne_zero]
  simp only [Function.comp_apply, smul_eq_mul, real_inner_smul_right, hk, cis]
  rw [← mul_assoc, hrs, mul_comm Complex.I]

private theorem inverse_coordinates (n : ℕ) :
    (⇑(toShellLinear n).symm : Shell n → Position n) = (splitCoordinates n).symm := by
  funext y
  apply (splitCoordinates n).injective
  rw [(splitCoordinates n).apply_symm_apply]
  change (toShellLinear n) ((toShellLinear n).symm y) = _
  rw [(toShellLinear n).apply_symm_apply]

theorem physicalPosition_memLp (c : Constants) {n : ℕ} {w : Position n → ℂ}
    (hw : MemLp w 2 volume) : MemLp (physicalPosition c w) 2 volume := by
  let R := radiusScale c
  have hR : 0 < R := radiusScale_pos c
  let D (p : Position n) := R • p
  have hmap : MemLp w 2 (Measure.map D volume) := by
    rw [Measure.map_addHaar_smul volume hR.ne']
    exact hw.smul_measure ENNReal.ofReal_ne_top
  have hd := hmap.comp_of_map (show AEMeasurable D volume from (by unfold D; fun_prop : Measurable D).aemeasurable)
  have hp : MeasurePreserving (⇑(toShellLinear n).symm) volume volume := by
    rw [inverse_coordinates]
    exact (toShell_preserving n).symm (splitCoordinates n)
  have hc : MemLp (fun y : Shell n => w (R • (toShellLinear n).symm y)) 2 volume :=
    hd.comp_measurePreserving hp
  exact hc.const_smul ((radiusScale c) ^ (3*n/2:ℝ))

/-- The canonical absolute normalization of a supplied Cartesian inverse
Fourier representative of the actual momentum coefficient. -/
theorem positionWave_of_cartesian (c : Constants) {n : ℕ} {f u : Shell n → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hu : f =ᵐ[volume] u) (hF : MemLp (𝓕⁻ (f ∘ toShell)) 2 volume) :
    IdleLaw.positionWave c u (physicalPosition c (𝓕⁻ (f ∘ toShell))) :=
  positionWave_of_integrable hf hf₂ (physicalPosition_memLp c hF) hu
    (fun y => (physicalPosition_integral c f y).symm)

/-- The absolute normalization preserves squared exterior mass when the
physical radius is converted to the ordinary inverse Fourier coordinate. -/
theorem physicalPosition_exterior (c : Constants) {n : ℕ} {w : Position n → ℂ}
    (hw : Measurable w) (T : ℝ) :
    (∫⁻ y in {y : Shell n | ∃ j, T ≤ ‖y j‖}, ENNReal.ofReal (‖physicalPosition c w y‖^2)) =
      ∫⁻ p in {p : Position n | ∃ j, radiusScale c * T ≤ ‖toShell p j‖},
        ENNReal.ofReal (‖w p‖^2) := by
  let R := radiusScale c
  have hR : 0 < R := radiusScale_pos c
  let D (p : Position n) := R • p
  let E (T : ℝ) : Set (Position n) := {p | ∃ j, T ≤ ‖toShell p j‖}
  let W (p : Position n) := ENNReal.ofReal (‖w p‖^2)
  have hD : Measurable D := by unfold D; fun_prop
  have hW : Measurable W := by unfold W; fun_prop
  have hE : MeasurableSet (E (R*T)) := by
    have h : E (R*T) = ⋃ j : Fin n, {p : Position n | R*T ≤ ‖toShell p j‖} := by ext; simp [E]
    rw [h]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j).comp (toShell_preserving n).measurable).norm)
  have hpre : D ⁻¹' E (R*T) = E T := by
    ext p
    change (∃ j, R*T ≤ ‖toShell (R • p) j‖) ↔ ∃ j, T ≤ ‖toShell p j‖
    have hh : toShell (R • p) = R • toShell p := rfl
    simp only [hh, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hR.le,
      mul_le_mul_iff_right₀ hR]
  let d := 3*n
  have hdim : Module.finrank ℝ (Position n) = d := by
    simp [d, Position, Axis, finrank_euclideanSpace, Nat.mul_comm]
  have hnorm (p : Position n) : ‖physicalPosition c w (toShell p)‖^2 =
      R^d * ‖w (D p)‖^2 := by
    have he : (toShellLinear n).symm (toShell p) = p := (toShellLinear n).symm_apply_apply p
    rw [physicalPosition, he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),
      mul_pow, ← Real.rpow_mul_natCast hR.le]
    have hd : 3*(n:ℝ)/2 * (2:ℕ) = (d : ℕ) := by dsimp [d]; push_cast; ring
    rw [hd, Real.rpow_natCast]
  have hmap : Measure.map D volume = ENNReal.ofReal ((R^d)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume hR.ne', hdim,
      abs_of_pos (inv_pos.mpr (pow_pos hR d))]
  calc
    _ = ∫⁻ p in E T, ENNReal.ofReal (‖physicalPosition c w (toShell p)‖^2) :=
      ((toShell_preserving n).setLIntegral_comp_preimage_emb
        (splitCoordinates n).measurableEmbedding _ _).symm
    _ = ENNReal.ofReal (R^d) * ∫⁻ p in E (R*T), W p ∂Measure.map D volume := by
      have hh (p : Position n) : ENNReal.ofReal (‖physicalPosition c w (toShell p)‖^2) =
          ENNReal.ofReal (R^d) * W (D p) := by
        rw [hnorm, ENNReal.ofReal_mul (pow_nonneg hR.le d)]
      simp_rw [hh]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_map hE hW hD, hpre]
    _ = _ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hR.le d), mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),
        ENNReal.ofReal_one, one_mul]

end QG.Scalar.Microscopic.PhysicalFourierRepresentative

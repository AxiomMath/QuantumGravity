import QG.Scalar.BlackHoles.Barriers.RadialWaves.Barrier
import QG.Scalar.BlackHoles.Barriers.Apertures.Evanescent
import QG.Scalar.BlackHoles.Barriers.Apertures.Thermal
import QG.ScalarModel.BlackHoles.LaunchPair
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set
open scoped ENNReal

theorem rates (F : Barrier) :
    (0 < integrated (fun i z => z * occupation F i z) ∧
      integrated (fun i z => z * occupation F i z) < ⊤) ∧
    (0 < integrated (fun i z => boson (occupation F i z)) ∧
      integrated (fun i z => boson (occupation F i z)) < ⊤) :=
  thermal_rates F (evanescent F)

theorem alpha_pos (F : Barrier) : 0 < alpha F :=
  ENNReal.toReal_pos (rates F).1.1.ne' (rates F).1.2.ne

theorem sigmaRate_pos (F : Barrier) : 0 < sigmaRate F :=
  ENNReal.toReal_pos (rates F).2.1.ne' (rates F).2.2.ne

def sectorRate (F : Barrier) (φ : ℝ → ℝ → ℝ) (s : Species) : ℝ≥0∞ :=
  ∑' n : ℕ, (↑(2 * (n + start s) + 1) : ℝ≥0∞) *
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (φ z (Γ F s (n + start s) z * thermal z) / (2 * Real.pi))

/-- Sum full multiplets, counting the odd and polar tensor channels separately. -/
theorem integrated_sectors (F : Barrier) (φ : ℝ → ℝ → ℝ) :
    integrated (fun i z => φ z (occupation F i z)) =
      sectorRate F φ .scalar + 2 * sectorRate F φ .odd := by
  have h : sectorRate F φ .polar = sectorRate F φ .odd := by
    refine tsum_congr fun n => congrArg (_ * ·) ?_
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp [start]
    rw [bothSpins F (n + 2) (by omega) z hz]
  unfold integrated occupation
  rw [tsum_multiplicities (fun s l => ∫⁻ z in Ioi (0 : ℝ),
    ENNReal.ofReal (φ z (Γ F s l z * thermal z) / (2 * Real.pi))), tsum_species]
  change sectorRate F φ .scalar + sectorRate F φ .odd + sectorRate F φ .polar = _
  rw [h, add_assoc, two_mul]

private theorem hasSum_integrated {g : ModeIndex → ℝ → ℝ}
    (hf : integrated g < ⊤) (hc : ∀ i, ContinuousOn (g i) (Ioi 0))
    (hp : ∀ i z, 0 < z → 0 < g i z) :
    HasSum (fun i => ∫ z in Ioi (0 : ℝ), g i z / (2 * Real.pi)) (integrated g).toReal := by
  unfold integrated at *
  have h := ENNReal.hasSum_toReal hf.ne
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf.ne)] at h
  convert h using 1
  funext i
  exact integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun z hz => (div_pos (hp i z hz) (by positivity)).le)
    (((hc i).div_const _).aestronglyMeasurable measurableSet_Ioi)

theorem hasSum_power (F : Barrier) :
    HasSum (fun i => ∫ z in Ioi (0 : ℝ), z * occupation F i z / (2 * Real.pi)) (alpha F) :=
  hasSum_integrated (rates F).1.2 (fun i => continuousOn_id.mul (occupation_continuousOn F i))
    fun i _ hz => mul_pos hz (occupation_pos F i hz)

theorem hasSum_entropy (F : Barrier) :
    HasSum (fun i => ∫ z in Ioi (0 : ℝ), boson (occupation F i z) / (2 * Real.pi)) (sigmaRate F) :=
  hasSum_integrated (rates F).2.2 (boson_occupation_continuousOn F)
    fun i _ hz => boson_pos (occupation_pos F i hz)

private theorem rescale {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) :
    (∫ z in Ioi (0 : ℝ), g z) = ∫ k in Ioi (0 : ℝ), m * g (m * k) := by
  have hi : (fun k => m * k) '' Ioi 0 = Ioi 0 := by
    ext z
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact mul_pos hm hk,
      fun hz => ⟨z / m, div_pos hz hm, mul_div_cancel₀ _ hm.ne'⟩⟩
  have hd (k : ℝ) : HasDerivAt (fun k => m * k) m k := by
    simpa only [mul_one] using (hasDerivAt_id' k).const_mul m
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi 0) (f' := fun _ => m)
    measurableSet_Ioi (fun k _ => (hd k).hasDerivWithinAt)
    (mul_right_injective₀ hm.ne').injOn g
  simpa only [hi, abs_of_pos hm, smul_eq_mul] using h

theorem power_rescale (F : Barrier) (i : ModeIndex) {m : ℝ} (hm : 0 < m) :
    (∫ k in Ioi (0 : ℝ), k * occupation F i (m * k) / (2 * Real.pi)) =
      (∫ z in Ioi (0 : ℝ), z * occupation F i z / (2 * Real.pi)) / m ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hm.ne'), rescale hm (fun z => z * occupation F i z / (2 * Real.pi)),
    ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring

theorem power_at_mass (F : Barrier) {m : ℝ} (hm : 0 < m) :
    HasSum (fun i => ∫ k in Ioi (0 : ℝ), k * occupation F i (m * k) / (2 * Real.pi))
      (alpha F / m ^ 2) :=
  by simpa only [power_rescale F _ hm] using (hasSum_power F).div_const (m ^ 2)

theorem entropy_at_mass (F : Barrier) {m : ℝ} (hm : 0 < m) :
    HasSum (fun i => ∫ k in Ioi (0 : ℝ), boson (occupation F i (m * k)) / (2 * Real.pi))
      (sigmaRate F / m) := by
  convert (hasSum_entropy F).div_const m using 1
  funext i
  rw [eq_div_iff hm.ne', rescale hm (fun z => boson (occupation F i z) / (2 * Real.pi)),
    integral_const_mul, mul_comm]

end QG.Scalar.Barriers

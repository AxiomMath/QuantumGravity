import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRawExpansion
import QG.Scalar.Fields.Newton.Spin.HighWickJetSum
import QG.Scalar.Fields.Newton.Spin.HighRawStage

/-! Add raw calibration jets with the same physical compression and curve. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral
open private high_wick_band_add from QG.Scalar.Fields.Newton.Spin.HighWickJetSum
open private high_raw_band_mono from QG.Scalar.Fields.Newton.Spin.HighRawStage
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {a L r : ℝ} {f : ℝ → Amp}

local notation "Joint" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore Joint)

/-- Add the coefficients and their prices on the common compressed column. -/
theorem OrbitRawJet.add {T U : Op completedHilbert} {t u : Amp → ℝ}
    {B D : ℕ → ℝ} {A C : ℕ → ℝ → EndJ}
    (hT : OrbitRawJet c a L r f T t B A) (hU : OrbitRawJet c a L r f U u D C) :
    OrbitRawJet c a L r f (T+U) (t+u) (B+D) (A+C) := by
  have hB : 0 ≤ B 0 := (by norm_num : (0 : ℝ) ≤ 7).trans hT.degree
  have hD : 0 ≤ D 0 := (by norm_num : (0 : ℝ) ≤ 7).trans hU.degree
  have hLeft : B 0 ≤ (B+D) 0 := le_add_of_nonneg_right hD
  have hRight : D 0 ≤ (B+D) 0 := le_add_of_nonneg_left hB
  refine ⟨hT.degree.trans hLeft, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact high_raw_band_mono (high_wick_band_add (hT.band q) (hU.band q))
      (max_le hLeft hRight) le_rfl
  · intro q hq s
    change A q s + C q s = 0
    rw [hT.zero q hq s, hU.zero q hq s, add_zero]
  · intro s
    exact (abs_add_le _ _).trans (add_le_add (hT.scalar s) (hU.scalar s))
  · intro s
    change A 0 s + C 0 s = ((t (f s) + u (f s) : ℝ) : ℂ) • 1
    rw [hT.constant s, hU.constant s, Complex.ofReal_add, add_smul]
  · intro s
    obtain ⟨g, hg, hgBound⟩ := hT.line s
    obtain ⟨k, hk, hkBound⟩ := hU.line s
    refine ⟨g+k, hg.add hk, ?_⟩
    intro p
    rw [weighted_amp_add]
    exact (normAmp_add_bound (hg.weighted p) (hk.weighted p)).trans
      (add_le_add (hgBound p) (hkBound p))
  · obtain ⟨Z, hZ, hTZ, hActionZ⟩ := hT.compressed
    obtain ⟨W, hW, hUW, hActionW⟩ := hU.compressed
    refine ⟨Z+W, (norm_add_le _ _).trans (add_le_add hZ hW), ?_, ?_⟩
    · rw [hTZ, hUW, mul_add, add_mul]
    · intro s V v
      let cap := (completedSectors.fock c.hbar).energy.P (Iic (c.mass*(4*a*r)))
      change cap ((Z+W) (V v.val)) = cap (V
        ((∑ q ∈ Finset.range 8, ((L⁻¹ : ℝ) : ℂ)^q • (A q s + C q s)) v).val)
      simp only [smul_add, Finset.sum_add_distrib, add_apply,
        LinearMap.add_apply, Submodule.coe_add, map_add]
      rw [hActionZ s v, hActionW s v]

/-- The empty jet has all coefficients zero and a valid degree-seven price. -/
theorem OrbitRawJet.zeroJet : OrbitRawJet c a L r f 0 0 (fun _ => 7) 0 := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    constructor
    · intro v
      simp only [Pi.zero_apply, LinearMap.zero_apply, Submodule.coe_zero]
      exact continuous_const
    · intro s v w
      simp
    · intro s G hG b hb v hv
      simp
      positivity
  · intro q hq s
    rfl
  · intro s
    norm_num
  · intro s
    simp
  · intro s
    refine ⟨0, (NewtonJetLine.const (J := Joint) completedSectors (f s) 0).mono (by norm_num), ?_⟩
    intro p
    have hWeight : weightAmp (labelWeight p) (0 : Amp) = 0 := funext fun _ => smul_zero _
    rw [hWeight, normAmp_zero]
    norm_num
  · exact ⟨0, by norm_num, by simp, by intros; simp⟩

end QG.Scalar.Dynamics.Einstein

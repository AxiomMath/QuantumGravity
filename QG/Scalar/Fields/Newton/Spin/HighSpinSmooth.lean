import QG.Scalar.Fields.SplitStress.LabSplitGram
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDirection
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadRestriction

/-! Weighted continuity of annular amplitudes represented by ordinary Stone lines. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay QG.Scalar.Dynamics.Radiation
open Canonical.CellRegion (bandScale)
open private spinDirectionWeight spinDirection_weighted from QG.Scalar.Fields.Newton.Spin.NewtonSpinDirection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "Core[" c "]" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
local notation "EndJ[" c "]" => Module.End ℂ Core[c]

private theorem spin_line_continuous (c : Constants) {B : ℝ → EndJ[c]} {D : ℝ → Amp}
    (hc : ∀ v : Core[c], Continuous (fun s => (B s v).val))
    (hD : ∀ s, BroadLine c (D s) (B s)) : Continuous (fun s => ampLp (D s)) := by
  let vac : Core[c] := ⟨completedSectors.vac,
    (Submodule.mem_iInf _).mpr fun m => (relativeEntry_vacuum_joint_graph completedSectors c.hbar m).1⟩
  have hPair (s t : ℝ) :
      ⟪ampLp (D s), ampLp (D t)⟫_ℂ = ⟪(B s vac).val, (B t vac).val⟫_ℂ := by
    obtain ⟨X, hX, hGraphX⟩ := (hD s).action
    obtain ⟨Y, hY, hGraphY⟩ := (hD t).action
    exact (ampLp_inner (hD s).amplitude (hD t).amplitude).trans
      (labSplitGram_vacuum completedSectors (hD s).amplitude (hD t).amplitude
        hX hY (hGraphX vac) (hGraphY vac)).symm
  have hDist (s t : ℝ) : dist (ampLp (D s)) (ampLp (D t)) =
      dist (B s vac).val (B t vac).val := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, hPair]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [hDist] using tendsto_iff_dist_tendsto_zero.mp (hc vac).continuousAt.tendsto

/-- At a fixed positive dilation, joint-core continuity of a Stone line
controls every label-weighted amplitude norm on its annular support. -/
theorem high_spin_smooth (c : Constants) (j : ℕ) {u : ℝ} (hu : 0 < u)
    {B : ℝ → EndJ[c]} {D : ℝ → Amp}
    (hc : ∀ v : Core[c], Continuous (fun s => (B s v).val)) (hD : ∀ s, BroadLine c (D s) (B s))
    (hSupp : ∀ s q, D s q ≠ 0 → u⁻¹ • q ∈ trialPhysicalAnnulus c j 1) (I : Set ℝ) :
    BroadSmoothCurve I D := by
  let a := (Real.exp (-(j : ℝ)^4) / 2) * c.mass / c.hbar
  let b := (2 * bandScale j ^ 16) * c.mass / c.hbar
  let lo := u * a
  let hi := u * b
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have ha : 0 < a := by dsimp only [a]; positivity [c.quantum]
  have hb : 0 ≤ b := by dsimp only [b]; positivity [c.quantum]
  have hlo : 0 < lo := mul_pos hu ha
  have hhi : 0 ≤ hi := mul_nonneg hu.le hb
  have hRadius {q : Space3} (hq : u⁻¹ • q ∈ trialPhysicalAnnulus c j 1) :
      lo ≤ ‖q‖ ∧ ‖q‖ ≤ hi := by
    have hAnnulus := trialPhysicalAnnulus_legEnergy c j (r := 1) zero_lt_one hq
    have hLow : a ≤ ‖u⁻¹ • q‖ := by
      apply (div_le_iff₀ c.quantum).mpr
      rw [mul_comm ‖u⁻¹ • q‖ c.hbar]
      exact (le_div_iff₀ hMass).mp (by simpa only [div_one, legEnergy] using hAnnulus.1)
    have hHigh : ‖u⁻¹ • q‖ ≤ b := by
      apply (le_div_iff₀ c.quantum).mpr
      rw [mul_comm ‖u⁻¹ • q‖ c.hbar]
      exact (div_le_iff₀ hMass).mp (by simpa only [div_one, legEnergy] using hAnnulus.2)
    have hNorm : ‖q‖ = u * ‖u⁻¹ • q‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu).le, ← mul_assoc,
        mul_inv_cancel₀ hu.ne', one_mul]
    rw [hNorm]
    exact ⟨mul_le_mul_of_nonneg_left hLow hu.le, mul_le_mul_of_nonneg_left hHigh hu.le⟩
  have hDiffSupp (s t : ℝ) (q : Space3) (hq : (D s - D t) q ≠ 0) :
      lo ≤ ‖q‖ ∧ ‖q‖ ≤ hi := by
    by_cases hs : D s q = 0
    · apply hRadius
      apply hSupp t q
      intro ht
      exact hq (by simp only [Pi.sub_apply, hs, ht, sub_self])
    · exact hRadius (hSupp s q hs)
  have hPlain := spin_line_continuous c hc hD
  refine ⟨fun s _ => (hD s).amplitude, fun s _ m => (hD s).weighted m, hPlain.continuousOn, ?_⟩
  intro m t _
  have hLimit := (ampLp_tendsto (fun s => (hD s).amplitude) (hD t).amplitude).mp
    (hPlain.continuousWithinAt (s := I) (x := t)).tendsto
  apply (ampLp_tendsto (fun s => (hD s).weighted m) ((hD t).weighted m)).mpr
  refine squeeze_zero (g := fun s => spinDirectionWeight lo hi m * normAmp (D s - D t))
    (fun _ => Real.sqrt_nonneg _) (fun s => ?_) ?_
  · rw [← weightAmp_sub]
    exact (spinDirection_weighted (amplitude_sub (hD s).amplitude (hD t).amplitude)
      hlo hhi (hDiffSupp s t) m).2
  · simpa only [mul_zero] using hLimit.const_mul (spinDirectionWeight lo hi m)

end QG.Scalar.Fields

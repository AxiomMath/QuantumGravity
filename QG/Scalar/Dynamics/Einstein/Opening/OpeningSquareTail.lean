import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallSquare

/-! The incident square-energy tail at the opening cutoff. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Radiation
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The small opening branch gives the sharp initial square cut for
the inverse comparison. -/
theorem opening_square_tail (c : Constants) (W : Windows)
    {L b : ℕ → ℝ} {f : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : MiddleInput b f) (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-(23/32 : ℝ))) :
    ∀ᶠ n in atTop,
      let u := completedSectors.scaling (L n)
        (completedSectors.displacement (L n • f n) (v n))
      let R := (W.stage (L n^5) : ℝ)^(-11/16 : ℝ)/2
      let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      ‖u - Sq.P (Iic (R/4)) u‖ ≤ 2 * ((L n)^2)⁻¹ := by
  obtain ⟨K, _, hSquare⟩ := hx.opening_square c W hL hb
    (show (0 : ℝ) < 23/32 by norm_num) (by norm_num) hSmall
  let C := c.hbar^2 / c.length^2 * K
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let stage (n : ℕ) : ℝ := W.stage (L n^5)
  have hStageTop : Tendsto stage atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (W.unbounded.comp ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL))
  have hGap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).comp hStageTop
  filter_upwards [hL.eventually_gt_atTop 0, hStageTop.eventually_gt_atTop 0,
    hGap.eventually_ge_atTop (8*C), hSquare v hv 2 (by norm_num)]
    with n hL₀ hStage hLarge hClose
  intro u R Sq
  obtain ⟨z, hz, hSupport⟩ := hClose
  have hCap : C * (stage n)^(-(23/32 : ℝ)) ≤ R/4 := by
    calc
      _ ≤ ((stage n)^(1/32 : ℝ) * (stage n)^(-(23/32 : ℝ))) / 8 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
        calc
          _ = (8*C) * (stage n)^(-(23/32 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hStage.le _)
      _ = _ := by
        rw [← Real.rpow_add hStage, show (1/32 : ℝ) + -(23/32 : ℝ) = -11/16 by norm_num]
        dsimp only [R, stage]
        ring
  let S := relativeEntry_countSquareEnergy c.hbar
  let P := Sq.P (Iic (R/4))
  have hzFix : P z = z := by
    apply completedSectors.ext
    intro m
    filter_upwards [S.spectral_event completedSectors (Iic (R/4)) measurableSet_Iic m z,
      hSupport m] with k hk hSupport
    rw [hk]
    by_cases hNZ : completedSectors.wave m z k ≠ 0
    · have hNorm : ∑ i, ‖k i‖^2 < K * (stage n)^(-(23/32 : ℝ)) / c.length^2 := by
        apply (lt_div_iff₀ (sq_pos_of_pos hLength)).mpr
        rw [Finset.sum_mul]
        simpa only [frequency, mul_pow, mul_comm (c.length^2)] using hSupport hNZ
      have hValue : S.value m k ≤ R/4 := calc
        _ = c.hbar^2 * ∑ i, ‖k i‖^2 := by
          simp only [S, relativeEntry_countSquareEnergy, mul_pow, Finset.mul_sum]
        _ ≤ c.hbar^2 * (K * (stage n)^(-(23/32 : ℝ)) / c.length^2) :=
          mul_le_mul_of_nonneg_left hNorm.le (sq_nonneg _)
        _ = C * (stage n)^(-(23/32 : ℝ)) := by dsimp only [C]; ring
        _ ≤ _ := hCap
      rw [ite_eq_left (show S.value m k ∈ Iic (R/4) from hValue)]
    · rw [not_ne_iff.mp hNZ, ite_self]
  have hzNear : ‖u-z‖ ≤ ((L n)^2)⁻¹ := by
    calc
      _ ≤ L n ^ (-(2 : ℝ)) := hz
      _ = _ := by
        rw [Real.rpow_neg hL₀.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  change ‖u - P u‖ ≤ _
  calc
    _ ≤ ‖u-z‖ + ‖z-P u‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ = ‖u-z‖ + ‖P (z-u)‖ := by rw [map_sub, hzFix]
    _ ≤ ‖u-z‖ + ‖u-z‖ :=
      add_le_add le_rfl (((fromSpectral Sq).toEvents.contract measurableSet_Iic (z-u)).trans_eq
        (norm_sub_rev z u))
    _ ≤ _ := by rw [two_mul]; exact add_le_add hzNear hzNear

end QG.Scalar.Dynamics.Einstein

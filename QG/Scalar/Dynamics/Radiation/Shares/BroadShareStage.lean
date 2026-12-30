import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! The stage at all retained radii is comparable to the single stage
used to split the quadratic variation of a closing history. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}

private theorem broad_share_stage_power (hW : TrialOnsets W) :
    ∀ᶠ x : ℝ in atTop, W.stage (x^33) ≤ W.stage x + 2 := by
  obtain ⟨d,h₀,hGrow,hAt⟩ := hW.levels
  let R (i : ℕ) := (2:ℝ)^d i
  have hR (i : ℕ) : 1 < R i := lt_of_lt_of_le (by norm_num) (h₀ i)
  have atR (i : ℕ) : W.stage (R i) = i+3 := by
    refine hAt i _ ⟨le_rfl,?_⟩
    exact (lt_self_pow₀ (hR i) (by omega : 1 < i+5)).trans_le (hGrow i)
  filter_upwards [W.unbounded.eventually_ge_atTop 36,eventually_ge_atTop (1:ℝ)] with x hx hx₁
  let i := W.stage x - 2
  have hxR : x ≤ R i := by
    by_contra! h
    have hu := W.increasing h.le
    rw [atR] at hu
    unfold i at hu
    omega
  have hPow : x^33 ≤ R (i+1) := calc
    _ ≤ R i ^ 33 := pow_le_pow_left₀ (zero_le_one.trans hx₁) hxR _
    _ ≤ R i ^ (i+5) := pow_le_pow_right₀ (hR i).le (by unfold i; omega)
    _ ≤ _ := hGrow i
  have hu := W.increasing hPow
  rw [atR] at hu
  unfold i at hu
  omega

def broadShareStage (W : Windows) (l : ℝ) : ℝ := W.stage (l^(98/100:ℝ))

theorem broad_share_stage_top (W : Windows) : Tendsto (broadShareStage W) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (tendsto_rpow_atTop (by norm_num :
    (0:ℝ) < 98/100)))

theorem broad_share_stages (hW : TrialOnsets W) (hw : Scheduled W j₀ w) :
    ∀ᶠ l : ℝ in atTop, 2 ≤ broadShareStage W l ∧
      ∀ i, l^(98/100:ℝ) ≤ r (w.d+i) → r (w.d+i) ≤ l^32 →
        broadShareStage W l ≤ w.J i ∧ w.J i ≤ 2 * broadShareStage W l := by
  filter_upwards [eventually_ge_atTop (1:ℝ), (broad_share_stage_top W).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 98/100)).eventually
      (broad_share_stage_power hW)] with l hl hs hp
  refine ⟨hs,?_⟩
  intro i h₁ h₂
  rw [hw.index]
  refine ⟨Nat.cast_le.mpr (W.increasing h₁),?_⟩
  have hu : r (w.d+i) ≤ (l^(98/100:ℝ))^33 := by
    refine h₂.trans ?_
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hl), ← Real.rpow_natCast l 32]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hJ : (W.stage (r (w.d+i)):ℝ) ≤ broadShareStage W l + 2 := by
    unfold broadShareStage
    exact_mod_cast (W.increasing hu).trans hp
  exact hJ.trans (by linarith only [hs])

/-- Use the same square of the logarithmic cutoff at all signed waits. -/
def broadShare (W : Windows) (δ a l b : ℝ) : ℝ :=
  (newtonColourLogFactor δ a (broadShareStage W l) (b^2))^2

theorem broad_share_unit (W : Windows) (δ a l b : ℝ) :
    broadShare W δ a l b ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, by
    unfold broadShare
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (newtonColourCut_bound δ a (broadShareStage W l) (b^2) 0)⟩

end QG.Scalar.Dynamics.Radiation

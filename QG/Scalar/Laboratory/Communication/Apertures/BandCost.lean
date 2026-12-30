import QG.Scalar.Laboratory.Communication.Apertures.BandLoss
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightScale
import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison

/-! The order-zero part of the signed cost controls the distance
from physical columns to the adjoint band read, including its phase. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q : ℕ} {δ a : ℝ} {U : Canonical.Timing.StockBand A j δ}
  {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}

def physicalLift (x : Realized c) (T : x.H.E →L[ℂ] FrameSpace x.H) (a : ℝ) (j : ℕ)
    {u : ℕ → Forty → x.H.E} (hu : ∀ i, MemLp (u i) 2 volume) (i : ℕ) : x.H.E :=
  x.J (bandLift T a j hu i)

theorem BandReader.costThrough_lift (hT : BandReader x S j T)
    {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E} {R : ℝ≥0∞}
    (hf : FrameEstimate U.labels U.P u R) (hc : Canonical.Timing.costThrough U q a v u) :
    centreColumnError v (physicalLift x T a j hf.finite) ≤
      2 * (ENNReal.ofReal ((j : ℝ)^(-2 * (q : ℤ))) + bandLoss j R) := by
  obtain ⟨b, hb, _, _, h⟩ := hc
  have h0 := h 0 (Nat.zero_le q)
  simp only [QG.Scalar.Laboratory.labPriceSq_zero] at h0
  have hEq : centreColumnError v (physicalLift x T a j hf.finite) =
      centreColumnError (x.J.symm ∘ v) (bandLift T a j hf.finite) := by
    refine tsum_congr fun i => ?_
    rw [Function.comp_apply, physicalLift, ← x.J.norm_map (x.J.symm (v i) - bandLift T a j hf.finite i), map_sub, x.J.apply_symm_apply]
  rw [hEq]
  apply (centreColumnError_le _ (fun i => cis (-baseMass j * (a + physicalS j)) • U.P (b i)) _).trans
  have hPlace := hT.placement hf hb a
  rw [centreColumnError_symm] at hPlace
  exact mul_le_mul' le_rfl (add_le_add h0 hPlace)

/-- Uniformity in every positive graph order, date, opening and flag. -/
theorem eventually_physicalLift_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {q : ℕ}, 1 ≤ q →
      2 * (ENNReal.ofReal ((j : ℝ)^(-2 * (q : ℤ))) + bandLoss j (rapidCost j 1)) ≤
        ENNReal.ofReal ε := by
  have hLim : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_rapid_scale 1,
    hLim.eventually_le_const (show 0 < ε / 10 by positivity)] with j hj hS hSmall q hq
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hJ : (j : ℝ)^(-2 * (q : ℤ)) ≤ ε / 10 := by
    refine le_trans (zpow_le_zpow_right₀ hj' (show (-2 * (q : ℤ)) ≤ -1 by omega)) ?_
    rwa [zpow_neg_one]
  have hR : (physicalS j)^(-4 : ℤ) ≤ ε / 10 := by
    have hOne : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
    refine le_trans (zpow_le_zpow_right₀ hOne (show (-4:ℤ) ≤ -1 by norm_num)) ?_
    simpa only [Nat.cast_one, zpow_neg_one] using hS.trans (by
      simpa only [Nat.cast_one, zpow_neg_one] using hSmall)
  have h₁ : rapidCost j 1 ≤ ENNReal.ofReal (ε / 10) := by
    simpa only [rapidCost, Nat.cast_one, zpow_neg_one] using ENNReal.ofReal_le_ofReal hSmall
  have hP : 0 ≤ ε / 10 := by positivity
  unfold bandLoss
  refine (mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hJ)
    (mul_le_mul' le_rfl (add_le_add h₁ (ENNReal.ofReal_le_ofReal hR))))).trans_eq ?_
  rw [← ENNReal.ofReal_add hP hP, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← ENNReal.ofReal_add hP (by positivity),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end QG.Scalar.Measurements.Laboratory

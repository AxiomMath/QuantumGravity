import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadBounds

/-! The logarithmic cut gives a uniform load gain on the near
shells. The same gain on the low-frequency shells comes directly
from their radius. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open private opening_far_ratio from QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadBounds

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {N : ℕ} (w : SplittingWindows N c)

/-- The alternatives refer to exactly the two parts of BroadSymbol. -/
def OpeningActive (δ a L B : ℝ) (f : Amp) (i : ℕ) : Prop :=
  let R := idealColourCutRadius w i
  L^(98/100:ℝ) ≤ R ∧
    (L^(102/100:ℝ) ≤ R ∨
      newtonColourLogFactor δ a (w.J i) (newtonProfileCentre c L B (1/R) f) ≠ 0)

theorem opening_active_load {δ a A : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) :
    ∃ K ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {B : ℝ}, 0 < B → B ≤ A*L →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 2) f) →
        normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        ∀ i, OpeningActive w δ a L B f i →
          let u := wickVertexDyadicStageLength (w.J i)
          openingLoad w i L f ≤ K * u^2 * (w.J i)^(-1/8:ℝ) := by
  let H := 24 / min c.length 1
  have hc : 0 < min c.length 1 :=
    lt_min (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) zero_lt_one
  have hH : 0 < H := by unfold H; positivity
  let K := max (144^2) (H * Real.sqrt (δ^2/a))
  refine ⟨K, (by norm_num : (1:ℝ) ≤ 144^2).trans (le_max_left ..),?_⟩
  filter_upwards [opening_charge_window c hA, opening_far_ratio w, eventually_gt_atTop (0:ℝ)]
    with L hCut hFar hL B hB hTop f hf hf₂ h₂ i hi u
  let R := idealColourCutRadius w i
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hJ : 1 < w.J i := (by norm_num : (1:ℝ) < 3).trans_le (w.stage i).1
  obtain ⟨hMin,hActive⟩ := hi
  rcases hActive with h | h
  · calc
      _ ≤ (144*u)^2 * (w.J i)^(-1/8:ℝ) :=
        (opening_load_geometric w hL i hf hf₂ h₂).trans (mul_le_mul_of_nonneg_left
          ((min_le_left ..).trans (hFar i h)) (sq_nonneg _))
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        exact le_max_left ..
  let q := newtonProfileCentre c L B (1/R) f
  have hCharge : (openingLoad w i L f)^2 ≤ (H*u)^2 * q :=
    opening_local_charge w i hL (hCut hB hTop hMin) hf
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans hCharge) (by unfold H; positivity)
  have hQ : q ≤ δ^2 / a * (w.J i)^(-1/4:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' ha).mpr (newtonColourCut_active _ _ _ _ 0 hδ ha hJ hq h)
  have hBound : openingLoad w i L f ≤
      H * Real.sqrt (δ^2/a) * u * (w.J i)^(-1/8:ℝ) := by
    apply (sq_le_sq₀ (openingLoad_nonneg ..) (by positivity)).mp
    refine hCharge.trans ((mul_le_mul_of_nonneg_left hQ (sq_nonneg _)).trans_eq ?_)
    rw [mul_pow (H * _ * u), mul_pow (H * _), mul_pow H (Real.sqrt _), Real.sq_sqrt (by positivity),
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ w.J i),
      show (-1/8:ℝ) * (2:ℕ) = -1/4 by norm_num]
    ring
  exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..)
    (le_self_pow₀ hu (by decide : (2:ℕ) ≠ 0)) (by positivity)
    (by unfold K; positivity)) (by positivity))

end QG.Scalar.Dynamics.Einstein

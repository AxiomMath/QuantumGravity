import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPrices
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadPairBounds
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadPureBounds

/-! Joint-column control for the quadratic and pure cubic shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- Fixed-order shell prices control the retained quadratic kernel and the
pure cubic kernel multiplied by the dilation. -/
theorem broad_cubic_control (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hp : BroadPrices w L y) (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n^32)
    {Q : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧
      ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))), BroadKernel C w (i n) hl hf (Q n)) :
    BroadControlled Jc L Q ∧ ∃ T : ℕ → EndJ, BroadControlled Jc L (fun n => (L n : ℂ) • T n) ∧
      ∀ᶠ n in atTop, ∃ hl : 1 ≤ L n, ∀ v,
        (T n v).1 = (completedSectors.scaling (L n)).symm (newtonCubicShell C w (i n)
          (newtonCubicScaled c hl (newtonJointToFree completedSectors c v))) := by
  constructor
  · apply BroadControlled.of_bounds hL
    intro m
    obtain ⟨A, hA, hShell⟩ := hp m
    obtain ⟨K, hK, hPair⟩ := broad_pair_bounds C w m
    refine ⟨m + 3, fun n => K * A n^123, broad_subpower_price hL hA K 123, ?_⟩
    filter_upwards [h, hi, hShell] with n hn hRadius hAn
    obtain ⟨hy, hl, hf, hQ⟩ := hn
    let r := idealColourCutRadius w (i n)
    have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w (i n))
    have hMin : min (L n / r) (r / L n) ≤ 1 := by
      rcases le_total (L n) r with hle | hle
      · exact (min_le_left _ _).trans ((div_le_one hr).mpr hle)
      · exact (min_le_right _ _).trans ((div_le_one (zero_lt_one.trans_le hl)).mpr hle)
    have hSqrt := (Real.sqrt_le_sqrt hMin).trans_eq Real.sqrt_one
    have hCoeff := mul_nonneg hK (pow_nonneg (zero_le_one.trans hAn.one) 123)
    exact movingCoreBound_mono (mul_le_of_le_one_right hCoeff hSqrt)
      (hPair hl hy hf hAn (i n) hRadius (Q n) hQ)
  · classical
    obtain ⟨K, hK, hPure⟩ := broad_pure_bounds C w
    let T (n : ℕ) : EndJ := if hl : 1 ≤ L n then (hPure hl (i n)).choose else 0
    have hT {n : ℕ} (hl : 1 ≤ L n) : T n = (hPure hl (i n)).choose := dite_eq_left hl
    have hLarge := hL.eventually_ge_atTop 1
    refine ⟨T, ?_, ?_⟩
    · apply BroadControlled.of_bounds hL
      intro m
      obtain ⟨A, hA, hShell⟩ := hp m
      refine ⟨m + 6, fun n => K m * A n^(m + 123), broad_subpower_price hL hA (K m) (m + 123), ?_⟩
      filter_upwards [hLarge, hi, hShell] with n hl hRadius hAn
      rw [hT hl]
      have hStage := (hAn.shell (i n) hRadius).2.1
      have hStage₀ := zero_le_one.trans (idealColourCut_stage w (i n)).1
      exact movingCoreBound_mono
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hStage₀ hStage _) (hK m))
        ((hPure hl (i n)).choose_spec.2 m)
    · filter_upwards [hLarge] with n hl
      exact ⟨hl, by rw [hT hl]; exact (hPure hl (i n)).choose_spec.1⟩

end QG.Scalar.Dynamics.Radiation

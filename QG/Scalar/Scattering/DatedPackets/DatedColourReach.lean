import QG.Scalar.Scattering.DatedPackets.DatedColourFloor
import QG.Scalar.Scattering.Products.PoleDyadTail
import QG.Scalar.Scattering.Products.PoleRotation

/-! A uniform output energy ball for the scheduled projected colour shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice

/-- Every scheduled projected shell sends the input energy ball at
`c.hbar / L` into the ball at `c.hbar * L ^ (-1 + ε)`, eventually in `L`. -/
theorem datedColour_reach {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1 / 4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {ε : ℝ} (hε : 0 < ε) :
    let r (n : ℕ) := (2 : ℝ) ^ (w.d + n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
      ∀ U : Op H, (∀ u v,
        ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n)
          S (w.cap n) (w.F n) D u v) →
      ∀ v : H.E, (S.fock c.hbar).energy.P (Iic (c.hbar * (1 / L))) v = v →
      let y := wickVertexDyadic_projectedShell S c.hbar (w.C₁ / r n) (w.C₂ / (r n)^2)
        (U + U.adjoint) v
      (S.fock c.hbar).energy.P (Iic (c.hbar * L ^ (-1 + ε))) y = y := by
  intro r ℓ
  let K := 4 * w.C₁ / c.hbar
  have hC₁ : 0 ≤ w.C₁ := (mul_nonneg (by norm_num) c.quantum.le).trans w.energy
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) hC₁) c.quantum.le
  have hStage (n : ℕ) : 1 ≤ ℓ n ∧ ℓ n ≤ 3 + Real.log (1 + r n) :=
    colour_length (w.stage n).1 (w.stage n).2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 : ℝ),
    poleDyad_annular hK zero_lt_one hε] with L hL hPow hTail
  intro n H S D hD U hU v hv y
  have hr : 0 < r n := by dsimp only [r]; positivity
  have hℓ : 1 ≤ ℓ n := (hStage n).1
  by_cases hOff : 24 * r n * ℓ n < L
  · have hy : y = 0 := datedColour_floor C c R ρ hr hℓ (w.I n) (w.meets n)
      S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) D (w.C₁ / r n) (w.C₂ / (r n)^2)
      U hU hL v hv hOff
    rw [hy, map_zero]
  have hOneShell := hTail w.d ℓ hStage {n} (by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    simpa only [mul_one, r] using le_of_not_gt hOff)
  have hRate : K / r n ≤ L ^ (-1 + ε) := by
    calc
      _ = K * 1 / r n := by rw [mul_one]
      _ ≤ K * ℓ n ^ 120 / r n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hℓ) hK) hr.le
      _ ≤ _ := by simpa only [Finset.sum_singleton] using hOneShell
  have hWidth : 2 * (w.C₁ / r n) ≤ c.hbar * L ^ (-1 + ε) / 2 := by
    calc
      _ = (c.hbar / 2) * (K / r n) := by dsimp only [K]; field_simp [c.quantum.ne', hr.ne']; ring
      _ ≤ (c.hbar / 2) * L ^ (-1 + ε) :=
        mul_le_mul_of_nonneg_left hRate (div_nonneg c.quantum.le (by norm_num))
      _ = _ := by ring
  have hInput : 1 / L ≤ L ^ (-1 + ε) / 2 := by
    calc
      _ = L⁻¹ * ((2 : ℝ) / 2) := by norm_num [one_div]
      _ ≤ L⁻¹ * (L ^ ε / 2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hPow (by norm_num)) (inv_nonneg.mpr hL.le)
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_neg_one, mul_div_assoc]
  have hCap : c.hbar * (1 / L) + 2 * (w.C₁ / r n) ≤ c.hbar * L ^ (-1 + ε) := by
    calc
      _ ≤ c.hbar * (L ^ (-1 + ε) / 2) + c.hbar * L ^ (-1 + ε) / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hInput c.quantum.le) hWidth
      _ = _ := by ring
  let E := (S.fock c.hbar).energy
  let b := c.hbar * (1 / L) + 2 * (w.C₁ / r n)
  let B := c.hbar * L ^ (-1 + ε)
  have hFix : E.P (Iic b) y = y :=
    datedColour_energy C c R hρ hρ₀ hρ₁ hr hℓ (w.I n) (w.meets n) (w.covers n)
      S hD (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) U hU
      (div_le_div_of_nonneg_right w.energy hr.le) (div_le_div_of_nonneg_right w.square (sq_nonneg _))
      (c.hbar * (1 / L)) v hv
  change E.P (Iic B) y = y
  calc
    _ = (E.P (Iic B) * E.P (Iic b)) y := by rw [mul_apply_eq_comp, hFix]
    _ = y := by
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_right.mpr (Iic_subset_Iic.mpr hCap), hFix]

end QG.Scalar.Scattering

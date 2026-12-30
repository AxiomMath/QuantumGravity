import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquareGuards
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius

/-! The low-energy projection supplies the two guards for the outer square cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false

private theorem broad_pair_square_price (W : Windows) :
    ∀ᶠ l : ℝ in atTop, l^(-1/4 : ℝ) ≤ outerSquarePrice W l := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (opening_radius_slow W (ρ := 1) zero_lt_one hNat (1/16) (by norm_num))
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (N : ℝ)] with l hl hNl
  have hl₀ : 0 < l := by linarith
  let n : ℕ := ⌈l⌉₊
  have hLn : l ≤ (n : ℝ) := Nat.le_ceil l
  have hn : N ≤ n := by exact_mod_cast hNl.trans hLn
  have hSlow := hN n hn
  have hRadius := opening_radius_pos W zero_lt_one (n : ℝ)
  rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
  have hDn : (1 + (W.stage ((n : ℝ)^5) : ℝ)) ≤ (n : ℝ)^(1/8 : ℝ) := calc
    _ = ((openingRadius W 1 (n : ℝ))⁻¹)^2 := by
      rw [openingRadius, one_div, inv_inv, Real.sq_sqrt (by positivity)]
    _ ≤ ((n : ℝ)^(1/16 : ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
    _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have hnSq : (n : ℝ) ≤ l^2 := calc
    _ ≤ l+1 := (Nat.ceil_lt_add_one hl₀.le).le
    _ ≤ 2*l := by linarith
    _ ≤ l^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hl hl₀.le
  have hStage : (W.stage (l^5) : ℝ) ≤ W.stage ((n : ℝ)^5) := by
    exact_mod_cast W.increasing (pow_le_pow_left₀ hl₀.le hLn 5)
  have hDen : 1 + (W.stage (l^5) : ℝ) ≤ l^(1/4 : ℝ) := calc
    _ ≤ 1 + (W.stage ((n : ℝ)^5) : ℝ) := by gcongr
    _ ≤ (n : ℝ)^(1/8 : ℝ) := hDn
    _ ≤ (l^2)^(1/8 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg n) hnSq (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl₀.le]; norm_num
  unfold outerSquarePrice
  rw [one_div, show (-1/4 : ℝ) = -(1/4) by norm_num, Real.rpow_neg hl₀.le]
  exact inv_anti₀ (by positivity) hDen

/-- Projecting to the low total-energy window also enforces the outer
square cap when the original wave has the low-energy square bound. -/
theorem broad_pair_floor_cut (c : Constants) (W : Windows) :
    ∀ᶠ l : ℝ in atTop, ∀ {z : completedHilbert.E},
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
        Canonical.RadialDelay.energy c k ≤ l^(2/3 : ℝ) →
        (∑ i, frequency c (k i)^2) < l^(-1/4 : ℝ)) →
      let y := (base c).F.energy.P (Iic (c.mass*l^(2/3 : ℝ))) z
      boundedEnergy (base c) (c.mass*l^3) y ∧
        QG.Scalar.Integration.SquareCap (base c) (Real.sqrt (1/(1+(W.stage (l^5) : ℝ)))) y := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_pair_square_price W] with l hl hPrice
  intro z hSquare y
  let D := c.mass*l^(2/3 : ℝ)
  let Q := (base c).F.energy.P (Iic D)
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    rw [← (base c).F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hD : boundedEnergy (base c) D y := DFunLike.congr_fun hQQ z
  have hUpper : D ≤ c.mass*l^3 := by
    apply mul_le_mul_of_nonneg_left _ hMass.le
    rw [← Real.rpow_natCast l 3]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine ⟨boundedEnergy_mono hUpper hD, ?_⟩
  intro m
  filter_upwards [energy_wave (x := base c) (measurableSet_Iic (a := D)) m z, hSquare m]
    with k hk hSquare σ hσ
  change completedSectors.wave m y k σ ≠ 0 at hσ
  change completedSectors.wave m y k =
    (if (freeTotal c.hbar k).1 ∈ Iic D then completedSectors.wave m z k else 0) at hk
  have hCut : (freeTotal c.hbar k).1 ∈ Iic D := by
    by_contra h
    rw [ite_eq_right h] at hk
    exact hσ (congrFun hk σ)
  rw [ite_eq_left hCut] at hk
  have hz : completedSectors.wave m z k ≠ 0 := fun he => hσ (congrFun (hk.trans he) σ)
  have hEnergy : Canonical.RadialDelay.energy c k ≤ l^(2/3 : ℝ) :=
    (div_le_iff₀ hMass).mpr (by simpa only [D, mul_comm] using (mem_Iic.mp hCut))
  change (∑ i, frequency c (k i)^2) < (Real.sqrt (outerSquarePrice W l))^2
  rw [Real.sq_sqrt (by unfold outerSquarePrice; positivity)]
  exact (hSquare hz hEnergy).trans_le hPrice

end QG.Scalar.Dynamics.Radiation
